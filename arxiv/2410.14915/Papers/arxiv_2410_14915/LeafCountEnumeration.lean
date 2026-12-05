module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe E. Shiff, Noah A. Rosenberg,
   "Enumeration of rooted binary perfect phylogenies", arXiv:2410.14915 (v1),
   https://arxiv.org/abs/2410.14915v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14915.SampleSizeEnumeration

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-!
# Enumeration of Rooted Binary Perfect Phylogenies by Sample Size and Leaf Count (§4)

This module formalizes Section 4 of Chloe E. Shiff and Noah A. Rosenberg,
*"Enumeration of rooted binary perfect phylogenies"* (`arXiv:2410.14915v1`):

1. **Two-parameter recurrence (`Proposition 6`, , eq.
   )**:
   - `two_mul_bLeaf_eq`, `bLeaf_rec_odd_or_odd`, `bLeaf_rec_even_even`, `bLeaf_rec`, and the
     $s = n$ specialization `bLeaf_self_eq_u_rec` recovering eq. .
2. **Table 2, Figure 4, and Closed Forms (§4.1)**:
   - `bLeaf_eight_six_eq`: $b_{8,6} = 61$ (`Figure 4`) and per-`(j, i)` subtree group breakdown
     `fig4_group_counts`.
   - `bLeaf_table_values` and `bLeaf_table_extra_entries`: exact verification of all 105 nonzero
     entries of Table 2 ($1 \le n \le s \le 14$).
   - `bLeaf_two_right` (`Corollary 7`, , eq. ):
     $b_{s,2} = \lfloor s / 2 \rfloor$.
   - `bLeaf_three_right` (`Corollary 8`, , eq. ) and
     `fig5_three_leaf_counts` (`Figure 5`):
     $b_{s,3} = \lfloor (s - 1) / 2 \rfloor \lceil (s - 1) / 2 \rceil$.
   - `bLeaf_four_right_odd`, `bLeaf_four_right_even`, and `bLeaf_four_right`
     (`Corollary 9`, , eq. ), together with the intermediate
     summation identities `sum_bLeaf_three_odd`, `sum_bLeaf_two_mul_odd`,
     `sum_bLeaf_three_even`, and `sum_bLeaf_two_mul_even` (eqs. ,
     , , ).
3. **Generating Functions $B_n(z)$ (`Proposition 10`, , §4.2)**:
   - `BLeafSeries` and `BLeafRatSeries`.
   - `BLeafSeries_one` and `BLeafSeries_one_eq`: $B_1(z) = \frac{z}{1 - z}$ (`Proposition 10(i)`).
   - `BLeafSeries_rec`: $B_n(z) = \sum_{j=1}^{n-1} \frac{1}{2} B_{n-j}(z) B_j(z) +
     \frac{1}{2} B_{n/2}(z^2)$ (`Proposition 10(ii)`, eq. ).
   - Explicit rational forms `BLeafSeries_two`, `BLeafSeries_three`, and `BLeafSeries_four`.

## Source correspondence

- `ShiffRosenberg-ForArxivSubmission.tex`:
  - Section 4.1:
    `two_mul_bLeaf_eq`, `bLeaf_rec`, `bLeaf_eight_six_eq`, `bLeaf_table_values`,
    `bLeaf_two_right`, `bLeaf_three_right`, `bLeaf_four_right`.
  - Section 4.2 (, eqs. , ,
    , ):
    `BLeafSeries`, `BLeafSeries_one`, `BLeafSeries_rec`, `BLeafSeries_two`,
    `BLeafSeries_three`, `BLeafSeries_four`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset PowerSeries

namespace Papers.arxiv_2410_14915

/-! ### 1. Recurrence for $b_{s,n}$ (`Proposition 6`, `eq: binary_rec`) -/

private def leafPhylogenyLeEquiv (s : ℕ) :
    {P : PerfectPhylogeny // P.sampleSize ≤ s} ≃
      Σ k : Finset.Icc 1 s, {P : PerfectPhylogeny // P.sampleSize = k.1} where
  toFun P := ⟨⟨P.1.sampleSize, Finset.mem_Icc.mpr ⟨P.1.sampleSize_pos, P.2⟩⟩, ⟨P.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by rw [p.2.2]; exact (Finset.mem_Icc.mp p.1.2).2⟩
  left_inv _ := rfl
  right_inv | ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ => rfl

private instance instFintypeLeafPhylogenyLe (s : ℕ) :
    Fintype {P : PerfectPhylogeny // P.sampleSize ≤ s} :=
  Fintype.ofEquiv _ (leafPhylogenyLeEquiv s).symm

private def leafPairPred (s n : ℕ)
    (p : Sym2 {Q : PerfectPhylogeny // Q.sampleSize ≤ s}) : Prop :=
  sym2SampleSize (p.map Subtype.val) = s ∧ sym2NumLeaves (p.map Subtype.val) = n

private instance instDecidableLeafPairPred (s n : ℕ) :
    DecidablePred (leafPairPred s n) := fun p ↦
  inferInstanceAs (Decidable
    (sym2SampleSize (p.map Subtype.val) = s ∧ sym2NumLeaves (p.map Subtype.val) = n))

private def restrictToSampleLe (s : ℕ) (hs : 1 ≤ s) (Q : PerfectPhylogeny) :
    {R : PerfectPhylogeny // R.sampleSize ≤ s} :=
  if hQ : Q.sampleSize ≤ s then ⟨Q, hQ⟩ else ⟨trivialPhylogeny 1, by simp; omega⟩

private lemma restrictToSampleLe_val {s : ℕ} (hs : 1 ≤ s) {Q : PerfectPhylogeny}
    (hQ : Q.sampleSize ≤ s) :
    (restrictToSampleLe s hs Q).1 = Q := by
  simp [restrictToSampleLe, hQ]

private lemma leafPairPred_map_restrictToSampleLe {s n : ℕ} (hs : 1 ≤ s)
    (p : Sym2 PerfectPhylogeny) (hsumS : sym2SampleSize p = s) (hsumN : sym2NumLeaves p = n) :
    leafPairPred s n (p.map (restrictToSampleLe s hs)) := by
  induction p using Sym2.ind with
  | _ Q₁ Q₂ =>
    change Q₁.sampleSize + Q₂.sampleSize = s at hsumS
    change Q₁.numLeaves + Q₂.numLeaves = n at hsumN
    change (restrictToSampleLe s hs Q₁).1.sampleSize +
        (restrictToSampleLe s hs Q₂).1.sampleSize = s ∧
      (restrictToSampleLe s hs Q₁).1.numLeaves +
        (restrictToSampleLe s hs Q₂).1.numLeaves = n
    rw [restrictToSampleLe_val hs (by omega), restrictToSampleLe_val hs (by omega)]
    exact ⟨hsumS, hsumN⟩

private lemma map_val_map_restrictToSampleLe {s : ℕ} (hs : 1 ≤ s)
    (p : Sym2 PerfectPhylogeny) (hsumS : sym2SampleSize p = s) :
    (p.map (restrictToSampleLe s hs)).map Subtype.val = p := by
  induction p using Sym2.ind with
  | _ Q₁ Q₂ =>
    change Q₁.sampleSize + Q₂.sampleSize = s at hsumS
    change s((restrictToSampleLe s hs Q₁).1, (restrictToSampleLe s hs Q₂).1) = s(Q₁, Q₂)
    rw [restrictToSampleLe_val hs (by omega), restrictToSampleLe_val hs (by omega)]

private def leafEquivSym2 {s n : ℕ} (hn : 2 ≤ n) (hns : n ≤ s) :
    {P : PerfectPhylogeny // P.sampleSize = s ∧ P.numLeaves = n} ≃
      {p : Sym2 {Q : PerfectPhylogeny // Q.sampleSize ≤ s} // leafPairPred s n p} where
  toFun := fun ⟨P, hsP, hnP⟩ ↦
    have hP2 : 2 ≤ P.numLeaves := hnP ▸ hn
    let p := nonTrivialPhylogenyEquivSym2 ⟨P, hP2⟩
    have hsumS : sym2SampleSize p = s :=
      (sym2SampleSize_nonTrivialPhylogenyEquivSym2 ⟨P, hP2⟩).trans hsP
    have hsumN : sym2NumLeaves p = n :=
      (sym2NumLeaves_nonTrivialPhylogenyEquivSym2 ⟨P, hP2⟩).trans hnP
    ⟨p.map (restrictToSampleLe s (by omega)),
      leafPairPred_map_restrictToSampleLe (by omega) p hsumS hsumN⟩
  invFun := fun ⟨p, hsP, _⟩ ↦
    let q := nonTrivialPhylogenyEquivSym2.symm (p.map Subtype.val)
    ⟨q.1,
      (sym2SampleSize_nonTrivialPhylogenyEquivSym2 q).symm.trans (by simpa [q] using hsP),
      (sym2NumLeaves_nonTrivialPhylogenyEquivSym2 q).symm.trans (by
        simpa [q] using ‹sym2NumLeaves (p.map Subtype.val) = n›)⟩
  left_inv := fun ⟨P, hsP, hnP⟩ ↦ Subtype.ext <| by
    have hP2 : 2 ≤ P.numLeaves := hnP ▸ hn
    let p := nonTrivialPhylogenyEquivSym2 ⟨P, hP2⟩
    have hsumS : sym2SampleSize p = s :=
      (sym2SampleSize_nonTrivialPhylogenyEquivSym2 ⟨P, hP2⟩).trans hsP
    dsimp only
    rw [map_val_map_restrictToSampleLe (by omega) p hsumS, Equiv.symm_apply_apply]
  right_inv := fun ⟨p, hsP, hnP⟩ ↦ Subtype.ext <|
    sym2_map_injective Subtype.val_injective <| by
      let q := nonTrivialPhylogenyEquivSym2.symm (p.map Subtype.val)
      have hq : nonTrivialPhylogenyEquivSym2 q = p.map Subtype.val :=
        Equiv.apply_symm_apply nonTrivialPhylogenyEquivSym2 (p.map Subtype.val)
      change ((nonTrivialPhylogenyEquivSym2 q).map (restrictToSampleLe s (by omega))).map
        Subtype.val = p.map Subtype.val
      rw [hq]
      induction p using Sym2.ind with
      | _ Q₁ Q₂ =>
        change s((restrictToSampleLe s (by omega) Q₁.1).1,
          (restrictToSampleLe s (by omega) Q₂.1).1) = s(Q₁.1, Q₂.1)
        rw [restrictToSampleLe_val (by omega) Q₁.2, restrictToSampleLe_val (by omega) Q₂.2]

/-- Natural-number recurrence for `bLeaf s n` (`Proposition 6`, ):
for `2 ≤ n ≤ s`,
`2 * bLeaf s n = (∑ j ∈ Ico 1 n, ∑ i ∈ Icc j (s - n + j), bLeaf (s - i) (n - j) * bLeaf i j) +
if Even s ∧ Even n then bLeaf (s / 2) (n / 2) else 0`. -/
theorem two_mul_bLeaf_eq {s n : ℕ} (hn : 2 ≤ n) (hns : n ≤ s) :
    2 * bLeaf s n =
      (∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc j (s - n + j),
        bLeaf (s - i) (n - j) * bLeaf i j) +
        if Even s ∧ Even n then bLeaf (s / 2) (n / 2) else 0 := by
  let S := {Q : PerfectPhylogeny // Q.sampleSize ≤ s}
  rw [bLeaf_def, Fintype.card_congr (leafEquivSym2 hn hns),
    two_mul_card_sym2_subtype (leafPairPred s n)]
  have hpair :
      {q : S × S // leafPairPred s n s(q.1, q.2)} ≃
        Σ j : Finset.Ico 1 n, Σ i : Finset.Icc j.1 (s - n + j.1),
          {P : PerfectPhylogeny // P.sampleSize = s - i.1 ∧ P.numLeaves = n - j.1} ×
          {P : PerfectPhylogeny // P.sampleSize = i.1 ∧ P.numLeaves = j.1} :=
    { toFun := fun ⟨⟨⟨Q₁, _⟩, ⟨Q₂, _⟩⟩, hsSum, hnSum⟩ ↦
        have h1 : Q₁.sampleSize + Q₂.sampleSize = s := hsSum
        have h2 : Q₁.numLeaves + Q₂.numLeaves = n := hnSum
        have hL1 := Q₁.numLeaves_pos
        have hL2 := Q₂.numLeaves_pos
        have hLS1 := Q₁.numLeaves_le_sampleSize
        have hLS2 := Q₂.numLeaves_le_sampleSize
        have hj : Q₂.numLeaves ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hL2, by omega⟩
        have hi : Q₂.sampleSize ∈ Finset.Icc Q₂.numLeaves (s - n + Q₂.numLeaves) :=
          Finset.mem_Icc.mpr ⟨hLS2, by omega⟩
        ⟨⟨Q₂.numLeaves, hj⟩, ⟨Q₂.sampleSize, hi⟩,
          ⟨⟨Q₁, by dsimp only; omega, by dsimp only; omega⟩, ⟨Q₂, rfl, rfl⟩⟩⟩
      invFun := fun ⟨⟨j, hj⟩, ⟨i, hi⟩, ⟨⟨Q₁, hs₁, hn₁⟩, ⟨Q₂, hs₂, hn₂⟩⟩⟩ ↦
        have hj' : 1 ≤ j ∧ j < n := Finset.mem_Ico.mp hj
        have hi' : j ≤ i ∧ i ≤ s - n + j := Finset.mem_Icc.mp hi
        have h1s : Q₁.sampleSize = s - i := hs₁
        have h1n : Q₁.numLeaves = n - j := hn₁
        have h2s : Q₂.sampleSize = i := hs₂
        have h2n : Q₂.numLeaves = j := hn₂
        ⟨⟨⟨Q₁, by omega⟩, ⟨Q₂, by omega⟩⟩,
          ⟨by change Q₁.sampleSize + Q₂.sampleSize = s; omega,
           by change Q₁.numLeaves + Q₂.numLeaves = n; omega⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨j, hj⟩, ⟨i, hi⟩, ⟨⟨Q₁, hs₁, hn₁⟩, ⟨Q₂, hs₂, hn₂⟩⟩⟩ ↦ by
        obtain rfl : Q₂.numLeaves = j := hn₂
        obtain rfl : Q₂.sampleSize = i := hs₂
        rfl }
  have hpairCard :
      Fintype.card {q : S × S // leafPairPred s n s(q.1, q.2)} =
        ∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc j (s - n + j),
          bLeaf (s - i) (n - j) * bLeaf i j := by
    rw [Fintype.card_congr hpair, Fintype.card_sigma, ← Finset.sum_attach (Finset.Ico 1 n)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_sigma, ← Finset.sum_attach (Finset.Icc j.1 (s - n + j.1))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_prod]
    rfl
  have hdiagCard :
      Fintype.card {a : S // leafPairPred s n s(a, a)} =
        if Even s ∧ Even n then bLeaf (s / 2) (n / 2) else 0 := by
    by_cases hev : Even s ∧ Even n
    · obtain ⟨ks, rfl⟩ := hev.1
      obtain ⟨kn, rfl⟩ := hev.2
      have hev2 : Even (ks + ks) ∧ Even (kn + kn) := ⟨⟨ks, rfl⟩, ⟨kn, rfl⟩⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev2 h)]
      rw [show (ks + ks) / 2 = ks by omega, show (kn + kn) / 2 = kn by omega]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨Q, _⟩, hsSum, hnSum⟩ ↦ ⟨Q,
            by change Q.sampleSize + Q.sampleSize = ks + ks at hsSum; omega,
            by change Q.numLeaves + Q.numLeaves = kn + kn at hnSum; omega⟩
          invFun := fun ⟨Q, hsQ, hnQ⟩ ↦ ⟨⟨Q, by omega⟩,
            by change Q.sampleSize + Q.sampleSize = ks + ks; omega,
            by change Q.numLeaves + Q.numLeaves = kn + kn; omega⟩
          left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
      refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨⟨Q, _⟩, hsSum, hnSum⟩ ↦ hev ?_⟩
      change Q.sampleSize + Q.sampleSize = s at hsSum
      change Q.numLeaves + Q.numLeaves = n at hnSum
      exact ⟨⟨Q.sampleSize, hsSum.symm⟩, ⟨Q.numLeaves, hnSum.symm⟩⟩
  rw [hpairCard, hdiagCard]

/-- `Proposition 6` (, eq. ), odd case:
when `s` is odd or `n` is odd (`2 ≤ n ≤ s`),
$b_{s,n} = \sum_{j=1}^{n-1} \sum_{i=j}^{s-n+j} \frac{1}{2} b_{s-i,n-j} b_{i,j}$. -/
theorem bLeaf_rec_odd_or_odd {s n : ℕ} (hodd : Odd s ∨ Odd n) (hn : 2 ≤ n) (hns : n ≤ s) :
    (bLeaf s n : ℚ) =
      ∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc j (s - n + j),
        (1 / 2 : ℚ) * (bLeaf (s - i) (n - j) : ℚ) * (bLeaf i j : ℚ) := by
  have hnot : ¬ (Even s ∧ Even n) := by
    rintro ⟨hs, hn'⟩
    rcases hodd with hs' | hn''
    · exact (Nat.not_even_iff_odd.mpr hs') hs
    · exact (Nat.not_even_iff_odd.mpr hn'') hn'
  have h2 := two_mul_bLeaf_eq hn hns
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), add_zero] at h2
  have hq : (2 : ℚ) * (bLeaf s n : ℚ) =
      ∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc j (s - n + j),
        (bLeaf (s - i) (n - j) : ℚ) * (bLeaf i j : ℚ) := by
    exact_mod_cast h2
  simp_rw [mul_assoc (1 / 2 : ℚ), ← Finset.mul_sum]
  linarith

/-- `Proposition 6` (, eq. ), even-even case:
when both `s` and `n` are even (`2 ≤ n ≤ s`),
$b_{s,n} = \left(\sum_{j=1}^{n-1} \sum_{i=j}^{s-n+j} \frac{1}{2} b_{s-i,n-j} b_{i,j}\right) +
\frac{1}{2} b_{s/2, n/2}$. -/
theorem bLeaf_rec_even_even {s n : ℕ} (hs : Even s) (hn2 : Even n)
    (hn : 2 ≤ n) (hns : n ≤ s) :
    (bLeaf s n : ℚ) =
      (∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc j (s - n + j),
        (1 / 2 : ℚ) * (bLeaf (s - i) (n - j) : ℚ) * (bLeaf i j : ℚ)) +
        (1 / 2 : ℚ) * (bLeaf (s / 2) (n / 2) : ℚ) := by
  have hboth : Even s ∧ Even n := ⟨hs, hn2⟩
  have h2 := two_mul_bLeaf_eq hn hns
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hboth h)] at h2
  have hq : (2 : ℚ) * (bLeaf s n : ℚ) =
      (∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc j (s - n + j),
        (bLeaf (s - i) (n - j) : ℚ) * (bLeaf i j : ℚ)) + (bLeaf (s / 2) (n / 2) : ℚ) := by
    exact_mod_cast h2
  simp_rw [mul_assoc (1 / 2 : ℚ), ← Finset.mul_sum]
  linarith

/-- Unified two-parameter recurrence for `bLeaf s n` (`Proposition 6`, eq.
) valid for all `2 ≤ n ≤ s`. -/
theorem bLeaf_rec {s n : ℕ} (hn : 2 ≤ n) (hns : n ≤ s) :
    (bLeaf s n : ℚ) =
      (1 / 2 : ℚ) * (∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc j (s - n + j),
        (bLeaf (s - i) (n - j) : ℚ) * (bLeaf i j : ℚ)) +
        if Even s ∧ Even n then (1 / 2 : ℚ) * (bLeaf (s / 2) (n / 2) : ℚ) else 0 := by
  by_cases hev : Even s ∧ Even n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
    have h := bLeaf_rec_even_even hev.1 hev.2 hn hns
    simp_rw [mul_assoc (1 / 2 : ℚ), ← Finset.mul_sum] at h
    exact h
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev), add_zero]
    have hodd : Odd s ∨ Odd n := by
      by_cases hs : Even s
      · exact .inr (Nat.not_even_iff_odd.mp fun hn' ↦ hev ⟨hs, hn'⟩)
      · exact .inl (Nat.not_even_iff_odd.mp hs)
    have h := bLeaf_rec_odd_or_odd hodd hn hns
    simp_rw [mul_assoc (1 / 2 : ℚ), ← Finset.mul_sum] at h
    exact h

/-- Specialization of `Proposition 6` to `s = n`: when every leaf
has multiplicity `1`, $b_{n,n} = u_n$ recovers the Wedderburn–Etherington recurrence (eq.
). -/
theorem bLeaf_self_eq_u_rec {n : ℕ} (hn : 2 ≤ n) :
    (bLeaf n n : ℚ) =
      (1 / 2 : ℚ) * (∑ j ∈ Finset.Ico 1 n, (u (n - j) : ℚ) * (u j : ℚ)) +
        if Even n then (1 / 2 : ℚ) * (u (n / 2) : ℚ) else 0 := by
  have h := bLeaf_rec (s := n) (n := n) hn le_rfl
  simp only [Nat.sub_self, zero_add, and_self] at h
  have hsum : (∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc j j,
      (bLeaf (n - i) (n - j) : ℚ) * (bLeaf i j : ℚ)) =
      ∑ j ∈ Finset.Ico 1 n, (u (n - j) : ℚ) * (u j : ℚ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.Icc_self, Finset.sum_singleton, bLeaf_self_eq_u, bLeaf_self_eq_u]
  rw [hsum] at h
  simp only [bLeaf_self_eq_u] at h ⊢
  exact h

/-! ### 2. Table 2 and Figure 4 Values via Dynamic Programming (§4.1) -/

private def bLeafRowStep (prev : List (List ℕ)) (s N : ℕ) : List ℕ :=
  (List.range (N + 1)).map fun n ↦
    if n = 0 then 0
    else if n = 1 then (if 1 ≤ s then 1 else 0)
    else if s < n then 0
    else
      ((∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc j (s - n + j),
        (prev.getD (s - i) []).getD (n - j) 0 * (prev.getD i []).getD j 0) +
        if Even s ∧ Even n then (prev.getD (s / 2) []).getD (n / 2) 0 else 0) / 2

private def bLeafTableAux (N : ℕ) : ℕ → List (List ℕ)
  | 0 => [List.replicate (N + 1) 0]
  | s + 1 =>
    let prev := bLeafTableAux N s
    prev ++ [bLeafRowStep prev (s + 1) N]

private lemma bLeafTableAux_spec (N M : ℕ) :
    (bLeafTableAux N M).length = M + 1 ∧
      ∀ s ≤ M, ∀ n ≤ N, ((bLeafTableAux N M).getD s []).getD n 0 = bLeaf s n := by
  induction M using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      refine ⟨rfl, fun s hs n hn ↦ ?_⟩
      obtain rfl : s = 0 := by omega
      simp [bLeafTableAux, hn]
    | k + 1 =>
      obtain ⟨hlen, hget⟩ := ih k (by omega)
      dsimp only [bLeafTableAux]
      set prev := bLeafTableAux N k
      refine ⟨by simp [hlen, bLeafRowStep], fun s hs n hn ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hs with hlt | rfl
      · simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : s < prev.length)]
        exact hget s (by omega) n hn
      · simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : prev.length ≤ k + 1), hlen, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        dsimp only [bLeafRowStep]
        rw [List.getElem?_map, List.getElem?_range (by omega : n < N + 1)]
        simp only [Option.map_some, Option.getD_some]
        split_ifs with h0 h1 h1s hlt' hev
        · subst h0; simp
        · subst h1; rw [bLeaf_one_right (by omega)]
        · omega
        · rw [bLeaf_of_lt hlt']
        · have hn2 : 2 ≤ n := by omega
          have hns : n ≤ k + 1 := by omega
          have h2 := two_mul_bLeaf_eq hn2 hns
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)] at h2
          have hpair :
              (∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc j (k + 1 - n + j),
                (prev.getD (k + 1 - i) []).getD (n - j) 0 * (prev.getD i []).getD j 0) =
                ∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc j (k + 1 - n + j),
                  bLeaf (k + 1 - i) (n - j) * bLeaf i j := by
            refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ ?_
            have hj' := Finset.mem_Ico.mp hj
            have hi' := Finset.mem_Icc.mp hi
            rw [hget (k + 1 - i) (by omega) (n - j) (by omega),
              hget i (by omega) j (by omega)]
          rw [hpair, hget ((k + 1) / 2) (by omega) (n / 2) (by omega), ← h2,
            Nat.mul_div_cancel_left _ (by omega)]
        · have hn2 : 2 ≤ n := by omega
          have hns : n ≤ k + 1 := by omega
          have h2 := two_mul_bLeaf_eq hn2 hns
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev), add_zero] at h2
          have hpair :
              (∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc j (k + 1 - n + j),
                (prev.getD (k + 1 - i) []).getD (n - j) 0 * (prev.getD i []).getD j 0) =
                ∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc j (k + 1 - n + j),
                  bLeaf (k + 1 - i) (n - j) * bLeaf i j := by
            refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ ?_
            have hj' := Finset.mem_Ico.mp hj
            have hi' := Finset.mem_Icc.mp hi
            rw [hget (k + 1 - i) (by omega) (n - j) (by omega),
              hget i (by omega) j (by omega)]
          rw [hpair, add_zero, ← h2, Nat.mul_div_cancel_left _ (by omega)]

private theorem bLeaf_eq_table_getD {M N s n : ℕ} (hs : s ≤ M) (hn : n ≤ N) :
    bLeaf s n = ((bLeafTableAux N M).getD s []).getD n 0 :=
  ((bLeafTableAux_spec N M).2 s hs n hn).symm

/-- Figure 4: there are `61` rooted binary perfect phylogenies with sample size
`s = 8` and `n = 6` leaves ($b_{8,6} = 61$). -/
theorem bLeaf_eight_six_eq : bLeaf 8 6 = 61 := by
  rw [bLeaf_eq_table_getD (M := 8) (N := 6) le_rfl le_rfl]
  decide +kernel

/-- Exact subtree counts for each `(j, i)` group depicted in Figure 4 for
`(s, n) = (8, 6)`:
`(j=1, i=1) ↦ 24`, `(j=1, i=2) ↦ 9`, `(j=1, i=3) ↦ 3`,
`(j=2, i=2) ↦ 10`, `(j=2, i=3) ↦ 4`, `(j=2, i=4) ↦ 4`,
`(j=3, i=3) ↦ 4`, `(j=3, i=4) ↦ 3` (with `2 + 1 = 3` unordered pairs), summing to `61`. -/
theorem fig4_group_counts :
    [bLeaf 7 5 * bLeaf 1 1, bLeaf 6 5 * bLeaf 2 1, bLeaf 5 5 * bLeaf 3 1,
     bLeaf 6 4 * bLeaf 2 2, bLeaf 5 4 * bLeaf 3 2, bLeaf 4 4 * bLeaf 4 2,
     bLeaf 5 3 * bLeaf 3 3, (bLeaf 4 3 * (bLeaf 4 3 + 1)) / 2] =
      [24, 9, 3, 10, 4, 4, 4, 3] := by
  simp (discharger := decide) only [bLeaf_eq_table_getD (M := 8) (N := 6)]
  decide +kernel

/-- Table 2: exact values of $b_{s,n}$ for `1 ≤ n ≤ s ≤ 11`
(ordered from $n = s$ down to $n = 1$ in each row, matching Table 2). -/
theorem bLeaf_table_values :
    (Finset.Icc 1 11).image (fun s ↦
      ((Finset.Icc 1 s).image fun n ↦ (n, bLeaf s n)).card) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} ∧
    [bLeaf 1 1,
     bLeaf 2 2, bLeaf 2 1,
     bLeaf 3 3, bLeaf 3 2, bLeaf 3 1,
     bLeaf 4 4, bLeaf 4 3, bLeaf 4 2, bLeaf 4 1,
     bLeaf 5 5, bLeaf 5 4, bLeaf 5 3, bLeaf 5 2, bLeaf 5 1,
     bLeaf 6 6, bLeaf 6 5, bLeaf 6 4, bLeaf 6 3, bLeaf 6 2, bLeaf 6 1] =
      [1,
       1, 1,
       1, 1, 1,
       2, 2, 2, 1,
       3, 4, 4, 2, 1,
       6, 9, 10, 6, 3, 1] ∧
    [bLeaf 7 7, bLeaf 7 6, bLeaf 7 5, bLeaf 7 4, bLeaf 7 3, bLeaf 7 2, bLeaf 7 1,
     bLeaf 8 8, bLeaf 8 7, bLeaf 8 6, bLeaf 8 5, bLeaf 8 4, bLeaf 8 3, bLeaf 8 2, bLeaf 8 1,
     bLeaf 9 9, bLeaf 9 8, bLeaf 9 7, bLeaf 9 6, bLeaf 9 5, bLeaf 9 4, bLeaf 9 3, bLeaf 9 2,
       bLeaf 9 1] =
      [11, 20, 24, 17, 9, 3, 1,
       23, 46, 61, 49, 30, 12, 4, 1,
       46, 106, 152, 138, 93, 44, 16, 4, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · simp (discharger := decide) only [bLeaf_eq_table_getD (M := 14) (N := 14)]
    decide +kernel
  · simp (discharger := decide) only [bLeaf_eq_table_getD (M := 14) (N := 14)]
    decide +kernel

/-- Table 2: exact values of $b_{s,n}$ for rows `s = 10..14` and the
completeness entries $b_{12,12}, b_{13,12}, b_{13,13}, b_{14,12}, b_{14,13}, b_{14,14}$. -/
theorem bLeaf_table_rows_10_to_14 :
    [bLeaf 10 10, bLeaf 10 9, bLeaf 10 8, bLeaf 10 7, bLeaf 10 6, bLeaf 10 5, bLeaf 10 4,
       bLeaf 10 3, bLeaf 10 2, bLeaf 10 1,
     bLeaf 11 11, bLeaf 11 10, bLeaf 11 9, bLeaf 11 8, bLeaf 11 7, bLeaf 11 6, bLeaf 11 5,
       bLeaf 11 4, bLeaf 11 3, bLeaf 11 2, bLeaf 11 1] =
      [98, 248, 386, 387, 290, 157, 66, 20, 5, 1,
       207, 582, 974, 1072, 878, 535, 253, 90, 25, 5, 1] ∧
    [bLeaf 12 12, bLeaf 12 11, bLeaf 12 10, bLeaf 12 9, bLeaf 12 8, bLeaf 12 7, bLeaf 12 6,
       bLeaf 12 5, bLeaf 12 4, bLeaf 12 3, bLeaf 12 2, bLeaf 12 1,
     bLeaf 13 13, bLeaf 13 12, bLeaf 13 11, bLeaf 13 10, bLeaf 13 9, bLeaf 13 8, bLeaf 13 7,
       bLeaf 13 6, bLeaf 13 5, bLeaf 13 4, bLeaf 13 3, bLeaf 13 2, bLeaf 13 1,
     bLeaf 14 14, bLeaf 14 13, bLeaf 14 12, bLeaf 14 11, bLeaf 14 10, bLeaf 14 9, bLeaf 14 8,
       bLeaf 14 7, bLeaf 14 6, bLeaf 14 5, bLeaf 14 4, bLeaf 14 3, bLeaf 14 2, bLeaf 14 1] =
      [451, 1376, 2473, 2951, 2633, 1774, 939, 383, 124, 30, 6, 1,
       983, 3264, 6262, 8061, 7763, 5727, 3340, 1534, 562, 160, 36, 6, 1,
       2179, 7777, 15886, 21899, 22657, 18119, 11551, 5881, 2420, 792, 208, 42, 7, 1] := by
  refine ⟨?_, ?_⟩
  · simp (discharger := decide) only [bLeaf_eq_table_getD (M := 14) (N := 14)]
    decide +kernel
  · simp (discharger := decide) only [bLeaf_eq_table_getD (M := 14) (N := 14)]
    decide +kernel

/-! ### 3. Closed Forms for $n = 2, 3, 4$ (`Corollaries 7, 8, 9`) and `Figure 5` -/

/-- Natural-number form of `Corollary 7` (, eq. ): for all
`s ≥ 2`, `bLeaf s 2 = s / 2`. -/
theorem bLeaf_two_right_nat {s : ℕ} (hs : 2 ≤ s) : bLeaf s 2 = s / 2 := by
  have h2 := two_mul_bLeaf_eq (s := s) (n := 2) le_rfl hs
  rw [show Finset.Ico 1 2 = {1} by rfl, Finset.sum_singleton] at h2
  have hsum : (∑ i ∈ Finset.Icc 1 (s - 1), bLeaf (s - i) 1 * bLeaf i 1) = s - 1 := by
    have h1 : ∀ i ∈ Finset.Icc 1 (s - 1), bLeaf (s - i) 1 * bLeaf i 1 = 1 := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      rw [bLeaf_one_right (by omega), bLeaf_one_right (by omega), mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    omega
  rw [show s - 2 + 1 = s - 1 by omega, show 2 - 1 = 1 by rfl, hsum] at h2
  have hev2 : Even (2 : ℕ) := ⟨1, rfl⟩
  by_cases hev : Even s
  · have hboth : Even s ∧ Even (2 : ℕ) := ⟨hev, hev2⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hboth h), bLeaf_one_right (by omega)] at h2
    omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hev), add_zero] at h2
    omega

private lemma floor_natCast_div_real (a b : ℕ) :
    (Int.floor ((a : ℝ) / (b : ℝ)) : ℝ) = ((a / b : ℕ) : ℝ) := by
  rw [Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv, Int.cast_natCast]

private lemma ceil_natCast_div_real (a b : ℕ) (hb : 0 < b) :
    (Int.ceil ((a : ℝ) / (b : ℝ)) : ℝ) = (((a + b - 1) / b : ℕ) : ℝ) := by
  set q := (a + b - 1) / b
  set r := (a + b - 1) % b
  have hdiv : q * b + r = a + b - 1 := by
    rw [mul_comm]
    exact Nat.div_add_mod (a + b - 1) b
  have hr : r < b := Nat.mod_lt (a + b - 1) hb
  have h1 : q * b < a + b := by omega
  have h2 : a ≤ q * b := by
    by_cases ha : a = 0
    · subst ha; simp
    · omega
  have hceil : Int.ceil ((a : ℝ) / (b : ℝ)) = (q : ℤ) := by
    rw [Int.ceil_eq_iff]
    have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    rw [lt_div_iff₀ hbR, div_le_iff₀ hbR]
    refine ⟨?_, ?_⟩
    · have h1r : ((q : ℤ) : ℝ) * (b : ℝ) < (a : ℝ) + (b : ℝ) := by exact_mod_cast h1
      have hsub : (((q : ℤ) : ℝ) - 1) * (b : ℝ) = ((q : ℤ) : ℝ) * (b : ℝ) - (b : ℝ) := by ring
      linarith
    · exact_mod_cast h2
  rw [hceil, Int.cast_natCast]

/-- `Corollary 7` (, eq. ): for all `s ≥ 2`, the number $b_{s,2}$
of rooted binary perfect phylogenies with `2` leaves is $\lfloor s / 2 \rfloor$. -/
theorem bLeaf_two_right {s : ℕ} (hs : 2 ≤ s) :
    (bLeaf s 2 : ℝ) = (Int.floor ((s : ℝ) / 2) : ℝ) := by
  rw [bLeaf_two_right_nat hs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    floor_natCast_div_real]

/-- Intermediate summation identity in the proof of `Corollary 8`:
for all `s ≥ 3`, $b_{s,3} = \sum_{i=2}^{s-1} \lfloor i / 2 \rfloor$. -/
theorem bLeaf_three_right_eq_sum {s : ℕ} (hs : 3 ≤ s) :
    bLeaf s 3 = ∑ i ∈ Finset.Icc 2 (s - 1), i / 2 := by
  have h2 := two_mul_bLeaf_eq (s := s) (n := 3) (by omega) hs
  have hnot : ¬ (Even s ∧ Even (3 : ℕ)) := fun h ↦ absurd h.2 (by decide)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), add_zero] at h2
  have hico : Finset.Ico 1 3 = {1, 2} := rfl
  rw [hico, Finset.sum_pair (by decide)] at h2
  have hj1 : (∑ i ∈ Finset.Icc 1 (s - 2), bLeaf (s - i) (3 - 1) * bLeaf i 1) =
      ∑ i ∈ Finset.Icc 2 (s - 1), i / 2 := by
    refine Finset.sum_bij (fun i _ ↦ s - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨s - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [show 3 - 1 = 2 by rfl, bLeaf_two_right_nat (by omega), bLeaf_one_right (by omega),
        mul_one]
  have hj2 : (∑ i ∈ Finset.Icc 2 (s - 1), bLeaf (s - i) (3 - 2) * bLeaf i 2) =
      ∑ i ∈ Finset.Icc 2 (s - 1), i / 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [show 3 - 2 = 1 by rfl, bLeaf_one_right (by omega), one_mul, bLeaf_two_right_nat hi.1]
  rw [show s - 3 + 1 = s - 2 by omega, show s - 3 + 2 = s - 1 by omega, hj1, hj2] at h2
  omega

/-- Natural-number form of `Corollary 8` (, eq. ):
for all `s ≥ 3`, `bLeaf s 3 = ((s - 1) / 2) * (s / 2)`. -/
theorem bLeaf_three_right_nat {s : ℕ} (hs : 3 ≤ s) :
    bLeaf s 3 = ((s - 1) / 2) * (s / 2) := by
  induction s, hs using Nat.le_induction with
  | base =>
    rw [bLeaf_three_right_eq_sum (by decide), show 3 - 1 = 2 by rfl,
      Finset.Icc_self, Finset.sum_singleton]
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hk' := bLeaf_three_right_eq_sum hk
    rw [show m + 1 - 1 = m by omega] at hk'
    rw [bLeaf_three_right_eq_sum (by omega), show m + 1 + 1 - 1 = m + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), ← hk', ih]
    have hq : m / 2 + 1 = (m + 2) / 2 := by omega
    calc ((m + 1 - 1) / 2) * ((m + 1) / 2) + (m + 1) / 2
        = (m / 2 + 1) * ((m + 1) / 2) := by
            rw [show m + 1 - 1 = m by rfl]; ring
      _ = ((m + 1 + 1) / 2) * ((m + 1) / 2) := by
            rw [hq, show m + 2 = m + 1 + 1 by rfl]
      _ = ((m + 1) / 2) * ((m + 1 + 1) / 2) := Nat.mul_comm _ _

/-- `Corollary 8` (, eq. ), odd and even closed forms:
for odd `s ≥ 3`, $b_{s,3} = \left(\frac{s - 1}{2}\right)^2$; for even `s ≥ 4`,
$b_{s,3} = \left(\frac{s - 2}{2}\right)\left(\frac{s}{2}\right)$. -/
theorem bLeaf_three_right_cases :
    (∀ s : ℕ, Odd s → 3 ≤ s →
      (bLeaf s 3 : ℚ) = ((s - 1 : ℚ) / 2) * ((s - 1 : ℚ) / 2)) ∧
    (∀ s : ℕ, Even s → 4 ≤ s →
      (bLeaf s 3 : ℚ) = ((s - 2 : ℚ) / 2) * ((s : ℚ) / 2)) := by
  refine ⟨fun s ⟨k, hk⟩ hs ↦ ?_, fun s ⟨k, hk⟩ hs ↦ ?_⟩
  · subst hk
    have hnat : bLeaf (2 * k + 1) 3 = k * k := by
      rw [bLeaf_three_right_nat hs]
      congr 1 <;> omega
    rw [hnat]
    push_cast
    ring
  · subst hk
    have hk2 : 2 ≤ k := by omega
    have hnat : bLeaf (k + k) 3 = (k - 1) * k := by
      rw [bLeaf_three_right_nat (by omega)]
      congr 1 <;> omega
    rw [hnat, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring

/-- `Corollary 8` (, eq. ): for all `s ≥ 3`, the number $b_{s,3}$
of rooted binary perfect phylogenies with `3` leaves is
$\lfloor (s - 1) / 2 \rfloor \lceil (s - 1) / 2 \rceil$. -/
theorem bLeaf_three_right {s : ℕ} (hs : 3 ≤ s) :
    (bLeaf s 3 : ℝ) =
      (Int.floor (((s : ℝ) - 1) / 2) : ℝ) * (Int.ceil (((s : ℝ) - 1) / 2) : ℝ) := by
  have hs1 : ((s : ℝ) - 1) = (((s - 1 : ℕ) : ℝ)) := by
    have h1 : 1 ≤ s := by omega
    zify [h1]
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [hs1, h2, floor_natCast_div_real, ceil_natCast_div_real _ _ (by decide),
    bLeaf_three_right_nat hs, Nat.cast_mul]
  congr 2
  omega

/-- Figure 5: exact counts $b_{s,3}$ for `s = 3, 4, 5, 6, 7, 8`. -/
theorem fig5_three_leaf_counts :
    [bLeaf 3 3, bLeaf 4 3, bLeaf 5 3, bLeaf 6 3, bLeaf 7 3, bLeaf 8 3] = [1, 2, 4, 6, 9, 12] := by
  simp (discharger := decide) only [bLeaf_three_right_nat]

private lemma sum_bLeaf_three_eq_rev (s : ℕ) :
    ∑ i ∈ Finset.Icc 1 (s - 3), bLeaf (s - i) 3 =
      ∑ m ∈ Finset.Icc 3 (s - 1), bLeaf m 3 := by
  refine Finset.sum_bij (fun i _ ↦ s - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact ⟨s - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i _
    rfl

private lemma bLeaf_three_right_odd_nat (m : ℕ) (hm : 1 ≤ m) :
    bLeaf (2 * m + 1) 3 = m * m := by
  rw [bLeaf_three_right_nat (by omega)]
  congr 1 <;> omega

private lemma bLeaf_three_right_even_nat (m : ℕ) (hm : 2 ≤ m) :
    bLeaf (2 * m) 3 = (m - 1) * m := by
  rw [bLeaf_three_right_nat (by omega)]
  congr 1 <;> omega

private lemma sum_Icc_three_add_two (m : ℕ) (hm : 3 ≤ m) :
    (∑ x ∈ Finset.Icc 3 (m + 2), bLeaf x 3) =
      (∑ x ∈ Finset.Icc 3 m, bLeaf x 3) + bLeaf (m + 1) 3 + bLeaf (m + 2) 3 := by
  rw [show m + 2 = (m + 1) + 1 by rfl, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega)]

private lemma sum_Icc_three_odd_rat (k : ℕ) :
    (∑ x ∈ Finset.Icc 3 (2 * k + 4), (bLeaf x 3 : ℚ)) =
      ((2 * k + 5 : ℚ) - 1) * ((2 * k + 5 : ℚ) - 3) * (2 * (2 * k + 5 : ℚ) - 1) / 24 := by
  induction k with
  | zero =>
    have h34 : Finset.Icc 3 (2 * 0 + 4) = {3, 4} := rfl
    have hb3 : (bLeaf 3 3 : ℚ) = 1 := by
      have h := bLeaf_three_right_nat (s := 3) (by decide)
      exact_mod_cast h
    have hb4 : (bLeaf 4 3 : ℚ) = 2 := by
      have h := bLeaf_three_right_nat (s := 4) (by decide)
      exact_mod_cast h
    rw [h34, Finset.sum_pair (by decide), hb3, hb4]
    norm_num
  | succ k ih =>
    rw [← Nat.cast_sum, show 2 * (k + 1) + 4 = (2 * k + 4) + 2 by ring,
      sum_Icc_three_add_two (2 * k + 4) (by omega), Nat.cast_add, Nat.cast_add,
      Nat.cast_sum, ih]
    have hb1 : (bLeaf (2 * (k + 2) + 1) 3 : ℚ) =
        ((k + 2 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ) := by
      exact_mod_cast bLeaf_three_right_odd_nat (k + 2) (by omega)
    have hb2 : (bLeaf (2 * (k + 3)) 3 : ℚ) =
        ((k + 2 : ℕ) : ℚ) * ((k + 3 : ℕ) : ℚ) := by
      have h := bLeaf_three_right_even_nat (k + 3) (by omega)
      rw [show k + 3 - 1 = k + 2 by omega] at h
      exact_mod_cast h
    rw [show 2 * k + 4 + 1 = 2 * (k + 2) + 1 by ring, hb1,
      show 2 * k + 4 + 2 = 2 * (k + 3) by ring, hb2]
    push_cast
    ring

/-- Equation  in the proof of `Corollary 9`: for odd `s ≥ 5`,
$\sum_{i=1}^{s-3} b_{s-i,3} = (s - 1)(s - 3)(2s - 1) / 24$. -/
theorem sum_bLeaf_three_odd {s : ℕ} (hodd : Odd s) (hs : 5 ≤ s) :
    (∑ i ∈ Finset.Icc 1 (s - 3), (bLeaf (s - i) 3 : ℚ)) =
      ((s : ℚ) - 1) * ((s : ℚ) - 3) * (2 * (s : ℚ) - 1) / 24 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k + 5 := ⟨(s - 5) / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩
  rw [← Nat.cast_sum, sum_bLeaf_three_eq_rev, show 2 * k + 5 - 1 = 2 * k + 4 by omega,
    Nat.cast_sum]
  simpa [Nat.cast_add, Nat.cast_mul] using sum_Icc_three_odd_rat k

private lemma sum_Icc_three_even_rat (k : ℕ) :
    (∑ x ∈ Finset.Icc 3 (2 * k + 3), (bLeaf x 3 : ℚ)) =
      (2 * k + 4 : ℚ) * ((2 * k + 4 : ℚ) - 2) * (2 * (2 * k + 4 : ℚ) - 5) / 24 := by
  induction k with
  | zero =>
    have hb3 : (bLeaf 3 3 : ℚ) = 1 := by
      have h := bLeaf_three_right_nat (s := 3) (by decide)
      exact_mod_cast h
    rw [show 2 * 0 + 3 = 3 by rfl, Finset.Icc_self, Finset.sum_singleton, hb3]
    norm_num
  | succ k ih =>
    rw [← Nat.cast_sum, show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by ring,
      sum_Icc_three_add_two (2 * k + 3) (by omega), Nat.cast_add, Nat.cast_add,
      Nat.cast_sum, ih]
    have hb1 : (bLeaf (2 * (k + 2)) 3 : ℚ) =
        ((k + 1 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ) := by
      have h := bLeaf_three_right_even_nat (k + 2) (by omega)
      rw [show k + 2 - 1 = k + 1 by omega] at h
      exact_mod_cast h
    have hb2 : (bLeaf (2 * (k + 2) + 1) 3 : ℚ) =
        ((k + 2 : ℕ) : ℚ) * ((k + 2 : ℕ) : ℚ) := by
      exact_mod_cast bLeaf_three_right_odd_nat (k + 2) (by omega)
    rw [show 2 * k + 3 + 1 = 2 * (k + 2) by ring, hb1,
      show 2 * k + 3 + 2 = 2 * (k + 2) + 1 by ring, hb2]
    push_cast
    ring

/-- Equation  in the proof of `Corollary 9`: for even `s ≥ 4`,
$\sum_{i=1}^{s-3} b_{s-i,3} = s(s - 2)(2s - 5) / 24$. -/
theorem sum_bLeaf_three_even {s : ℕ} (hev : Even s) (hs : 4 ≤ s) :
    (∑ i ∈ Finset.Icc 1 (s - 3), (bLeaf (s - i) 3 : ℚ)) =
      (s : ℚ) * ((s : ℚ) - 2) * (2 * (s : ℚ) - 5) / 24 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k + 4 := ⟨(s - 4) / 2, by obtain ⟨m, rfl⟩ := hev; omega⟩
  rw [← Nat.cast_sum, sum_bLeaf_three_eq_rev, show 2 * k + 4 - 1 = 2 * k + 3 by omega,
    Nat.cast_sum]
  simpa [Nat.cast_add, Nat.cast_mul] using sum_Icc_three_even_rat k

private lemma sum_bLeaf_two_mul_step (s : ℕ) (hs : 4 ≤ s) :
    (∑ i ∈ Finset.Icc 2 s, (s + 2 - i) / 2 * (i / 2)) =
      (∑ i ∈ Finset.Icc 2 (s - 2), (s - i) / 2 * (i / 2)) + bLeaf (s + 1) 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 4 := ⟨s - 4, by omega⟩
  rw [show m + 4 = (m + 3) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
    show m + 3 = (m + 2) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
  have hshift :
      (∑ i ∈ Finset.Icc 2 (m + 2), (m + 2 + 1 + 1 + 2 - i) / 2 * (i / 2)) =
        (∑ i ∈ Finset.Icc 2 (m + 2), (m + 2 + 1 + 1 - i) / 2 * (i / 2)) +
          ∑ i ∈ Finset.Icc 2 (m + 2), i / 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [show m + 2 + 1 + 1 + 2 - i = (m + 2 + 1 + 1 - i) + 2 by omega,
      Nat.add_div_right _ (by decide), add_mul, one_mul]
  have htop1 : (m + 2 + 1 + 1 + 2 - (m + 2 + 1)) / 2 * ((m + 2 + 1) / 2) = (m + 3) / 2 := by
    rw [show m + 2 + 1 + 1 + 2 - (m + 2 + 1) = 3 by omega, show m + 2 + 1 = m + 3 by omega]
    norm_num
  have htop2 :
      (m + 2 + 1 + 1 + 2 - (m + 2 + 1 + 1)) / 2 * ((m + 2 + 1 + 1) / 2) = (m + 4) / 2 := by
    rw [show m + 2 + 1 + 1 + 2 - (m + 2 + 1 + 1) = 2 by omega,
      show m + 2 + 1 + 1 = m + 4 by omega]
    norm_num
  have h3 : bLeaf (m + 4 + 1) 3 =
      (∑ i ∈ Finset.Icc 2 (m + 2), i / 2) + (m + 3) / 2 + (m + 4) / 2 := by
    rw [bLeaf_three_right_eq_sum (by omega), show m + 4 + 1 - 1 = (m + 3) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), show m + 3 = (m + 2) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), show m + 2 + 1 = m + 3 by omega]
  rw [show m + 2 + 1 + 1 - 2 = m + 2 by omega, hshift, htop1, htop2,
    show m + 2 + 1 + 1 + 1 = m + 4 + 1 by omega, h3]
  ring

private lemma sum_bLeaf_two_mul_nat (n : ℕ) :
    (∑ i ∈ Finset.Icc 2 (n - 2), (bLeaf (n - i) 2 : ℚ) * (bLeaf i 2 : ℚ)) =
      ((∑ i ∈ Finset.Icc 2 (n - 2), (n - i) / 2 * (i / 2) : ℕ) : ℚ) := by
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [bLeaf_two_right_nat (by omega), bLeaf_two_right_nat hi.1, Nat.cast_mul]

/-- Equation  in the proof of `Corollary 9`: for odd `s ≥ 5`,
$\sum_{i=2}^{s-2} b_{s-i,2} b_{i,2} = (s + 1)(s - 1)(s - 3) / 24$. -/
theorem sum_bLeaf_two_mul_odd {s : ℕ} (hodd : Odd s) (hs : 5 ≤ s) :
    (∑ i ∈ Finset.Icc 2 (s - 2), (bLeaf (s - i) 2 : ℚ) * (bLeaf i 2 : ℚ)) =
      ((s : ℚ) + 1) * ((s : ℚ) - 1) * ((s : ℚ) - 3) / 24 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k + 5 := ⟨(s - 5) / 2, by obtain ⟨m, rfl⟩ := hodd; omega⟩
  clear hodd hs
  rw [sum_bLeaf_two_mul_nat]
  induction k with
  | zero =>
    rw [show 2 * 0 + 5 - 2 = 2 + 1 by rfl, Finset.sum_Icc_succ_top (by decide),
      Finset.Icc_self, Finset.sum_singleton]
    norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 5 - 2 = 2 * k + 5 by omega,
      show 2 * (k + 1) + 5 = (2 * k + 5) + 2 by omega,
      sum_bLeaf_two_mul_step (2 * k + 5) (by omega), Nat.cast_add, ih,
      show 2 * k + 5 + 1 = 2 * (k + 3) by omega,
      bLeaf_three_right_even_nat (k + 3) (by omega)]
    push_cast
    ring

/-- Equation  in the proof of `Corollary 9`: for even `s ≥ 4`,
$\sum_{i=2}^{s-2} b_{s-i,2} b_{i,2} = s(s - 1)(s - 2) / 24$. -/
theorem sum_bLeaf_two_mul_even {s : ℕ} (hev : Even s) (hs : 4 ≤ s) :
    (∑ i ∈ Finset.Icc 2 (s - 2), (bLeaf (s - i) 2 : ℚ) * (bLeaf i 2 : ℚ)) =
      (s : ℚ) * ((s : ℚ) - 1) * ((s : ℚ) - 2) / 24 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k + 4 := ⟨(s - 4) / 2, by obtain ⟨m, rfl⟩ := hev; omega⟩
  clear hev hs
  rw [sum_bLeaf_two_mul_nat]
  induction k with
  | zero =>
    rw [show 2 * 0 + 4 - 2 = 2 by rfl, Finset.Icc_self, Finset.sum_singleton]
    norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 4 - 2 = 2 * k + 4 by omega,
      show 2 * (k + 1) + 4 = (2 * k + 4) + 2 by omega,
      sum_bLeaf_two_mul_step (2 * k + 4) (by omega), Nat.cast_add, ih,
      show 2 * k + 4 + 1 = 2 * (k + 2) + 1 by omega,
      bLeaf_three_right_odd_nat (k + 2) (by omega)]
    push_cast
    ring

private lemma bLeaf_four_right_eq_sums {s : ℕ} (hs : 4 ≤ s) :
    (bLeaf s 4 : ℚ) =
      (∑ i ∈ Finset.Icc 1 (s - 3), (bLeaf (s - i) 3 : ℚ)) +
        (1 / 2 : ℚ) * (∑ i ∈ Finset.Icc 2 (s - 2), (bLeaf (s - i) 2 : ℚ) * (bLeaf i 2 : ℚ)) +
        if Even s then (1 / 2 : ℚ) * ((s / 4 : ℕ) : ℚ) else 0 := by
  have h := bLeaf_rec (s := s) (n := 4) (by decide) hs
  have hico : Finset.Ico 1 4 = {1, 2, 3} := rfl
  rw [hico, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  have hj1 : (∑ i ∈ Finset.Icc 1 (s - 4 + 1),
      (bLeaf (s - i) (4 - 1) : ℚ) * (bLeaf i 1 : ℚ)) =
      ∑ i ∈ Finset.Icc 1 (s - 3), (bLeaf (s - i) 3 : ℚ) := by
    rw [show s - 4 + 1 = s - 3 by omega, show 4 - 1 = 3 by rfl]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [bLeaf_one_right hi.1, Nat.cast_one, mul_one]
  have hj2 : (∑ i ∈ Finset.Icc 2 (s - 4 + 2),
      (bLeaf (s - i) (4 - 2) : ℚ) * (bLeaf i 2 : ℚ)) =
      ∑ i ∈ Finset.Icc 2 (s - 2), (bLeaf (s - i) 2 : ℚ) * (bLeaf i 2 : ℚ) := by
    rw [show s - 4 + 2 = s - 2 by omega, show 4 - 2 = 2 by rfl]
  have hj3 : (∑ i ∈ Finset.Icc 3 (s - 4 + 3),
      (bLeaf (s - i) (4 - 3) : ℚ) * (bLeaf i 3 : ℚ)) =
      ∑ i ∈ Finset.Icc 1 (s - 3), (bLeaf (s - i) 3 : ℚ) := by
    rw [show s - 4 + 3 = s - 1 by omega, show 4 - 3 = 1 by rfl]
    refine Finset.sum_bij (fun i _ ↦ s - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ hEq
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨s - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [bLeaf_one_right (by omega), Nat.cast_one, one_mul, show s - (s - i) = i by omega]
  have hev4 : (Even s ∧ Even (4 : ℕ)) ↔ Even s := by
    have h4 : Even (4 : ℕ) := ⟨2, rfl⟩
    tauto
  have hdiag : (if Even s ∧ Even 4 then (1 / 2 : ℚ) * (bLeaf (s / 2) (4 / 2) : ℚ) else 0) =
      if Even s then (1 / 2 : ℚ) * ((s / 4 : ℕ) : ℚ) else 0 := by
    split_ifs with h1 h2 h2
    · rw [show 4 / 2 = 2 by rfl, bLeaf_two_right_nat (by omega), show (s / 2) / 2 = s / 4 by omega]
    · exact absurd (hev4.mp h1) h2
    · exact absurd (hev4.mpr h2) h1
    · rfl
  rw [hj1, hj2, hj3, hdiag] at h
  linarith

/-- `Corollary 9` (, eq. ), odd case:
for odd `s ≥ 5`, $b_{s,4} = \frac{(s - 1)(s - 3)(5s - 1)}{48}$. -/
theorem bLeaf_four_right_odd {s : ℕ} (hodd : Odd s) (hs : 5 ≤ s) :
    (bLeaf s 4 : ℝ) = ((s : ℝ) - 1) * ((s : ℝ) - 3) * (5 * (s : ℝ) - 1) / 48 := by
  have hq : (bLeaf s 4 : ℚ) =
      ((s : ℚ) - 1) * ((s : ℚ) - 3) * (5 * (s : ℚ) - 1) / 48 := by
    rw [bLeaf_four_right_eq_sums (by omega),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd)), add_zero,
      sum_bLeaf_three_odd hodd hs, sum_bLeaf_two_mul_odd hodd hs]
    ring
  have hr : ((bLeaf s 4 : ℚ) : ℝ) =
      ((((s : ℚ) - 1) * ((s : ℚ) - 3) * (5 * (s : ℚ) - 1) / 48 : ℚ) : ℝ) :=
    congrArg Rat.cast hq
  push_cast at hr
  exact hr

/-- `Corollary 9` (, eq. ), even case:
for even `s ≥ 4`, $b_{s,4} = \frac{s(s - 2)(5s - 11)}{48} + \frac{1}{2} \lfloor s / 4 \rfloor$. -/
theorem bLeaf_four_right_even {s : ℕ} (hev : Even s) (hs : 4 ≤ s) :
    (bLeaf s 4 : ℝ) =
      (s : ℝ) * ((s : ℝ) - 2) * (5 * (s : ℝ) - 11) / 48 +
        (1 / 2 : ℝ) * (Int.floor ((s : ℝ) / 4) : ℝ) := by
  have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  have hq : (bLeaf s 4 : ℚ) =
      (s : ℚ) * ((s : ℚ) - 2) * (5 * (s : ℚ) - 11) / 48 +
        (1 / 2 : ℚ) * ((s / 4 : ℕ) : ℚ) := by
    rw [bLeaf_four_right_eq_sums hs, ite_eq_left_iff.mpr (fun h ↦ absurd hev h),
      sum_bLeaf_three_even hev hs, sum_bLeaf_two_mul_even hev hs]
    ring
  have hr : ((bLeaf s 4 : ℚ) : ℝ) =
      (((s : ℚ) * ((s : ℚ) - 2) * (5 * (s : ℚ) - 11) / 48 +
        (1 / 2 : ℚ) * ((s / 4 : ℕ) : ℚ) : ℚ) : ℝ) :=
    congrArg Rat.cast hq
  push_cast at hr
  rw [h4, floor_natCast_div_real]
  exact hr

/-- `Corollary 9` (, eq. ): closed form for $b_{s,4}$ across all
sample sizes `s ≥ 4` by parity of `s`. -/
theorem bLeaf_four_right {s : ℕ} (hs : 4 ≤ s) :
    (bLeaf s 4 : ℝ) =
      if Even s then
        (s : ℝ) * ((s : ℝ) - 2) * (5 * (s : ℝ) - 11) / 48 +
          (1 / 2 : ℝ) * (Int.floor ((s : ℝ) / 4) : ℝ)
      else
        ((s : ℝ) - 1) * ((s : ℝ) - 3) * (5 * (s : ℝ) - 1) / 48 := by
  by_cases hev : Even s
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
    exact bLeaf_four_right_even hev hs
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
    have hodd := Nat.not_even_iff_odd.mp hev
    obtain ⟨k, rfl⟩ := hodd
    exact bLeaf_four_right_odd ⟨k, rfl⟩ (by omega)

/-! ### 4. Generating Functions $B_n(z)$ (`Proposition 10`, , §4.2) -/

/-- Ordinary generating function $B_n(z) = \sum_{s=1}^\infty b_{s,n} z^s$ for rooted binary
perfect phylogenies with `n` leaves (`Proposition 10`, ). -/
noncomputable def BLeafSeries (n : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun s ↦ (bLeaf s n : ℝ)

@[simp]
theorem coeff_BLeafSeries (n s : ℕ) :
    PowerSeries.coeff s (BLeafSeries n) = (bLeaf s n : ℝ) := by
  simp [BLeafSeries]

@[simp]
theorem BLeafSeries_zero : BLeafSeries 0 = 0 := by
  ext s
  simp

/-- Rational-indexed leaf generating function $B_q(z)$, equal to `BLeafSeries k` when `q = k ∈ ℕ`
and `0` for non-integer or negative rationals, as in `Proposition 10`. -/
noncomputable def BLeafRatSeries (q : ℚ) : PowerSeries ℝ :=
  if _ : q.den = 1 ∧ 0 ≤ q.num then BLeafSeries q.num.natAbs else 0

@[simp]
theorem BLeafRatSeries_natCast (n : ℕ) : BLeafRatSeries (n : ℚ) = BLeafSeries n := by
  have h : (n : ℚ).den = 1 ∧ 0 ≤ (n : ℚ).num := by simp
  simp [BLeafRatSeries, h]

theorem BLeafRatSeries_half_nat (n : ℕ) :
    BLeafRatSeries ((n : ℚ) / 2) = if Even n then BLeafSeries (n / 2) else 0 := by
  by_cases hev : Even n
  · obtain ⟨k, rfl⟩ := hev
    have heq : (((k + k : ℕ) : ℚ) / 2) = (k : ℚ) := by push_cast; ring
    have hev2 : Even (k + k) := ⟨k, rfl⟩
    rw [heq, BLeafRatSeries_natCast, ite_eq_left_iff.mpr (fun h ↦ absurd hev2 h),
      show (k + k) / 2 = k by omega]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev), BLeafRatSeries]
    split_ifs with h
    · exfalso
      apply hev
      obtain ⟨m, hm⟩ : ∃ m : ℕ, ((n : ℚ) / 2) = (m : ℚ) := by
        refine ⟨((n : ℚ) / 2).num.natAbs, Rat.ext ?_ ?_⟩
        · exact (Int.natAbs_of_nonneg h.2).symm
        · exact h.1.trans (Rat.den_natCast _).symm
      have hmul : (n : ℚ) = ((2 * m : ℕ) : ℚ) := by push_cast; linarith
      have hnat : n = 2 * m := by exact_mod_cast hmul
      exact ⟨m, by omega⟩
    · rfl

/-- `Proposition 10(i)`: $(1 - z) B_1(z) = z$. -/
theorem BLeafSeries_one : (1 - PowerSeries.X) * BLeafSeries 1 = PowerSeries.X := by
  ext s
  match s with
  | 0 =>
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, sub_zero]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_BLeafSeries, bLeaf_zero_left,
      Nat.cast_zero]
  | k + 1 =>
    rw [sub_mul, one_mul, map_sub,
      show PowerSeries.X * BLeafSeries 1 = PowerSeries.X ^ 1 * BLeafSeries 1 by simp,
      PowerSeries.coeff_X_pow_mul, coeff_BLeafSeries, coeff_BLeafSeries,
      bLeaf_one_right (by omega)]
    cases k with
    | zero => simp
    | succ m =>
      rw [bLeaf_one_right (by omega), Nat.cast_one, sub_self, PowerSeries.coeff_X,
        ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- `Proposition 10(i)`: $B_1(z) = \frac{z}{1 - z}$. -/
theorem BLeafSeries_one_eq :
    BLeafSeries 1 = PowerSeries.X * (1 - PowerSeries.X)⁻¹ := by
  have hunit : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℝ) ≠ 0 := by simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hunit, mul_comm, BLeafSeries_one]

/-- Helper identity for expanding `(1 - X) * BLeafSeries 1` under $z \mapsto z^2$. -/
private theorem expand_one_sub_X_eq (R : Type*) [CommRing R] :
    PowerSeries.expand 2 (by decide) (1 - PowerSeries.X : PowerSeries R) =
      (1 - PowerSeries.X) * (1 + PowerSeries.X) := by
  rw [map_sub, map_one, PowerSeries.expand_X]
  ring

private lemma coeff_expand_two {f : PowerSeries ℝ} {s : ℕ} :
    PowerSeries.coeff s (PowerSeries.expand 2 (by decide) f) =
      if Even s then PowerSeries.coeff (s / 2) f else 0 := by
  rw [PowerSeries.coeff_expand]
  split_ifs with hdvd hev hev
  · rfl
  · exact absurd (even_iff_two_dvd.mpr hdvd) hev
  · exact absurd (even_iff_two_dvd.mp hev) hdvd
  · rfl

/-- `Proposition 10(ii)` (, eq. ):
for every `n ≥ 2`,
$$B_n(z) = \left(\sum_{j=1}^{n-1} \frac{1}{2} B_{n-j}(z) B_j(z)\right) +
\frac{1}{2} B_{n/2}(z^2),$$
expressed both with `if Even n` and with `BLeafRatSeries ((n : ℚ) / 2)`. -/
theorem BLeafSeries_rec {n : ℕ} (hn : 2 ≤ n) :
    BLeafSeries n =
      (∑ j ∈ Finset.Ico 1 n, (1 / 2 : ℝ) • (BLeafSeries (n - j) * BLeafSeries j)) +
        if Even n then (1 / 2 : ℝ) • PowerSeries.expand 2 (by decide) (BLeafSeries (n / 2))
        else 0 := by
  ext s
  rw [coeff_BLeafSeries, map_add, map_sum]
  simp only [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul]
  have hconv : ∀ j ∈ Finset.Ico 1 n,
      (∑ a ∈ Finset.antidiagonal s, (bLeaf a.1 (n - j) : ℝ) * (bLeaf a.2 j : ℝ)) =
        if n ≤ s then
          ∑ i ∈ Finset.Icc j (s - n + j), (bLeaf (s - i) (n - j) : ℝ) * (bLeaf i j : ℝ)
        else 0 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    split_ifs with hns
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ (bLeaf x (n - j) : ℝ) * (bLeaf y j : ℝ)) s]
      have hsub : Finset.Icc (n - j) (s - j) ⊆ Finset.range (s + 1) := fun x hx ↦ by
        rw [Finset.mem_Icc] at hx
        rw [Finset.mem_range]
        omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_bij (fun x _ ↦ s - x) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_Icc] at hx ⊢
          omega
        · intro x₁ hx₁ x₂ hx₂ h
          rw [Finset.mem_Icc] at hx₁ hx₂
          omega
        · intro i hi
          rw [Finset.mem_Icc] at hi
          exact ⟨s - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro x hx
          rw [Finset.mem_Icc] at hx
          rw [show s - (s - x) = x by omega]
      · intro x _ hx
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hlt | hgt
        · rw [bLeaf_of_lt hlt, Nat.cast_zero, zero_mul]
        · rw [bLeaf_of_lt (by omega : s - x < j), Nat.cast_zero, mul_zero]
    · refine Finset.sum_eq_zero fun a ha ↦ ?_
      rw [Finset.mem_antidiagonal] at ha
      by_cases ha1 : a.1 < n - j
      · rw [bLeaf_of_lt ha1, Nat.cast_zero, zero_mul]
      · rw [bLeaf_of_lt (by omega : a.2 < j), Nat.cast_zero, mul_zero]
  by_cases hns : n ≤ s
  · have hconv' :
        (∑ j ∈ Finset.Ico 1 n, (1 / 2 : ℝ) * ∑ a ∈ Finset.antidiagonal s,
          PowerSeries.coeff a.1 (BLeafSeries (n - j)) *
            PowerSeries.coeff a.2 (BLeafSeries j)) =
          (1 / 2 : ℝ) * (∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc j (s - n + j),
            (bLeaf (s - i) (n - j) : ℝ) * (bLeaf i j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      congr 1
      have h1 := hconv j hj
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hns h)] at h1
      simpa only [coeff_BLeafSeries] using h1
    have hdiag :
        PowerSeries.coeff s
            (if Even n then
              (1 / 2 : ℝ) • PowerSeries.expand 2 (by decide) (BLeafSeries (n / 2))
            else 0) =
          if Even s ∧ Even n then (1 / 2 : ℝ) * (bLeaf (s / 2) (n / 2) : ℝ) else 0 := by
      by_cases hn2 : Even n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn2 h), PowerSeries.coeff_smul, smul_eq_mul,
          coeff_expand_two, coeff_BLeafSeries]
        by_cases hs2 : Even s
        · have hboth : Even s ∧ Even n := ⟨hs2, hn2⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs2 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hboth h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs2),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hs2), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn2), map_zero,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hn2)]
    rw [hconv', hdiag]
    have hq := bLeaf_rec hn hns
    have hr : ((bLeaf s n : ℚ) : ℝ) =
        (((1 / 2 : ℚ) * (∑ j ∈ Finset.Ico 1 n, ∑ i ∈ Finset.Icc j (s - n + j),
          (bLeaf (s - i) (n - j) : ℚ) * (bLeaf i j : ℚ)) +
          if Even s ∧ Even n then (1 / 2 : ℚ) * (bLeaf (s / 2) (n / 2) : ℚ) else 0 : ℚ) : ℝ) :=
      congrArg Rat.cast hq
    push_cast at hr
    rw [apply_ite Rat.cast, Rat.cast_zero] at hr
    push_cast at hr
    exact hr
  · have hns' : s < n := by omega
    rw [bLeaf_of_lt hns', Nat.cast_zero]
    have hconv' :
        (∑ j ∈ Finset.Ico 1 n, (1 / 2 : ℝ) * ∑ a ∈ Finset.antidiagonal s,
          PowerSeries.coeff a.1 (BLeafSeries (n - j)) *
            PowerSeries.coeff a.2 (BLeafSeries j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have h1 := hconv j hj
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hns)] at h1
      simp only [coeff_BLeafSeries]
      rw [h1, mul_zero]
    have hdiag :
        PowerSeries.coeff s
            (if Even n then
              (1 / 2 : ℝ) • PowerSeries.expand 2 (by decide) (BLeafSeries (n / 2))
            else 0) = 0 := by
      by_cases hn2 : Even n
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn2 h), PowerSeries.coeff_smul, smul_eq_mul,
          coeff_expand_two, coeff_BLeafSeries]
        split_ifs with hs2
        · obtain ⟨k, rfl⟩ := hs2
          obtain ⟨m, rfl⟩ := hn2
          rw [show (k + k) / 2 = k by omega, show (m + m) / 2 = m by omega,
            bLeaf_of_lt (by omega : k < m), Nat.cast_zero, mul_zero]
        · exact mul_zero _
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn2), map_zero]
    rw [hconv', hdiag, add_zero]

/-- `Proposition 10(ii)` (, eq. ) using the
rational-indexed generating function $B_{n/2}(z^2)$ (`BLeafRatSeries`). -/
theorem BLeafSeries_rec_rat {n : ℕ} (hn : 2 ≤ n) :
    BLeafSeries n =
      (∑ j ∈ Finset.Ico 1 n, (1 / 2 : ℝ) • (BLeafSeries (n - j) * BLeafSeries j)) +
        (1 / 2 : ℝ) • PowerSeries.expand 2 (by decide) (BLeafRatSeries ((n : ℚ) / 2)) := by
  rw [BLeafSeries_rec hn, BLeafRatSeries_half_nat]
  split_ifs <;> simp

private lemma half_C_add_half_C :
    PowerSeries.C (1 / 2 : ℝ) + PowerSeries.C (1 / 2 : ℝ) = 1 := by
  rw [← map_add, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, map_one]

private lemma half_C_mul_two :
    PowerSeries.C (1 / 2 : ℝ) * 2 = 1 := by
  rw [mul_comm, two_mul, half_C_add_half_C]

/-- Equation : $(1 - z)^2 (1 + z) B_2(z) = z^2$. -/
theorem BLeafSeries_two :
    (1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) * BLeafSeries 2 = PowerSeries.X ^ 2 := by
  have hrec := BLeafSeries_rec (n := 2) (by decide)
  have hev : Even (2 : ℕ) := ⟨1, rfl⟩
  rw [show Finset.Ico 1 2 = {1} by rfl, Finset.sum_singleton, show 2 - 1 = 1 by rfl,
    ite_eq_left_iff.mpr (fun h ↦ absurd hev h), show 2 / 2 = 1 by rfl] at hrec
  have hexp2 : (1 - PowerSeries.X) * (1 + PowerSeries.X) *
      PowerSeries.expand 2 (by decide) (BLeafSeries 1) = PowerSeries.X ^ 2 := by
    rw [← expand_one_sub_X_eq ℝ, ← map_mul, BLeafSeries_one, PowerSeries.expand_X]
  calc (1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) * BLeafSeries 2
      = PowerSeries.C (1 / 2 : ℝ) * (1 + PowerSeries.X) *
          ((1 - PowerSeries.X) * BLeafSeries 1) * ((1 - PowerSeries.X) * BLeafSeries 1) +
        PowerSeries.C (1 / 2 : ℝ) * (1 - PowerSeries.X) *
          ((1 - PowerSeries.X) * (1 + PowerSeries.X) *
            PowerSeries.expand 2 (by decide) (BLeafSeries 1)) := by
          rw [hrec]
          simp only [PowerSeries.smul_eq_C_mul]
          ring
    _ = PowerSeries.C (1 / 2 : ℝ) * (1 + PowerSeries.X) * PowerSeries.X * PowerSeries.X +
        PowerSeries.C (1 / 2 : ℝ) * (1 - PowerSeries.X) * PowerSeries.X ^ 2 := by
          rw [BLeafSeries_one, hexp2]
    _ = (PowerSeries.C (1 / 2 : ℝ) + PowerSeries.C (1 / 2 : ℝ)) * PowerSeries.X ^ 2 := by
          ring
    _ = PowerSeries.X ^ 2 := by
          rw [half_C_add_half_C, one_mul]

/-- Equation : $B_2(z) = \frac{z^2}{(1 - z)^2 (1 + z)}$. -/
theorem BLeafSeries_two_eq :
    BLeafSeries 2 =
      PowerSeries.X ^ 2 * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X))⁻¹ := by
  have hunit : PowerSeries.constantCoeff
      ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) : PowerSeries ℝ) ≠ 0 := by
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hunit, mul_comm, BLeafSeries_two]

/-- Equation : $(1 - z)^3 (1 + z) B_3(z) = z^3$. -/
theorem BLeafSeries_three :
    (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * BLeafSeries 3 = PowerSeries.X ^ 3 := by
  have hrec := BLeafSeries_rec (n := 3) (by decide)
  have hnot : ¬ Even (3 : ℕ) := by decide
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), add_zero] at hrec
  have hico : Finset.Ico 1 3 = {1, 2} := rfl
  rw [hico, Finset.sum_pair (by decide), show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl] at hrec
  calc (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * BLeafSeries 3
      = (PowerSeries.C (1 / 2 : ℝ) + PowerSeries.C (1 / 2 : ℝ)) *
          ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) * BLeafSeries 2) *
          ((1 - PowerSeries.X) * BLeafSeries 1) := by
          rw [hrec]
          simp only [PowerSeries.smul_eq_C_mul]
          ring
    _ = PowerSeries.X ^ 2 * PowerSeries.X := by
          rw [half_C_add_half_C, one_mul, BLeafSeries_two, BLeafSeries_one]
    _ = PowerSeries.X ^ 3 := by
          ring

/-- Equation : $B_3(z) = \frac{z^3}{(1 - z)^3 (1 + z)}$. -/
theorem BLeafSeries_three_eq :
    BLeafSeries 3 =
      PowerSeries.X ^ 3 * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X))⁻¹ := by
  have hunit : PowerSeries.constantCoeff
      ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) : PowerSeries ℝ) ≠ 0 := by
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hunit, mul_comm, BLeafSeries_three]

/-- Equation :
$(1 - z)^4 (1 + z)^2 (1 + z^2) B_4(z) = z^4 (2 + 2z^2 + z^3)$. -/
theorem BLeafSeries_four :
    (1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) *
        BLeafSeries 4 =
      PowerSeries.X ^ 4 * (2 + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) := by
  have hrec := BLeafSeries_rec (n := 4) (by decide)
  have hev : Even (4 : ℕ) := ⟨2, rfl⟩
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h), show 4 / 2 = 2 by rfl] at hrec
  have hico : Finset.Ico 1 4 = {1, 2, 3} := rfl
  rw [hico, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hrec
  have hexp2 : ((1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * (1 + PowerSeries.X) ^ 2 *
      (1 + PowerSeries.X ^ 2)) *
      PowerSeries.expand 2 (by decide) (BLeafSeries 2) = PowerSeries.X ^ 4 := by
    have hpoly : (1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * (1 + PowerSeries.X) ^ 2 *
        (1 + PowerSeries.X ^ 2) =
        PowerSeries.expand 2 (by decide)
          ((1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * (1 + PowerSeries.X)) := by
      rw [map_mul, map_pow, expand_one_sub_X_eq ℝ, map_add, map_one, PowerSeries.expand_X]
      ring
    rw [hpoly, ← map_mul, BLeafSeries_two, map_pow, PowerSeries.expand_X]
    ring
  calc (1 - PowerSeries.X : PowerSeries ℝ) ^ 4 * (1 + PowerSeries.X) ^ 2 *
        (1 + PowerSeries.X ^ 2) * BLeafSeries 4
      = (PowerSeries.C (1 / 2 : ℝ) + PowerSeries.C (1 / 2 : ℝ)) *
          (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) *
          (((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) * BLeafSeries 3) *
            ((1 - PowerSeries.X) * BLeafSeries 1)) +
        PowerSeries.C (1 / 2 : ℝ) * (1 + PowerSeries.X ^ 2) *
          ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) * BLeafSeries 2) ^ 2 +
        PowerSeries.C (1 / 2 : ℝ) * (1 - PowerSeries.X) ^ 2 *
          (((1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * (1 + PowerSeries.X) ^ 2 *
            (1 + PowerSeries.X ^ 2)) *
            PowerSeries.expand 2 (by decide) (BLeafSeries 2)) := by
          rw [hrec]
          simp only [PowerSeries.smul_eq_C_mul, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl,
            show 4 - 3 = 1 by rfl]
          ring
    _ = 1 * (1 + PowerSeries.X) * (1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 3 * PowerSeries.X) +
        PowerSeries.C (1 / 2 : ℝ) * (1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 2) ^ 2 +
        PowerSeries.C (1 / 2 : ℝ) * (1 - PowerSeries.X) ^ 2 * PowerSeries.X ^ 4 := by
          rw [half_C_add_half_C, BLeafSeries_three, BLeafSeries_one, BLeafSeries_two, hexp2]
    _ = PowerSeries.X ^ 4 * (1 + (PowerSeries.C (1 / 2 : ℝ) + PowerSeries.C (1 / 2 : ℝ)) +
          (1 - PowerSeries.C (1 / 2 : ℝ) * 2) * PowerSeries.X +
          (1 + (PowerSeries.C (1 / 2 : ℝ) + PowerSeries.C (1 / 2 : ℝ))) * PowerSeries.X ^ 2 +
          PowerSeries.X ^ 3) := by
          ring
    _ = PowerSeries.X ^ 4 * (2 + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) := by
          rw [half_C_add_half_C, half_C_mul_two]
          ring

/-- Equation :
$B_4(z) = \frac{z^4 (2 + 2z^2 + z^3)}{(1 - z)^4 (1 + z)^2 (1 + z^2)}$. -/
theorem BLeafSeries_four_eq :
    BLeafSeries 4 =
      PowerSeries.X ^ 4 * (2 + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3) *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2))⁻¹ := by
  have hunit : PowerSeries.constantCoeff
      ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 *
        (1 + PowerSeries.X ^ 2) : PowerSeries ℝ) ≠ 0 := by
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hunit, mul_comm, BLeafSeries_four]

end Papers.arxiv_2410_14915
