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

public import PaperLib.Combinatorics.Analytic.Pringsheim
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.RingTheory.PowerSeries.Catalan
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2410_14915.UnlabeledTrees
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Enumeration of Rooted Binary Perfect Phylogenies by Sample Size (§3.1–§3.3)

This module formalizes Section 3.1, Section 3.2, and the Catalan bound and radius of convergence
estimates of Section 3.3 from Chloe E. Shiff and Noah A. Rosenberg,
*"Enumeration of rooted binary perfect phylogenies"* (`arXiv:2410.14915v1`):

1. **Sample-size recurrence (`Proposition 1`, )**:
   - `two_mul_b_eq_add_two`, `b_rec_odd`, `b_rec_even`, and `b_rec` (eqs.
     , ).
   - `b_table_values`, `b_five_eq_fourteen`, and `b_sixty_eq`: exact verification of
     $b_1, \dots, b_{14}$ (Table 1, OEIS A113822), Figure 2 ($s = 5$), and $b_{60}$.
2. **Generating function equation (`Proposition 2`, )**:
   - `BSeries` and `BSeries_eq`:
     $B(z) = \frac{1}{2} B(z)^2 + \frac{1}{2} B(z^2) + \frac{z}{1 - z}$
     (eq. ).
3. **Catalan upper bound and convergence radius bounds (`Lemma 3`, `Corollary 4`)**:
   - `b_le_catalan`: $b_s \le C_s$ for all $s \ge 1$.
   - `BSeries_radius_bounds`: $\frac{1}{4} \le \beta \le \rho \le 1$,
     where $\beta$ and $\rho$ are the radii of convergence of $B(z)$ and $U(z)$.

## Source correspondence

- `ShiffRosenberg-ForArxivSubmission.tex`:
  - Section 3.1 (, eq. ):
    `two_mul_b_eq_add_two`, `b_rec_odd`, `b_rec_even`.
  - Section 3.2 (eq. , ,
    eq. ): `b_rec`, `BSeries`, `BSeries_eq`.
  - Section 3.3:
    `b_table_values`, `half_b_succ_le_catalan`, `b_le_catalan`, `BSeries_radius_bounds`,
    `b_sixty_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2410_14915

/-! ### 1. Sample-Size Recurrence and Table 1 Values (§3.1–§3.2) -/

private def phylogenyLeEquiv (s : ℕ) :
    {P : PerfectPhylogeny // P.sampleSize ≤ s} ≃
      Σ k : Finset.Icc 1 s, {P : PerfectPhylogeny // P.sampleSize = k.1} where
  toFun P := ⟨⟨P.1.sampleSize, Finset.mem_Icc.mpr ⟨P.1.sampleSize_pos, P.2⟩⟩, ⟨P.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by rw [p.2.2]; exact (Finset.mem_Icc.mp p.1.2).2⟩
  left_inv _ := rfl
  right_inv | ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ => rfl

private instance instFintypePhylogenyLe (s : ℕ) :
    Fintype {P : PerfectPhylogeny // P.sampleSize ≤ s} :=
  Fintype.ofEquiv _ (phylogenyLeEquiv s).symm

private def sampleEquivUnitSumSym2 {s : ℕ} (hs : 2 ≤ s) :
    {P : PerfectPhylogeny // P.sampleSize = s} ≃
      Unit ⊕ {p : Sym2 {Q : PerfectPhylogeny // Q.sampleSize ≤ s} //
        sym2SampleSize (p.map Subtype.val) = s} where
  toFun := fun ⟨P, hP⟩ ↦
    if h2 : 2 ≤ P.numLeaves then
      Sum.inr
        ⟨(nonTrivialPhylogenyEquivSym2 ⟨P, h2⟩).map fun Q ↦
          if hQ : Q.sampleSize ≤ s then ⟨Q, hQ⟩ else ⟨trivialPhylogeny 1, by simp; omega⟩, by
          set p := nonTrivialPhylogenyEquivSym2 ⟨P, h2⟩
          have hsum : sym2SampleSize p = s :=
            (sym2SampleSize_nonTrivialPhylogenyEquivSym2 ⟨P, h2⟩).trans hP
          revert hsum
          induction p using Sym2.ind with
          | _ Q₁ Q₂ =>
            intro hsum
            change Q₁.sampleSize + Q₂.sampleSize = s at hsum
            change sym2SampleSize
              s((if h₁ : Q₁.sampleSize ≤ s then (⟨Q₁, h₁⟩ : {Q : PerfectPhylogeny //
                  Q.sampleSize ≤ s}) else ⟨trivialPhylogeny 1, by simp; omega⟩).1,
                (if h₂ : Q₂.sampleSize ≤ s then (⟨Q₂, h₂⟩ : {Q : PerfectPhylogeny //
                  Q.sampleSize ≤ s}) else ⟨trivialPhylogeny 1, by simp; omega⟩).1) = s
            split_ifs <;> simp_all <;> omega⟩
    else
      Sum.inl ()
  invFun := fun x ↦ match x with
    | Sum.inl () => ⟨trivialPhylogeny ⟨s, by omega⟩, rfl⟩
    | Sum.inr ⟨p, hp⟩ =>
      ⟨(nonTrivialPhylogenyEquivSym2.symm (p.map Subtype.val)).1, by
        have hsum := sym2SampleSize_nonTrivialPhylogenyEquivSym2
          (nonTrivialPhylogenyEquivSym2.symm (p.map Subtype.val))
        simpa [hp] using hsum.symm⟩
  left_inv := fun ⟨P, hP⟩ ↦ Subtype.ext <| by
    by_cases h2 : 2 ≤ P.numLeaves
    · have hId : ((nonTrivialPhylogenyEquivSym2 ⟨P, h2⟩).map fun Q ↦
          if hQ : Q.sampleSize ≤ s then (⟨Q, hQ⟩ : {Q : PerfectPhylogeny // Q.sampleSize ≤ s})
          else ⟨trivialPhylogeny 1, by simp; omega⟩).map Subtype.val =
          nonTrivialPhylogenyEquivSym2 ⟨P, h2⟩ := by
        set p := nonTrivialPhylogenyEquivSym2 ⟨P, h2⟩
        have hsum : sym2SampleSize p = s :=
          (sym2SampleSize_nonTrivialPhylogenyEquivSym2 ⟨P, h2⟩).trans hP
        revert hsum
        induction p using Sym2.ind with
        | _ Q₁ Q₂ =>
          intro hsum
          change Q₁.sampleSize + Q₂.sampleSize = s at hsum
          change s((if h₁ : Q₁.sampleSize ≤ s then (⟨Q₁, h₁⟩ : {Q : PerfectPhylogeny //
              Q.sampleSize ≤ s}) else ⟨trivialPhylogeny 1, by simp; omega⟩).1,
            (if h₂ : Q₂.sampleSize ≤ s then (⟨Q₂, h₂⟩ : {Q : PerfectPhylogeny //
              Q.sampleSize ≤ s}) else ⟨trivialPhylogeny 1, by simp; omega⟩).1) = s(Q₁, Q₂)
          split_ifs <;> first | rfl | omega
      dsimp only
      simp only [h2, ↓reduceDIte]
      rw [hId, Equiv.symm_apply_apply]
    · have hpos := P.numLeaves_pos
      have h1 : P.numLeaves = 1 := by omega
      obtain ⟨a, rfl⟩ := PerfectPhylogeny.numLeaves_eq_one_iff.mp h1
      simp only [PerfectPhylogeny.sampleSize_trivialPhylogeny] at hP
      dsimp only
      simp only [h2, ↓reduceDIte]
      exact congrArg trivialPhylogeny (PNat.coe_injective hP.symm)
  right_inv := fun x ↦ by
    cases x with
    | inl u =>
      cases u
      rfl
    | inr p =>
      rcases p with ⟨p, hp⟩
      set Q := (nonTrivialPhylogenyEquivSym2.symm (p.map Subtype.val)).1
      have hQ2 : 2 ≤ Q.numLeaves := (nonTrivialPhylogenyEquivSym2.symm (p.map Subtype.val)).2
      dsimp only
      split_ifs with hQ2'
      · congr 1
        refine Subtype.ext <| sym2_map_injective Subtype.val_injective ?_
        let S := {Q : PerfectPhylogeny // Q.sampleSize ≤ s}
        let g : PerfectPhylogeny → S := fun R ↦
          if hR : R.sampleSize ≤ s then ⟨R, hR⟩ else ⟨trivialPhylogeny 1, by simp; omega⟩
        have hq : nonTrivialPhylogenyEquivSym2 (nonTrivialPhylogenyEquivSym2.symm
            (p.map Subtype.val)) = p.map Subtype.val :=
          Equiv.apply_symm_apply nonTrivialPhylogenyEquivSym2 (p.map Subtype.val)
        change ((nonTrivialPhylogenyEquivSym2 _).map g).map Subtype.val = p.map Subtype.val
        rw [congrArg (fun q ↦ (q.map g).map Subtype.val) hq]
        induction p using Sym2.ind with
        | _ Q₁ Q₂ =>
          change s((if h₁ : Q₁.1.sampleSize ≤ s then (⟨Q₁.1, h₁⟩ : S) else
              ⟨trivialPhylogeny 1, by simp; omega⟩).1,
            (if h₂ : Q₂.1.sampleSize ≤ s then (⟨Q₂.1, h₂⟩ : S) else
              ⟨trivialPhylogeny 1, by simp; omega⟩).1) = s(Q₁.1, Q₂.1)
          split_ifs
          · rfl
          · exact absurd Q₂.2 ‹_›
          · exact absurd Q₁.2 ‹_›
          · exact absurd Q₁.2 ‹_›
      · exact absurd hQ2 hQ2'

/-- Natural-number form of `Proposition 1` (, eq.
): for every `s ≥ 2`,
`2 * b s = 2 + (∑ i ∈ Finset.Ico 1 s, b (s - i) * b i) + if Even s then b (s / 2) else 0`. -/
theorem two_mul_b_eq_add_two {s : ℕ} (hs : 2 ≤ s) :
    2 * b s = 2 + (∑ i ∈ Finset.Ico 1 s, b (s - i) * b i) +
      if Even s then b (s / 2) else 0 := by
  let S := {Q : PerfectPhylogeny // Q.sampleSize ≤ s}
  have hcardB : b s =
      1 + Fintype.card {p : Sym2 S // sym2SampleSize (p.map Subtype.val) = s} := by
    rw [b_def, Fintype.card_congr (sampleEquivUnitSumSym2 hs), Fintype.card_sum, Fintype.card_unit]
  rw [hcardB, mul_add, mul_one, two_mul_card_sym2_subtype (fun p : Sym2 S ↦
    sym2SampleSize (p.map Subtype.val) = s)]
  have hpair : {q : S × S // sym2SampleSize (Sym2.map Subtype.val s(q.1, q.2)) = s} ≃
      Σ i : Finset.Ico 1 s,
        {P : PerfectPhylogeny // P.sampleSize = s - i.1} ×
        {P : PerfectPhylogeny // P.sampleSize = i.1} :=
    { toFun := fun ⟨⟨⟨Q₁, h₁⟩, ⟨Q₂, h₂⟩⟩, hsum⟩ ↦
        have h12 : Q₁.sampleSize + Q₂.sampleSize = s := by simpa using hsum
        have hpos₁ : 1 ≤ Q₁.sampleSize := Q₁.sampleSize_pos
        have hpos₂ : 1 ≤ Q₂.sampleSize := Q₂.sampleSize_pos
        have hi : Q₂.sampleSize ∈ Finset.Ico 1 s :=
          Finset.mem_Ico.mpr ⟨hpos₂, by omega⟩
        ⟨⟨Q₂.sampleSize, hi⟩, ⟨⟨Q₁, by dsimp; omega⟩, ⟨Q₂, rfl⟩⟩⟩
      invFun := fun ⟨⟨i, hi⟩, ⟨⟨Q₁, h₁⟩, ⟨Q₂, h₂⟩⟩⟩ ↦
        have hi' : 1 ≤ i ∧ i < s := Finset.mem_Ico.mp hi
        have h1' : Q₁.sampleSize = s - i := h₁
        have h2' : Q₂.sampleSize = i := h₂
        ⟨⟨⟨Q₁, by omega⟩, ⟨Q₂, by omega⟩⟩, by simp [h1', h2']; omega⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, rfl⟩⟩⟩ ↦ rfl }
  have hpairCard :
      Fintype.card {q : S × S // sym2SampleSize (Sym2.map Subtype.val s(q.1, q.2)) = s} =
        ∑ i ∈ Finset.Ico 1 s, b (s - i) * b i := by
    rw [Fintype.card_congr hpair, Fintype.card_sigma, ← Finset.sum_attach (Finset.Ico 1 s)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.card_prod]
    rfl
  have hdiagCard : Fintype.card {a : S // sym2SampleSize (Sym2.map Subtype.val s(a, a)) = s} =
      if Even s then b (s / 2) else 0 := by
    by_cases hev : Even s
    · obtain ⟨k, rfl⟩ := hev
      have hdiv : (k + k) / 2 = k := by omega
      have hev2 : Even (k + k) := ⟨k, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev2 h), hdiv]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨Q, _⟩, hsum⟩ ↦ ⟨Q, by
            have : Q.sampleSize + Q.sampleSize = k + k := by simpa using hsum
            omega⟩
          invFun := fun ⟨Q, hQ⟩ ↦ ⟨⟨Q, by omega⟩, by simp [hQ]⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
      refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨⟨Q, _⟩, hsum⟩ ↦ hev ?_⟩
      have h2 : Q.sampleSize + Q.sampleSize = s := by simpa using hsum
      exact ⟨Q.sampleSize, h2.symm⟩
  rw [hpairCard, hdiagCard, add_assoc]

/-- `Proposition 1` (, eq. ), odd case:
for odd `s ≥ 3`, $b_s = 1 + \sum_{i=1}^{s-1} \frac{1}{2} b_{s-i} b_i$. -/
theorem b_rec_odd {s : ℕ} (hodd : Odd s) (hs : 3 ≤ s) :
    (b s : ℚ) = 1 + ∑ i ∈ Finset.Ico 1 s, (1 / 2 : ℚ) * (b (s - i) : ℚ) * (b i : ℚ) := by
  have h2 := two_mul_b_eq_add_two (by omega : 2 ≤ s)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hodd)), add_zero] at h2
  have hq : (2 : ℚ) * (b s : ℚ) = 2 + ∑ i ∈ Finset.Ico 1 s, (b (s - i) : ℚ) * (b i : ℚ) := by
    exact_mod_cast h2
  simp_rw [mul_assoc (1 / 2 : ℚ)]
  rw [← Finset.mul_sum]
  linarith

/-- `Proposition 1` (, eq. ), even case:
for even `s ≥ 2`,
$b_s = 1 + \left(\sum_{i=1}^{s-1} \frac{1}{2} b_{s-i} b_i\right) + \frac{1}{2} b_{s/2}$. -/
theorem b_rec_even {s : ℕ} (hev : Even s) (hs : 2 ≤ s) :
    (b s : ℚ) = 1 + (∑ i ∈ Finset.Ico 1 s, (1 / 2 : ℚ) * (b (s - i) : ℚ) * (b i : ℚ)) +
      (1 / 2 : ℚ) * (b (s / 2) : ℚ) := by
  have h2 := two_mul_b_eq_add_two hs
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)] at h2
  have hq : (2 : ℚ) * (b s : ℚ) =
      2 + (∑ i ∈ Finset.Ico 1 s, (b (s - i) : ℚ) * (b i : ℚ)) + (b (s / 2) : ℚ) := by
    exact_mod_cast h2
  simp_rw [mul_assoc (1 / 2 : ℚ)]
  rw [← Finset.mul_sum]
  linarith

/-- Unified sample-size recurrence (eq. ) valid for all `s ≥ 1`:
$b_s = \frac{1}{2} \left(\sum_{i=1}^{s-1} b_{s-i} b_i\right) + \frac{1}{2} b_{s/2} + 1$,
where $b_{s/2}$ vanishes for odd `s`. -/
theorem b_rec {s : ℕ} (hs : 1 ≤ s) :
    (b s : ℚ) = (1 / 2 : ℚ) * (∑ i ∈ Finset.Ico 1 s, (b (s - i) : ℚ) * (b i : ℚ)) +
      (if Even s then (1 / 2 : ℚ) * (b (s / 2) : ℚ) else 0) + 1 := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp
  · by_cases hev : Even s
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
      have h := b_rec_even hev hs2
      simp_rw [mul_assoc (1 / 2 : ℚ), ← Finset.mul_sum] at h
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev), add_zero]
      have hodd : Odd s := Nat.not_even_iff_odd.mp hev
      obtain ⟨k, rfl⟩ := hodd
      have h := b_rec_odd ⟨k, rfl⟩ (by omega)
      simp_rw [mul_assoc (1 / 2 : ℚ), ← Finset.mul_sum] at h
      linarith

private def dotList : List ℕ → List ℕ → ℕ → ℕ
  | x :: xs, y :: ys, acc => dotList xs ys (acc + x * y)
  | _, _, acc => acc

private lemma dotList_eq (l₁ l₂ : List ℕ) (h : l₂.length ≤ l₁.length) (acc : ℕ) :
    dotList l₁ l₂ acc = acc + ∑ j ∈ Finset.range l₂.length, l₁.getD j 0 * l₂.getD j 0 := by
  induction l₂ generalizing l₁ acc with
  | nil => simp [dotList]
  | cons y ys ih =>
    cases l₁ with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at h
      rw [dotList, ih xs h]
      simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
      ring

private def bRevStep (rev : List ℕ) (k : ℕ) : List ℕ :=
  let next :=
    (2 + dotList rev rev.reverse.tail 0 +
      if k % 2 = 0 then rev.getD (k - 1 - k / 2) 0 else 0) / 2
  next :: rev

private def bRev : ℕ → List ℕ
  | 0 => [0]
  | 1 => [1, 0]
  | n + 2 => bRevStep (bRev (n + 1)) (n + 2)

private theorem bRev_spec (n : ℕ) :
    (bRev n).length = n + 1 ∧ ∀ k ≤ n, (bRev n).getD (n - k) 0 = b k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      refine ⟨rfl, fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := by omega
      simp [bRev]
    | 1 =>
      refine ⟨rfl, fun k hk ↦ ?_⟩
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [bRev]
    | m + 2 =>
      obtain ⟨hlen, hget⟩ := ih (m + 1) (by omega)
      dsimp only [bRev, bRevStep]
      set rev := bRev (m + 1)
      refine ⟨by simp [hlen], fun k hk ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · rw [show m + 2 - k = (m + 1 - k) + 1 by omega, List.getD_cons_succ]
        exact hget k (by omega)
      · rw [Nat.sub_self, List.getD_cons_zero]
        have h2 := two_mul_b_eq_add_two (s := m + 2) (by omega)
        have htail_len : rev.reverse.tail.length = m + 1 := by
          simp [hlen]
        have hdot : dotList rev rev.reverse.tail 0 =
            ∑ i ∈ Finset.Ico 1 (m + 2), b (m + 2 - i) * b i := by
          rw [dotList_eq rev rev.reverse.tail (by omega), zero_add, htail_len,
            Finset.sum_Ico_eq_sum_range, show m + 2 - 1 = m + 1 by omega]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hj1 : rev.getD j 0 = b (m + 2 - (1 + j)) := by
            have h1 := hget (m + 1 - j) (by omega)
            rw [show m + 1 - (m + 1 - j) = j by omega] at h1
            rwa [show m + 2 - (1 + j) = m + 1 - j by omega]
          have hj2 : rev.reverse.tail.getD j 0 = b (1 + j) := by
            have hlen' : rev.length = m + 2 := hlen
            rw [List.getD_eq_getElem?_getD, List.getElem?_tail,
              List.getElem?_reverse (by omega : j + 1 < rev.length), hlen']
            have h1 := hget (1 + j) (by omega)
            rw [List.getD_eq_getElem?_getD] at h1
            rwa [show m + 2 - 1 - (j + 1) = m + 1 - (1 + j) by omega]
          rw [hj1, hj2]
        have hdiv : (if (m + 2) % 2 = 0 then rev.getD (m + 2 - 1 - (m + 2) / 2) 0 else 0) =
            if Even (m + 2) then b ((m + 2) / 2) else 0 := by
          by_cases hev : Even (m + 2)
          · have hmod : (m + 2) % 2 = 0 := Nat.even_iff.mp hev
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hev h)]
            have h1 := hget ((m + 2) / 2) (by omega)
            rwa [show m + 2 - 1 - (m + 2) / 2 = m + 1 - (m + 2) / 2 by omega]
          · have hmod : (m + 2) % 2 ≠ 0 := fun h ↦ hev (Nat.even_iff.mpr h)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hev)]
        rw [← hdot, ← hdiv] at h2
        rw [← h2, Nat.mul_div_cancel_left _ (by omega)]

private theorem b_eq_bRev_getD {n k : ℕ} (hk : k ≤ n) : b k = (bRev n).getD (n - k) 0 :=
  ((bRev_spec n).2 k hk).symm

/-- Exact initial terms $b_1, \dots, b_{14}$ from Table 1 (, OEIS
A113822). -/
theorem b_table_values :
    [b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, b 9, b 10, b 11, b 12, b 13, b 14] =
      [1, 2, 3, 7, 14, 35, 85, 226, 600, 1658, 4622, 13141, 37699, 109419] := by
  simp (discharger := decide) only [b_eq_bRev_getD (n := 14)]
  decide

private theorem b_two_eq : b 2 = 2 := by
  rw [b_eq_bRev_getD (n := 2) le_rfl]
  decide

/-- Figure 2 count: for sample size `s = 5`, there are `14` non-empty
rooted binary perfect phylogenies. -/
theorem b_five_eq_fourteen : b 5 = 14 := by
  rw [b_eq_bRev_getD (n := 5) le_rfl]
  decide

/-- Exact value $b_{60} = 4{,}753{,}678{,}474{,}171{,}125{,}902{,}623{,}929{,}051$ cited in
Section 3.3. -/
theorem b_sixty_eq : b 60 = 4753678474171125902623929051 := by
  rw [b_eq_bRev_getD (n := 60) le_rfl]
  decide +kernel

/-! ### 2. Generating Function Equation for $B(z)$ (§3.2) -/

/-- Ordinary generating function $B(z) = \sum_{s=0}^\infty b_s z^s$ of rooted binary perfect
phylogenies by sample size (`Proposition 2`, eq. ). -/
noncomputable def BSeries : PowerSeries ℝ :=
  PowerSeries.mk fun s ↦ (b s : ℝ)

@[simp]
theorem coeff_BSeries (s : ℕ) : PowerSeries.coeff s BSeries = (b s : ℝ) := by
  simp [BSeries]

@[simp]
theorem constantCoeff_BSeries : PowerSeries.constantCoeff BSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_BSeries, b_zero, Nat.cast_zero]

instance instHasNonnegCoeffsBSeries : PowerSeries.HasNonnegCoeffs BSeries := by
  rw [PowerSeries.hasNonnegCoeffs_iff]
  intro s
  rw [coeff_BSeries]
  exact Nat.cast_nonneg _

/-- Over any field, `(1 - PowerSeries.X)⁻¹ = PowerSeries.mk 1` is the geometric series
$\sum_{s=0}^\infty z^s$. -/
theorem inv_one_sub_X_eq_mk_one (k : Type*) [Field k] :
    (1 - PowerSeries.X : PowerSeries k)⁻¹ = PowerSeries.mk 1 := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  ext n
  cases n with
  | zero =>
    simp [mul_sub]
  | succ m =>
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hsum0 : (∑ x ∈ Finset.range m,
        PowerSeries.coeff x (PowerSeries.mk 1 : PowerSeries k) *
          PowerSeries.coeff (m + 1 - x) (PowerSeries.X : PowerSeries k)) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr (by omega), mul_zero]
    rw [hsum0, zero_add]
    simp

/-- `Proposition 2` (, eq. ):
the generating function $B(z)$ satisfies
$B(z) = \frac{1}{2} B(z)^2 + \frac{1}{2} B(z^2) + \frac{z}{1 - z}$. -/
theorem BSeries_eq :
    BSeries =
      (1 / 2 : ℝ) • (BSeries ^ 2) +
        (1 / 2 : ℝ) • PowerSeries.expand 2 (by decide) BSeries +
        PowerSeries.X * (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ := by
  rw [inv_one_sub_X_eq_mk_one]
  ext s
  cases s with
  | zero =>
    simp [sq]
  | succ m =>
    have hrec : (b (m + 1) : ℝ) =
        (1 / 2 : ℝ) * (∑ i ∈ Finset.Ico 1 (m + 1), (b (m + 1 - i) : ℝ) * (b i : ℝ)) +
          (1 / 2 : ℝ) * (if Even (m + 1) then (b ((m + 1) / 2) : ℝ) else 0) + 1 := by
      have hq := b_rec (s := m + 1) (by omega)
      have hr : ((b (m + 1) : ℚ) : ℝ) =
          (((1 / 2 : ℚ) * (∑ i ∈ Finset.Ico 1 (m + 1), (b (m + 1 - i) : ℚ) * (b i : ℚ)) +
            (if Even (m + 1) then (1 / 2 : ℚ) * (b ((m + 1) / 2) : ℚ) else 0) + 1 : ℚ) : ℝ) :=
        congrArg Rat.cast hq
      push_cast at hr
      rw [apply_ite Rat.cast, Rat.cast_zero] at hr
      push_cast at hr
      rw [mul_ite, mul_zero]
      exact hr
    have hsq : PowerSeries.coeff (m + 1) (BSeries ^ 2) =
        ∑ i ∈ Finset.Ico 1 (m + 1), (b (m + 1 - i) : ℝ) * (b i : ℝ) := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [coeff_BSeries, Nat.sub_self, b_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
      rw [Finset.sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show 1 + k = k + 1 by omega, mul_comm]
    have hexp : PowerSeries.coeff (m + 1) (PowerSeries.expand 2 (by decide) BSeries) =
        if Even (m + 1) then (b ((m + 1) / 2) : ℝ) else 0 := by
      rw [PowerSeries.coeff_expand]
      split_ifs with hdvd hev hev
      · rw [coeff_BSeries]
      · exact absurd (even_iff_two_dvd.mpr hdvd) hev
      · exact absurd (even_iff_two_dvd.mp hev) hdvd
      · rfl
    have hgeom : PowerSeries.coeff (m + 1)
        (PowerSeries.X * (PowerSeries.mk 1 : PowerSeries ℝ)) = 1 := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ']
      have h0 : PowerSeries.coeff 0 (PowerSeries.X : PowerSeries ℝ) *
          PowerSeries.coeff (m + 1 - 0) (PowerSeries.mk 1 : PowerSeries ℝ) = 0 := by
        simp
      have hsum : (∑ x ∈ Finset.range (m + 1),
          PowerSeries.coeff (x + 1) (PowerSeries.X : PowerSeries ℝ) *
            PowerSeries.coeff (m + 1 - (x + 1)) (PowerSeries.mk 1 : PowerSeries ℝ)) = 1 := by
        rw [Finset.sum_range_succ']
        have htail : (∑ x ∈ Finset.range m,
            PowerSeries.coeff (x + 1 + 1) (PowerSeries.X : PowerSeries ℝ) *
              PowerSeries.coeff (m + 1 - (x + 1 + 1)) (PowerSeries.mk 1 : PowerSeries ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [PowerSeries.coeff_X, ite_eq_right_iff.mpr (by omega), zero_mul]
        rw [htail, zero_add]
        simp
      rw [h0, hsum, add_zero]
    rw [coeff_BSeries, map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
      smul_eq_mul, smul_eq_mul, hsq, hexp, hgeom, hrec]

/-! ### 3. Catalan Bound and Convergence Radius Bounds (`Lemma 3`, `Corollary 4`) -/

private theorem one_le_catalan (k : ℕ) : 1 ≤ catalan k := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ catalan i * catalan (j - i)),
      Finset.sum_range_succ']
    have hj : 1 ≤ catalan 0 * catalan (j - 0) := by simp [ih]
    omega

/-- Catalan numbers are strictly increasing for indices `a ≥ 1`. -/
theorem catalan_strictMono_of_one_le {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    catalan a < catalan b := by
  have hstep : ∀ n : ℕ, 1 ≤ n → catalan n < catalan (n + 1) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    nth_rw 2 [catalan_succ]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ catalan i * catalan (m + 1 - i)),
      Finset.sum_range_succ, Finset.sum_range_succ']
    have hpos : 0 < catalan (m + 1) := one_le_catalan (m + 1)
    simp only [Nat.sub_self, Nat.sub_zero, catalan_zero, one_mul, mul_one]
    omega
  induction hab with
  | refl => exact hstep a ha
  | step hab' ih => exact ih.trans (hstep _ (ha.trans (Nat.le_of_lt hab')))

/-- Catalan numbers are nondecreasing on all of `ℕ`. -/
theorem catalan_mono {a b : ℕ} (hab : a ≤ b) : catalan a ≤ catalan b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [catalan_zero]
      exact one_le_catalan b
    · exact (catalan_strictMono_of_one_le ha hlt).le

private lemma catalan_eq_first_add_Ico (N : ℕ) (hN : 1 ≤ N) :
    catalan N = catalan (N - 1) + ∑ k ∈ Finset.Ico 1 N, catalan (N - 1 - k) * catalan k := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ catalan i * catalan (m - i)),
    Finset.sum_range_succ']
  simp only [Nat.sub_zero, catalan_zero, one_mul, Nat.add_sub_cancel]
  rw [Finset.sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [show 1 + k = k + 1 by omega, show m - (k + 1) = m - k - 1 by omega, mul_comm]

private lemma catalan_succ_eq_ends_add_Ico (N : ℕ) (hN : 1 ≤ N) :
    catalan (N + 1) =
      catalan N + (∑ k ∈ Finset.Ico 1 N, catalan (N - k) * catalan k) + catalan N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [catalan_succ,
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ catalan i * catalan (m + 1 - i)),
    Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero, catalan_zero, one_mul, mul_one]
  rw [Finset.sum_Ico_eq_sum_range, show m + 1 - 1 = m by omega]
  have hsum : (∑ k ∈ Finset.range m, catalan (k + 1) * catalan (m + 1 - (k + 1))) =
      ∑ k ∈ Finset.range m, catalan (m + 1 - (1 + k)) * catalan (1 + k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [show k + 1 = 1 + k by omega, mul_comm]
  rw [hsum]
  ring

/-- First inductive bound in `Lemma 3`: `b (s + 1) ≤ 2 * catalan s`
(equivalently $\frac{1}{2} b_{s+1} \le C_s$) for all `s ≥ 0`. -/
theorem b_succ_le_two_mul_catalan (s : ℕ) : b (s + 1) ≤ 2 * catalan s := by
  induction s using Nat.strong_induction_on with
  | ind N ih =>
    rcases (by omega : N = 0 ∨ N = 1 ∨ 2 ≤ N) with rfl | rfl | hN2
    · simp
    · rw [b_two_eq, catalan_one]
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      have h2 := two_mul_b_eq_add_two (s := M + 2) (by omega)
      rw [Finset.sum_Ico_eq_sum_range, show M + 2 - 1 = M + 1 by omega,
        Finset.sum_range_succ'] at h2
      have hfirst : b (M + 2 - (1 + 0)) * b (1 + 0) = b (M + 1) := by simp
      have hmid : (∑ k ∈ Finset.range M,
          b (M + 2 - (1 + (k + 1))) * b (1 + (k + 1))) ≤
          4 * ∑ k ∈ Finset.Ico 1 (M + 1), catalan (M - k) * catalan k := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum, show M + 1 - 1 = M by omega]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have h1 : b (M + 2 - (1 + (k + 1))) = b ((M - (1 + k)) + 1) := by congr 1; omega
        have h2' : b (1 + (k + 1)) = b ((1 + k) + 1) := rfl
        rw [h1, h2']
        have ih1 := ih (M - (1 + k)) (by omega)
        have ih2 := ih (1 + k) (by omega)
        calc b ((M - (1 + k)) + 1) * b ((1 + k) + 1)
            ≤ (2 * catalan (M - (1 + k))) * (2 * catalan (1 + k)) :=
              Nat.mul_le_mul ih1 ih2
          _ = 4 * (catalan (M - (1 + k)) * catalan (1 + k)) := by ring
      have hbN : b (M + 1) ≤ 2 * catalan M := ih M (by omega)
      have hrem : 2 + (if Even (M + 2) then b ((M + 2) / 2) else 0) ≤ 2 * catalan M := by
        by_cases hev : Even (M + 2)
        · obtain ⟨m, hm⟩ := hev
          have hm2 : 2 ≤ m := by omega
          have hdiv : (M + 2) / 2 = (m - 1) + 1 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, hm⟩ h), hdiv]
          have ihm := ih (m - 1) (by omega)
          have hlt : catalan (m - 1) + 1 ≤ catalan M :=
            catalan_strictMono_of_one_le (by omega) (by omega)
          omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev), add_zero]
          have h1 : 1 ≤ catalan M := one_le_catalan M
          omega
      have hcat := catalan_eq_first_add_Ico (M + 1) (by omega)
      rw [Nat.add_sub_cancel] at hcat
      have h4 : 2 * b (M + 2) ≤ 4 * catalan (M + 1) := by
        calc 2 * b (M + 2)
            = 2 + (b (M + 1) + ∑ k ∈ Finset.range M,
                b (M + 2 - (1 + (k + 1))) * b (1 + (k + 1))) +
                if Even (M + 2) then b ((M + 2) / 2) else 0 := by
              rw [h2, hfirst, add_comm (∑ k ∈ Finset.range M, _)]
          _ = (b (M + 1) + (2 + if Even (M + 2) then b ((M + 2) / 2) else 0)) +
                ∑ k ∈ Finset.range M, b (M + 2 - (1 + (k + 1))) * b (1 + (k + 1)) := by
              omega
          _ ≤ (2 * catalan M + 2 * catalan M) +
                4 * ∑ k ∈ Finset.Ico 1 (M + 1), catalan (M - k) * catalan k :=
              Nat.add_le_add (Nat.add_le_add hbN hrem) hmid
          _ ≤ 4 * (catalan M + ∑ k ∈ Finset.Ico 1 (M + 1), catalan (M - k) * catalan k) := by
              rw [mul_add]; omega
          _ = 4 * catalan (M + 1) := by rw [← hcat]
      change b (M + 2) ≤ 2 * catalan (M + 1)
      omega

/-- Real-valued form of the first inductive bound in `Lemma 3`:
$\frac{1}{2} b_{s+1} \le C_s$ for all `s ≥ 0`. -/
theorem half_b_succ_le_catalan (s : ℕ) : (1 / 2 : ℝ) * (b (s + 1) : ℝ) ≤ (catalan s : ℝ) := by
  have h : (b (s + 1) : ℝ) ≤ 2 * (catalan s : ℝ) := by
    exact_mod_cast b_succ_le_two_mul_catalan s
  linarith

/-- `Lemma 3`: for every `s ≥ 1`,
$b_s \le C_s = \frac{1}{s+1}\binom{2s}{s}$. -/
theorem b_le_catalan {s : ℕ} (hs : 1 ≤ s) : b s ≤ catalan s := by
  induction s using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
    · simp
    · rw [b_two_eq, catalan_two]
    · obtain ⟨M, rfl⟩ : ∃ M, n = M + 2 := ⟨n - 2, by omega⟩
      have h2 := two_mul_b_eq_add_two (s := M + 2) (by omega)
      rw [Finset.sum_Ico_eq_sum_range, show M + 2 - 1 = M + 1 by omega,
        Finset.sum_range_succ'] at h2
      have hfirst : b (M + 2 - (1 + 0)) * b (1 + 0) = b (M + 1) := by simp
      have hmid : (∑ k ∈ Finset.range M,
          b (M + 2 - (1 + (k + 1))) * b (1 + (k + 1))) ≤
          2 * ∑ k ∈ Finset.Ico 1 (M + 1), catalan (M + 1 - k) * catalan k := by
        rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum, show M + 1 - 1 = M by omega]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have h1 : b (M + 2 - (1 + (k + 1))) = b (M + 1 - (1 + k)) := by congr 1; omega
        have h2' : b (1 + (k + 1)) = b ((1 + k) + 1) := rfl
        rw [h1, h2']
        have ih1 := ih (M + 1 - (1 + k)) (by omega) (by omega)
        have ih2 := b_succ_le_two_mul_catalan (1 + k)
        calc b (M + 1 - (1 + k)) * b ((1 + k) + 1)
            ≤ catalan (M + 1 - (1 + k)) * (2 * catalan (1 + k)) :=
              Nat.mul_le_mul ih1 ih2
          _ = 2 * (catalan (M + 1 - (1 + k)) * catalan (1 + k)) := by ring
      have hbN : b (M + 1) ≤ catalan (M + 1) := ih (M + 1) (by omega) (by omega)
      have hrem : 2 + (if Even (M + 2) then b ((M + 2) / 2) else 0) ≤ 2 * catalan (M + 1) := by
        have hcat_mono : catalan M ≤ catalan (M + 1) := catalan_mono (by omega)
        by_cases hev : Even (M + 2)
        · obtain ⟨m, hm⟩ := hev
          have hm2 : 2 ≤ m := by omega
          have hdiv : (M + 2) / 2 = (m - 1) + 1 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, hm⟩ h), hdiv]
          have ihm := b_succ_le_two_mul_catalan (m - 1)
          have hlt : catalan (m - 1) + 1 ≤ catalan M :=
            catalan_strictMono_of_one_le (by omega) (by omega)
          omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hev), add_zero]
          have h1 : 1 ≤ catalan (M + 1) := one_le_catalan (M + 1)
          omega
      have hcat := catalan_succ_eq_ends_add_Ico (M + 1) (by omega)
      have h4 : 2 * b (M + 2) ≤ 2 * catalan (M + 2) := by
        calc 2 * b (M + 2)
            = (b (M + 1) + (2 + if Even (M + 2) then b ((M + 2) / 2) else 0)) +
                ∑ k ∈ Finset.range M, b (M + 2 - (1 + (k + 1))) * b (1 + (k + 1)) := by
              rw [h2, hfirst]; omega
          _ ≤ (catalan (M + 1) + 2 * catalan (M + 1)) +
                2 * ∑ k ∈ Finset.Ico 1 (M + 1), catalan (M + 1 - k) * catalan k :=
              Nat.add_le_add (Nat.add_le_add hbN hrem) hmid
          _ ≤ 2 * (catalan (M + 1) + (∑ k ∈ Finset.Ico 1 (M + 1),
                catalan (M + 1 - k) * catalan k) + catalan (M + 1)) := by
              rw [mul_add, mul_add]; omega
          _ = 2 * catalan (M + 2) := by rw [hcat]
      change b (M + 2) ≤ catalan (M + 2)
      omega

/-- Global version of `Lemma 3`: $b_s \le C_s$ for every `s : ℕ` (including `s = 0`). -/
theorem b_le_catalan_all (s : ℕ) : b s ≤ catalan s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · exact b_le_catalan hs

/-- Exponential upper bound $C_s \le 4^s$ for Catalan numbers. -/
theorem catalan_le_four_pow (s : ℕ) : catalan s ≤ 4 ^ s := by
  rw [catalan_eq_centralBinom_div]
  calc Nat.centralBinom s / (s + 1)
      ≤ Nat.centralBinom s := Nat.div_le_self _ _
    _ = (2 * s).choose s := Nat.centralBinom_eq_two_mul_choose s
    _ ≤ 2 ^ (2 * s) := Nat.choose_le_two_pow (2 * s) s
    _ = 4 ^ s := by rw [pow_mul]; norm_num

/-- Exponential upper bound $b_s \le 4^s$ for all `s : ℕ`. -/
theorem b_le_four_pow (s : ℕ) : b s ≤ 4 ^ s :=
  (b_le_catalan_all s).trans (catalan_le_four_pow s)

/-- Lower bound in `Corollary 4`: the radius of convergence $\beta$
of $B(z)$ satisfies $\frac{1}{4} \le \beta$. -/
theorem BSeries_radius_ge_one_fourth : ((1 / 4 : ℝ≥0) : ℝ≥0∞) ≤ BSeries.radius := by
  refine PowerSeries.le_radius_of_bound 1 (r := (1 / 4 : ℝ≥0)) fun s ↦ ?_
  rw [coeff_BSeries, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hb4 : (b s : ℝ) ≤ (4 : ℝ) ^ s := by exact_mod_cast b_le_four_pow s
  calc (b s : ℝ) * ((1 / 4 : ℝ≥0) : ℝ) ^ s
      ≤ (4 : ℝ) ^ s * (1 / 4 : ℝ) ^ s := by
        gcongr
        norm_num
    _ = 1 := by rw [← mul_pow]; norm_num

/-- Strict positivity of the convergence radius of $B(z)$ (`Corollary 4`). -/
theorem BSeries_radius_pos : 0 < BSeries.radius :=
  lt_of_lt_of_le (by simp) BSeries_radius_ge_one_fourth

/-- Upper bound in `Corollary 4`: $\beta \le \rho$, where $\rho$ is
the radius of convergence of the Wedderburn–Etherington generating function $U(z)$. -/
theorem BSeries_radius_le_USeries_radius : BSeries.radius ≤ USeries.radius := by
  refine PowerSeries.radius_le_radius_of_norm_coeff_le fun s ↦ ?_
  rw [coeff_USeries, coeff_BSeries, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast u_le_b s

/-- `Corollary 4`: the radius of convergence $\beta$ of $B(z)$
satisfies $\frac{1}{4} \le \beta \le \rho$, where $\rho$ is the radius of convergence of $U(z)$. -/
theorem BSeries_radius_bounds :
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) ≤ BSeries.radius ∧ BSeries.radius ≤ USeries.radius :=
  ⟨BSeries_radius_ge_one_fourth, BSeries_radius_le_USeries_radius⟩

/-- `BSeries` converges on the open disc of radius `1 / 4`. -/
theorem BSeries_onOpenDisc_one_fourth : BSeries.OnOpenDisc (1 / 4) := by
  rw [PowerSeries.onOpenDisc_iff]
  intro r hr hr14
  refine PowerSeries.isRestricted_of_lt_radius ?_
  have hlt : ‖r‖ₑ < ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    have hrnn : ‖r‖₊ < (1 / 4 : ℝ≥0) := by
      rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hr]
      exact hr14
    simpa [eNorm_eq_nnNorm] using ENNReal.coe_lt_coe.mpr hrnn
  exact hlt.trans_le BSeries_radius_ge_one_fourth

/-- Strict inequality $U(x) < B(x)$ on any positive interval `(0, R)` where both series converge
(Section 3.3). -/
theorem BSeries_gt_USeries_on_Ioo {R x : ℝ} (hU : USeries.OnOpenDisc R)
    (hB : BSeries.OnOpenDisc R) (hx0 : 0 < x) (hxR : x < R) :
    USeries.evalAt x < BSeries.evalAt x := by
  have hx_norm : ‖x‖ < R := by rwa [Real.norm_of_nonneg hx0.le]
  have hsU : Summable fun s : ℕ ↦ (u s : ℝ) * x ^ s := by
    simpa [coeff_USeries, smul_eq_mul] using (hU.hasSum_evalAt hx_norm).summable
  have hsB : Summable fun s : ℕ ↦ (b s : ℝ) * x ^ s := by
    simpa [coeff_BSeries, smul_eq_mul] using (hB.hasSum_evalAt hx_norm).summable
  rw [PowerSeries.evalAt_def USeries x, PowerSeries.evalAt_def BSeries x]
  simp_rw [coeff_USeries, coeff_BSeries, smul_eq_mul]
  exact hsU.tsum_lt_tsum (i := 2) (fun s ↦ mul_le_mul_of_nonneg_right
    (by exact_mod_cast u_le_b s) (pow_nonneg hx0.le s))
    (mul_lt_mul_of_pos_right (by exact_mod_cast u_lt_b_of_two_le (by omega)) (pow_pos hx0 2))
    hsB

private def leftCombTree : ℕ → UnlabeledTree
  | 0 => unlabeledLeaf
  | n + 1 => unlabeledBranch (leftCombTree n) unlabeledLeaf

private lemma numLeaves_leftCombTree (n : ℕ) : (leftCombTree n).numLeaves = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [leftCombTree, ih]

/-- For every `s ≥ 1`, there is at least one rooted binary unlabeled tree with `s` leaves. -/
theorem one_le_u_of_pos {s : ℕ} (hs : 1 ≤ s) : 1 ≤ u s := by
  have hpos : 0 < Fintype.card {T : UnlabeledTree // T.numLeaves = s} :=
    Fintype.card_pos_iff.mpr ⟨⟨leftCombTree (s - 1), by rw [numLeaves_leftCombTree]; omega⟩⟩
  rw [u_def]
  omega

/-- The Wedderburn–Etherington generating series $U(z)$ has radius of convergence $\rho \le 1$. -/
theorem USeries_radius_le_one : USeries.radius ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hlt' : ‖(1 : ℝ)‖ₑ < USeries.radius := by simpa only [eNorm_one] using hlt
  have hres : USeries.IsRestricted (1 : ℝ) :=
    PowerSeries.isRestricted_of_lt_radius hlt'
  have htend : Filter.Tendsto (fun s : ℕ ↦ ‖PowerSeries.coeff s USeries‖ * (1 : ℝ) ^ s)
      Filter.atTop (𝓝 0) :=
    (PowerSeries.isRestricted_iff' (1 : ℝ) USeries).mp hres
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  have h1 := hN (N + 1) (by omega)
  rw [Real.dist_eq, sub_zero, coeff_USeries, Real.norm_of_nonneg (Nat.cast_nonneg _), one_pow,
    mul_one, abs_of_nonneg (Nat.cast_nonneg _)] at h1
  have hu : (1 : ℝ) ≤ (u (N + 1) : ℝ) := by exact_mod_cast one_le_u_of_pos (by omega)
  linarith

end Papers.arxiv_2410_14915

