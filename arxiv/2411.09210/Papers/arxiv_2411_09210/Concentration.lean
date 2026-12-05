module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinghao Ma, Jiaxi Su, Dong-Ling Deng,
   "Classical Verification of Quantum Learning Advantages with Noises", arXiv:2411.09210,
   https://arxiv.org/abs/2411.09210. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Concentration
public import Papers.arxiv_2411_09210.Defs

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mismatch Probabilities, Tie-Breaking, and Finite Concentration Inequalities

This module proves the probabilistic ingredients underlying Theorem 1,
Corollary 1, Theorem 2, and Theorem 3 of arXiv:2411.09210:

* Pairwise Hamming-nearest mismatch probability under independent bit-flip noise (Lemma S3 in the
  paper's proof sketch, `main.tex:170`): `pairMismatchProb d η ≤ η` for all `d ≥ 1` and
  `0 ≤ η ≤ 1/2`, together with the exponential decay bound `(2 √η)^d`.
* Pointwise uniform tie-breaking bound `nearestMatchPMF_ne_le`.
* Multiplicative Chernoff lower and upper tail inequalities on finite product PMFs.
* Uniform Fourier-coefficient Hoeffding bound `empiricalFourier_hoeffding`.

## Main definitions

* `Papers.arxiv_2411_09210.pairWeight`, `Papers.arxiv_2411_09210.pairIndicator`,
  `Papers.arxiv_2411_09210.pairMismatchProb`: pairwise tie-weighted mismatch indicators and
  binomial tail probability.
* `Papers.arxiv_2411_09210.nearestFinset`, `Papers.arxiv_2411_09210.nearestMatchPMF`:
  Hamming-nearest elements in a candidate set `L'` and uniform random tie-breaking distribution.
* `Papers.arxiv_2411_09210.empiricalFourier`: empirical Fourier estimator from `k'` classical
  random examples.

## Main results

* `Papers.arxiv_2411_09210.pairMismatchProb_le_eta`: `pairMismatchProb d η ≤ η` for `d ≥ 1`
  and `0 ≤ η ≤ 1/2`.
* `Papers.arxiv_2411_09210.bitFlipVec_pairWeight_expect`: exact expectation of `pairWeight`
  under `bitFlipVec`.
* `Papers.arxiv_2411_09210.bitFlipVec_pairIndicator_prob_le`:
  `Pr[d_H(e, u) ≤ wt(e)] ≤ (2 √η)^{wt(u)}`.
* `Papers.arxiv_2411_09210.nearestMatchPMF_ne_le`: uniform tie-breaking mismatch probability
  bound.
* `Papers.arxiv_2411_09210.pi_bern_lower_tail`, `Papers.arxiv_2411_09210.pi_bern_upper_tail`:
  finite multiplicative Chernoff bounds.
* `Papers.arxiv_2411_09210.empiricalFourier_hoeffding`: two-sided Hoeffding bound for
  empirical Fourier coefficients.
-/

public section

namespace Papers.arxiv_2411_09210

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Hamming distance invariance and pairwise mismatch probability -/

theorem hammingDist_add_left {m : ℕ} (s a b : BitString m) :
    hammingDist (s + a) (s + b) = hammingDist a b := by
  simp only [hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Bool.add_eq_xor]
  cases s i <;> cases a i <;> cases b i <;> decide

/-- Tie-weighted pairwise mismatch score for noise `e` against difference vector `u = s + s'`. -/
noncomputable def pairWeight {m : ℕ} (e u : BitString m) : ℝ :=
  if hammingDist e u < hammingWeight e then 1
  else if hammingDist e u = hammingWeight e then 1 / 2
  else 0

/-- Boolean indicator that `u` is at least as close to `e` as `0` is. -/
def pairIndicator {m : ℕ} (e u : BitString m) : Bool :=
  decide (hammingDist e u ≤ hammingWeight e)

theorem pairWeight_nonneg {m : ℕ} (e u : BitString m) : 0 ≤ pairWeight e u := by
  unfold pairWeight
  split_ifs <;> norm_num

theorem pairWeight_le_one {m : ℕ} (e u : BitString m) : pairWeight e u ≤ 1 := by
  unfold pairWeight
  split_ifs <;> norm_num

theorem pairWeight_le_pairIndicator {m : ℕ} (e u : BitString m) :
    pairWeight e u ≤ if pairIndicator e u then 1 else 0 := by
  unfold pairWeight pairIndicator
  by_cases h1 : hammingDist e u < hammingWeight e
  · have hle : hammingDist e u ≤ hammingWeight e := le_of_lt h1
    simp [h1, hle]
  · by_cases h2 : hammingDist e u = hammingWeight e
    · simp only [h2, lt_self_iff_false, ite_false, ite_true, le_refl, decide_true]
      norm_num
    · have hnot : ¬hammingDist e u ≤ hammingWeight e := by omega
      simp [h1, h2, hnot]

theorem pairWeight_zero_eq_zero {m : ℕ} {u : BitString m} (hu : 1 ≤ hammingWeight u) :
    pairWeight (0 : BitString m) u = 0 := by
  have hd : hammingDist (0 : BitString m) u = hammingWeight u := by
    rw [hammingDist_comm, hammingWeight_eq_hammingDist_zero]
  have hw0 : hammingWeight (0 : BitString m) = 0 := hammingWeight_zero m
  have hnot1 : ¬(hammingDist (0 : BitString m) u < hammingWeight (0 : BitString m)) := by omega
  have hnot2 : ¬(hammingDist (0 : BitString m) u = hammingWeight (0 : BitString m)) := by omega
  unfold pairWeight
  simp only [hnot1, hnot2, ite_false]

/-- Half-weighted binomial tail probability `Pr[Bin(d, η) > d/2] + (1/2) Pr[Bin(d, η) = d/2]`. -/
noncomputable def pairMismatchProb (d : ℕ) (η : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    (d.choose j : ℝ) * η ^ j * (1 - η) ^ (d - j) *
      (if d < 2 * j then 1 else if 2 * j = d then 1 / 2 else 0)

private noncomputable def binomTerm (d j : ℕ) (η : ℝ) : ℝ :=
  (d.choose j : ℝ) * η ^ j * (1 - η) ^ (d - j)

private theorem binomTerm_nonneg {d j : ℕ} {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    0 ≤ binomTerm d j η := by
  unfold binomTerm
  have : 0 ≤ 1 - η := sub_nonneg.mpr h1
  positivity

private theorem binomTerm_succ_succ (d j : ℕ) (hj : j ≤ d) (η : ℝ) :
    binomTerm (d + 1) (j + 1) η =
      (1 - η) * binomTerm d (j + 1) η + η * binomTerm d j η := by
  unfold binomTerm
  rw [Nat.choose_succ_succ, Nat.cast_add]
  have hsub1 : d + 1 - (j + 1) = d - j := by omega
  by_cases hjd : j = d
  · subst hjd
    simp only [Nat.choose_self, Nat.cast_one, Nat.choose_succ_self, Nat.cast_zero, add_zero,
      zero_mul, mul_zero, zero_add, Nat.sub_self, pow_zero, mul_one, pow_succ]
    ring
  · have hsub2 : d - j = (d - (j + 1)) + 1 := by omega
    rw [hsub1, hsub2, pow_succ, pow_succ]
    ring

private theorem sum_binomTerm_ge_succ (d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d + 1) (η : ℝ) :
    ∑ j ∈ Finset.Ico k (d + 2), binomTerm (d + 1) j η =
      (1 - η) * (∑ j ∈ Finset.Ico k (d + 1), binomTerm d j η) +
        η * (∑ j ∈ Finset.Ico (k - 1) (d + 1), binomTerm d j η) := by
  have hshift :
      ∑ j ∈ Finset.Ico k (d + 2), binomTerm (d + 1) j η =
        ∑ j ∈ Finset.Ico (k - 1) (d + 1), binomTerm (d + 1) (j + 1) η := by
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Ico] at ha hb
      omega
    · intro b hb
      rw [Finset.mem_Ico] at hb
      exact ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have : j - 1 + 1 = j := by omega
      rw [this]
  rw [hshift]
  have hterm : ∀ j ∈ Finset.Ico (k - 1) (d + 1),
      binomTerm (d + 1) (j + 1) η =
        (1 - η) * binomTerm d (j + 1) η + η * binomTerm d j η := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact binomTerm_succ_succ d j (by omega) η
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  have hzero : binomTerm d (d + 1) η = 0 := by
    simp [binomTerm]
  have hshift2 :
      ∑ j ∈ Finset.Ico (k - 1) (d + 1), binomTerm d (j + 1) η =
        ∑ j ∈ Finset.Ico k (d + 2), binomTerm d j η := by
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
    · intro a _ b _ hab; omega
    · intro b hb; rw [Finset.mem_Ico] at hb
      exact ⟨b - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hshift2, Finset.sum_Ico_succ_top hkd, hzero, add_zero]

private theorem pairMismatchProb_odd (k : ℕ) (η : ℝ) :
    pairMismatchProb (2 * k + 1) η =
      ∑ j ∈ Finset.Ico (k + 1) (2 * k + 2), binomTerm (2 * k + 1) j η := by
  unfold pairMismatchProb binomTerm
  have hrange : Finset.range (2 * k + 1 + 1) = Finset.Ico 0 (2 * k + 2) := by
    ext j; simp only [Finset.mem_range, Finset.mem_Ico, zero_le, true_and]
  rw [hrange]
  rw [← Finset.sum_subset (Finset.Ico_subset_Ico_left (Nat.zero_le (k + 1))) (by
    intro j hj hnot
    rw [Finset.mem_Ico] at hj hnot
    have hlt : ¬(2 * k + 1 < 2 * j) := by omega
    have hne : ¬(2 * j = 2 * k + 1) := by omega
    simp [hlt, hne])]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  have hgt : 2 * k + 1 < 2 * j := by omega
  simp [hgt]

private theorem pairMismatchProb_even (k : ℕ) (hk : 1 ≤ k) (η : ℝ) :
    pairMismatchProb (2 * k) η =
      (1 / 2 : ℝ) * binomTerm (2 * k) k η +
        ∑ j ∈ Finset.Ico (k + 1) (2 * k + 1), binomTerm (2 * k) j η := by
  unfold pairMismatchProb binomTerm
  have hrange : Finset.range (2 * k + 1) = Finset.Ico 0 (2 * k + 1) := by
    ext j; simp
  rw [hrange]
  have hsplit := Finset.sum_Ico_consecutive (f := fun j =>
      (Nat.choose (2 * k) j : ℝ) * η ^ j * (1 - η) ^ (2 * k - j) *
        (if 2 * k < 2 * j then 1 else if 2 * j = 2 * k then 1 / 2 else 0))
    (Nat.zero_le k) (by omega : k ≤ 2 * k + 1)
  rw [← hsplit]
  have hleft :
      ∑ j ∈ Finset.Ico 0 k,
        (Nat.choose (2 * k) j : ℝ) * η ^ j * (1 - η) ^ (2 * k - j) *
          (if 2 * k < 2 * j then 1 else if 2 * j = 2 * k then 1 / 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have h1 : ¬(2 * k < 2 * j) := by omega
    have h2 : ¬(2 * j = 2 * k) := by omega
    simp [h1, h2]
  rw [hleft, zero_add, Finset.sum_eq_sum_Ico_succ_bot (by omega : k < 2 * k + 1)]
  have hmid :
      (Nat.choose (2 * k) k : ℝ) * η ^ k * (1 - η) ^ (2 * k - k) *
        (if 2 * k < 2 * k then 1 else if 2 * k = 2 * k then 1 / 2 else 0) =
      1 / 2 * ((Nat.choose (2 * k) k : ℝ) * η ^ k * (1 - η) ^ (2 * k - k)) := by
    simp [mul_comm]
  rw [hmid]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hj
  have hgt : 2 * k < 2 * j := by omega
  simp [hgt]

private theorem pairMismatchProb_even_eq_odd (k : ℕ) (hk : 1 ≤ k) (η : ℝ) :
    pairMismatchProb (2 * k) η = pairMismatchProb (2 * k - 1) η := by
  have h2k : 2 * k = (2 * (k - 1) + 1) + 1 := by omega
  have h2km1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [pairMismatchProb_even k hk η, h2km1, pairMismatchProb_odd (k - 1) η]
  have hk1 : k - 1 + 1 = k := by omega
  have h2k2 : 2 * (k - 1) + 2 = 2 * k := by omega
  rw [hk1, h2k2]
  have htail := sum_binomTerm_ge_succ (2 * k - 1) (k + 1) (by omega) (by omega) η
  have hsub1 : 2 * k - 1 + 1 = 2 * k := by omega
  have hsub2 : 2 * k - 1 + 2 = 2 * k + 1 := by omega
  have hsub3 : k + 1 - 1 = k := by omega
  rw [hsub1, hsub2, hsub3] at htail
  have hmid := binomTerm_succ_succ (2 * k - 1) (k - 1) (by omega) η
  rw [hsub1, hk1] at hmid
  have hsplit_k :
      ∑ j ∈ Finset.Ico k (2 * k), binomTerm (2 * k - 1) j η =
        binomTerm (2 * k - 1) k η + ∑ j ∈ Finset.Ico (k + 1) (2 * k), binomTerm (2 * k - 1) j η :=
    Finset.sum_eq_sum_Ico_succ_bot (a := k) (b := 2 * k) (by omega)
      (fun j => binomTerm (2 * k - 1) j η)
  have hsymm : η * binomTerm (2 * k - 1) (k - 1) η = (1 - η) * binomTerm (2 * k - 1) k η := by
    unfold binomTerm
    have hch : (2 * k - 1).choose (k - 1) = (2 * k - 1).choose k := by
      rw [← Nat.choose_symm (by omega : k ≤ 2 * k - 1)]
      congr 1
      omega
    have he1 : 2 * k - 1 - (k - 1) = k := by omega
    have he2 : 2 * k - 1 - k = k - 1 := by omega
    have hp1 : η * η ^ (k - 1) = η ^ k := by
      conv_rhs => rw [← hk1, pow_succ']
    have hp2 : (1 - η) * (1 - η) ^ (k - 1) = (1 - η) ^ k := by
      conv_rhs => rw [← hk1, pow_succ']
    rw [hch, he1, he2]
    calc
      η * ((Nat.choose (2 * k - 1) k : ℝ) * η ^ (k - 1) * (1 - η) ^ k)
          = (Nat.choose (2 * k - 1) k : ℝ) * (η * η ^ (k - 1)) * (1 - η) ^ k := by ring
      _ = (Nat.choose (2 * k - 1) k : ℝ) * η ^ k * ((1 - η) * (1 - η) ^ (k - 1)) := by
            rw [hp1, hp2]
      _ = (1 - η) * ((Nat.choose (2 * k - 1) k : ℝ) * η ^ k * (1 - η) ^ (k - 1)) := by ring
  rw [← h2km1, htail, hmid, hsplit_k]
  linarith

private theorem pairMismatchProb_odd_le_even (k : ℕ) (hk : 1 ≤ k) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    pairMismatchProb (2 * k + 1) η ≤ pairMismatchProb (2 * k) η := by
  rw [pairMismatchProb_odd k η, pairMismatchProb_even k hk η]
  have htail := sum_binomTerm_ge_succ (2 * k) (k + 1) (by omega) (by omega) η
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub] at htail
  have hsplit_k :
      ∑ j ∈ Finset.Ico k (2 * k + 1), binomTerm (2 * k) j η =
        binomTerm (2 * k) k η + ∑ j ∈ Finset.Ico (k + 1) (2 * k + 1), binomTerm (2 * k) j η :=
    Finset.sum_eq_sum_Ico_succ_bot (a := k) (b := 2 * k + 1) (by omega)
      (fun j => binomTerm (2 * k) j η)
  rw [htail, hsplit_k]
  have hbt : 0 ≤ binomTerm (2 * k) k η := binomTerm_nonneg h0 (by linarith)
  nlinarith

/-- **Lemma S3 (`main.tex:170`)**: For any Hamming distance `d ≥ 1` and flip probability
`η ∈ [0, 1/2]`, the tie-weighted pairwise mismatch probability is at most `η`. -/
theorem pairMismatchProb_le_eta {d : ℕ} (hd : 1 ≤ d) {η : ℝ}
    (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    pairMismatchProb d η ≤ η := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases Nat.eq_or_lt_of_le hd with rfl | hgt
    · simp [pairMismatchProb, Finset.sum_range_succ]
    · rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hk : 1 ≤ k := by omega
        have heq : k + k = 2 * k := by omega
        rw [heq, pairMismatchProb_even_eq_odd k hk η]
        exact ih (2 * k - 1) (by omega) (by omega)
      · have hk : 1 ≤ k := by omega
        exact (pairMismatchProb_odd_le_even k hk h0 h1).trans (ih (2 * k) (by omega) (by omega))

/-- Relating the binomial sum over all noise vectors to `pairMismatchProb` (and the indicator
probability). -/
theorem bitFlipVec_pairWeight_expect {m : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (u : BitString m) :
    ∑ e : BitString m, (bitFlipVec m η hη0 hη1 e).toReal * pairWeight e u =
      pairMismatchProb (hammingWeight u) η := by
  classical
  let D : Finset (Fin m) := supportFinset u
  let Dc : Finset (Fin m) := Dᶜ
  have hDcard : D.card = hammingWeight u := card_supportFinset_eq_hammingWeight u
  have hsplit_dist : ∀ e : BitString m,
      (hammingDist e u < hammingWeight e ↔ D.card < 2 * (D.filter fun i => e i = true).card) ∧
      (hammingDist e u = hammingWeight e ↔ 2 * (D.filter fun i => e i = true).card = D.card) := by
    intro e
    have hwt : hammingWeight e =
        (D.filter fun i => e i = true).card + (Dc.filter fun i => e i = true).card := by
      have hdisj : Disjoint (D.filter fun i => e i = true) (Dc.filter fun i => e i = true) :=
        Finset.disjoint_filter_filter disjoint_compl_right
      rw [← Finset.card_union_of_disjoint hdisj, ← card_supportFinset_eq_hammingWeight]
      refine congrArg Finset.card (Finset.ext fun i => ?_)
      simp only [Dc, Finset.mem_union, Finset.mem_filter, Finset.mem_compl, mem_supportFinset]
      by_cases hi : i ∈ D <;> simp [hi]
    have hhd : hammingDist e u =
        (D.card - (D.filter fun i => e i = true).card) + (Dc.filter fun i => e i = true).card := by
      have hsub : (D.filter fun i => e i = false).card =
          D.card - (D.filter fun i => e i = true).card := by
        have hs := Finset.card_filter_add_card_filter_not (s := D) (fun i => e i = true)
        have hf : (D.filter fun i => ¬e i = true) = D.filter fun i => e i = false := by
          ext i; simp
        rw [hf] at hs
        omega
      rw [← hsub]
      have hdisj : Disjoint (D.filter fun i => e i = false) (Dc.filter fun i => e i = true) :=
        Finset.disjoint_filter_filter disjoint_compl_right
      rw [← Finset.card_union_of_disjoint hdisj]
      simp only [hammingDist]
      refine congrArg Finset.card (Finset.ext fun i => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Dc, Finset.mem_compl, D, mem_supportFinset]
      cases e i <;> cases u i <;> simp
    have hle : (D.filter fun i => e i = true).card ≤ D.card := Finset.card_filter_le _ _
    constructor <;> omega
  have hp_eq : ∀ e : BitString m,
      pairWeight e u =
        if D.card < 2 * (D.filter fun i => e i = true).card then 1
        else if 2 * (D.filter fun i => e i = true).card = D.card then 1 / 2
        else 0 := by
    intro e
    unfold pairWeight
    by_cases h1 : hammingDist e u < hammingWeight e
    · have h1' := (hsplit_dist e).1.mp h1
      simp [h1, h1']
    · have h1' : ¬(D.card < 2 * (D.filter fun i => e i = true).card) := mt (hsplit_dist e).1.mpr h1
      by_cases h2 : hammingDist e u = hammingWeight e
      · have h2' := (hsplit_dist e).2.mp h2
        simp [h2, h2']
      · have h2' : ¬(2 * (D.filter fun i => e i = true).card = D.card) :=
          mt (hsplit_dist e).2.mpr h2
        simp [h1, h1', h2, h2']
  simp_rw [hp_eq]
  let equivDom : (BitString m) ≃ ((D → Bool) × (Dc → Bool)) :=
    { toFun := fun e => (fun i => e i.1, fun i => e i.1)
      invFun := fun p i => if h : i ∈ D then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_compl.mpr h⟩
      left_inv := fun e => by
        funext i; by_cases h : i ∈ D <;> simp [h]
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by
          have hnot : i ∉ D := Finset.mem_compl.mp hi
          simp [hnot]) }
  have hprob_split : ∀ e : BitString m,
      (bitFlipVec m η hη0 hη1 e).toReal =
        (∏ i : D, (bernBoolPMF η hη0 hη1 (e i.1)).toReal) *
        (∏ i : Dc, (bernBoolPMF η hη0 hη1 (e i.1)).toReal) := by
    intro e
    have hDc : (∏ i ∈ Dᶜ, (bernBoolPMF η hη0 hη1 (e i)).toReal) =
        ∏ i : Dc, (bernBoolPMF η hη0 hη1 (e i.1)).toReal :=
      (Finset.prod_coe_sort Dc (fun i => (bernBoolPMF η hη0 hη1 (e i)).toReal)).symm
    rw [bitFlipVec_apply hη0 hη1, ENNReal.toReal_prod,
      ← Finset.prod_mul_prod_compl D (fun i => (bernBoolPMF η hη0 hη1 (e i)).toReal),
      ← Finset.prod_coe_sort D, hDc]
  simp_rw [hprob_split]
  have hsum_prod := Fintype.sum_equiv equivDom
    (fun e =>
      ((∏ i : D, (bernBoolPMF η hη0 hη1 (e i.1)).toReal) *
        (∏ i : Dc, (bernBoolPMF η hη0 hη1 (e i.1)).toReal)) *
      (if D.card < 2 * (D.filter fun i => e i = true).card then 1
       else if 2 * (D.filter fun i => e i = true).card = D.card then 1 / 2 else 0))
    (fun p =>
      ((∏ i : D, (bernBoolPMF η hη0 hη1 (p.1 i)).toReal) *
        (∏ i : Dc, (bernBoolPMF η hη0 hη1 (p.2 i)).toReal)) *
      (if D.card < 2 * (Finset.univ.filter fun i : D => p.1 i = true).card then 1
       else if 2 * (Finset.univ.filter fun i : D => p.1 i = true).card = D.card then 1 / 2
       else 0))
    (fun e => by
      have hcard_eq : (D.filter fun i => e i = true).card =
          (Finset.univ.filter fun i : D => e i.1 = true).card := by
        refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
        · intro i hi; simp [(Finset.mem_filter.mp hi).2]
        · intro a _ b _ hab; exact congrArg Subtype.val hab
        · intro b hb; exact ⟨b.1, Finset.mem_filter.mpr ⟨b.2, (Finset.mem_filter.mp hb).2⟩, rfl⟩
      have h1 : (equivDom e).1 = fun i => e i.1 := rfl
      have h2 : (equivDom e).2 = fun i => e i.1 := rfl
      rw [h1, h2, hcard_eq])
  rw [hsum_prod, Fintype.sum_prod_type]
  have hsum_compl :
      (∑ y : Dc → Bool, ∏ i : Dc, (bernBoolPMF η hη0 hη1 (y i)).toReal) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Dc) (b : Bool) => (bernBoolPMF η hη0 hη1 b).toReal)]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fintype.sum_bool, bernBoolPMF_toReal_true hη0 hη1, bernBoolPMF_toReal_false hη0 hη1]
    ring
  have hfactor :
      (∑ x : D → Bool, ∑ y : Dc → Bool,
        ((∏ i : D, (bernBoolPMF η hη0 hη1 (x i)).toReal) *
          (∏ i : Dc, (bernBoolPMF η hη0 hη1 (y i)).toReal)) *
        (if D.card < 2 * (Finset.univ.filter fun i : D => x i = true).card then 1
         else if 2 * (Finset.univ.filter fun i : D => x i = true).card = D.card then 1 / 2
         else 0)) =
      ∑ x : D → Bool,
        (∏ i : D, (bernBoolPMF η hη0 hη1 (x i)).toReal) *
        (if D.card < 2 * (Finset.univ.filter fun i : D => x i = true).card then 1
         else if 2 * (Finset.univ.filter fun i : D => x i = true).card = D.card then 1 / 2
         else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    calc
      ∑ y : Dc → Bool,
          ((∏ i : D, (bernBoolPMF η hη0 hη1 (x i)).toReal) *
            (∏ i : Dc, (bernBoolPMF η hη0 hη1 (y i)).toReal)) * _
          = (∏ i : D, (bernBoolPMF η hη0 hη1 (x i)).toReal) *
              (if D.card < 2 * (Finset.univ.filter fun i : D => x i = true).card then 1
               else if 2 * (Finset.univ.filter fun i : D => x i = true).card = D.card then 1 / 2
               else 0) * (∑ y : Dc → Bool, ∏ i : Dc, (bernBoolPMF η hη0 hη1 (y i)).toReal) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by rw [hsum_compl, mul_one]
  rw [hfactor]
  have hterm_D : ∀ x : D → Bool,
      (∏ i : D, (bernBoolPMF η hη0 hη1 (x i)).toReal) =
        η ^ (Finset.univ.filter fun i : D => x i = true).card *
          (1 - η) ^ (D.card - (Finset.univ.filter fun i : D => x i = true).card) := by
    intro x
    have h1 : ∀ i : D, (bernBoolPMF η hη0 hη1 (x i)).toReal = if x i = true then η else 1 - η := by
      intro i
      cases x i
      · simp [hη1]
      · simp [hη0]
    simp only [h1, Finset.prod_ite, Finset.prod_const]
    have hcomp : (Finset.univ.filter fun i : D => ¬x i = true).card =
        D.card - (Finset.univ.filter fun i : D => x i = true).card := by
      have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D))
        (fun i => x i = true)
      simp only [Finset.card_univ, Fintype.card_coe] at hs
      omega
    rw [hcomp]
  simp_rw [hterm_D]
  rw [pairMismatchProb, ← hDcard]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (D → Bool)))
    (t := Finset.range (D.card + 1))
    (g := fun x : D → Bool => (Finset.univ.filter fun i : D => x i = true).card)
    (fun x _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa [Fintype.card_coe] using Finset.card_filter_le (Finset.univ : Finset D)
        (fun i => x i = true))))
    (fun x =>
      η ^ (Finset.univ.filter fun i : D => x i = true).card *
        (1 - η) ^ (D.card - (Finset.univ.filter fun i : D => x i = true).card) *
        (if D.card < 2 * (Finset.univ.filter fun i : D => x i = true).card then 1
         else if 2 * (Finset.univ.filter fun i : D => x i = true).card = D.card then 1 / 2
         else 0))
  rw [← hfib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hconst : ∀ x ∈ Finset.univ.filter (fun x : D → Bool =>
      (Finset.univ.filter fun i : D => x i = true).card = j),
      η ^ (Finset.univ.filter fun i : D => x i = true).card *
        (1 - η) ^ (D.card - (Finset.univ.filter fun i : D => x i = true).card) *
        (if D.card < 2 * (Finset.univ.filter fun i : D => x i = true).card then 1
         else if 2 * (Finset.univ.filter fun i : D => x i = true).card = D.card then 1 / 2
         else 0) =
      η ^ j * (1 - η) ^ (D.card - j) *
        (if D.card < 2 * j then 1 else if 2 * j = D.card then 1 / 2 else 0) := by
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard_fib : (Finset.univ.filter fun x : D → Bool =>
      (Finset.univ.filter fun i : D => x i = true).card = j).card = D.card.choose j := by
    have hbij : (Finset.univ.filter fun x : D → Bool =>
        (Finset.univ.filter fun i : D => x i = true).card = j).card =
        (Finset.powersetCard j (Finset.univ : Finset D)).card := by
      refine Finset.card_bij (fun x _ => Finset.univ.filter fun i : D => x i = true) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x _ y _ hxy
        funext i
        have hi : (i ∈ Finset.univ.filter fun i : D => x i = true) ↔
            (i ∈ Finset.univ.filter fun i : D => y i = true) := by rw [hxy]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Bool.eq_iff_iff.mpr hi
      · intro S hS
        refine ⟨fun i => decide (i ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have heq : (Finset.univ.filter fun i : D => decide (i ∈ S) = true) = S := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          rw [heq]
          exact (Finset.mem_powersetCard.mp hS).2
        · ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
  rw [hcard_fib]
  ring

/-- Exponential tail bound on `Pr[d_H(e, u) ≤ wt(e)] ≤ (2 √η)^{wt(u)}` for `η ∈ [0, 1/2]`. -/
theorem bitFlipVec_pairIndicator_prob_le {m : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (u : BitString m) :
    ((bitFlipVec m η hη0 (by linarith)).toOuterMeasure {e | pairIndicator e u = true}).toReal ≤
      (2 * Real.sqrt η) ^ hammingWeight u := by
  classical
  have hη1' : η ≤ 1 := by linarith
  let D : Finset (Fin m) := supportFinset u
  let Dc : Finset (Fin m) := Dᶜ
  have hDcard : D.card = hammingWeight u := card_supportFinset_eq_hammingWeight u
  have hind_iff : ∀ e : BitString m,
      pairIndicator e u = true ↔ D.card ≤ 2 * (D.filter fun i => e i = true).card := by
    intro e
    unfold pairIndicator
    rw [decide_eq_true_iff]
    have hwt : hammingWeight e =
        (D.filter fun i => e i = true).card + (Dc.filter fun i => e i = true).card := by
      have hdisj : Disjoint (D.filter fun i => e i = true) (Dc.filter fun i => e i = true) :=
        Finset.disjoint_filter_filter disjoint_compl_right
      rw [← Finset.card_union_of_disjoint hdisj, ← card_supportFinset_eq_hammingWeight]
      refine congrArg Finset.card (Finset.ext fun i => ?_)
      simp only [Dc, Finset.mem_union, Finset.mem_filter, Finset.mem_compl, mem_supportFinset]
      by_cases hi : i ∈ D <;> simp [hi]
    have hhd : hammingDist e u =
        (D.card - (D.filter fun i => e i = true).card) + (Dc.filter fun i => e i = true).card := by
      have hsub : (D.filter fun i => e i = false).card =
          D.card - (D.filter fun i => e i = true).card := by
        have hs := Finset.card_filter_add_card_filter_not (s := D) (fun i => e i = true)
        have hf : (D.filter fun i => ¬e i = true) = D.filter fun i => e i = false := by
          ext i; simp
        rw [hf] at hs; omega
      rw [← hsub]
      have hdisj : Disjoint (D.filter fun i => e i = false) (Dc.filter fun i => e i = true) :=
        Finset.disjoint_filter_filter disjoint_compl_right
      rw [← Finset.card_union_of_disjoint hdisj]
      simp only [hammingDist]
      refine congrArg Finset.card (Finset.ext fun i => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Dc, Finset.mem_compl, D, mem_supportFinset]
      cases e i <;> cases u i <;> simp
    have hle : (D.filter fun i => e i = true).card ≤ D.card := Finset.card_filter_le _ _
    omega
  rw [Probability.PMF.toOuterMeasure_apply_toReal]
  have hstep : ∀ e : BitString m,
      (if e ∈ {e | pairIndicator e u = true} then (bitFlipVec m η hη0 hη1' e).toReal else 0) ≤
        (∏ _i : D, Real.sqrt η) * (∏ i : Dc, (bernBoolPMF η hη0 hη1' (e i.1)).toReal) := by
    intro e
    split_ifs with h
    · simp only [Set.mem_ofPred_eq] at h
      have hDc : (∏ i ∈ Dᶜ, (bernBoolPMF η hη0 hη1' (e i)).toReal) =
          ∏ i : Dc, (bernBoolPMF η hη0 hη1' (e i.1)).toReal :=
        (Finset.prod_coe_sort Dc (fun i => (bernBoolPMF η hη0 hη1' (e i)).toReal)).symm
      rw [bitFlipVec_apply hη0 hη1', ENNReal.toReal_prod,
        ← Finset.prod_mul_prod_compl D (fun i => (bernBoolPMF η hη0 hη1' (e i)).toReal),
        ← Finset.prod_coe_sort D, hDc]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
      have hprod_eq :
          (∏ i : D, (bernBoolPMF η hη0 hη1' (e i.1)).toReal) =
            η ^ (D.filter fun i => e i = true).card *
              (1 - η) ^ (D.card - (D.filter fun i => e i = true).card) := by
        have h1 : ∀ i : D,
            (bernBoolPMF η hη0 hη1' (e i.1)).toReal = if e i.1 = true then η else 1 - η := by
          intro i
          cases e i.1
          · simp [hη1']
          · simp [hη0]
        simp only [h1, Finset.prod_ite, Finset.prod_const]
        have hcf : (Finset.univ.filter fun i : D => e i.1 = true).card =
            (D.filter fun i => e i = true).card := by
          refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩
          · intro a _ b _ hab; exact Subtype.ext hab
          · intro b hb
            exact ⟨⟨b, (Finset.mem_filter.mp hb).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩
        have hcomp : (Finset.univ.filter fun i : D => ¬e i.1 = true).card =
            D.card - (D.filter fun i => e i = true).card := by
          have hs := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D))
            (fun i => e i.1 = true)
          simp only [Finset.card_univ, Fintype.card_coe, hcf] at hs
          omega
        rw [hcf, hcomp]
      rw [hprod_eq, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      have hsqrt_le : Real.sqrt η ≤ 1 := by
        rw [Real.sqrt_le_one]; linarith
      have h1sub : (1 - η) ^ (D.card - (D.filter fun i => e i = true).card) ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr hη1') (by linarith)
      have hge : D.card ≤ 2 * (D.filter fun i => e i = true).card := (hind_iff e).mp h
      calc
        η ^ (D.filter fun i => e i = true).card *
            (1 - η) ^ (D.card - (D.filter fun i => e i = true).card)
            ≤ η ^ (D.filter fun i => e i = true).card * 1 :=
              mul_le_mul_of_nonneg_left h1sub (pow_nonneg hη0 _)
        _ = (Real.sqrt η ^ 2) ^ (D.filter fun i => e i = true).card := by
              rw [mul_one, Real.sq_sqrt hη0]
        _ = Real.sqrt η ^ (2 * (D.filter fun i => e i = true).card) := by
              rw [← pow_mul]
        _ ≤ Real.sqrt η ^ D.card :=
              pow_le_pow_of_le_one (Real.sqrt_nonneg _) hsqrt_le hge
    · exact mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
        (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
  rw [← hDcard]
  have hsum_step :
      (∑ a : BitString m,
        @ite ℝ (a ∈ {e | pairIndicator e u = true}) (Classical.propDecidable _)
          (bitFlipVec m η hη0 (by linarith) a).toReal 0) ≤
      ∑ e : BitString m,
        (∏ _i : D, Real.sqrt η) * (∏ i : Dc, (bernBoolPMF η hη0 hη1' (e i.1)).toReal) := by
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases h : e ∈ {e | pairIndicator e u = true}
    · simpa [h] using hstep e
    · simpa [h] using hstep e
  refine hsum_step.trans_eq ?_
  let equivDom : (BitString m) ≃ ((D → Bool) × (Dc → Bool)) :=
    { toFun := fun e => (fun i => e i.1, fun i => e i.1)
      invFun := fun p i => if h : i ∈ D then p.1 ⟨i, h⟩ else p.2 ⟨i, Finset.mem_compl.mpr h⟩
      left_inv := fun e => by funext i; by_cases h : i ∈ D <;> simp [h]
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by have hnot : i ∉ D := Finset.mem_compl.mp hi; simp [hnot]) }
  have hsum_eq := Fintype.sum_equiv equivDom
    (fun e => (∏ _i : D, Real.sqrt η) * (∏ i : Dc, (bernBoolPMF η hη0 hη1' (e i.1)).toReal))
    (fun p => (∏ _i : D, Real.sqrt η) * (∏ i : Dc, (bernBoolPMF η hη0 hη1' (p.2 i)).toReal))
    (fun _ => rfl)
  rw [hsum_eq, Fintype.sum_prod_type]
  have hsum_compl :
      (∑ y : Dc → Bool, ∏ i : Dc, (bernBoolPMF η hη0 hη1' (y i)).toReal) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Dc) (b : Bool) => (bernBoolPMF η hη0 hη1' b).toReal)]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fintype.sum_bool, bernBoolPMF_toReal_true hη0 hη1',
      bernBoolPMF_toReal_false hη0 hη1']
    ring
  have hinner : ∀ _x : D → Bool,
      (∑ y : Dc → Bool,
        (∏ _i : D, Real.sqrt η) * (∏ i : Dc, (bernBoolPMF η hη0 hη1' (y i)).toReal)) =
      ∏ _i : D, Real.sqrt η := fun _ => by
    rw [← Finset.mul_sum, hsum_compl, mul_one]
  rw [Finset.sum_congr rfl fun x _ => hinner x]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool,
    nsmul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Nat.cast_pow,
    Nat.cast_ofNat, mul_pow]

/-! ### Nearest-neighbor matching with uniform tie-breaking -/

/-- Minimum Hamming distance from `t` to a nonempty candidate set `L'`. -/
def minHammingDist {m : ℕ} (L' : Finset (BitString m)) (hL : L'.Nonempty)
    (t : BitString m) : ℕ :=
  L'.inf' hL fun u => hammingDist t u

/-- The subset of elements of `L'` minimizing Hamming distance to `t`. -/
def nearestFinset {m : ℕ} (L' : Finset (BitString m)) (hL : L'.Nonempty)
    (t : BitString m) : Finset (BitString m) :=
  L'.filter fun u => hammingDist t u = minHammingDist L' hL t

theorem nearestFinset_nonempty {m : ℕ} (L' : Finset (BitString m)) (hL : L'.Nonempty)
    (t : BitString m) : (nearestFinset L' hL t).Nonempty := by
  obtain ⟨u, hu, hmin⟩ := Finset.exists_mem_eq_inf' hL (fun u => hammingDist t u)
  exact ⟨u, Finset.mem_filter.mpr ⟨hu, hmin.symm⟩⟩

theorem nearestFinset_subset {m : ℕ} (L' : Finset (BitString m)) (hL : L'.Nonempty)
    (t : BitString m) : nearestFinset L' hL t ⊆ L' :=
  Finset.filter_subset _ _

/-- Uniform random tie-breaking distribution over the Hamming-nearest elements of `L'` to `t`. -/
noncomputable def nearestMatchPMF {m : ℕ} (L' : Finset (BitString m)) (hL : L'.Nonempty)
    (t : BitString m) : PMF (BitString m) :=
  PMF.uniformOfFinset (nearestFinset L' hL t) (nearestFinset_nonempty L' hL t)

theorem mem_support_nearestMatchPMF {m : ℕ} (L' : Finset (BitString m)) (hL : L'.Nonempty)
    (t u : BitString m) : u ∈ (nearestMatchPMF L' hL t).support → u ∈ L' := by
  intro hu
  rw [nearestMatchPMF, PMF.mem_support_uniformOfFinset_iff] at hu
  exact nearestFinset_subset L' hL t hu

/-- Pointwise tie-breaking mismatch bound: for `s ∈ L'` and noisy `t = s + e`, the probability
that `nearestMatchPMF L' hL (s + e)` fails to output `s` is at most
`min 1 (∑ s' ∈ L'.erase s, pairWeight e (s + s'))`. -/
theorem nearestMatchPMF_ne_le {m : ℕ} (L' : Finset (BitString m)) (hL : L'.Nonempty)
    {s : BitString m} (hs : s ∈ L') (e : BitString m) :
    ((nearestMatchPMF L' hL (s + e)).toOuterMeasure {u | u ≠ s}).toReal ≤
      min 1 (∑ s' ∈ L'.erase s, pairWeight e (s + s')) := by
  classical
  have hle1 : ((nearestMatchPMF L' hL (s + e)).toOuterMeasure {u | u ≠ s}).toReal ≤ 1 := by
    have := Probability.PMF.toOuterMeasure_le_one (nearestMatchPMF L' hL (s + e)) {u | u ≠ s}
    exact (ENNReal.toReal_mono ENNReal.one_ne_top this).trans_eq ENNReal.toReal_one
  refine le_min hle1 ?_
  have hdist : ∀ s' : BitString m,
      hammingDist (s + e) s' = hammingDist e (s + s') ∧
      hammingDist (s + e) s = hammingWeight e := by
    intro s'
    constructor
    · have hss' : s + (s + s') = s' := by
        funext i
        simp only [Pi.add_apply, Bool.add_eq_xor]
        cases s i <;> cases s' i <;> decide
      conv_lhs => rw [← hss']
      exact hammingDist_add_left s e (s + s')
    · rw [hammingWeight_eq_hammingDist_zero]
      have hs0 : s + 0 = s := by
        funext i
        simp [Bool.zero_eq_false]
      have := hammingDist_add_left s e 0
      simpa [hs0] using this
  let M := nearestFinset L' hL (s + e)
  have hMne : M.Nonempty := nearestFinset_nonempty L' hL (s + e)
  by_cases hsM : s ∈ M
  · have hprob :
        ((nearestMatchPMF L' hL (s + e)).toOuterMeasure {u | u ≠ s}).toReal =
          ((M.erase s).card : ℝ) / (M.card : ℝ) := by
      rw [Probability.PMF.toOuterMeasure_apply_toReal]
      have hterm : ∀ u : BitString m,
          (if u ≠ s then (nearestMatchPMF L' hL (s + e) u).toReal else 0) =
            if u ∈ M.erase s then (1 : ℝ) / (M.card : ℝ) else 0 := by
        intro u
        by_cases hu : u ∈ M
        · have hunif : (nearestMatchPMF L' hL (s + e) u).toReal = (1 : ℝ) / (M.card : ℝ) := by
            rw [nearestMatchPMF, PMF.uniformOfFinset_apply]
            split_ifs with h'
            · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
            · exact absurd hu h'
          by_cases hus : u = s
          · simp [hus]
          · simp [hus, hu, hunif]
        · have hzero : (nearestMatchPMF L' hL (s + e) u).toReal = 0 := by
            rw [nearestMatchPMF, PMF.uniformOfFinset_apply]
            split_ifs with h'
            · exact absurd h' hu
            · exact ENNReal.toReal_zero
          have hnot : u ∉ M.erase s := fun h => hu (Finset.mem_of_mem_erase h)
          by_cases hus : u = s
          · simp [hus]
          · simp [hus, hzero, hnot]
      have hsum_eq :
          (∑ a : BitString m,
            @ite ℝ (a ∈ {u | u ≠ s}) (Classical.propDecidable _)
              (nearestMatchPMF L' hL (s + e) a).toReal 0) =
          ∑ u : BitString m, if u ∈ M.erase s then (1 : ℝ) / (M.card : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hite :
            (@ite ℝ (u ∈ {u | u ≠ s}) (Classical.propDecidable _)
              (nearestMatchPMF L' hL (s + e) u).toReal 0) =
            if u ≠ s then (nearestMatchPMF L' hL (s + e) u).toReal else 0 := by
          split_ifs <;> first | rfl | contradiction
        exact hite.trans (hterm u)
      rw [hsum_eq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_one_div]
    rw [hprob]
    set r := (M.erase s).card
    have hMcard : M.card = r + 1 := by
      have := Finset.card_erase_add_one hsM
      omega
    have hsub_M : M.erase s ⊆ L'.erase s :=
      Finset.erase_subset_erase s (nearestFinset_subset L' hL (s + e))
    have hsum_ge : (r : ℝ) * (1 / 2) ≤ ∑ s' ∈ L'.erase s, pairWeight e (s + s') := by
      calc
        (r : ℝ) * (1 / 2) = ∑ _s' ∈ M.erase s, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s' ∈ M.erase s, pairWeight e (s + s') := by
          refine Finset.sum_le_sum fun s' hs' => ?_
          have hs'M : s' ∈ M := Finset.mem_of_mem_erase hs'
          have hdeq : hammingDist (s + e) s' = hammingDist (s + e) s := by
            rw [(Finset.mem_filter.mp hs'M).2, (Finset.mem_filter.mp hsM).2]
          rw [(hdist s').1, (hdist s').2] at hdeq
          simp [pairWeight, hdeq]
        _ ≤ ∑ s' ∈ L'.erase s, pairWeight e (s + s') :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_M fun _ _ _ => pairWeight_nonneg _ _
    have hr_bound : (r : ℝ) / ((r + 1 : ℕ) : ℝ) ≤ (r : ℝ) * (1 / 2) := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · simp [hr0]
      · have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hrpos
        rw [div_le_iff₀ (by positivity)]
        push_cast
        nlinarith
    rw [hMcard]
    exact hr_bound.trans hsum_ge
  · obtain ⟨u, huM⟩ := hMne
    have huL : u ∈ L' := nearestFinset_subset L' hL (s + e) huM
    have hune : u ≠ s := fun h => hsM (h ▸ huM)
    have hu_erase : u ∈ L'.erase s := Finset.mem_erase.mpr ⟨hune, huL⟩
    have hlt : hammingDist (s + e) u < hammingDist (s + e) s := by
      have hmin_le : minHammingDist L' hL (s + e) ≤ hammingDist (s + e) s :=
        Finset.inf'_le _ hs
      have hne : hammingDist (s + e) s ≠ minHammingDist L' hL (s + e) :=
        fun h => hsM (Finset.mem_filter.mpr ⟨hs, h⟩)
      have hu_eq : hammingDist (s + e) u = minHammingDist L' hL (s + e) :=
        (Finset.mem_filter.mp huM).2
      omega
    rw [(hdist u).1, (hdist u).2] at hlt
    have hpw : pairWeight e (s + u) = 1 := by simp [pairWeight, hlt]
    have hsingle : (1 : ℝ) ≤ ∑ s' ∈ L'.erase s, pairWeight e (s + s') := by
      rw [← hpw]
      exact Finset.single_le_sum (fun x _ => pairWeight_nonneg e (s + x)) hu_erase
    exact hle1.trans hsingle

/-! ### Finite multiplicative Chernoff bounds on product PMFs -/

private theorem exp_neg_le_one_sub_add_half_sq {γ : ℝ} (hγ : 0 ≤ γ) :
    Real.exp (-γ) ≤ 1 - γ + γ ^ 2 / 2 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ 1 - t + t ^ 2 / 2 - Real.exp (-t) := by
    intro t ht
    have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun z => 1 - z + z ^ 2 / 2 - Real.exp (-z)) (-1 + x + Real.exp (-x)) x := by
      intro x _
      have hd1 : HasDerivAt (fun z : ℝ => 1 - z + z ^ 2 / 2) (-1 + x) x := by
        have hsq : HasDerivAt (fun z : ℝ => z * z) (1 * x + x * 1) x :=
          (hasDerivAt_id x).mul (hasDerivAt_id x)
        have hsq' : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
          convert hsq using 1
          · funext z; ring
          · ring
        have hlin : HasDerivAt (fun z : ℝ => (1 : ℝ) - z) (0 - 1) x :=
          (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have hadd : HasDerivAt (fun z : ℝ => (1 : ℝ) - z + z ^ 2 / 2)
            ((0 - 1) + (2 * x) / 2) x :=
          hlin.add (hsq'.div_const 2)
        convert hadd using 1
        ring
      have hd2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-x)) x := by
        have hcomp := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
        simpa [Function.comp_def] using hcomp
      have hsub := hd1.sub hd2
      convert hsub using 1
      ring
    have hmono : MonotoneOn (fun z => 1 - z + z ^ 2 / 2 - Real.exp (-z)) (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact Continuous.continuousOn (by fun_prop)
      · intro x hx
        exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hderiv x (interior_subset hx)).deriv]
        have := Real.add_one_le_exp (-x)
        linarith
    have h0 := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    simpa using h0
  linarith [h1 γ hγ]

/-- Lower-tail multiplicative Chernoff inequality for `k` i.i.d. Bernoulli(`q`) trials:
`Pr[∑ X_j ≤ (1 - γ) k q] ≤ exp(-γ² k q / 2)`. -/
theorem pi_bern_lower_tail {k : ℕ} (p : PMF Bool) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    ((Probability.PMF.pi fun _ : Fin k => p).toOuterMeasure
      {ω | ((Finset.univ.filter fun j : Fin k => ω j = true).card : ℝ) ≤
        (1 - γ) * k * (p true).toReal}).toReal ≤
      Real.exp (-(γ ^ 2 * k * (p true).toReal) / 2) := by
  classical
  set q := (p true).toReal
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hsum_p : q + (p false).toReal = 1 := by
    have h := Probability.PMF.sum_toReal p
    rwa [Fintype.sum_bool] at h
  have hq1 : q ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := p false)]
  have hpf : (p false).toReal = 1 - q := by linarith
  let t : ℝ := γ
  have hmarkov :
      ((Probability.PMF.pi fun _ : Fin k => p).toOuterMeasure
        {ω | ((Finset.univ.filter fun j : Fin k => ω j = true).card : ℝ) ≤
          (1 - γ) * k * q}).toReal *
        Real.exp (-t * ((1 - γ) * k * q)) ≤
      ∑ ω : Fin k → Bool,
        (Probability.PMF.pi (fun _ : Fin k => p) ω).toReal *
          Real.exp (-t * ((Finset.univ.filter fun j : Fin k => ω j = true).card : ℝ)) := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with hω
    · simp only [Set.mem_ofPred_eq] at hω
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact Real.exp_le_exp.mpr (by nlinarith)
    · rw [zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hmgf :
      (∑ ω : Fin k → Bool,
        (Probability.PMF.pi (fun _ : Fin k => p) ω).toReal *
          Real.exp (-t * ((Finset.univ.filter fun j : Fin k => ω j = true).card : ℝ))) =
      ((1 - q) + q * Real.exp (-t)) ^ k := by
    have hprod_term : ∀ ω : Fin k → Bool,
        (Probability.PMF.pi (fun _ : Fin k => p) ω).toReal *
          Real.exp (-t * ((Finset.univ.filter fun j : Fin k => ω j = true).card : ℝ)) =
        ∏ j : Fin k, (p (ω j)).toReal * Real.exp (if ω j = true then -t else 0) := by
      intro ω
      rw [Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib,
        ← Real.exp_sum]
      congr 2
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      ring
    simp_rw [hprod_term]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) =>
      (p b).toReal * Real.exp (if b = true then -t else 0))]
    have hsingle : ∀ _j : Fin k,
        (∑ b : Bool, (p b).toReal * Real.exp (if b = true then -t else 0)) =
          (1 - q) + q * Real.exp (-t) := by
      intro _
      rw [Fintype.sum_bool]
      simp [hpf, q, add_comm]
    rw [Finset.prod_congr rfl fun j _ => hsingle j, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hsingle_le : (1 - q) + q * Real.exp (-t) ≤ Real.exp (-q * (1 - Real.exp (-t))) := by
    have h := Real.add_one_le_exp (-q * (1 - Real.exp (-t)))
    linarith
  have hsingle_nonneg : 0 ≤ (1 - q) + q * Real.exp (-t) := by
    have : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    positivity
  have hmgf_le : ((1 - q) + q * Real.exp (-t)) ^ k ≤ Real.exp (-k * q * (1 - Real.exp (-t))) := by
    calc
      ((1 - q) + q * Real.exp (-t)) ^ k
          ≤ (Real.exp (-q * (1 - Real.exp (-t)))) ^ k :=
            pow_le_pow_left₀ hsingle_nonneg hsingle_le k
      _ = Real.exp (k * (-q * (1 - Real.exp (-t)))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp (-k * q * (1 - Real.exp (-t))) := by congr 1; ring
  have hbound :
      ((Probability.PMF.pi fun _ : Fin k => p).toOuterMeasure
        {ω | ((Finset.univ.filter fun j : Fin k => ω j = true).card : ℝ) ≤
          (1 - γ) * k * q}).toReal ≤
      Real.exp (t * ((1 - γ) * k * q) - k * q * (1 - Real.exp (-t))) := by
    have h1 := hmarkov.trans (hmgf.le.trans hmgf_le)
    have hcancel :
        Real.exp (-t * ((1 - γ) * k * q)) * Real.exp (t * ((1 - γ) * k * q)) = 1 := by
      rw [← Real.exp_add]
      have : -t * ((1 - γ) * k * q) + t * ((1 - γ) * k * q) = 0 := by ring
      rw [this, Real.exp_zero]
    set P := ((Probability.PMF.pi fun _ : Fin k => p).toOuterMeasure
      {ω | ((Finset.univ.filter fun j : Fin k => ω j = true).card : ℝ) ≤
        (1 - γ) * k * q}).toReal
    calc
      P = P * (Real.exp (-t * ((1 - γ) * k * q)) * Real.exp (t * ((1 - γ) * k * q))) := by
            rw [hcancel, mul_one]
      _ = (P * Real.exp (-t * ((1 - γ) * k * q))) * Real.exp (t * ((1 - γ) * k * q)) := by
            ring
      _ ≤ Real.exp (-k * q * (1 - Real.exp (-t))) * Real.exp (t * ((1 - γ) * k * q)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (t * ((1 - γ) * k * q) - k * q * (1 - Real.exp (-t))) := by
            rw [← Real.exp_add]; congr 1; ring
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  have hexp := exp_neg_le_one_sub_add_half_sq hγ0
  have hkq : 0 ≤ (k : ℝ) * q := by positivity
  nlinarith

/-- Upper-tail multiplicative Chernoff inequality for `N` i.i.d. Bernoulli trials with success
probability at most `q₀`: for `0 < q₀ ≤ α`,
`Pr[∑ X_j ≥ α N] ≤ (e q₀ / α)^(α N)`. -/
theorem pi_bern_upper_tail {N : ℕ} (p : PMF Bool) {q₀ α : ℝ}
    (hq₀ : 0 < q₀) (hp : (p true).toReal ≤ q₀) (hα : q₀ ≤ α) :
    ((Probability.PMF.pi fun _ : Fin N => p).toOuterMeasure
      {ω | α * N ≤ ((Finset.univ.filter fun j : Fin N => ω j = true).card : ℝ)}).toReal ≤
      (Real.exp 1 * q₀ / α) ^ (α * N) := by
  classical
  have hαpos : 0 < α := lt_of_lt_of_le hq₀ hα
  set q := (p true).toReal
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hsum_p : q + (p false).toReal = 1 := by
    have h := Probability.PMF.sum_toReal p
    rwa [Fintype.sum_bool] at h
  have hpf : (p false).toReal = 1 - q := by linarith
  have hq1 : q ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := p false)]
  let t : ℝ := Real.log (α / q₀)
  have ht0 : 0 ≤ t := Real.log_nonneg ((one_le_div hq₀).mpr hα)
  have hexpt : Real.exp t = α / q₀ := Real.exp_log (div_pos hαpos hq₀)
  have hmarkov :
      ((Probability.PMF.pi fun _ : Fin N => p).toOuterMeasure
        {ω | α * N ≤ ((Finset.univ.filter fun j : Fin N => ω j = true).card : ℝ)}).toReal *
        Real.exp (t * (α * N)) ≤
      ∑ ω : Fin N → Bool,
        (Probability.PMF.pi (fun _ : Fin N => p) ω).toReal *
          Real.exp (t * ((Finset.univ.filter fun j : Fin N => ω j = true).card : ℝ)) := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with hω
    · simp only [Set.mem_ofPred_eq] at hω
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact Real.exp_le_exp.mpr (by nlinarith)
    · rw [zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hmgf :
      (∑ ω : Fin N → Bool,
        (Probability.PMF.pi (fun _ : Fin N => p) ω).toReal *
          Real.exp (t * ((Finset.univ.filter fun j : Fin N => ω j = true).card : ℝ))) =
      ((1 - q) + q * Real.exp t) ^ N := by
    have hprod_term : ∀ ω : Fin N → Bool,
        (Probability.PMF.pi (fun _ : Fin N => p) ω).toReal *
          Real.exp (t * ((Finset.univ.filter fun j : Fin N => ω j = true).card : ℝ)) =
        ∏ j : Fin N, (p (ω j)).toReal * Real.exp (if ω j = true then t else 0) := by
      intro ω
      rw [Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib,
        ← Real.exp_sum]
      congr 2
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      ring
    simp_rw [hprod_term]
    rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) =>
      (p b).toReal * Real.exp (if b = true then t else 0))]
    have hsingle : ∀ _j : Fin N,
        (∑ b : Bool, (p b).toReal * Real.exp (if b = true then t else 0)) =
          (1 - q) + q * Real.exp t := by
      intro _
      rw [Fintype.sum_bool]
      simp [hpf, q, add_comm]
    rw [Finset.prod_congr rfl fun j _ => hsingle j, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hsingle_le : (1 - q) + q * Real.exp t ≤ Real.exp α := by
    have hq_et : q * (Real.exp t - 1) ≤ α := by
      rw [hexpt]
      have hpos_sub : 0 ≤ α / q₀ - 1 := sub_nonneg.mpr ((one_le_div hq₀).mpr hα)
      calc
        q * (α / q₀ - 1) ≤ q₀ * (α / q₀ - 1) := mul_le_mul_of_nonneg_right hp hpos_sub
        _ = α - q₀ := by field_simp
        _ ≤ α := by linarith
    have h1 := Real.add_one_le_exp α
    linarith
  have hsingle_nonneg : 0 ≤ (1 - q) + q * Real.exp t := by
    have : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    positivity
  have hmgf_le : ((1 - q) + q * Real.exp t) ^ N ≤ Real.exp (α * N) := by
    calc
      ((1 - q) + q * Real.exp t) ^ N ≤ (Real.exp α) ^ N :=
        pow_le_pow_left₀ hsingle_nonneg hsingle_le N
      _ = Real.exp (N * α) := (Real.exp_nat_mul α N).symm
      _ = Real.exp (α * N) := by congr 1; ring
  have hfinal_eq :
      Real.exp (α * N - t * (α * N)) = (Real.exp 1 * q₀ / α) ^ (α * N) := by
    have hpos : 0 < Real.exp 1 * q₀ / α := by positivity
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    have hlog : Real.log (Real.exp 1 * q₀ / α) = 1 - t := by
      rw [Real.log_div (by positivity) (ne_of_gt hαpos),
        Real.log_mul (Real.exp_pos 1).ne' (ne_of_gt hq₀), Real.log_exp]
      have ht_eq : t = Real.log α - Real.log q₀ :=
        Real.log_div (ne_of_gt hαpos) (ne_of_gt hq₀)
      linarith
    rw [hlog]
    ring
  calc
    _ = _ * Real.exp (t * (α * N)) * Real.exp (-(t * (α * N))) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.exp (α * N) * Real.exp (-(t * (α * N))) :=
          mul_le_mul_of_nonneg_right (hmarkov.trans (hmgf.le.trans hmgf_le)) (Real.exp_pos _).le
    _ = Real.exp (α * N - t * (α * N)) := by
          rw [← Real.exp_add]; ring_nf
    _ = (Real.exp 1 * q₀ / α) ^ (α * N) := hfinal_eq

/-! ### Empirical Fourier estimator and Hoeffding bound -/

/-- Empirical Fourier coefficient `(1 / k') ∑_{j} g(x_j) χ_s(x_j)` computed from `k'` classical
random examples (`main.tex:189`). -/
noncomputable def empiricalFourier {n k' : ℕ} (f : BooleanFunction n)
    (xs : Fin k' → BitString n) (s : BitString n) : ℝ :=
  (∑ j : Fin k', signOfBool f (xs j) * chiBit s (xs j)) / (k' : ℝ)

/-- Two-sided Hoeffding bound for `empiricalFourier` (`main.tex:193`):
`Pr[|ĝ(s) - g̃(s)| ≥ γ] ≤ 2 exp(-k' γ² / 2)`. -/
theorem empiricalFourier_hoeffding {n k' : ℕ} (f : BooleanFunction n) (s : BitString n)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ((PMF.uniformOfFintype (Fin k' → BitString n)).toOuterMeasure
      {xs | γ ≤ |empiricalFourier f xs s - fourierHat f s|}).toReal ≤
      2 * Real.exp (-(k' * γ ^ 2) / 2) := by
  have h := Probability.PMF.uniform_abs_sum_div_sub_expect_ge_le (m := k') (α := BitString n)
    (fun x => signOfBool f x * chiBit s x)
    (fun x => by simp [abs_mul])
    hγ
  have hrew :
      (PMF.uniformOfFintype (Fin k' → BitString n)).toOuterMeasure
        {xs | γ ≤ |empiricalFourier f xs s - fourierHat f s|} ≤
      ENNReal.ofReal (2 * Real.exp (-(k' * γ ^ 2) / 2)) := by
    simpa [empiricalFourier, fourierHat_eq_expect] using h
  exact (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _)
    (by positivity)).mp hrew

end Papers.arxiv_2411_09210
