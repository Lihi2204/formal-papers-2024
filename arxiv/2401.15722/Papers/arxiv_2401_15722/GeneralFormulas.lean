module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Daniella Bar-Lev, Alberto
   Ravagnani, Eitan Yaakobi, "A Combinatorial Perspective on Random Access Efficiency for DNA
   Storage", arXiv:2401.15722, https://arxiv.org/abs/2401.15722, DOI:
   https://doi.org/10.1109/tit.2025.3623202. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2401_15722.Defs

import PaperLib.Order.MobiusInversion.SubsetInclusion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Expectation Formulas for Random Access Coverage Depth

This module establishes the two general combinatorial formulas for the expected random access
coverage depth of a linear code generator matrix `G` from Section 3
and Section 4 of Gruica, Bar-Lev, Ravagnani, and Yaakobi
(`arXiv:2401.15722`), together with the introductory example and systematic MDS corollary:

- Binomial and harmonic summation identities (`sum_choose_mul_neg_one_pow_div_eq_inv_choose`,
  `sum_choose_div_choose_eq_mul_harmonic`, `sum_choose_mul_neg_one_pow_div_eq_harmonic`).
- First general expectation formula via `alphaSubspace`/`alpha`/`alphaSubset`/`alphaTilde`
  (`expRecoveryTimeSubspace_eq_harmonic_sub_sum`, `expTau_eq_harmonic_sub_sum`,
  `expTauSubset_eq_harmonic_sub_sum`, `expTauTilde_eq_harmonic_sub_sum`).
- Introductory `[5, 2]_q` example (`exIntroMatrix`,
  `stdBasisVec_zero_mem_spanCols_exIntroMatrix_iff`, `expTau_exIntroMatrix_zero`,
  `expTau_exIntroMatrix_one`, `TMax_exIntroMatrix`).
- Systematic MDS recovery-set counts and constant coverage depth `k`
  (`alpha_of_isMDS_isSystematic`, `expTau_eq_of_isMDS_isSystematic`,
  `TMax_eq_of_isMDS_isSystematic`).
- Second general expectation formula via minimal recovery-set union intersections
  `betaVec`/`beta`/`betaTilde` (`expRecoveryTime_eq_sum_betaVec`, `expTau_eq_sum_beta`,
  `expTauTilde_eq_sum_betaTilde`).

## Main declarations

- `sum_choose_mul_neg_one_pow_div_eq_inv_choose`, `sum_choose_div_choose_eq_mul_harmonic`,
  `sum_choose_mul_neg_one_pow_div_eq_harmonic`.
- `expRecoveryTimeSubspace_eq_harmonic_sub_sum`,
  `expRecoveryTimeSubspace_eq_harmonic_sub_sum_of_ne_bot`,
  `expRecoveryTime_eq_harmonic_sub_sum`, `expRecoveryTime_eq_harmonic_sub_sum_of_ne_zero`,
  `expTau_eq_harmonic_sub_sum`, `expTauSubset_eq_harmonic_sub_sum`,
  `expTauTilde_eq_harmonic_sub_sum`, `expTauTilde_eq_harmonic_sub_sum_of_col_ne_zero`.
- `exIntroMatrix`, `stdBasisVec_zero_mem_spanCols_exIntroMatrix_iff`,
  `stdBasisVec_one_mem_spanCols_exIntroMatrix_iff`, `alpha_exIntroMatrix_zero`,
  `alpha_exIntroMatrix_one`, `expTau_exIntroMatrix_zero`, `expTau_exIntroMatrix_one`,
  `TMax_exIntroMatrix`.
- `alpha_of_isMDS_isSystematic`, `expTau_eq_of_isMDS_isSystematic`,
  `TMax_eq_of_isMDS_isSystematic`.
- `expRecoveryTime_eq_sum_betaVec_range`, `expRecoveryTime_eq_sum_betaVec`,
  `expTau_eq_sum_beta`, `expTauTilde_eq_sum_betaTilde`.

## Source correspondence

- `main.tex` (`arXiv:2401.15722`):
  - `\eqref{eq:dani}` (L369–371): `sum_choose_mul_neg_one_pow_div_eq_inv_choose`.
  - Lemma  (L326–373), Remark (L375–385), `\eqref{eq:aaa}` (L521–523):
    `expRecoveryTimeSubspace_eq_harmonic_sub_sum`, `expTau_eq_harmonic_sub_sum`,
    `expTauSubset_eq_harmonic_sub_sum`, `expTauTilde_eq_harmonic_sub_sum`.
  - Example  (L223–234, L390–403): `exIntroMatrix`,
    `expTau_exIntroMatrix_zero`, `expTau_exIntroMatrix_one`, `TMax_exIntroMatrix`.
  - Corollary  (L408–438): `alpha_of_isMDS_isSystematic`,
    `expTau_eq_of_isMDS_isSystematic`, `TMax_eq_of_isMDS_isSystematic`.
  - Lemma  (L461–492) & `\widetilde{\beta}` analogue (L1147–1151):
    `sum_choose_mul_neg_one_pow_div_eq_harmonic`, `expRecoveryTime_eq_sum_betaVec`,
    `expTau_eq_sum_beta`, `expTauTilde_eq_sum_betaTilde`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15722

open MeasureTheory ProbabilityTheory

section BinomialHarmonicIdentities

private lemma sum_range_inv_eq_harmonic (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ)⁻¹ = (harmonic n : ℝ) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]

private lemma sum_choose_mul_neg_one_pow_div_base :
    ∀ s n : ℕ, s < n →
      ∑ j ∈ Finset.range (s + 1),
          (s.choose j : ℝ) * (-1 : ℝ) ^ j / ((n : ℝ) - s + j) =
        1 / ((n : ℝ) * ((n - 1).choose s : ℝ))
  | 0, n, _ => by simp
  | s + 1, n, hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ n)
    have ih1 := sum_choose_mul_neg_one_pow_div_base s (m + 1) (by omega)
    have ih2 := sum_choose_mul_neg_one_pow_div_base s (m + 2) (by omega)
    have hsplit :
        ∑ j ∈ Finset.range (s + 2),
            ((s + 1).choose j : ℝ) * (-1 : ℝ) ^ j / (((m + 2 : ℕ) : ℝ) - (s + 1 : ℕ) + j) =
          1 / (((m + 2 : ℕ) : ℝ) - (s + 1 : ℕ)) +
            ((∑ j ∈ Finset.range (s + 1),
                (s.choose (j + 1) : ℝ) * (-1 : ℝ) ^ (j + 1) /
                  (((m + 2 : ℕ) : ℝ) - (s + 1 : ℕ) + (j + 1 : ℕ))) +
              ∑ j ∈ Finset.range (s + 1),
                (s.choose j : ℝ) * (-1 : ℝ) ^ (j + 1) /
                  (((m + 2 : ℕ) : ℝ) - (s + 1 : ℕ) + (j + 1 : ℕ))) := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
        Nat.cast_zero, add_zero, add_comm _ (1 / _), ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    have hfirst :
        1 / (((m + 2 : ℕ) : ℝ) - (s + 1 : ℕ)) +
            ∑ j ∈ Finset.range (s + 1),
              (s.choose (j + 1) : ℝ) * (-1 : ℝ) ^ (j + 1) /
                (((m + 2 : ℕ) : ℝ) - (s + 1 : ℕ) + (j + 1 : ℕ)) =
          ∑ j ∈ Finset.range (s + 1),
            (s.choose j : ℝ) * (-1 : ℝ) ^ j / (((m + 1 : ℕ) : ℝ) - s + j) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s),
        Nat.cast_zero, zero_mul, zero_div, add_zero]
      symm
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
        Nat.cast_zero, add_zero, add_comm _ (1 / _)]
      congr 1
      · push_cast; ring_nf
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast; ring_nf
    have hsecond :
        ∑ j ∈ Finset.range (s + 1),
            (s.choose j : ℝ) * (-1 : ℝ) ^ (j + 1) /
              (((m + 2 : ℕ) : ℝ) - (s + 1 : ℕ) + (j + 1 : ℕ)) =
          -∑ j ∈ Finset.range (s + 1),
            (s.choose j : ℝ) * (-1 : ℝ) ^ j / (((m + 2 : ℕ) : ℝ) - s + j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hden : ((m + 2 : ℕ) : ℝ) - (s + 1 : ℕ) + (j + 1 : ℕ) =
          ((m + 2 : ℕ) : ℝ) - s + j := by
        push_cast; ring
      rw [hden, pow_succ]; ring
    rw [hsplit, ← add_assoc, hfirst, hsecond, ih1, ih2]
    simp only [Nat.add_sub_cancel]
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have hm2 : (0 : ℝ) < m + 2 := by positivity
    have hc1 : (0 : ℝ) < (m.choose s : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : s ≤ m)
    have hc2 : (0 : ℝ) < ((m + 1).choose s : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : s ≤ m + 1)
    have hc3 : (0 : ℝ) < ((m + 1).choose (s + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : s + 1 ≤ m + 1)
    have hpas : ((m + 1).choose s : ℝ) + ((m + 1).choose (s + 1) : ℝ) =
        ((m + 2).choose (s + 1) : ℝ) := by
      exact_mod_cast (Nat.choose_succ_succ (m + 1) s).symm
    have hmul1 : ((m + 2 : ℕ) : ℝ) * ((m + 1).choose s : ℝ) =
        ((s + 1 : ℕ) : ℝ) * ((m + 2).choose (s + 1) : ℝ) := by
      exact_mod_cast (mul_comm ((m + 2).choose (s + 1)) (s + 1) ▸
        Nat.add_one_mul_choose_eq (m + 1) s)
    have hmul2 : ((m + 1 : ℕ) : ℝ) * (m.choose s : ℝ) =
        ((s + 1 : ℕ) : ℝ) * ((m + 1).choose (s + 1) : ℝ) := by
      exact_mod_cast (mul_comm ((m + 1).choose (s + 1)) (s + 1) ▸
        Nat.add_one_mul_choose_eq m s)
    push_cast at hmul1 hmul2 ⊢
    field_simp
    linear_combination
      ((m + 1).choose (s + 1) : ℝ) * hmul1 -
        (((m + 1).choose s : ℝ) + ((m + 1).choose (s + 1) : ℝ)) * hmul2 -
        ((s : ℝ) + 1) * ((m + 1).choose (s + 1) : ℝ) * hpas

/-- Alternating binomial-reciprocal identity (`\eqref{eq:dani}`): for `s < n`,
`∑ j ∈ Finset.range (s + 1), (s.choose j) * (-1)^j * n / (n - s + j) = 1 / ((n - 1).choose s)`.
-/
theorem sum_choose_mul_neg_one_pow_div_eq_inv_choose {n s : ℕ} (hs : s < n) :
    ∑ j ∈ Finset.range (s + 1),
        (s.choose j : ℝ) * (-1 : ℝ) ^ j * (n : ℝ) / ((n : ℝ) - s + j) =
      1 / ((n - 1).choose s : ℝ) := by
  have hmul :
      ∑ j ∈ Finset.range (s + 1),
          (s.choose j : ℝ) * (-1 : ℝ) ^ j * (n : ℝ) / ((n : ℝ) - s + j) =
        (n : ℝ) * ∑ j ∈ Finset.range (s + 1),
          (s.choose j : ℝ) * (-1 : ℝ) ^ j / ((n : ℝ) - s + j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hmul, sum_choose_mul_neg_one_pow_div_base s n hs]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Sum of consecutive binomial ratios:
`∑ s ∈ Finset.range n, (n.choose s) / ((n - 1).choose s) = n * harmonic n`. -/
theorem sum_choose_div_choose_eq_mul_harmonic (n : ℕ) :
    ∑ s ∈ Finset.range n, (n.choose s : ℝ) / ((n - 1).choose s : ℝ) =
      (n : ℝ) * (harmonic n : ℝ) := by
  cases n with
  | zero => simp
  | succ n =>
    have hterm :
        ∀ s ∈ Finset.range (n + 1),
          ((n + 1).choose s : ℝ) / (n.choose s : ℝ) = (n + 1 : ℝ) / ((n + 1 : ℝ) - s) := by
      intro s hs
      rw [Finset.mem_range] at hs
      have hc : (n.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hlt : (s : ℝ) < (n + 1 : ℝ) := by exact_mod_cast hs
      have hden : (n + 1 : ℝ) - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hcast : (n.choose s : ℝ) * (n + 1 : ℝ) =
          ((n + 1).choose s : ℝ) * ((n + 1 : ℝ) - s) := by
        have h' : (n.choose s : ℝ) * ((n + 1 : ℕ) : ℝ) =
            ((n + 1).choose s : ℝ) * ((n + 1 - s : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_mul_succ_eq n s
        rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h'
      field_simp; linear_combination -hcast
    rw [Nat.add_sub_cancel, Finset.sum_congr rfl hterm]
    have hpull :
        ∑ s ∈ Finset.range (n + 1), (n + 1 : ℝ) / ((n + 1 : ℝ) - s) =
          ((n + 1 : ℕ) : ℝ) * ∑ s ∈ Finset.range (n + 1), ((n + 1 : ℝ) - s)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; push_cast; ring
    rw [hpull, ← sum_range_inv_eq_harmonic (n + 1), ← Finset.sum_range_reflect _ (n + 1)]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    rw [show n + 1 - 1 - s = n - s by omega, Nat.cast_sub (by omega), Nat.cast_add,
      Nat.cast_one]
    congr 1; ring

/-- Alternating binomial-harmonic identity:
`∑ k ∈ Finset.Icc 1 l, (-1)^(k + 1) * (l.choose k) / k = harmonic l`. -/
theorem sum_choose_mul_neg_one_pow_div_eq_harmonic (l : ℕ) :
    ∑ k ∈ Finset.Icc 1 l, (-1 : ℝ) ^ (k + 1) * (l.choose k : ℝ) / k = (harmonic l : ℝ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hsplit :
        ∑ k ∈ Finset.Icc 1 (l + 1), (-1 : ℝ) ^ (k + 1) * ((l + 1).choose k : ℝ) / k =
          (∑ k ∈ Finset.Icc 1 (l + 1), (-1 : ℝ) ^ (k + 1) * (l.choose k : ℝ) / k) +
            ∑ k ∈ Finset.Icc 1 (l + 1), (-1 : ℝ) ^ (k + 1) * (l.choose (k - 1) : ℝ) / k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      rcases k with _ | m
      · omega
      · rw [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]; ring
    have hfirst :
        ∑ k ∈ Finset.Icc 1 (l + 1), (-1 : ℝ) ^ (k + 1) * (l.choose k : ℝ) / k =
          (harmonic l : ℝ) := by
      have hico : Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self l)]
      simpa using ih
    have hsecond :
        ∑ k ∈ Finset.Icc 1 (l + 1), (-1 : ℝ) ^ (k + 1) * (l.choose (k - 1) : ℝ) / k =
          ((l + 1 : ℕ) : ℝ)⁻¹ := by
      have hterm :
          ∀ k ∈ Finset.Icc 1 (l + 1),
            (-1 : ℝ) ^ (k + 1) * (l.choose (k - 1) : ℝ) / k =
              ((l + 1 : ℕ) : ℝ)⁻¹ * ((-1 : ℝ) ^ (k + 1) * ((l + 1).choose k : ℝ)) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rcases k with _ | m
        · omega
        · have hmul : ((l + 1 : ℕ) : ℝ) * (l.choose m : ℝ) =
              ((l + 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_one_mul_choose_eq l m
          have hk0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hl0 : ((l + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
          have hdiv : (l.choose m : ℝ) / ((m + 1 : ℕ) : ℝ) =
              ((l + 1 : ℕ) : ℝ)⁻¹ * ((l + 1).choose (m + 1) : ℝ) := by
            field_simp; linear_combination hmul
          rw [Nat.add_sub_cancel, mul_div_assoc, hdiv]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hz := Int.alternating_sum_range_choose (n := l + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hz
      have hr : ∑ m ∈ Finset.range (l + 2), (-1 : ℝ) ^ m * ((l + 1).choose m : ℝ) = 0 := by
        exact_mod_cast hz
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at hr
      have hIcc :
          ∑ k ∈ Finset.Icc 1 (l + 1), (-1 : ℝ) ^ (k + 1) * ((l + 1).choose k : ℝ) =
            -∑ m ∈ Finset.range (l + 1), (-1 : ℝ) ^ (m + 1) * ((l + 1).choose (m + 1) : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
          (fun a ha b hb _ ↦ by rw [Finset.mem_Icc] at ha hb; omega)
          (fun m hm ↦ by
            rw [Finset.mem_range] at hm
            exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel m 1⟩)
          (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            rcases k with _ | m
            · omega
            · rw [Nat.add_sub_cancel, pow_succ (_ : ℝ) (m + 1)]; ring)
      rw [hIcc, show -∑ m ∈ Finset.range (l + 1), _ = (1 : ℝ) by linarith, mul_one]
    rw [hsplit, hfirst, hsecond, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]

end BinomialHarmonicIdentities

section FirstExpectationFormula

private lemma count_surjections_fin_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (X : Finset ι) :
    ((Finset.univ.filter fun f : Fin r → ι ↦ Finset.univ.image f = X).card : ℝ) =
      ∑ Y ∈ X.powerset, (-1 : ℝ) ^ (X.card + Y.card) * (Y.card : ℝ) ^ r := by
  let Φ : Finset ι → ℝ := fun Z ↦
    ((Finset.univ.filter fun f : Fin r → ι ↦ Finset.univ.image f = Z).card : ℝ)
  have hcum : ∀ A : Finset ι, ∑ Y ∈ A.powerset, Φ Y = (A.card : ℝ) ^ r := by
    intro A
    let S : Finset (Fin r → ι) := Finset.univ.filter fun f : Fin r → ι ↦ ∀ m : Fin r, f m ∈ A
    have hmap : Set.MapsTo (fun f : Fin r → ι ↦ Finset.univ.image f) (S : Set _)
        (A.powerset : Set _) := by
      intro f hf
      rw [Finset.mem_coe, Finset.mem_filter] at hf
      rw [Finset.mem_coe, Finset.mem_powerset]
      intro y hy; obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hy; exact hf.2 m
    have hS_eq : S.card = A.card ^ r := by
      let φ : {f : Fin r → ι // f ∈ S} ≃ (Fin r → A) :=
        { toFun := fun ⟨f, hf⟩ m ↦ ⟨f m, (Finset.mem_filter.mp hf).2 m⟩
          invFun := fun g ↦
            ⟨fun m ↦ (g m).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m ↦ (g m).2⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_coe S, Fintype.card_congr φ, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_fin]
    have hfib : ∀ Y ∈ A.powerset,
        (S.filter fun f : Fin r → ι ↦ Finset.univ.image f = Y).card =
          (Finset.univ.filter fun f : Fin r → ι ↦ Finset.univ.image f = Y).card := by
      intro Y hY; congr 1; ext f
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun m ↦
        (Finset.mem_powerset.mp hY) (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ m)), h⟩⟩
    have hnat : A.card ^ r = ∑ Y ∈ A.powerset,
        (Finset.univ.filter fun f : Fin r → ι ↦ Finset.univ.image f = Y).card := by
      rw [← hS_eq, Finset.card_eq_sum_card_fiberwise hmap]
      exact Finset.sum_congr rfl hfib
    dsimp only [Φ]; exact_mod_cast hnat.symm
  have hinv := Finset.sum_powerset_mobius_inversion (R := ℝ) Φ X
  simp_rw [hcum, smul_eq_mul] at hinv
  exact hinv.symm

private lemma probEvent_not_le_spanCols_eq {F κ ι : Type*} [Semiring F] [Fintype ι]
    [Nonempty ι] (G : Matrix κ ι F) {W : Submodule F (κ → F)}
    [DecidablePred fun X : Finset ι ↦ W ≤ spanCols G (X : Set ι)]
    (r : ℕ) :
    probEvent ι {ω : ℕ → ι | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTimeSubspace G W ω} =
      ∑ X ∈ (Finset.univ : Finset (Finset ι)).filter
          (fun X : Finset ι ↦ ¬ W ≤ spanCols G (X : Set ι)),
        ∑ Y ∈ X.powerset,
          (-1 : ℝ) ^ (X.card + Y.card) * ((Y.card : ℝ) / (Fintype.card ι : ℝ)) ^ r := by
  classical
  rw [succ_le_recoveryTimeSubspace_eq_prefix_event,
    probEvent_eq_card_div_pow r (fun f : Fin r → ι ↦ ¬ W ≤ spanCols G (Set.range f))]
  let bad : Finset (Finset ι) :=
    Finset.univ.filter fun X : Finset ι ↦ ¬ W ≤ spanCols G (X : Set ι)
  let Fset : Finset (Fin r → ι) :=
    Finset.univ.filter fun f : Fin r → ι ↦ ¬ W ≤ spanCols G (Set.range f)
  have hcard_Fset : Nat.card {f : Fin r → ι // ¬ W ≤ spanCols G (Set.range f)} = Fset.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe Fset]
    exact Fintype.card_congr
      { toFun := fun ⟨f, hf⟩ ↦ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
        invFun := fun ⟨f, hf⟩ ↦ ⟨f, (Finset.mem_filter.mp hf).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hmap : Set.MapsTo (fun f : Fin r → ι ↦ Finset.univ.image f) (Fset : Set _)
      (bad : Set _) := by
    intro f hf
    rw [Finset.mem_coe, Finset.mem_filter] at hf ⊢
    exact ⟨Finset.mem_univ _, by simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      using hf.2⟩
  have hfib : ∀ X ∈ bad,
      (Fset.filter fun f : Fin r → ι ↦ Finset.univ.image f = X).card =
        (Finset.univ.filter fun f : Fin r → ι ↦ Finset.univ.image f = X).card := by
    intro X hX; congr 1; ext f
    simp only [Fset, bad, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨by simpa only [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, h] using hX, h⟩⟩
  have hFset_sum : (Fset.card : ℝ) = ∑ X ∈ bad,
      ∑ Y ∈ X.powerset, (-1 : ℝ) ^ (X.card + Y.card) * (Y.card : ℝ) ^ r := by
    have hnat : Fset.card = ∑ X ∈ bad,
        (Finset.univ.filter fun f : Fin r → ι ↦ Finset.univ.image f = X).card := by
      rw [Finset.card_eq_sum_card_fiberwise hmap]; exact Finset.sum_congr rfl hfib
    rw [hnat, Nat.cast_sum]
    exact Finset.sum_congr rfl fun X _ ↦ count_surjections_fin_eq r X
  rw [hcard_Fset, hFset_sum, Nat.card_eq_fintype_card, Finset.sum_div]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  rw [div_pow]; ring

/-- First general formula (`\ref{lem:fi}`) for the expected stopping time
`expRecoveryTimeSubspace G W` of recovering a target subspace `W ≤ spanCols G Set.univ`. -/
theorem expRecoveryTimeSubspace_eq_harmonic_sub_sum {F κ ι : Type*} [Semiring F]
    [Finite ι] [Nonempty ι] (G : Matrix κ ι F) {W : Submodule F (κ → F)}
    (hW : W ≤ spanCols G Set.univ) :
    expRecoveryTimeSubspace G W =
      (Nat.card ι : ℝ) * (harmonic (Nat.card ι) : ℝ) -
        ∑ s ∈ Finset.range (Nat.card ι),
          (alphaSubspace G W s : ℝ) / ((Nat.card ι - 1).choose s : ℝ) := by
  classical
  cases nonempty_fintype ι
  let n := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  let bad : Finset (Finset ι) :=
    Finset.univ.filter fun X : Finset ι ↦ ¬ W ≤ spanCols G (X : Set ι)
  have hbad_lt : ∀ X ∈ bad, X.card < n := by
    intro X hX
    have hne : X ≠ Finset.univ := by
      rintro rfl
      exact (Finset.mem_filter.mp hX).2 (by simpa only [Finset.coe_univ] using hW)
    simpa only [Finset.card_univ] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  have htsum_each : ∀ X ∈ bad, ∀ Y ∈ X.powerset,
      Summable (fun r : ℕ ↦ (-1 : ℝ) ^ (X.card + Y.card) * ((Y.card : ℝ) / (n : ℝ)) ^ r) ∧
      ∑' r : ℕ, (-1 : ℝ) ^ (X.card + Y.card) * ((Y.card : ℝ) / (n : ℝ)) ^ r =
        (-1 : ℝ) ^ (X.card + Y.card) * (n : ℝ) / ((n : ℝ) - Y.card) := by
    intro X hX Y hY
    have hYlt : Y.card < n :=
      (Finset.card_le_card (Finset.mem_powerset.mp hY)).trans_lt (hbad_lt X hX)
    have hq0 : 0 ≤ (Y.card : ℝ) / (n : ℝ) := by positivity
    have hq1 : (Y.card : ℝ) / (n : ℝ) < 1 :=
      (div_lt_one (by exact_mod_cast hn_pos)).mpr (by exact_mod_cast hYlt)
    refine ⟨(summable_geometric_of_lt_one hq0 hq1).mul_left _, ?_⟩
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    have hden : (n : ℝ) - (Y.card : ℝ) ≠ 0 := by
      have h : (Y.card : ℝ) < n := by exact_mod_cast hYlt
      linarith
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    field_simp
  rw [expRecoveryTimeSubspace_eq_tsum hW]
  simp_rw [probEvent_not_le_spanCols_eq G]
  rw [Summable.tsum_finsetSum]
  · have hswap :
        ∑ X ∈ bad, ∑' r : ℕ, ∑ Y ∈ X.powerset,
            (-1 : ℝ) ^ (X.card + Y.card) * ((Y.card : ℝ) / (n : ℝ)) ^ r =
          ∑ X ∈ bad, (1 : ℝ) / ((n - 1).choose X.card : ℝ) := by
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      rw [Summable.tsum_finsetSum (fun Y hY ↦ (htsum_each X hX Y hY).1),
        Finset.sum_congr rfl fun Y hY ↦ (htsum_each X hX Y hY).2]
      have hsdiff :
          ∑ Y ∈ X.powerset, (-1 : ℝ) ^ (X.card + Y.card) * (n : ℝ) / ((n : ℝ) - Y.card) =
            ∑ Z ∈ X.powerset,
              (-1 : ℝ) ^ Z.card * (n : ℝ) / ((n : ℝ) - X.card + Z.card) := by
        refine Finset.sum_bij (fun Y _ ↦ X \ Y)
          (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
          (fun Y₁ hY₁ Y₂ hY₂ heq ↦ by
            rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hY₁), heq,
              Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hY₂)])
          (fun Z hZ ↦ ⟨X \ Z, Finset.mem_powerset.mpr Finset.sdiff_subset,
            Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hZ)⟩)
          fun Y hY ↦ ?_
        have hYX := Finset.mem_powerset.mp hY
        have hYXcard : Y.card ≤ X.card := Finset.card_le_card hYX
        have hcardZ : (X \ Y).card = X.card - Y.card := Finset.card_sdiff_of_subset hYX
        have hsign : (-1 : ℝ) ^ (X.card + Y.card) = (-1 : ℝ) ^ (X \ Y).card := by
          rw [hcardZ, show X.card + Y.card = (X.card - Y.card) + 2 * Y.card by omega,
            pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        have hden : (n : ℝ) - (Y.card : ℝ) = (n : ℝ) - X.card + (X \ Y).card := by
          rw [hcardZ, Nat.cast_sub hYXcard]; ring
        rw [hsign, hden]
      rw [hsdiff, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range (X.card + 1))
        (g := Finset.card) (fun Z hZ ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hZ))))]
      have hgrp :
          ∑ j ∈ Finset.range (X.card + 1),
              ∑ Z ∈ X.powerset with Z.card = j,
                (-1 : ℝ) ^ Z.card * (n : ℝ) / ((n : ℝ) - X.card + Z.card) =
            ∑ j ∈ Finset.range (X.card + 1),
              (X.card.choose j : ℝ) * (-1 : ℝ) ^ j * (n : ℝ) / ((n : ℝ) - X.card + j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hfilt : X.powerset.filter (fun Z ↦ Z.card = j) = X.powersetCard j := by
          ext Z; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        rw [hfilt, Finset.sum_congr rfl fun Z hZ ↦ by rw [(Finset.mem_powersetCard.mp hZ).2],
          Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring
      rw [hgrp]
      exact sum_choose_mul_neg_one_pow_div_eq_inv_choose (hbad_lt X hX)
    rw [hswap, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range n) (g := Finset.card)
      (fun X hX ↦ Finset.mem_range.mpr (hbad_lt X hX))]
    have hbad_grp :
        ∑ s ∈ Finset.range n,
            ∑ X ∈ bad with X.card = s, (1 : ℝ) / ((n - 1).choose X.card : ℝ) =
          ∑ s ∈ Finset.range n,
            ((n.choose s : ℝ) - (alphaSubspace G W s : ℝ)) / ((n - 1).choose s : ℝ) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_congr rfl fun X hX ↦ by rw [(Finset.mem_filter.mp hX).2],
        Finset.sum_const, nsmul_eq_mul, mul_one_div]
      congr 1
      have hsplit_card :
          (Finset.univ.powersetCard s : Finset (Finset ι)).card =
            (bad.filter fun X ↦ X.card = s).card +
              ((Finset.univ.powersetCard s).filter
                fun X : Finset ι ↦ W ≤ spanCols G (X : Set ι)).card := by
        have h1 : bad.filter (fun X ↦ X.card = s) =
            (Finset.univ.powersetCard s).filter
              fun X : Finset ι ↦ ¬ W ≤ spanCols G (X : Set ι) := by
          ext X
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
            Finset.subset_univ]
          exact and_comm
        rw [h1, add_comm]
        exact (Finset.card_filter_add_card_filter_not
          (fun X : Finset ι ↦ W ≤ spanCols G (X : Set ι))).symm
      rw [Finset.card_powersetCard, Finset.card_univ,
        ← alphaSubspace_eq_card_finset] at hsplit_card
      have hnat : (n.choose s : ℝ) =
          ((bad.filter fun X ↦ X.card = s).card : ℝ) + (alphaSubspace G W s : ℝ) := by
        exact_mod_cast hsplit_card
      linarith
    rw [hbad_grp]
    have hsub_sum :
        ∑ s ∈ Finset.range n,
            ((n.choose s : ℝ) - (alphaSubspace G W s : ℝ)) / ((n - 1).choose s : ℝ) =
          (∑ s ∈ Finset.range n, (n.choose s : ℝ) / ((n - 1).choose s : ℝ)) -
            ∑ s ∈ Finset.range n, (alphaSubspace G W s : ℝ) / ((n - 1).choose s : ℝ) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_; ring
    rw [hsub_sum, sum_choose_div_choose_eq_mul_harmonic n, Nat.card_eq_fintype_card]
  · exact fun X hX ↦ summable_sum fun Y hY ↦ (htsum_each X hX Y hY).1

/-- For a nontrivial subspace `W ≠ ⊥`, no `0`-element column subset recovers `W`. -/
theorem alphaSubspace_zero_of_ne_bot {F κ ι : Type*} [Semiring F] [Finite ι]
    (G : Matrix κ ι F) {W : Submodule F (κ → F)} (hW : W ≠ ⊥) :
    alphaSubspace G W 0 = 0 := by
  rw [alphaSubspace_def, Nat.card_eq_zero]; left
  refine ⟨fun ⟨S, hcard, hle⟩ ↦ ?_⟩
  have hS : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp hcard
  rw [hS, spanCols_empty, le_bot_iff] at hle; exact hW hle

/-- First general formula (`\ref{lem:fi}`) for a nonzero subspace `W ≠ ⊥`, starting at `s = 1`. -/
theorem expRecoveryTimeSubspace_eq_harmonic_sub_sum_of_ne_bot {F κ ι : Type*} [Semiring F]
    [Finite ι] [Nonempty ι] (G : Matrix κ ι F) {W : Submodule F (κ → F)}
    (hW : W ≤ spanCols G Set.univ) (hWne : W ≠ ⊥) :
    expRecoveryTimeSubspace G W =
      (Nat.card ι : ℝ) * (harmonic (Nat.card ι) : ℝ) -
        ∑ s ∈ Finset.Ico 1 (Nat.card ι),
          (alphaSubspace G W s : ℝ) / ((Nat.card ι - 1).choose s : ℝ) := by
  rw [expRecoveryTimeSubspace_eq_harmonic_sub_sum G hW,
    Finset.sum_Ico_eq_sub _ (Nat.card_pos (α := ι))]
  simp [alphaSubspace_zero_of_ne_bot G hWne]

/-- First general formula for recovering a single vector `v ∈ spanCols G Set.univ`. -/
theorem expRecoveryTime_eq_harmonic_sub_sum {F κ ι : Type*} [Semiring F]
    [Finite ι] [Nonempty ι] (G : Matrix κ ι F) {v : κ → F} (hv : v ∈ spanCols G Set.univ) :
    expRecoveryTime G v =
      (Nat.card ι : ℝ) * (harmonic (Nat.card ι) : ℝ) -
        ∑ s ∈ Finset.range (Nat.card ι),
          (alphaSubspace G (F ∙ v) s : ℝ) / ((Nat.card ι - 1).choose s : ℝ) := by
  rw [expRecoveryTime_def]
  exact expRecoveryTimeSubspace_eq_harmonic_sub_sum G
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)

/-- First general formula (`\ref{lem:fi}`) for recovering a nonzero vector
`v ∈ spanCols G Set.univ`. -/
theorem expRecoveryTime_eq_harmonic_sub_sum_of_ne_zero {F κ ι : Type*} [Semiring F]
    [Finite ι] [Nonempty ι] (G : Matrix κ ι F) {v : κ → F}
    (hv : v ∈ spanCols G Set.univ) (hv0 : v ≠ 0) :
    expRecoveryTime G v =
      (Nat.card ι : ℝ) * (harmonic (Nat.card ι) : ℝ) -
        ∑ s ∈ Finset.Ico 1 (Nat.card ι),
          (alphaSubspace G (F ∙ v) s : ℝ) / ((Nat.card ι - 1).choose s : ℝ) := by
  rw [expRecoveryTime_def]
  exact expRecoveryTimeSubspace_eq_harmonic_sub_sum_of_ne_bot G
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
    (fun h ↦ hv0 (Submodule.span_singleton_eq_bot.mp h))

/-- Lemma `\ref{lem:fi}`: expected recovery time `expTau G i` expressed via `alpha G i s`. -/
theorem expTau_eq_harmonic_sub_sum {F κ ι : Type*} [Semiring F] [Nontrivial F]
    [Finite ι] [Nonempty ι] (G : Matrix κ ι F) {i : κ}
    (hi : stdBasisVec κ F i ∈ spanCols G Set.univ) :
    expTau G i =
      (Nat.card ι : ℝ) * (harmonic (Nat.card ι) : ℝ) -
        ∑ s ∈ Finset.Ico 1 (Nat.card ι),
          (alpha G i s : ℝ) / ((Nat.card ι - 1).choose s : ℝ) := by
  rw [expTau_def]; simp_rw [alpha_def]
  exact expRecoveryTime_eq_harmonic_sub_sum_of_ne_zero G hi (stdBasisVec_ne_zero κ F i)

/-- No `0`-element column subset recovers a nonempty subset `I` of basis vectors. -/
theorem alphaSubset_zero_of_nonempty {F κ ι : Type*} [Semiring F] [Nontrivial F]
    [Finite ι] (G : Matrix κ ι F) {I : Set κ} (hI : I.Nonempty) :
    alphaSubset G I 0 = 0 := by
  rw [alphaSubset_def]; refine alphaSubspace_zero_of_ne_bot G ?_
  obtain ⟨i₀, hi₀⟩ := hI; intro hbot
  have hmem : stdBasisVec κ F i₀ ∈ Submodule.span F (stdBasisVec κ F '' I) :=
    Submodule.subset_span ⟨i₀, hi₀, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem; exact stdBasisVec_ne_zero κ F i₀ hmem

/-- Remark after Lemma `\ref{lem:fi}`: expected recovery time `expTauSubset G I` for a nonempty
subset `I` of recoverable basis vectors. -/
theorem expTauSubset_eq_harmonic_sub_sum {F κ ι : Type*} [Semiring F] [Nontrivial F]
    [Finite ι] [Nonempty ι] (G : Matrix κ ι F) {I : Set κ} (hI : I.Nonempty)
    (hspan : ∀ i ∈ I, stdBasisVec κ F i ∈ spanCols G Set.univ) :
    expTauSubset G I =
      (Nat.card ι : ℝ) * (harmonic (Nat.card ι) : ℝ) -
        ∑ s ∈ Finset.Ico 1 (Nat.card ι),
          (alphaSubset G I s : ℝ) / ((Nat.card ι - 1).choose s : ℝ) := by
  rw [expTauSubset_def]; simp_rw [alphaSubset_def]
  have hle : Submodule.span F (stdBasisVec κ F '' I) ≤ spanCols G Set.univ := by
    rw [Submodule.span_le]; rintro _ ⟨i, hi, rfl⟩; exact hspan i hi
  have hne : Submodule.span F (stdBasisVec κ F '' I) ≠ ⊥ := by
    obtain ⟨i₀, hi₀⟩ := hI; intro hbot
    have hmem : stdBasisVec κ F i₀ ∈ Submodule.span F (stdBasisVec κ F '' I) :=
      Submodule.subset_span ⟨i₀, hi₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem; exact stdBasisVec_ne_zero κ F i₀ hmem
  exact expRecoveryTimeSubspace_eq_harmonic_sub_sum_of_ne_bot G hle hne

/-- Unconditional `\eqref{eq:aaa}` formula for the `j`-th encoded strand `expTauTilde G j`. -/
theorem expTauTilde_eq_harmonic_sub_sum {F κ ι : Type*} [Semiring F]
    [Finite ι] [Nonempty ι] (G : Matrix κ ι F) (j : ι) :
    expTauTilde G j =
      (Nat.card ι : ℝ) * (harmonic (Nat.card ι) : ℝ) -
        ∑ s ∈ Finset.range (Nat.card ι),
          (alphaTilde G j s : ℝ) / ((Nat.card ι - 1).choose s : ℝ) := by
  rw [expTauTilde_def]; simp_rw [alphaTilde_def]
  exact expRecoveryTime_eq_harmonic_sub_sum G (col_mem_spanCols G (Set.mem_univ j))

/-- Variant of `\eqref{eq:aaa}` starting at `s = 1` when column `j` is nonzero. -/
theorem expTauTilde_eq_harmonic_sub_sum_of_col_ne_zero {F κ ι : Type*} [Semiring F]
    [Finite ι] [Nonempty ι] (G : Matrix κ ι F) {j : ι} (hj : G.col j ≠ 0) :
    expTauTilde G j =
      (Nat.card ι : ℝ) * (harmonic (Nat.card ι) : ℝ) -
        ∑ s ∈ Finset.Ico 1 (Nat.card ι),
          (alphaTilde G j s : ℝ) / ((Nat.card ι - 1).choose s : ℝ) := by
  rw [expTauTilde_def]; simp_rw [alphaTilde_def]
  exact expRecoveryTime_eq_harmonic_sub_sum_of_ne_zero G
    (col_mem_spanCols G (Set.mem_univ j)) hj

end FirstExpectationFormula

section ExampleIntro

/-- The `2 × 5` generator matrix from Example `\ref{ex:introE}`:
`[[1, 0, 1, 0, 1], [0, 1, 0, 1, 1]]`. -/
def exIntroMatrix (F : Type*) [Zero F] [One F] : Matrix (Fin 2) (Fin 5) F :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ (j = 0 ∨ j = 2 ∨ j = 4)) ∨ (i = 1 ∧ (j = 1 ∨ j = 3 ∨ j = 4)) then 1 else 0

theorem exIntroMatrix_def (F : Type*) [Zero F] [One F] :
    exIntroMatrix F = Matrix.of fun i j ↦
      if (i = 0 ∧ (j = 0 ∨ j = 2 ∨ j = 4)) ∨ (i = 1 ∧ (j = 1 ∨ j = 3 ∨ j = 4)) then 1 else 0 := by
  rw [exIntroMatrix]

@[simp]
theorem exIntroMatrix_apply (F : Type*) [Zero F] [One F] (i : Fin 2) (j : Fin 5) :
    exIntroMatrix F i j =
      if (i = 0 ∧ (j = 0 ∨ j = 2 ∨ j = 4)) ∨ (i = 1 ∧ (j = 1 ∨ j = 3 ∨ j = 4)) then 1 else 0 := by
  rw [exIntroMatrix_def, Matrix.of_apply]

private lemma exIntroMatrix_col_eq {F : Type*} [Semiring F] (j : Fin 5) :
    (exIntroMatrix F).col j =
      match j with
      | 0 => stdBasisVec (Fin 2) F 0
      | 1 => stdBasisVec (Fin 2) F 1
      | 2 => stdBasisVec (Fin 2) F 0
      | 3 => stdBasisVec (Fin 2) F 1
      | 4 => stdBasisVec (Fin 2) F 0 + stdBasisVec (Fin 2) F 1 := by
  ext i; fin_cases i <;> fin_cases j <;> simp [stdBasisVec_def]

private lemma exIntroMatrix_span_coords {F : Type*} [Field F] {S : Set (Fin 5)}
    {v : Fin 2 → F} (hv : v ∈ spanCols (exIntroMatrix F) S) :
    ∃ c' : Fin 5 → F, (∀ j ∉ S, c' j = 0) ∧
      v 0 = c' 0 + c' 2 + c' 4 ∧ v 1 = c' 1 + c' 3 + c' 4 := by
  classical
  rw [← Set.coe_toFinset S, mem_spanCols_finset_iff] at hv
  obtain ⟨c, hc⟩ := hv
  let c' : Fin 5 → F := fun j ↦ if j ∈ S.toFinset then c j else 0
  have hsum : v = ∑ j : Fin 5, c' j • (exIntroMatrix F).col j := by
    calc v = ∑ j ∈ S.toFinset, c j • (exIntroMatrix F).col j := hc
      _ = ∑ j ∈ S.toFinset, c' j • (exIntroMatrix F).col j :=
        Finset.sum_congr rfl fun j hj ↦ by dsimp only [c']; split_ifs; rfl
      _ = ∑ j : Fin 5, c' j • (exIntroMatrix F).col j :=
        Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
          dsimp only [c']; split_ifs; exact zero_smul _ _
  refine ⟨c', fun j hj ↦ by simp [c', hj], ?_, ?_⟩
  · have h0 := congrFun hsum 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      exIntroMatrix_apply, Fin.sum_univ_five] at h0
    simpa [add_assoc] using h0
  · have h1 := congrFun hsum 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      exIntroMatrix_apply, Fin.sum_univ_five] at h1
    simpa [add_assoc] using h1

/-- Characterization of recovery sets for `e_0` in Example `\ref{ex:introE}`. -/
theorem stdBasisVec_zero_mem_spanCols_exIntroMatrix_iff (F : Type*) [Field F]
    (S : Set (Fin 5)) :
    stdBasisVec (Fin 2) F 0 ∈ spanCols (exIntroMatrix F) S ↔
      (0 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S ∨
        ((4 : Fin 5) ∈ S ∧ ((1 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S)) := by
  constructor
  · intro h
    obtain ⟨c', hc', h0eq, h1eq⟩ := exIntroMatrix_span_coords h
    simp only [stdBasisVec_apply_self,
      stdBasisVec_apply_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)] at h0eq h1eq
    by_cases h0 : (0 : Fin 5) ∈ S
    · exact Or.inl h0
    · by_cases h2 : (2 : Fin 5) ∈ S
      · exact Or.inr (Or.inl h2)
      · have hc4 : c' 4 = 1 := by
          rw [hc' 0 h0, hc' 2 h2, zero_add, zero_add] at h0eq; exact h0eq.symm
        have h4 : (4 : Fin 5) ∈ S := by
          by_contra h4; rw [hc' 4 h4] at hc4; exact zero_ne_one hc4
        refine Or.inr (Or.inr ⟨h4, ?_⟩)
        by_contra h13; rw [not_or] at h13
        rw [hc' 1 h13.1, hc' 3 h13.2, hc4, zero_add, zero_add] at h1eq
        exact zero_ne_one h1eq
  · rintro (h0 | h2 | ⟨h4, h1 | h3⟩)
    · simpa [exIntroMatrix_col_eq 0] using col_mem_spanCols (exIntroMatrix F) h0
    · simpa [exIntroMatrix_col_eq 2] using col_mem_spanCols (exIntroMatrix F) h2
    · have hc4 := col_mem_spanCols (exIntroMatrix F) h4
      have hc1 := col_mem_spanCols (exIntroMatrix F) h1
      rw [exIntroMatrix_col_eq 4] at hc4; rw [exIntroMatrix_col_eq 1] at hc1
      simpa using Submodule.sub_mem _ hc4 hc1
    · have hc4 := col_mem_spanCols (exIntroMatrix F) h4
      have hc3 := col_mem_spanCols (exIntroMatrix F) h3
      rw [exIntroMatrix_col_eq 4] at hc4; rw [exIntroMatrix_col_eq 3] at hc3
      simpa using Submodule.sub_mem _ hc4 hc3

/-- Characterization of recovery sets for `e_1` in Example `\ref{ex:introE}`. -/
theorem stdBasisVec_one_mem_spanCols_exIntroMatrix_iff (F : Type*) [Field F]
    (S : Set (Fin 5)) :
    stdBasisVec (Fin 2) F 1 ∈ spanCols (exIntroMatrix F) S ↔
      (1 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S ∨
        ((4 : Fin 5) ∈ S ∧ ((0 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S)) := by
  constructor
  · intro h
    obtain ⟨c', hc', h0eq, h1eq⟩ := exIntroMatrix_span_coords h
    simp only [stdBasisVec_apply_self,
      stdBasisVec_apply_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)] at h0eq h1eq
    by_cases h1 : (1 : Fin 5) ∈ S
    · exact Or.inl h1
    · by_cases h3 : (3 : Fin 5) ∈ S
      · exact Or.inr (Or.inl h3)
      · have hc4 : c' 4 = 1 := by
          rw [hc' 1 h1, hc' 3 h3, zero_add, zero_add] at h1eq; exact h1eq.symm
        have h4 : (4 : Fin 5) ∈ S := by
          by_contra h4; rw [hc' 4 h4] at hc4; exact zero_ne_one hc4
        refine Or.inr (Or.inr ⟨h4, ?_⟩)
        by_contra h02; rw [not_or] at h02
        rw [hc' 0 h02.1, hc' 2 h02.2, hc4, zero_add, zero_add] at h0eq
        exact zero_ne_one h0eq
  · rintro (h1 | h3 | ⟨h4, h0 | h2⟩)
    · simpa [exIntroMatrix_col_eq 1] using col_mem_spanCols (exIntroMatrix F) h1
    · simpa [exIntroMatrix_col_eq 3] using col_mem_spanCols (exIntroMatrix F) h3
    · have hc4 := col_mem_spanCols (exIntroMatrix F) h4
      have hc0 := col_mem_spanCols (exIntroMatrix F) h0
      rw [exIntroMatrix_col_eq 4] at hc4; rw [exIntroMatrix_col_eq 0] at hc0
      simpa using Submodule.sub_mem _ hc4 hc0
    · have hc4 := col_mem_spanCols (exIntroMatrix F) h4
      have hc2 := col_mem_spanCols (exIntroMatrix F) h2
      rw [exIntroMatrix_col_eq 4] at hc4; rw [exIntroMatrix_col_eq 2] at hc2
      simpa using Submodule.sub_mem _ hc4 hc2

private lemma alpha_exIntroMatrix_zero_eq_card (F : Type*) [Field F] (s : ℕ) :
    alpha (exIntroMatrix F) 0 s =
      ((Finset.univ.powersetCard s).filter fun S : Finset (Fin 5) ↦
        (0 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S ∨
          ((4 : Fin 5) ∈ S ∧ ((1 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S))).card := by
  classical
  rw [alpha_eq_card_finset (exIntroMatrix F) 0 s]
  congr 1; ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.mem_coe, stdBasisVec_zero_mem_spanCols_exIntroMatrix_iff]

private lemma alpha_exIntroMatrix_one_eq_card (F : Type*) [Field F] (s : ℕ) :
    alpha (exIntroMatrix F) 1 s =
      ((Finset.univ.powersetCard s).filter fun S : Finset (Fin 5) ↦
        (1 : Fin 5) ∈ S ∨ (3 : Fin 5) ∈ S ∨
          ((4 : Fin 5) ∈ S ∧ ((0 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S))).card := by
  classical
  rw [alpha_eq_card_finset (exIntroMatrix F) 1 s]
  congr 1; ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.mem_coe, stdBasisVec_one_mem_spanCols_exIntroMatrix_iff]

/-- Recovery counts `alpha (exIntroMatrix F) 0 s` for `s = 1, 2, 3, 4` are `(2, 9, 10, 5)`. -/
theorem alpha_exIntroMatrix_zero (F : Type*) [Field F] :
    alpha (exIntroMatrix F) 0 1 = 2 ∧ alpha (exIntroMatrix F) 0 2 = 9 ∧
      alpha (exIntroMatrix F) 0 3 = 10 ∧ alpha (exIntroMatrix F) 0 4 = 5 := by
  simp only [alpha_exIntroMatrix_zero_eq_card]; decide

/-- Recovery counts `alpha (exIntroMatrix F) 1 s` for `s = 1, 2, 3, 4` are `(2, 9, 10, 5)`. -/
theorem alpha_exIntroMatrix_one (F : Type*) [Field F] :
    alpha (exIntroMatrix F) 1 1 = 2 ∧ alpha (exIntroMatrix F) 1 2 = 9 ∧
      alpha (exIntroMatrix F) 1 3 = 10 ∧ alpha (exIntroMatrix F) 1 4 = 5 := by
  simp only [alpha_exIntroMatrix_one_eq_card]; decide

private lemma expTau_exIntroMatrix_of_counts {F : Type*} [Field F] {i : Fin 2}
    (hmem : stdBasisVec (Fin 2) F i ∈ spanCols (exIntroMatrix F) Set.univ)
    (ha : alpha (exIntroMatrix F) i 1 = 2 ∧ alpha (exIntroMatrix F) i 2 = 9 ∧
      alpha (exIntroMatrix F) i 3 = 10 ∧ alpha (exIntroMatrix F) i 4 = 5) :
    expTau (exIntroMatrix F) i = 23 / 12 := by
  rw [expTau_eq_harmonic_sub_sum (exIntroMatrix F) hmem, show Nat.card (Fin 5) = 5 by simp]
  obtain ⟨ha1, ha2, ha3, ha4⟩ := ha
  have hsum :
      ∑ s ∈ Finset.Ico 1 5, (alpha (exIntroMatrix F) i s : ℝ) / ((4 : ℕ).choose s : ℝ) =
        (2 : ℝ) / 4 + 9 / 6 + 10 / 4 + 5 / 1 := by
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), Nat.Ico_succ_singleton, Finset.sum_singleton,
      ha1, ha2, ha3, ha4]
    norm_num [Nat.choose]
  have h5 : (harmonic 5 : ℝ) = 137 / 60 := by
    simp only [harmonic_succ, harmonic_zero]; norm_num
  rw [show 5 - 1 = 4 by rfl, hsum, h5]; norm_num

/-- Expected recovery time of strand `0` for Example `\ref{ex:introE}` is `23 / 12`. -/
theorem expTau_exIntroMatrix_zero (F : Type*) [Field F] :
    expTau (exIntroMatrix F) 0 = 23 / 12 :=
  expTau_exIntroMatrix_of_counts
    ((stdBasisVec_zero_mem_spanCols_exIntroMatrix_iff F Set.univ).mpr (Or.inl (Set.mem_univ 0)))
    (alpha_exIntroMatrix_zero F)

/-- Expected recovery time of strand `1` for Example `\ref{ex:introE}` is `23 / 12`. -/
theorem expTau_exIntroMatrix_one (F : Type*) [Field F] :
    expTau (exIntroMatrix F) 1 = 23 / 12 :=
  expTau_exIntroMatrix_of_counts
    ((stdBasisVec_one_mem_spanCols_exIntroMatrix_iff F Set.univ).mpr (Or.inl (Set.mem_univ 1)))
    (alpha_exIntroMatrix_one F)

/-- Maximum expected recovery time `TMax (exIntroMatrix F)` is `23 / 12`. -/
theorem TMax_exIntroMatrix (F : Type*) [Field F] :
    TMax (exIntroMatrix F) = 23 / 12 := by
  refine TMax_eq_of_const fun i ↦ ?_
  fin_cases i
  · exact expTau_exIntroMatrix_zero F
  · exact expTau_exIntroMatrix_one F

end ExampleIntro

section MDSCorollary

/-- Recovery-set counts `alpha G i s` for a systematic generator matrix `G` of an MDS code
(`Corollary \ref{cor:mds}`). -/
theorem alpha_of_isMDS_isSystematic {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}
    [NeZero k] {C : TauCeti.LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C)
    {G : Matrix (Fin k) (Fin n) F} (hG : C.IsGeneratorMatrix G)
    (hsys : IsSystematic G) (i : Fin k) (s : ℕ) :
    alpha G i s =
      if 1 ≤ s ∧ s < k then (n - 1).choose (s - 1)
      else if k ≤ s then n.choose s
      else 0 := by
  classical
  have hkn : k ≤ n := hsys.le
  have hli : LinearIndependent F G.row := by
    let e : Fin k ↪ Fin n := ⟨Fin.castLE hsys.le, Fin.castLE_injective hsys.le⟩
    rw [linearIndependent_iff'ₛ]
    intro s f g hfg j hj
    have h1 := congrFun hfg (e j)
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
      (isSystematicOn_def G e).mp hsys.isSystematicOn] at h1
    simpa [hj] using h1
  have hkpos : 0 < k := NeZero.pos k
  have hdim : Module.finrank F C = k := by
    have hc := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
    rwa [Fintype.card_fin, eq_comm] at hc
  have hcol_li_le : ∀ T : Finset (Fin n), T.card ≤ k →
      LinearIndepOn F G.col (T : Set (Fin n)) := by
    intro T hT
    obtain ⟨U, hTU, hUcard⟩ := Finset.exists_superset_card_eq hT (by simpa using hkn)
    have hiff := TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
      hMDS.ne_bot hG hli
    rw [hdim] at hiff
    exact (hiff.mp hMDS (U : Set (Fin n))
      (by simpa only [Set.ncard_coe_finset] using hUcard)).mono (Finset.coe_subset.mpr hTU)
  let i0 : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
  have hi0_col : G.col i0 = stdBasisVec (Fin k) F i :=
    col_eq_stdBasisVec_of_isSystematicOn hsys.isSystematicOn i
  by_cases hs0 : s = 0
  · subst hs0
    split_ifs <;> try omega
    exact alpha_zero G i
  · by_cases hsk : s < k
    · split_ifs <;> try omega
      rw [alpha_eq_card_finset]
      have hmem_iff : ∀ S ∈ Finset.univ.powersetCard s,
          (stdBasisVec (Fin k) F i ∈ spanCols G (S : Set (Fin n))) ↔ i0 ∈ S := by
        intro S hS
        constructor
        · intro hmem
          by_contra hi0S
          have hTcard : (insert i0 S).card ≤ k := by
            rw [Finset.card_insert_of_notMem hi0S, (Finset.mem_powersetCard.mp hS).2]; omega
          have hTli := hcol_li_le (insert i0 S) hTcard
          rw [Finset.coe_insert] at hTli
          have hin : (⟨i0, Set.mem_insert i0 (S : Set (Fin n))⟩ :
              ↑(insert i0 (S : Set (Fin n)))) ∉
              {x : ↑(insert i0 (S : Set (Fin n))) | x.1 ∈ (S : Set (Fin n))} := by
            simpa using hi0S
          have hnotMem := hTli.notMem_span_image hin
          have hsub : ((fun x : ↑(insert i0 (S : Set (Fin n))) ↦ G.col x.1) ''
              {x : ↑(insert i0 (S : Set (Fin n))) | x.1 ∈ (S : Set (Fin n))}) =
              (G.col '' (S : Set (Fin n))) := by
            ext v; constructor
            · rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ⟨a, ha, rfl⟩
            · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, Set.mem_insert_of_mem i0 ha⟩, ha, rfl⟩
          rw [hsub] at hnotMem; rw [spanCols_def, ← hi0_col] at hmem; exact hnotMem hmem
        · intro hi0S; rw [← hi0_col]; exact col_mem_spanCols G (Finset.mem_coe.mpr hi0S)
      have hfilt :
          (Finset.univ.powersetCard s).filter
              (fun S : Finset (Fin n) ↦
                stdBasisVec (Fin k) F i ∈ spanCols G (S : Set (Fin n))) =
            (Finset.univ.powersetCard s).filter (fun S : Finset (Fin n) ↦ i0 ∈ S) := by
        ext S; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hS, hm⟩ ↦ ⟨hS, (hmem_iff S hS).mp hm⟩,
          fun ⟨hS, hm⟩ ↦ ⟨hS, (hmem_iff S hS).mpr hm⟩⟩
      rw [hfilt]
      have himg : ((Finset.univ.erase i0).powersetCard (s - 1)).image (insert i0) =
          (Finset.univ.powersetCard s).filter (fun S : Finset (Fin n) ↦ i0 ∈ S) := by
        ext S
        simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_erase,
          true_and, Finset.mem_filter, Finset.subset_univ]
        refine ⟨?_, ?_⟩
        · rintro ⟨T, ⟨hi0T, hTcard⟩, rfl⟩
          exact ⟨by rw [Finset.card_insert_of_notMem hi0T, hTcard]; omega,
            Finset.mem_insert_self i0 T⟩
        · rintro ⟨hScard, hi0S⟩
          exact ⟨S.erase i0, ⟨Finset.notMem_erase i0 S, by
            rw [Finset.card_erase_of_mem hi0S, hScard]⟩, Finset.insert_erase hi0S⟩
      have hinj :
          Set.InjOn (insert i0)
            (((Finset.univ.erase i0).powersetCard (s - 1) :
              Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
        intro A hA B hB hAB
        rw [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_erase] at hA hB
        have h1 := congrArg (fun T : Finset (Fin n) ↦ T.erase i0) hAB
        simpa only [Finset.erase_insert hA.1.2, Finset.erase_insert hB.1.2] using h1
      rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    · have hks : k ≤ s := by omega
      split_ifs <;> try omega
      rw [alpha_eq_card_finset]
      have hfilt :
          (Finset.univ.powersetCard s).filter
              (fun S : Finset (Fin n) ↦
                stdBasisVec (Fin k) F i ∈ spanCols G (S : Set (Fin n))) =
            Finset.univ.powersetCard s := by
        rw [Finset.filter_eq_self]
        intro S hS
        obtain ⟨T, hTS, hTcard⟩ :=
          Finset.exists_subset_card_eq ((Finset.mem_powersetCard.mp hS).2 ▸ hks)
        have hTli := hcol_li_le T hTcard.le
        have hspan_top : spanCols G (T : Set (Fin n)) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [spanCols_def, Set.image_eq_range, finrank_span_eq_card hTli]
          simp [hTcard]
        exact spanCols_mono G (Finset.coe_subset.mpr hTS) (hspan_top ▸ Submodule.mem_top)
      rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Corollary `\ref{cor:mds}`: for every systematic generator matrix `G` of an MDS code of
dimension `k`, every information strand has expected recovery time `expTau G i = k`. -/
theorem expTau_eq_of_isMDS_isSystematic {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}
    [NeZero n] [NeZero k] {C : TauCeti.LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C)
    {G : Matrix (Fin k) (Fin n) F} (hG : C.IsGeneratorMatrix G)
    (hsys : IsSystematic G) (i : Fin k) :
    expTau G i = (k : ℝ) := by
  have hk_pos : 0 < k := NeZero.pos k
  have hkn : k ≤ n := hsys.le
  let i0 : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩
  have hmem : stdBasisVec (Fin k) F i ∈ spanCols G Set.univ := by
    rw [← col_eq_stdBasisVec_of_isSystematicOn hsys.isSystematicOn i]
    exact col_mem_spanCols G (Set.mem_univ i0)
  rw [expTau_eq_harmonic_sub_sum G hmem, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsplit :
      ∑ s ∈ Finset.Ico 1 n, (alpha G i s : ℝ) / ((n - 1).choose s : ℝ) =
        (∑ s ∈ Finset.Ico 1 k, (alpha G i s : ℝ) / ((n - 1).choose s : ℝ)) +
          ∑ s ∈ Finset.Ico k n, (alpha G i s : ℝ) / ((n - 1).choose s : ℝ) :=
    (Finset.sum_Ico_consecutive _ hk_pos hkn).symm
  have hpart1 :
      ∑ s ∈ Finset.Ico 1 k, (alpha G i s : ℝ) / ((n - 1).choose s : ℝ) =
        ∑ s ∈ Finset.Ico 1 k, ((n : ℝ) / ((n : ℝ) - s) - 1) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    rw [alpha_of_isMDS_isSystematic hMDS hG hsys i s]
    split_ifs <;> try omega
    have hnat := Nat.choose_succ_right_eq (n - 1) (s - 1)
    rw [Nat.sub_add_cancel hs.1, show n - 1 - (s - 1) = n - s by omega] at hnat
    have hc : ((n - 1).choose s : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : s ≤ n - 1)).ne'
    have hns : (n : ℝ) - s ≠ 0 := by
      have hlt : (s : ℝ) < n := by exact_mod_cast (hs.2.trans_le hkn)
      linarith
    have hcast : ((n - 1).choose s : ℝ) * s =
        ((n - 1).choose (s - 1) : ℝ) * ((n : ℝ) - s) := by
      have h' : ((n - 1).choose s : ℝ) * s =
          ((n - 1).choose (s - 1) : ℝ) * ((n - s : ℕ) : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_sub (hs.2.le.trans hkn)] at h'
    field_simp; linear_combination -hcast
  have hpart2 :
      ∑ s ∈ Finset.Ico k n, (alpha G i s : ℝ) / ((n - 1).choose s : ℝ) =
        ∑ s ∈ Finset.Ico k n, (n : ℝ) / ((n : ℝ) - s) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Ico] at hs
    rw [alpha_of_isMDS_isSystematic hMDS hG hsys i s]
    split_ifs <;> try omega
    have hnat := Nat.choose_mul_succ_eq (n - 1) s
    rw [Nat.sub_add_cancel (NeZero.pos n)] at hnat
    have hc : ((n - 1).choose s : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : s ≤ n - 1)).ne'
    have hns : (n : ℝ) - s ≠ 0 := by
      have hlt : (s : ℝ) < n := by exact_mod_cast hs.2
      linarith
    have hcast : ((n - 1).choose s : ℝ) * n = (n.choose s : ℝ) * ((n : ℝ) - s) := by
      have h' : ((n - 1).choose s : ℝ) * n = (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rwa [Nat.cast_sub hs.2.le] at h'
    field_simp; linear_combination -hcast
  have hsub1 :
      ∑ s ∈ Finset.Ico 1 k, ((n : ℝ) / ((n : ℝ) - s) - 1) =
        (∑ s ∈ Finset.Ico 1 k, (n : ℝ) / ((n : ℝ) - s)) - ((k : ℝ) - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_sub hk_pos, Nat.cast_one]
  have hcomb := Finset.sum_Ico_consecutive (fun s ↦ (n : ℝ) / ((n : ℝ) - s)) hk_pos hkn
  have hhar_prev :
      ∑ s ∈ Finset.Ico 1 n, (n : ℝ) / ((n : ℝ) - s) = (n : ℝ) * (harmonic (n - 1) : ℝ) := by
    rw [show ∑ s ∈ Finset.Ico 1 n, (n : ℝ) / ((n : ℝ) - s) =
        (n : ℝ) * ∑ s ∈ Finset.Ico 1 n, ((n : ℝ) - s)⁻¹ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring,
      ← sum_range_inv_eq_harmonic (n - 1)]
    congr 1
    refine Finset.sum_bij (fun s _ ↦ n - 1 - s)
      (fun s hs ↦ by rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega)
      (fun a ha b hb _ ↦ by rw [Finset.mem_Ico] at ha hb; omega)
      (fun m hm ↦ by
        rw [Finset.mem_range] at hm
        exact ⟨n - 1 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun s hs ↦ by
        rw [Finset.mem_Ico] at hs
        rw [show n - 1 - s + 1 = n - s by omega, Nat.cast_sub (by omega)])
  have hhar_n : (harmonic n : ℝ) = (harmonic (n - 1) : ℝ) + (n : ℝ)⁻¹ := by
    conv_lhs => rw [← Nat.sub_add_cancel (NeZero.pos n), harmonic_succ, Rat.cast_add,
      Rat.cast_inv, Rat.cast_natCast, Nat.sub_add_cancel (NeZero.pos n)]
  rw [hsplit, hpart1, hpart2, hsub1]
  have hsum_all :
      (∑ s ∈ Finset.Ico 1 k, (n : ℝ) / ((n : ℝ) - s)) - ((k : ℝ) - 1) +
          ∑ s ∈ Finset.Ico k n, (n : ℝ) / ((n : ℝ) - s) =
        (n : ℝ) * (harmonic (n - 1) : ℝ) - ((k : ℝ) - 1) := by
    linarith [hcomb, hhar_prev]
  rw [hsum_all, hhar_n]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos n).ne'
  field_simp; ring

/-- Corollary `\ref{cor:mds}`: for every systematic generator matrix `G` of an MDS code of
dimension `k`, `TMax G = k`. -/
theorem TMax_eq_of_isMDS_isSystematic {F : Type*} [Field F] [DecidableEq F] {n k : ℕ}
    [NeZero n] [NeZero k] {C : TauCeti.LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C)
    {G : Matrix (Fin k) (Fin n) F} (hG : C.IsGeneratorMatrix G)
    (hsys : IsSystematic G) :
    TMax G = (k : ℝ) :=
  TMax_eq_of_const fun i ↦ expTau_eq_of_isMDS_isSystematic hMDS hG hsys i

end MDSCorollary

section SecondExpectationFormula

private lemma isProbabilityMeasure_iidUniformMeasure' (ι : Type*) [Finite ι] [Nonempty ι] :
    @IsProbabilityMeasure (ℕ → ι) (sampleMeasSpace ι) (iidUniformMeasure ι) := by
  let _ : MeasurableSpace (ℕ → ι) := sampleMeasSpace ι
  refine ⟨?_⟩
  have h1 : (iidUniformMeasure ι Set.univ).toReal = 1 := by
    rw [← Measure.real_def, ← probEvent_def, probEvent_univ]
  have hne : iidUniformMeasure ι Set.univ ≠ ⊤ := by
    intro htop; rw [htop, ENNReal.toReal_top] at h1; norm_num at h1
  rw [← ENNReal.ofReal_toReal hne, h1, ENNReal.ofReal_one]

private lemma probEvent_compl_eq_one_sub {ι : Type*} [Finite ι] [Nonempty ι]
    {E : Set (ℕ → ι)} (hE : @MeasurableSet (ℕ → ι) (sampleMeasSpace ι) E) :
    probEvent ι Eᶜ = 1 - probEvent ι E := by
  have huniv : @Measure.real (ℕ → ι) (sampleMeasSpace ι) (iidUniformMeasure ι) Set.univ = 1 := by
    rw [← probEvent_def, probEvent_univ]
  let _ : MeasurableSpace (ℕ → ι) := sampleMeasSpace ι
  have _ : IsProbabilityMeasure (iidUniformMeasure ι) :=
    isProbabilityMeasure_iidUniformMeasure' ι
  rw [probEvent_def, probEvent_def, measureReal_compl hE,
    show (iidUniformMeasure ι).real Set.univ = 1 from huniv]

private lemma probEvent_disjoint_range_finset {ι : Type*} [Finite ι] [Nonempty ι]
    (r : ℕ) (T : Finset ι) :
    probEvent ι {ω : ℕ → ι | Disjoint (ω '' Set.Iio r) (T : Set ι)} =
      (((Nat.card ι : ℝ) - T.card) / (Nat.card ι : ℝ)) ^ r := by
  classical
  cases nonempty_fintype ι
  have heq :
      {ω : ℕ → ι | Disjoint (ω '' Set.Iio r) (T : Set ι)} =
        {ω : ℕ → ι | ∀ m : Fin r, ω m.1 ∉ T} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.disjoint_left, Set.mem_image, Set.mem_Iio,
      Finset.mem_coe, forall_exists_index, and_imp]
    exact ⟨fun h m hmT ↦ h m.1 m.2 rfl hmT, fun h _ m hm heq hxT ↦ h ⟨m, hm⟩ (heq ▸ hxT)⟩
  rw [heq, probEvent_eq_card_div_pow r (fun f ↦ ∀ m : Fin r, f m ∉ T)]
  let φ : {f : Fin r → ι // ∀ m : Fin r, f m ∉ T} ≃ (Fin r → {x : ι // x ∉ T}) :=
    { toFun := fun ⟨f, hf⟩ m ↦ ⟨f m, hf m⟩
      invFun := fun g ↦ ⟨fun m ↦ (g m).1, fun m ↦ (g m).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr φ, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    show Fintype.card {x : ι // x ∈ T} = T.card from Fintype.card_coe T, Nat.cast_pow,
    Nat.cast_sub (Finset.card_le_univ T), Nat.card_eq_fintype_card, div_pow]

private lemma probEvent_not_subset_eq {ι : Type*} [Finite ι] [Nonempty ι]
    (r : ℕ) (K : Finset ι) :
    probEvent ι {ω : ℕ → ι | ¬ ((K : Set ι) ⊆ ω '' Set.Iio r)} =
      ∑ T ∈ K.powerset with T.Nonempty,
        (-1 : ℝ) ^ (T.card + 1) * (((Nat.card ι : ℝ) - T.card) / (Nat.card ι : ℝ)) ^ r := by
  classical
  let _ : MeasurableSpace (ℕ → ι) := sampleMeasSpace ι
  have _ : IsProbabilityMeasure (iidUniformMeasure ι) :=
    isProbabilityMeasure_iidUniformMeasure' ι
  let e : Fin K.card ≃ K := (K.equivFin).symm
  let g : (ℕ → ι) → Set ι := fun ω ↦ ω '' Set.Iio r
  let U : Fin K.card → Set ι := fun a ↦ ({(e a).1} : Set ι)
  have hhit : {ω : ℕ → ι | (K : Set ι) ⊆ ω '' Set.Iio r} = Set.hitMissFilter g ∅ U := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_hitMissFilter_iff]
    simp only [Set.disjoint_left, Set.mem_empty_iff_false, not_false_eq_true, implies_true,
      true_and, Set.inter_singleton_nonempty, g, U]
    exact ⟨fun h a ↦ h (Finset.mem_coe.mpr (e a).2), fun h x hx ↦ by
      obtain ⟨a, ha⟩ := e.surjective ⟨x, Finset.mem_coe.mp hx⟩
      simpa [ha] using h a⟩
  have hmeas_miss : ∀ A : Set ι, MeasurableSet {ω : ℕ → ι | Disjoint (g ω) A} := by
    intro A
    have hset : {ω : ℕ → ι | Disjoint (g ω) A} = {ω : ℕ → ι | ∀ m : Fin r, ω m.1 ∉ A} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.disjoint_left, Set.mem_image, Set.mem_Iio,
        forall_exists_index, and_imp, g]
      exact ⟨fun h m hx ↦ h m.1 m.2 rfl hx, fun h _ m hm heq hx ↦ h ⟨m, hm⟩ (heq ▸ hx)⟩
    rw [hset]
    exact measurableSet_prefix_event r (fun f ↦ ∀ m : Fin r, f m ∉ A)
  have hmeas_hit : MeasurableSet {ω : ℕ → ι | (K : Set ι) ⊆ ω '' Set.Iio r} := by
    rw [hhit]
    exact measurableSet_hitMissFilter g Set.univ
      (fun _ _ ↦ hmeas_miss _) trivial (fun _ ↦ trivial)
  rw [show {ω : ℕ → ι | ¬ ((K : Set ι) ⊆ ω '' Set.Iio r)} =
      {ω : ℕ → ι | (K : Set ι) ⊆ ω '' Set.Iio r}ᶜ from rfl,
    probEvent_compl_eq_one_sub hmeas_hit, hhit, probEvent_def,
    measureReal_hitMissFilter_eq_sum_powerset (iidUniformMeasure ι) g Set.univ
      (fun _ _ _ _ ↦ trivial) (fun _ _ ↦ hmeas_miss _) trivial (fun _ ↦ trivial)]
  let emb : Fin K.card ↪ ι := ⟨fun a ↦ (e a).1, fun a b h ↦ e.injective (Subtype.ext h)⟩
  have hemb : ∀ a, emb a = (e a).1 := fun _ ↦ rfl
  have hbij :
      ∑ J ∈ (Finset.univ : Finset (Fin K.card)).powerset,
          (-1 : ℝ) ^ J.card *
            (iidUniformMeasure ι).real {ω | Disjoint (g ω) (∅ ∪ ⋃ a ∈ J, U a)} =
        ∑ T ∈ K.powerset,
          (-1 : ℝ) ^ T.card * (((Nat.card ι : ℝ) - T.card) / (Nat.card ι : ℝ)) ^ r := by
    refine Finset.sum_bij (fun J _ ↦ J.map emb)
      (fun J _ ↦ Finset.mem_powerset.mpr fun x hx ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact (e a).2)
      (fun _ _ _ _ h ↦ Finset.map_injective emb h)
      (fun T hT ↦ by
        rw [Finset.mem_powerset] at hT
        refine ⟨(T.subtype (· ∈ K)).map ⟨fun x ↦ e.symm x, fun _ _ h ↦ e.symm.injective h⟩,
          Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        ext x
        rw [Finset.mem_map]
        refine ⟨?_, fun hxT ↦ ⟨e.symm ⟨x, hT hxT⟩,
          Finset.mem_map.mpr ⟨⟨x, hT hxT⟩, Finset.mem_subtype.mpr hxT, rfl⟩,
          by simp [hemb]⟩⟩
        rintro ⟨a, ha, rfl⟩
        obtain ⟨⟨y, hyK⟩, hyT, hya⟩ := Finset.mem_map.mp ha
        have hya' : e.symm ⟨y, hyK⟩ = a := hya
        rw [hemb, ← hya', Equiv.apply_symm_apply]
        exact Finset.mem_subtype.mp hyT)
      (fun J _ ↦ by
        have hunion : (∅ ∪ ⋃ a ∈ J, U a) = ((J.map emb : Finset ι) : Set ι) := by
          ext x
          simp only [Set.empty_union, Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_map, hemb, U]
          exact ⟨fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, hx.symm⟩, fun ⟨a, ha, hx⟩ ↦ ⟨a, ha, hx.symm⟩⟩
        rw [hunion, ← probEvent_def, probEvent_disjoint_range_finset, Finset.card_map])
  rw [hbij, ← Finset.add_sum_erase K.powerset _ (Finset.mem_powerset.mpr (Finset.empty_subset K))]
  have hzero : (-1 : ℝ) ^ (∅ : Finset ι).card *
      (((Nat.card ι : ℝ) - (∅ : Finset ι).card) / (Nat.card ι : ℝ)) ^ r = 1 := by
    have hn0 : (Nat.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := ι)).ne'
    simp [hn0]
  rw [hzero, show K.powerset.erase ∅ = K.powerset.filter Finset.Nonempty from by
    ext T; simp [Finset.nonempty_iff_ne_empty, and_comm],
    sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [pow_succ (_ : ℝ) T.card]; ring

private lemma tsum_probEvent_not_subset_eq {ι : Type*} [Finite ι] [Nonempty ι] (K : Finset ι) :
    Summable (fun r : ℕ ↦ probEvent ι {ω : ℕ → ι | ¬ ((K : Set ι) ⊆ ω '' Set.Iio r)}) ∧
      ∑' r : ℕ, probEvent ι {ω : ℕ → ι | ¬ ((K : Set ι) ⊆ ω '' Set.Iio r)} =
        (Nat.card ι : ℝ) * (harmonic K.card : ℝ) := by
  classical
  simp_rw [probEvent_not_subset_eq _ K]
  have hterm :
      ∀ T ∈ K.powerset.filter Finset.Nonempty,
        Summable (fun r : ℕ ↦
          (-1 : ℝ) ^ (T.card + 1) * (((Nat.card ι : ℝ) - T.card) / (Nat.card ι : ℝ)) ^ r) ∧
        ∑' r : ℕ, (-1 : ℝ) ^ (T.card + 1) *
            (((Nat.card ι : ℝ) - T.card) / (Nat.card ι : ℝ)) ^ r =
          (-1 : ℝ) ^ (T.card + 1) * (Nat.card ι : ℝ) / T.card := by
    intro T hT
    have hTpos : 0 < T.card := (Finset.mem_filter.mp hT).2.card_pos
    have hTle : T.card ≤ Nat.card ι := by
      cases nonempty_fintype ι; rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ T
    have hq0 : 0 ≤ ((Nat.card ι : ℝ) - T.card) / (Nat.card ι : ℝ) := by
      apply div_nonneg
      · have hle : (T.card : ℝ) ≤ Nat.card ι := by exact_mod_cast hTle
        linarith
      · positivity
    have hq1 : ((Nat.card ι : ℝ) - T.card) / (Nat.card ι : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast Nat.card_pos (α := ι))]
      have hpos : (0 : ℝ) < T.card := by exact_mod_cast hTpos
      linarith
    refine ⟨(summable_geometric_of_lt_one hq0 hq1).mul_left _, ?_⟩
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    have hn0 : (Nat.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := ι)).ne'
    have h1q : 1 - ((Nat.card ι : ℝ) - T.card) / (Nat.card ι : ℝ) =
        (T.card : ℝ) / (Nat.card ι : ℝ) := by field_simp; ring
    rw [h1q, inv_div]; ring
  refine ⟨summable_sum fun T hT ↦ (hterm T hT).1, ?_⟩
  rw [Summable.tsum_finsetSum fun T hT ↦ (hterm T hT).1,
    Finset.sum_congr rfl fun T hT ↦ (hterm T hT).2,
    ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 K.card) (g := Finset.card)
      (fun T hT ↦ by
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        exact Finset.mem_Icc.mpr ⟨hT.2.card_pos, Finset.card_le_card hT.1⟩)]
  have hgrp :
      ∑ k ∈ Finset.Icc 1 K.card,
          ∑ T ∈ (K.powerset.filter Finset.Nonempty) with T.card = k,
            (-1 : ℝ) ^ (T.card + 1) * (Nat.card ι : ℝ) / T.card =
        (Nat.card ι : ℝ) *
          ∑ k ∈ Finset.Icc 1 K.card, (-1 : ℝ) ^ (k + 1) * (K.card.choose k : ℝ) / k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hfilt : (K.powerset.filter Finset.Nonempty).filter (fun T ↦ T.card = k) =
        K.powersetCard k := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨hTK, _⟩, hcard⟩ ↦ ⟨hTK, hcard⟩,
        fun ⟨hTK, hcard⟩ ↦ ⟨⟨hTK, Finset.card_pos.mp (hcard ▸ hk.1)⟩, hcard⟩⟩
    rw [hfilt, Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2],
      Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]; ring
  rw [hgrp, sum_choose_mul_neg_one_pow_div_eq_harmonic]

/-- Second general formula (`\ref{lem:bsj}`), `Finset.range` form: expected recovery time
`expRecoveryTime G v` expressed in terms of `betaVec G v s l` for `0 ≤ l ≤ Nat.card ι`. -/
theorem expRecoveryTime_eq_sum_betaVec_range {F κ ι : Type*} [Semiring F]
    [Finite ι] [Nonempty ι] (G : Matrix κ ι F) {v : κ → F} (hv : v ∈ spanCols G Set.univ) :
    expRecoveryTime G v =
      (Nat.card ι : ℝ) *
        ∑ l ∈ Finset.range (Nat.card ι + 1),
          (harmonic l : ℝ) *
            ∑ s ∈ Finset.Icc 1 (Nat.card (minimalRecoverySets G v)),
              (-1 : ℝ) ^ (s + 1) * (betaVec G v s l : ℝ) := by
  classical
  cases nonempty_fintype ι
  let _ : MeasurableSpace (ℕ → ι) := sampleMeasSpace ι
  have _ : IsProbabilityMeasure (iidUniformMeasure ι) :=
    isProbabilityMeasure_iidUniformMeasure' ι
  let L : ℕ := Nat.card (minimalRecoverySets G v)
  have hLpos : 0 < L := by
    have _ : Nonempty (minimalRecoverySets G v) :=
      (nonempty_minimalRecoverySets_iff.mpr hv).to_subtype
    exact Nat.card_pos
  let _ := (Set.toFinite (minimalRecoverySets G v)).fintype
  let e : Fin L ≃ minimalRecoverySets G v :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).symm
  let R : Fin L → Set ι := fun a ↦ (e a).1
  let Rf : Fin L → Finset ι := fun a ↦ (R a).toFinset
  have hprob_r :
      ∀ r : ℕ, probEvent ι {ω | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTime G v ω} =
        ∑ J ∈ (Finset.univ : Finset (Fin L)).powerset with J.Nonempty,
          (-1 : ℝ) ^ (J.card + 1) * probEvent ι
            {ω : ℕ → ι | ¬ (((J.biUnion Rf : Finset ι) : Set ι) ⊆ ω '' Set.Iio r)} := by
    intro r
    let g : (ℕ → ι) → Set ι := fun ω ↦ (ω '' Set.Iio r)ᶜ
    have hset : {ω : ℕ → ι | ((r + 1 : ℕ) : ℕ∞) ≤ recoveryTime G v ω} =
        Set.hitMissFilter g ∅ R := by
      ext ω
      rw [Set.mem_ofPred_eq, succ_le_recoveryTime_iff,
        isRecoverySet_iff_exists_minimalRecoverySet, Set.mem_hitMissFilter_iff]
      simp only [Set.disjoint_left, Set.mem_empty_iff_false, not_false_eq_true, implies_true,
        true_and, g]
      push Not
      refine ⟨fun h a ↦ ?_, fun h S hS ↦ ?_⟩
      · obtain ⟨x, hxR, hxω⟩ := Set.not_subset.mp (h (R a) (e a).2)
        exact ⟨x, hxω, hxR⟩
      · obtain ⟨a, ha⟩ := e.surjective ⟨S, hS⟩
        obtain ⟨x, hxω, hxR⟩ := h a
        have hRa : R a = S := congrArg Subtype.val ha
        exact Set.not_subset.mpr ⟨x, hRa ▸ hxR, hxω⟩
    have hmeas : ∀ A : Set ι, MeasurableSet {ω : ℕ → ι | Disjoint (g ω) A} := by
      intro A
      have heq : {ω : ℕ → ι | Disjoint (g ω) A} =
          {ω : ℕ → ι | A ⊆ Set.range fun m : Fin r ↦ ω m.1} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.disjoint_compl_left_iff_subset, g]
        have himg : ω '' Set.Iio r = Set.range fun m : Fin r ↦ ω m.1 := by
          ext x; simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
          exact ⟨fun ⟨m, hm, hmx⟩ ↦ ⟨⟨m, hm⟩, hmx⟩, fun ⟨m, hmx⟩ ↦ ⟨m.1, m.2, hmx⟩⟩
        rw [himg]
      rw [heq]; exact measurableSet_prefix_event r (fun f ↦ A ⊆ Set.range f)
    rw [hset, probEvent_def,
      measureReal_hitMissFilter_eq_sum_powerset (iidUniformMeasure ι) g Set.univ
        (fun _ _ _ _ ↦ trivial) (fun _ _ ↦ hmeas _) trivial (fun _ ↦ trivial)]
    have hterm :
        ∀ J ∈ (Finset.univ : Finset (Fin L)).powerset,
          (-1 : ℝ) ^ J.card *
            (iidUniformMeasure ι).real {ω | Disjoint (g ω) (∅ ∪ ⋃ a ∈ J, R a)} =
          (-1 : ℝ) ^ J.card - (-1 : ℝ) ^ J.card * probEvent ι
            {ω : ℕ → ι | ¬ (((J.biUnion Rf : Finset ι) : Set ι) ⊆ ω '' Set.Iio r)} := by
      intro J _
      have hunion : (∅ ∪ ⋃ a ∈ J, R a) = ((J.biUnion Rf : Finset ι) : Set ι) := by
        ext x; simp [Rf]
      have hdisj :
          {ω : ℕ → ι | Disjoint (g ω) ((J.biUnion Rf : Finset ι) : Set ι)} =
            {ω : ℕ → ι | ¬ (((J.biUnion Rf : Finset ι) : Set ι) ⊆ ω '' Set.Iio r)}ᶜ := by
        ext ω; simp [Set.disjoint_compl_left_iff_subset, g]
      have hmeas_not : MeasurableSet
          {ω : ℕ → ι | ¬ (((J.biUnion Rf : Finset ι) : Set ι) ⊆ ω '' Set.Iio r)} := by
        rw [← compl_compl {ω : ℕ → ι | ¬ _}, ← hdisj]; exact (hmeas _).compl
      rw [hunion, hdisj, ← probEvent_def, probEvent_compl_eq_one_sub hmeas_not]; ring
    have hsum0 : ∑ J ∈ (Finset.univ : Finset (Fin L)).powerset, (-1 : ℝ) ^ J.card = 0 := by
      have hz := congrArg (Int.cast : ℤ → ℝ)
        (Finset.sum_powerset_neg_one_pow_card (x := (Finset.univ : Finset (Fin L))))
      have hne : (Finset.univ : Finset (Fin L)) ≠ ∅ :=
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hLpos)).ne_empty
      simpa [hne] using hz
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hsum0, zero_sub,
      ← Finset.sum_neg_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.empty_subset _)),
      show -((-1 : ℝ) ^ (∅ : Finset (Fin L)).card *
        probEvent ι {ω : ℕ → ι | ¬ ((((∅ : Finset (Fin L)).biUnion Rf : Finset ι) : Set ι) ⊆
          ω '' Set.Iio r)}) = 0 by simp,
      zero_add, show (Finset.univ : Finset (Fin L)).powerset.erase ∅ =
        (Finset.univ : Finset (Fin L)).powerset.filter Finset.Nonempty from by
      ext J; simp [Finset.nonempty_iff_ne_empty, and_comm]]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [pow_succ (_ : ℝ) J.card]; ring
  rw [expRecoveryTime_def,
    expRecoveryTimeSubspace_eq_tsum ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)]
  simp_rw [← recoveryTime_def, hprob_r]
  rw [Summable.tsum_finsetSum
    (fun J _ ↦ (tsum_probEvent_not_subset_eq (J.biUnion Rf)).1.mul_left _)]
  have hswap :
      ∑ J ∈ (Finset.univ : Finset (Fin L)).powerset with J.Nonempty,
          ∑' r : ℕ, (-1 : ℝ) ^ (J.card + 1) * probEvent ι
            {ω : ℕ → ι | ¬ (((J.biUnion Rf : Finset ι) : Set ι) ⊆ ω '' Set.Iio r)} =
        (Nat.card ι : ℝ) *
          ∑ J ∈ (Finset.univ : Finset (Fin L)).powerset with J.Nonempty,
            (-1 : ℝ) ^ (J.card + 1) * (harmonic (J.biUnion Rf).card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [tsum_mul_left, (tsum_probEvent_not_subset_eq (J.biUnion Rf)).2]; ring
  rw [hswap]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (Nat.card ι + 1))
    (g := fun J : Finset (Fin L) ↦ (J.biUnion Rf).card)
    (fun J _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      rw [Nat.card_eq_fintype_card]; exact Finset.card_le_univ _)))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 L) (g := Finset.card)
    (fun J hJ ↦ by
      rw [Finset.mem_filter, Finset.mem_filter] at hJ
      exact Finset.mem_Icc.mpr ⟨hJ.1.2.card_pos,
        Finset.card_le_univ J |>.trans_eq (Fintype.card_fin L)⟩),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  let subF :=
    (((Finset.univ : Finset (Fin L)).powerset.filter Finset.Nonempty).filter
      (fun J ↦ (J.biUnion Rf).card = l)).filter (fun J ↦ J.card = s)
  have hconst :
      ∑ J ∈ subF, (-1 : ℝ) ^ (J.card + 1) * (harmonic (J.biUnion Rf).card : ℝ) =
        ∑ _ ∈ subF, (harmonic l : ℝ) * (-1 : ℝ) ^ (s + 1) := by
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    simp only [subF, Finset.mem_filter] at hJ; rw [hJ.2, hJ.1.2]; ring
  have himg_eq : ∀ S ⊆ minimalRecoverySets G v,
      R '' ((Finset.univ.filter fun a ↦ R a ∈ S) : Set (Fin L)) = S := by
    intro S hSsub; ext T
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ha, fun hTS ↦ ?_⟩
    obtain ⟨a, ha⟩ := e.surjective ⟨T, hSsub hTS⟩
    exact ⟨a, by simpa [R, ha] using hTS, congrArg Subtype.val ha⟩
  have hcard_beta : subF.card = betaVec G v s l := by
    rw [betaVec_def, ← Fintype.card_coe subF, Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun ⟨J, hJ⟩ ↦ ⟨R '' (J : Set (Fin L)),
          by rintro _ ⟨a, _, rfl⟩; exact (e a).2,
          by
            simp only [subF, Finset.mem_filter] at hJ
            rw [Set.ncard_image_of_injective _ (fun a b h ↦ e.injective (Subtype.ext h)),
              Set.ncard_coe_finset, hJ.2],
          by
            simp only [subF, Finset.mem_filter] at hJ
            have hu : ⋃₀ (R '' (J : Set (Fin L))) = ((J.biUnion Rf : Finset ι) : Set ι) := by
              ext x; simp [Rf]
            rw [hu, Set.ncard_coe_finset, hJ.1.2]⟩
        invFun := fun ⟨S, hSsub, hScard, hSunion⟩ ↦ ⟨Finset.univ.filter fun a ↦ R a ∈ S, by
          have hcardJ : (Finset.univ.filter fun a ↦ R a ∈ S).card = s := by
            rw [← Set.ncard_coe_finset,
              ← Set.ncard_image_of_injective _ (fun a b h ↦ e.injective (Subtype.ext h)),
              himg_eq S hSsub, hScard]
          have hbu : (((Finset.univ.filter fun a ↦ R a ∈ S).biUnion Rf : Finset ι) : Set ι) =
              ⋃₀ S := by
            ext x
            simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
              true_and, Set.mem_iUnion, Set.mem_toFinset, Set.mem_sUnion, Rf]
            refine ⟨fun ⟨a, ha, hx⟩ ↦ ⟨R a, ha, hx⟩, fun ⟨T, hTS, hxT⟩ ↦ ?_⟩
            obtain ⟨a, ha⟩ := e.surjective ⟨T, hSsub hTS⟩
            exact ⟨a, by simpa [R, ha] using hTS, by simpa [R, ha] using hxT⟩
          simp only [subF, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
          exact ⟨⟨Finset.card_pos.mp (hcardJ.symm ▸ hs.1),
            by rw [← Set.ncard_coe_finset, hbu, hSunion]⟩, hcardJ⟩⟩
        left_inv := fun ⟨J, _⟩ ↦ by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_image, Finset.mem_coe]
          exact ⟨fun ⟨b, hb, hab⟩ ↦ (e.injective (Subtype.ext hab)) ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
        right_inv := fun ⟨S, hSsub, _, _⟩ ↦ Subtype.ext (himg_eq S hSsub) }
  change (∑ J ∈ subF, (-1 : ℝ) ^ (J.card + 1) * (harmonic (J.biUnion Rf).card : ℝ)) = _
  rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard_beta]; ring

/-- Second general formula (`\ref{lem:bsj}`): expected recovery time `expRecoveryTime G v`
expressed in terms of `betaVec G v s l` for `1 ≤ l ≤ Nat.card ι`. -/
theorem expRecoveryTime_eq_sum_betaVec {F κ ι : Type*} [Semiring F]
    [Finite ι] [Nonempty ι] (G : Matrix κ ι F) {v : κ → F} (hv : v ∈ spanCols G Set.univ) :
    expRecoveryTime G v =
      (Nat.card ι : ℝ) *
        ∑ l ∈ Finset.Icc 1 (Nat.card ι),
          (harmonic l : ℝ) *
            ∑ s ∈ Finset.Icc 1 (Nat.card (minimalRecoverySets G v)),
              (-1 : ℝ) ^ (s + 1) * (betaVec G v s l : ℝ) := by
  rw [expRecoveryTime_eq_sum_betaVec_range G hv]
  congr 1
  have hIcc : Finset.Icc 1 (Nat.card ι) = (Finset.range (Nat.card ι + 1)).erase 0 := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
  rw [hIcc, ← Finset.add_sum_erase (Finset.range (Nat.card ι + 1)) _
    (Finset.mem_range.mpr (Nat.succ_pos _))]
  simp [harmonic_zero]

/-- Lemma `\ref{lem:bsj}` for information strand `i`: `expTau G i` expressed in terms of
`beta G i s l`. -/
theorem expTau_eq_sum_beta {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) {i : κ} (hi : stdBasisVec κ F i ∈ spanCols G Set.univ) :
    expTau G i =
      (Nat.card ι : ℝ) *
        ∑ l ∈ Finset.Icc 1 (Nat.card ι),
          (harmonic l : ℝ) *
            ∑ s ∈ Finset.Icc 1 (Nat.card (minimalRecoverySets G (stdBasisVec κ F i))),
              (-1 : ℝ) ^ (s + 1) * (beta G i s l : ℝ) := by
  rw [expTau_def]; simp_rw [beta_def]
  exact expRecoveryTime_eq_sum_betaVec G hi

/-- Analogue of Lemma `\ref{lem:bsj}` for encoded strand `j`: `expTauTilde G j` expressed in
terms of `betaTilde G j s l`. -/
theorem expTauTilde_eq_sum_betaTilde {F κ ι : Type*} [Semiring F] [Finite ι] [Nonempty ι]
    (G : Matrix κ ι F) (j : ι) :
    expTauTilde G j =
      (Nat.card ι : ℝ) *
        ∑ l ∈ Finset.Icc 1 (Nat.card ι),
          (harmonic l : ℝ) *
            ∑ s ∈ Finset.Icc 1 (Nat.card (minimalRecoverySets G (G.col j))),
              (-1 : ℝ) ^ (s + 1) * (betaTilde G j s l : ℝ) := by
  rw [expTauTilde_def]; simp_rw [betaTilde_def]
  exact expRecoveryTime_eq_sum_betaVec G (col_mem_spanCols G (Set.mem_univ j))

end SecondExpectationFormula

end Papers.arxiv_2401_15722
