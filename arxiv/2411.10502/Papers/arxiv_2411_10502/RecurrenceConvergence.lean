module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, "Strategies in a misère
   two-player tree search game", arXiv:2411.10502, https://arxiv.org/abs/2411.10502. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Papers.arxiv_2411_10502.RecurrenceSequences

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Convergence and Rational Certification of the Path Recurrence Constant

Defines the normalized sequence `a_k = (s_k + 2(k + 1)) / (k^2 + 7k + 6)` and the triple spread
`b_k = max {|a_k - a_{k+1}|, |a_{k+1} - a_{k+2}|, |a_k - a_{k+2}|}`, proves Proposition 3.3
(`b_{k-1} ≤ (4 / (k + 1)) b_{k-3}`, factorial/double-factorial decay bounds, and existence of the
limit `a = limitConst`), and certifies `a` to 24 decimal places via exact rational evaluation at
`k = 44`.

## Main declarations

- `aSeqRat`, `aSeq`, `bSeqRat`, `bSeq`: normalized sequence `a_k` and triple spread `b_k`.
- `aSeq_rec`, `aSeq_sub_pred`, `bSeq_antitone`, `abs_aSeq_sub_le_bSeq`, `bSeq_rec`,
  `bSeq_two_mul_le`, `bSeq_two_mul_add_one_le`, `tendsto_bSeq_zero`, `cauchySeq_aSeq`:
  weighted-average recurrence, super-exponential contraction bounds, and Cauchy convergence.
- `limitConst`, `tendsto_aSeq_limitConst`, `exists_tendsto_aSeq`, `abs_limitConst_sub_aSeq_le`,
  `abs_limitConst_sub_aSeq_le_pred`, `limitConst_bounds`, `two_mul_limitConst_approx_ten`,
  `two_mul_limitConst_interval_ten`, `two_mul_limitConst_approx_fifteen`,
  `limitConst_lt_appendix`, `not_two_mul_limitConst_approx_fifteen_appendix`: limit `a` and
  exact rational certifications.

## Source correspondence

Formalizes Proposition 3.3 and the numerical certification of the limiting constant `a` in Ben
Andrews, *Strategies in a misère two-player tree search game* (`arXiv:2411.10502`).

## Formalization Notes

Documents the floating-point rounding drift in the Appendix of `arXiv:2411.10502` (where a 64-bit
IEEE-754 run up to `n = 10^6` produces `a ≈ 0.29944452190971205` and `2a ≈ 0.598889043819424`,
refuted by `limitConst_lt_appendix` and `not_two_mul_limitConst_approx_fifteen_appendix`).
-/

@[expose] public section

namespace Papers.arxiv_2411_10502

open Filter Finset
open scoped Nat Topology

/-! ### 1. Normalized sequence `a_k` and triple spread `b_k` -/

/-- Rational normalized sequence `a_k = (s_k + 2(k + 1)) / (k^2 + 7k + 6)`. -/
def aSeqRat (k : ℕ) : ℚ :=
  (pathWeightedSumRat k + 2 * (k + 1 : ℚ)) / ((k : ℚ) ^ 2 + 7 * k + 6)

/-- Real normalized sequence `a_k = (s_k + 2(k + 1)) / (k^2 + 7k + 6)`. -/
def aSeq (k : ℕ) : ℝ := (aSeqRat k : ℝ)

/-- Rational triple spread `b_k = max {|a_k - a_{k+1}|, |a_{k+1} - a_{k+2}|, |a_k - a_{k+2}|}`. -/
def bSeqRat (k : ℕ) : ℚ :=
  max |aSeqRat k - aSeqRat (k + 1)|
    (max |aSeqRat (k + 1) - aSeqRat (k + 2)| |aSeqRat k - aSeqRat (k + 2)|)

/-- Real triple spread `b_k`. -/
def bSeq (k : ℕ) : ℝ := (bSeqRat k : ℝ)

lemma aSeqRat_def (k : ℕ) :
    aSeqRat k = (pathWeightedSumRat k + 2 * (k + 1 : ℚ)) / ((k : ℚ) ^ 2 + 7 * k + 6) := rfl
lemma aSeq_def (k : ℕ) : aSeq k = (aSeqRat k : ℝ) := rfl
lemma bSeqRat_def (k : ℕ) :
    bSeqRat k = max |aSeqRat k - aSeqRat (k + 1)|
      (max |aSeqRat (k + 1) - aSeqRat (k + 2)| |aSeqRat k - aSeqRat (k + 2)|) := rfl
lemma bSeq_def (k : ℕ) : bSeq k = (bSeqRat k : ℝ) := rfl

/-- Expression for `pathWeightedSumRat m` in terms of `aSeqRat m`. -/
lemma pathWeightedSumRat_eq_aSeqRat (m : ℕ) :
    pathWeightedSumRat m = aSeqRat m * ((m : ℚ) ^ 2 + 7 * m + 6) - 2 * (m + 1 : ℚ) := by
  rw [aSeqRat_def]
  have hpos : (0 : ℚ) < (m : ℚ) ^ 2 + 7 * m + 6 := by positivity
  field_simp
  ring

private lemma aSeqRat_rec {k : ℕ} (hk : 3 ≤ k) :
    aSeqRat k =
      (aSeqRat (k - 1) * k * (k + 5) + 2 * aSeqRat (k - 3) * (k + 3)) /
        ((k + 6) * (k + 1)) := by
  have hs := pathWeightedSumRat_rec hk
  rw [pathWeightedSumRat_eq_aSeqRat k, pathWeightedSumRat_eq_aSeqRat (k - 1),
    pathWeightedSumRat_eq_aSeqRat (k - 3)] at hs
  have hc1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc3 : ((k - 3 : ℕ) : ℚ) = (k : ℚ) - 3 := by rw [Nat.cast_sub hk]; norm_num
  rw [hc1, hc3] at hs
  have hkm2 : (k : ℚ) - 2 ≠ 0 := by
    have h3 : (3 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  have hdiv : (2 / ((k : ℚ) - 2)) *
      (aSeqRat (k - 3) * (((k : ℚ) - 3) ^ 2 + 7 * ((k : ℚ) - 3) + 6) -
        2 * ((k : ℚ) - 3 + 1)) = 2 * (aSeqRat (k - 3) * ((k : ℚ) + 3) - 2) := by
    have hid : aSeqRat (k - 3) * (((k : ℚ) - 3) ^ 2 + 7 * ((k : ℚ) - 3) + 6) -
        2 * ((k : ℚ) - 3 + 1) = ((k : ℚ) - 2) * (aSeqRat (k - 3) * ((k : ℚ) + 3) - 2) := by ring
    rw [hid]
    field_simp
  rw [hdiv] at hs
  have hnum : aSeqRat k * ((k + 6) * (k + 1)) =
      aSeqRat (k - 1) * k * (k + 5) + 2 * aSeqRat (k - 3) * (k + 3) := by linarith
  have hk6 : (k : ℚ) + 6 ≠ 0 := by positivity
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  rw [← hnum]
  field_simp

/-- Real weighted-average recurrence expressing `a_k` in terms of `a_{k-1}` and `a_{k-3}`
for `k ≥ 3`. -/
theorem aSeq_rec {k : ℕ} (hk : 3 ≤ k) :
    aSeq k =
      (aSeq (k - 1) * k * (k + 5) + 2 * aSeq (k - 3) * (k + 3)) / ((k + 6) * (k + 1)) := by
  simp only [aSeq_def]
  exact_mod_cast aSeqRat_rec hk

private lemma aSeqRat_sub_pred {k : ℕ} (hk : 3 ≤ k) :
    aSeqRat k - aSeqRat (k - 1) =
      (-2 * k - 6) * (aSeqRat (k - 1) - aSeqRat (k - 3)) / ((k + 6) * (k + 1)) := by
  rw [aSeqRat_rec hk]
  have hk6 : (k : ℚ) + 6 ≠ 0 := by positivity
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Difference identity `a_k - a_{k-1} = (-2k - 6)(a_{k-1} - a_{k-3}) / ((k + 6)(k + 1))`
for `k ≥ 3`. -/
theorem aSeq_sub_pred {k : ℕ} (hk : 3 ≤ k) :
    aSeq k - aSeq (k - 1) =
      (-2 * k - 6) * (aSeq (k - 1) - aSeq (k - 3)) / ((k + 6) * (k + 1)) := by
  simp only [aSeq_def]
  exact_mod_cast aSeqRat_sub_pred hk

/-- Nonnegativity of `bSeqRat k`. -/
lemma bSeqRat_nonneg (k : ℕ) : 0 ≤ bSeqRat k := by
  rw [bSeqRat_def]
  exact le_max_of_le_left (abs_nonneg _)

private lemma bSeqRat_succ_le (k : ℕ) : bSeqRat (k + 1) ≤ bSeqRat k := by
  have hk3 : 3 ≤ k + 3 := by omega
  have h1 : |aSeqRat (k + 1) - aSeqRat (k + 2)| ≤ bSeqRat k := by
    rw [bSeqRat_def]
    exact le_max_of_le_right (le_max_left _ _)
  have h2 : |aSeqRat (k + 2) - aSeqRat (k + 3)| ≤ bSeqRat k := by
    have h := aSeqRat_sub_pred hk3
    rw [show k + 3 - 1 = k + 2 by rfl, show k + 3 - 3 = k by rfl] at h
    rw [abs_sub_comm, h, abs_div, abs_mul]
    have hcoeff : (2 * (k : ℚ) + 12) / (((k : ℚ) + 9) * ((k : ℚ) + 4)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℚ) k]
    have hnum : |-2 * ((k + 3 : ℕ) : ℚ) - 6| = 2 * (k : ℚ) + 12 := by
      rw [show -2 * ((k + 3 : ℕ) : ℚ) - 6 = -(2 * (k : ℚ) + 12) by push_cast; ring,
        abs_neg, abs_of_nonneg (by positivity)]
    have hden : |(((k + 3 : ℕ) : ℚ) + 6) * (((k + 3 : ℕ) : ℚ) + 1)| =
        ((k : ℚ) + 9) * ((k : ℚ) + 4) := by
      rw [show (((k + 3 : ℕ) : ℚ) + 6) * (((k + 3 : ℕ) : ℚ) + 1) =
        ((k : ℚ) + 9) * ((k : ℚ) + 4) by push_cast; ring, abs_of_nonneg (by positivity)]
    rw [hnum, hden, mul_div_right_comm, abs_sub_comm (aSeqRat (k + 2)) (aSeqRat k)]
    exact (mul_le_mul hcoeff (by rw [bSeqRat_def]; exact le_max_of_le_right (le_max_right _ _))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h3 : |aSeqRat (k + 1) - aSeqRat (k + 3)| ≤ bSeqRat k := by
    have hrec := aSeqRat_rec hk3
    rw [show k + 3 - 1 = k + 2 by rfl, show k + 3 - 3 = k by rfl] at hrec
    set w1 : ℚ := ((k + 3 : ℕ) : ℚ) * (((k + 3 : ℕ) : ℚ) + 5) /
      ((((k + 3 : ℕ) : ℚ) + 6) * (((k + 3 : ℕ) : ℚ) + 1))
    set w2 : ℚ := 2 * (((k + 3 : ℕ) : ℚ) + 3) /
      ((((k + 3 : ℕ) : ℚ) + 6) * (((k + 3 : ℕ) : ℚ) + 1))
    have hw1 : 0 ≤ w1 := by positivity
    have hw2 : 0 ≤ w2 := by positivity
    have hw_sum : w1 + w2 = 1 := by
      dsimp [w1, w2]
      have hden : (((k + 3 : ℕ) : ℚ) + 6) * (((k + 3 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    have hcomb : aSeqRat (k + 1) - aSeqRat (k + 3) =
        w1 * (aSeqRat (k + 1) - aSeqRat (k + 2)) + w2 * (aSeqRat (k + 1) - aSeqRat k) := by
      rw [hrec]
      dsimp [w1, w2]
      have hden : (((k + 3 : ℕ) : ℚ) + 6) * (((k + 3 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    have hle2 : |aSeqRat (k + 1) - aSeqRat k| ≤ bSeqRat k := by
      rw [abs_sub_comm, bSeqRat_def]
      exact le_max_left _ _
    calc |aSeqRat (k + 1) - aSeqRat (k + 3)|
        = |w1 * (aSeqRat (k + 1) - aSeqRat (k + 2)) +
            w2 * (aSeqRat (k + 1) - aSeqRat k)| := by rw [hcomb]
      _ ≤ |w1 * (aSeqRat (k + 1) - aSeqRat (k + 2))| +
            |w2 * (aSeqRat (k + 1) - aSeqRat k)| := abs_add_le _ _
      _ = w1 * |aSeqRat (k + 1) - aSeqRat (k + 2)| +
            w2 * |aSeqRat (k + 1) - aSeqRat k| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2]
      _ ≤ w1 * bSeqRat k + w2 * bSeqRat k :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hw1) (mul_le_mul_of_nonneg_left hle2 hw2)
      _ = bSeqRat k := by rw [← add_mul, hw_sum, one_mul]
  rw [bSeqRat_def]
  exact max_le h1 (max_le h2 h3)

/-- The triple spread sequence `(b_k)` is monotonically nonincreasing. -/
theorem bSeq_antitone : Antitone bSeq := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  simp only [bSeq_def]
  exact_mod_cast bSeqRat_succ_le k

private lemma max_sub_min_le (x y z : ℝ) :
    max x (max y z) - min x (min y z) ≤ max |x - y| (max |y - z| |x - z|) := by
  have h1 : |x - y| ≤ max |x - y| (max |y - z| |x - z|) := le_max_left _ _
  have h2 : |y - z| ≤ max |x - y| (max |y - z| |x - z|) := le_max_of_le_right (le_max_left _ _)
  have h3 : |x - z| ≤ max |x - y| (max |y - z| |x - z|) := le_max_of_le_right (le_max_right _ _)
  generalize max |x - y| (max |y - z| |x - z|) = b at h1 h2 h3 ⊢
  obtain ⟨hxy, hyx⟩ := abs_sub_le_iff.mp h1
  obtain ⟨hyz, hzy⟩ := abs_sub_le_iff.mp h2
  obtain ⟨hxz, hzx⟩ := abs_sub_le_iff.mp h3
  rw [sub_le_iff_le_add, add_min, add_min]
  refine max_le (le_min (by linarith) (le_min (by linarith) (by linarith)))
    (max_le (le_min (by linarith) (le_min (by linarith) (by linarith)))
      (le_min (by linarith) (le_min (by linarith) (by linarith))))

/-- All future values `a_i` for `i ≥ k` lie within `b_k` of `a_k`. -/
theorem abs_aSeq_sub_le_bSeq {k i : ℕ} (hki : k ≤ i) : |aSeq i - aSeq k| ≤ bSeq k := by
  let m : ℝ := min (aSeq k) (min (aSeq (k + 1)) (aSeq (k + 2)))
  let M : ℝ := max (aSeq k) (max (aSeq (k + 1)) (aSeq (k + 2)))
  have hmem : ∀ j : ℕ, k ≤ j → m ≤ aSeq j ∧ aSeq j ≤ M := by
    intro j hkj
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases lt_or_ge j (k + 3) with hlt | hge
      · rcases (by omega : j = k ∨ j = k + 1 ∨ j = k + 2) with rfl | rfl | rfl
        · exact ⟨min_le_left _ _, le_max_left _ _⟩
        · exact ⟨min_le_of_right_le (min_le_left _ _), le_max_of_le_right (le_max_left _ _)⟩
        · exact ⟨min_le_of_right_le (min_le_right _ _), le_max_of_le_right (le_max_right _ _)⟩
      · have ih1 := ih (j - 1) (by omega) (by omega)
        have ih3 := ih (j - 3) (by omega) (by omega)
        set w1 : ℝ := (j : ℝ) * ((j : ℝ) + 5) / (((j : ℝ) + 6) * ((j : ℝ) + 1))
        set w2 : ℝ := 2 * ((j : ℝ) + 3) / (((j : ℝ) + 6) * ((j : ℝ) + 1))
        have hw1 : 0 ≤ w1 := by positivity
        have hw2 : 0 ≤ w2 := by positivity
        have hw_sum : w1 + w2 = 1 := by
          dsimp [w1, w2]
          have hden : ((j : ℝ) + 6) * ((j : ℝ) + 1) ≠ 0 := by positivity
          field_simp
          ring
        rw [show aSeq j = w1 * aSeq (j - 1) + w2 * aSeq (j - 3) by
          rw [aSeq_rec (by omega)]; dsimp [w1, w2]; ring]
        refine ⟨?_, ?_⟩
        · calc m = w1 * m + w2 * m := by rw [← add_mul, hw_sum, one_mul]
            _ ≤ w1 * aSeq (j - 1) + w2 * aSeq (j - 3) :=
              add_le_add (mul_le_mul_of_nonneg_left ih1.1 hw1)
                (mul_le_mul_of_nonneg_left ih3.1 hw2)
        · calc w1 * aSeq (j - 1) + w2 * aSeq (j - 3) ≤ w1 * M + w2 * M :=
              add_le_add (mul_le_mul_of_nonneg_left ih1.2 hw1)
                (mul_le_mul_of_nonneg_left ih3.2 hw2)
            _ = M := by rw [← add_mul, hw_sum, one_mul]
  have hik : m ≤ aSeq i ∧ aSeq i ≤ M := hmem i hki
  have hkk : m ≤ aSeq k ∧ aSeq k ≤ M := hmem k le_rfl
  have habs : |aSeq i - aSeq k| ≤ M - m := abs_le.mpr ⟨by linarith [hik.1, hkk.2],
    by linarith [hik.2, hkk.1]⟩
  refine habs.trans ?_
  rw [bSeq_def, bSeqRat_def]
  push_cast [aSeq_def]
  exact max_sub_min_le (aSeq k) (aSeq (k + 1)) (aSeq (k + 2))

private lemma abs_aSeq_sub_pred_le {m : ℕ} (hm : 3 ≤ m) :
    |aSeq m - aSeq (m - 1)| ≤
      ((2 * (m : ℝ) + 6) / (((m : ℝ) + 6) * ((m : ℝ) + 1))) * bSeq (m - 3) := by
  rw [aSeq_sub_pred hm, abs_div, abs_mul]
  have hnum : |-2 * (m : ℝ) - 6| = 2 * (m : ℝ) + 6 := by
    rw [show -2 * (m : ℝ) - 6 = -(2 * (m : ℝ) + 6) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  have hden : |((m : ℝ) + 6) * ((m : ℝ) + 1)| = ((m : ℝ) + 6) * ((m : ℝ) + 1) :=
    abs_of_nonneg (by positivity)
  rw [hnum, hden, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (abs_aSeq_sub_le_bSeq (by omega : m - 3 ≤ m - 1)) (by positivity)

/-- Two-step contraction inequality `b_{k-1} ≤ (4 / (k + 1)) * b_{k-3}` for `k ≥ 3`. -/
theorem bSeq_rec {k : ℕ} (hk : 3 ≤ k) :
    bSeq (k - 1) ≤ (4 / ((k : ℝ) + 1)) * bSeq (k - 3) := by
  have hb_nn : 0 ≤ bSeq (k - 3) := by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg (k - 3)
  set c1 : ℝ := (2 * (k : ℝ) + 6) / (((k : ℝ) + 6) * ((k : ℝ) + 1))
  set c2 : ℝ := (2 * (k : ℝ) + 8) / (((k : ℝ) + 7) * ((k : ℝ) + 2))
  have hc1_nn : 0 ≤ c1 := by positivity
  have hc2_nn : 0 ≤ c2 := by positivity
  have hd1 : |aSeq (k - 1) - aSeq ((k - 1) + 1)| ≤ c1 * bSeq (k - 3) := by
    have h := abs_aSeq_sub_pred_le hk
    rw [abs_sub_comm] at h
    rwa [show (k - 1) + 1 = k by omega]
  have hd2 : |aSeq ((k - 1) + 1) - aSeq ((k - 1) + 2)| ≤ c2 * bSeq (k - 3) := by
    have h := abs_aSeq_sub_pred_le (by omega : 3 ≤ k + 1)
    rw [show k + 1 - 1 = k by rfl, show k + 1 - 3 = k - 2 by omega, abs_sub_comm] at h
    have h' : |aSeq k - aSeq (k + 1)| ≤ c2 * bSeq (k - 2) := by
      convert h using 2
      dsimp [c2]
      push_cast
      ring
    have h'' := h'.trans (mul_le_mul_of_nonneg_left
      (bSeq_antitone (by omega : k - 3 ≤ k - 2)) hc2_nn)
    rwa [show (k - 1) + 1 = k by omega, show (k - 1) + 2 = k + 1 by omega]
  have hd3 : |aSeq (k - 1) - aSeq ((k - 1) + 2)| ≤ (c1 + c2) * bSeq (k - 3) := by
    have htri := abs_sub_le (aSeq (k - 1)) (aSeq ((k - 1) + 1)) (aSeq ((k - 1) + 2))
    linarith
  have hc1_le : c1 * bSeq (k - 3) ≤ (c1 + c2) * bSeq (k - 3) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc2_nn) hb_nn
  have hc2_le : c2 * bSeq (k - 3) ≤ (c1 + c2) * bSeq (k - 3) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc1_nn) hb_nn
  have hb_le : bSeq (k - 1) ≤ (c1 + c2) * bSeq (k - 3) := by
    rw [bSeq_def, bSeqRat_def]
    push_cast [aSeq_def]
    exact max_le (hd1.trans hc1_le) (max_le (hd2.trans hc2_le) hd3)
  have hpoly : c1 + c2 ≤ 4 / ((k : ℝ) + 1) := by
    dsimp [c1, c2]
    have hden1 : (0 : ℝ) < ((k : ℝ) + 6) * ((k : ℝ) + 1) := by positivity
    have hden2 : (0 : ℝ) < ((k : ℝ) + 7) * ((k : ℝ) + 2) := by positivity
    rw [div_add_div _ _ hden1.ne' hden2.ne', div_le_div_iff₀ (by positivity) (by positivity),
      ← sub_nonneg]
    ring_nf
    positivity
  exact hb_le.trans (mul_le_mul_of_nonneg_right hpoly hb_nn)

/-- Evaluation of `aSeq k` from `pathWeightedSum k`. -/
lemma aSeq_eq_of_sum {k : ℕ} {s : ℝ} (hs : pathWeightedSum k = s) :
    aSeq k = (s + 2 * ((k : ℝ) + 1)) / ((k : ℝ) ^ 2 + 7 * k + 6) := by
  rw [aSeq_def, aSeqRat_def, ← hs, pathWeightedSum_def]
  push_cast
  rfl

/-- Evaluation of `bSeq k` from three consecutive values of `aSeq`. -/
lemma bSeq_eq_of_a {k : ℕ} {a0 a1 a2 : ℝ}
    (h0 : aSeq k = a0) (h1 : aSeq (k + 1) = a1) (h2 : aSeq (k + 2) = a2) :
    bSeq k = max |a0 - a1| (max |a1 - a2| |a0 - a2|) := by
  rw [bSeq_def, bSeqRat_def, ← h0, ← h1, ← h2]
  push_cast [aSeq_def]
  rfl

lemma bSeq_0_val : bSeq 0 = 1 / 21 := by
  have hs0 : pathWeightedSum 0 = 0 := by rw [pathWeightedSum_eq_sum]; simp
  have hb0 := bSeq_eq_of_a (aSeq_eq_of_sum hs0) (aSeq_eq_of_sum pathWeightedSum_one)
    (aSeq_eq_of_sum pathWeightedSum_two)
  norm_num at hb0
  exact hb0

lemma bSeq_1_val : bSeq 1 = 5 / 252 := by
  have hb1 := bSeq_eq_of_a (aSeq_eq_of_sum pathWeightedSum_one)
    (aSeq_eq_of_sum pathWeightedSum_two) (aSeq_eq_of_sum pathWeightedSum_three)
  norm_num at hb1
  exact hb1

lemma bSeq_2_val : bSeq 2 = 1 / 72 := by
  have hs4 : pathWeightedSum 4 = 5 := by
    rw [pathWeightedSum_succ, pathWeightedSum_three, pathFirstSeq_of_two_le (by omega),
      pathSecondSeq_two]
    norm_num
  have hb2 := bSeq_eq_of_a (aSeq_eq_of_sum pathWeightedSum_two)
    (aSeq_eq_of_sum pathWeightedSum_three) (aSeq_eq_of_sum hs4)
  norm_num at hb2
  exact hb2

/-- Closed-form factorial upper bound `b_{2l} ≤ 2^l / (21 * (l + 1)!)`. -/
theorem bSeq_two_mul_le (l : ℕ) :
    bSeq (2 * l) ≤ (2 : ℝ) ^ l / (21 * ((l + 1)! : ℝ)) := by
  induction l with
  | zero => rw [mul_zero, bSeq_0_val]; norm_num
  | succ l ih =>
    have hrec := bSeq_rec (by omega : 3 ≤ 2 * l + 3)
    rw [show 2 * l + 3 - 1 = 2 * (l + 1) by omega,
      show 2 * l + 3 - 3 = 2 * l by omega] at hrec
    refine (hrec.trans (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq ?_
    have hfac : (((l + 1 + 1)! : ℕ) : ℝ) = ((l : ℝ) + 2) * ((l + 1)! : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac, pow_succ]
    have hden : (l : ℝ) + 2 ≠ 0 := by positivity
    have hfac_ne : ((l + 1)! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Closed-form double-factorial upper bound `b_{2m + 1} ≤ ((15 / 252) * 4^m) / (2m + 3)‼`. -/
theorem bSeq_two_mul_add_one_le (m : ℕ) :
    bSeq (2 * m + 1) ≤ ((15 / 252 : ℝ) * (4 : ℝ) ^ m) / (((2 * m + 3)‼ : ℕ) : ℝ) := by
  induction m with
  | zero => rw [mul_zero, zero_add, bSeq_1_val]; norm_num
  | succ m ih =>
    have hrec := bSeq_rec (by omega : 3 ≤ 2 * m + 4)
    rw [show 2 * m + 4 - 1 = 2 * (m + 1) + 1 by omega,
      show 2 * m + 4 - 3 = 2 * m + 1 by omega] at hrec
    refine (hrec.trans (mul_le_mul_of_nonneg_left ih (by positivity))).trans_eq ?_
    have hdf : (((2 * (m + 1) + 3)‼ : ℕ) : ℝ) =
        (2 * (m : ℝ) + 5) * (((2 * m + 3)‼ : ℕ) : ℝ) := by
      rw [show 2 * (m + 1) + 3 = (2 * m + 3) + 2 by omega, Nat.doubleFactorial_add_two]
      push_cast
      ring
    rw [hdf, pow_succ]
    have hden_ne : 2 * (m : ℝ) + 5 ≠ 0 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    have hdf_ne : (((2 * m + 3)‼ : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.doubleFactorial_pos (2 * m + 3)).ne'
    push_cast
    field_simp
    ring

/-! ### 2. Convergence of `(a_k)` and rational certification of `limitConst` -/

private lemma tendsto_sq_mul_bSeq_zero_shift (k₀ : ℕ) (hk₀ : 16 ≤ k₀) :
    Filter.Tendsto (fun m : ℕ ↦ ((k₀ + 2 * m : ℕ) : ℝ) ^ 2 * bSeq (k₀ + 2 * m))
      Filter.atTop (nhds 0) := by
  let u : ℕ → ℝ := fun m ↦ ((k₀ + 2 * m : ℕ) : ℝ) ^ 2 * bSeq (k₀ + 2 * m)
  have hu_nn : ∀ m, 0 ≤ u m := fun m ↦ by
    dsimp [u, bSeq]
    exact mul_nonneg (sq_nonneg _) (by exact_mod_cast bSeqRat_nonneg (k₀ + 2 * m))
  have hu_step : ∀ m, u (m + 1) ≤ (2 / 5 : ℝ) * u m := by
    intro m
    dsimp [u]
    have hm_ge : 16 ≤ k₀ + 2 * m := le_trans hk₀ (Nat.le_add_right _ _)
    have hrec := bSeq_rec (by omega : 3 ≤ k₀ + 2 * m + 3)
    rw [show k₀ + 2 * m + 3 - 1 = k₀ + 2 * (m + 1) by omega,
      show k₀ + 2 * m + 3 - 3 = k₀ + 2 * m by omega] at hrec
    have h1 : (4 / (((k₀ + 2 * m + 3 : ℕ) : ℝ) + 1)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (by omega : 4 * 5 ≤ 1 * ((k₀ + 2 * m + 3) + 1))
    have hb_step : bSeq (k₀ + 2 * (m + 1)) ≤ (1 / 5 : ℝ) * bSeq (k₀ + 2 * m) :=
      hrec.trans (mul_le_mul_of_nonneg_right h1 (by
        rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg (k₀ + 2 * m)))
    have hsq : ((k₀ + 2 * (m + 1) : ℕ) : ℝ) ^ 2 ≤ 2 * ((k₀ + 2 * m : ℕ) : ℝ) ^ 2 := by
      have hm16 : (16 : ℝ) ≤ ((k₀ + 2 * m : ℕ) : ℝ) := by exact_mod_cast hm_ge
      rw [show ((k₀ + 2 * (m + 1) : ℕ) : ℝ) = ((k₀ + 2 * m : ℕ) : ℝ) + 2 by push_cast; ring]
      nlinarith
    calc ((k₀ + 2 * (m + 1) : ℕ) : ℝ) ^ 2 * bSeq (k₀ + 2 * (m + 1))
        ≤ (2 * ((k₀ + 2 * m : ℕ) : ℝ) ^ 2) * ((1 / 5 : ℝ) * bSeq (k₀ + 2 * m)) :=
          mul_le_mul hsq hb_step (by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg _) (by positivity)
      _ = (2 / 5 : ℝ) * (((k₀ + 2 * m : ℕ) : ℝ) ^ 2 * bSeq (k₀ + 2 * m)) := by ring
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (2 / 5 : ℝ) ^ m * u 0) Filter.atTop (nhds 0) := by
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 5 : ℝ))
        (by norm_num) (by norm_num)).mul tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall hu_nn)
    (Eventually.of_forall fun m ↦ le_geom (by norm_num) m fun k _ ↦ hu_step k)

/-- Convergence of `n^2 * b_n` to `0`. -/
lemma tendsto_sq_mul_bSeq_zero :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * bSeq n) Filter.atTop (nhds 0) := by
  have heven := tendsto_sq_mul_bSeq_zero_shift 16 (by omega)
  have hodd := tendsto_sq_mul_bSeq_zero_shift 17 (by omega)
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨M1, hM1⟩ := heven ε hε
  obtain ⟨M2, hM2⟩ := hodd ε hε
  refine ⟨16 + 2 * max M1 M2, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd (n - 16) with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show n = 16 + 2 * m by omega]; exact hM1 m (by omega)
  · rw [show n = 17 + 2 * m by omega]; exact hM2 m (by omega)

/-- The spread sequence `(b_k)` converges to `0`. -/
theorem tendsto_bSeq_zero : Filter.Tendsto bSeq Filter.atTop (nhds 0) := by
  have hnn : ∀ n : ℕ, 0 ≤ bSeq n := fun n ↦ by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg n
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_sq_mul_bSeq_zero
    (Eventually.of_forall hnn) (eventually_atTop.mpr ⟨1, fun n hn ↦
      le_mul_of_one_le_left (hnn n) (one_le_pow₀ (by exact_mod_cast hn))⟩)

/-- The sequence `(a_k)` is Cauchy. -/
theorem cauchySeq_aSeq : CauchySeq aSeq := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_bSeq_zero ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [Real.dist_eq]
  rcases le_total m n with hmn | hnm
  · have hb : bSeq m < ε := by
      have h := hN m hm
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg m)] at h
    rw [abs_sub_comm]
    exact (abs_aSeq_sub_le_bSeq hmn).trans_lt hb
  · have hb : bSeq n < ε := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg n)] at h
    exact (abs_aSeq_sub_le_bSeq hnm).trans_lt hb

/-- Limiting constant `a = lim_{k → ∞} a_k`. -/
noncomputable def limitConst : ℝ := limUnder Filter.atTop aSeq

/-- The sequence `(a_k)` converges to `limitConst`. -/
theorem tendsto_aSeq_limitConst : Filter.Tendsto aSeq Filter.atTop (nhds limitConst) :=
  cauchySeq_aSeq.tendsto_limUnder

/-- A finite real limit exists for the sequence `(a_k)`. -/
theorem exists_tendsto_aSeq : ∃ a : ℝ, Filter.Tendsto aSeq Filter.atTop (nhds a) :=
  ⟨limitConst, tendsto_aSeq_limitConst⟩

/-- Quantitative approximation bound `|a - a_k| ≤ b_k` for all `k`. -/
theorem abs_limitConst_sub_aSeq_le (k : ℕ) : |limitConst - aSeq k| ≤ bSeq k := by
  have hmem := Metric.isClosed_closedBall.mem_of_tendsto tendsto_aSeq_limitConst
    (eventually_atTop.mpr ⟨k, fun i hi ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq]; exact abs_aSeq_sub_le_bSeq hi⟩)
  rwa [Metric.mem_closedBall, Real.dist_eq] at hmem

/-- Improved approximation bound `|a - a_k| ≤ b_{k-1}` for `k ≥ 1`. -/
theorem abs_limitConst_sub_aSeq_le_pred {k : ℕ} (hk : 1 ≤ k) :
    |limitConst - aSeq k| ≤ bSeq (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  simpa using (abs_limitConst_sub_aSeq_le (m + 1)).trans (bSeq_antitone (Nat.le_succ m))

/-- Exact 24-decimal-place bracketing interval for `limitConst`. -/
theorem limitConst_bounds :
    (0.299444521909711417123228 : ℝ) < limitConst ∧
      limitConst < (0.299444521909711417123229 : ℝ) := by
  have ha43 := aSeq_eq_of_sum (pathWeightedSum_of_pairEq 43
    122683352539626596878812656545759811412528623
    220019416895661236389226335021977600000000 (by decide) (by rw [st43_eq]; rfl))
  have ha44 := aSeq_eq_of_sum (pathWeightedSum_of_pairEq 44
    78217751133574024507105139535069854875930406827
    133991824889457692961038838028384358400000000 (by decide) (by rw [st44_eq]; rfl))
  have ha45 := aSeq_eq_of_sum (pathWeightedSum_of_pairEq 45
    636645833968386260651879261662453365842444267
    1042832302307091547027089599134937088000000 (by decide) (by rw [st45_eq]; rfl))
  have hb43 := bSeq_eq_of_a ha43 ha44 ha45
  have hlo : (0.299444521909711417123228 : ℝ) < aSeq 44 - bSeq 43 := by rw [ha44, hb43]; norm_num
  have hhi : aSeq 44 + bSeq 43 < (0.299444521909711417123229 : ℝ) := by rw [ha44, hb43]; norm_num
  have herr := abs_le.mp (abs_limitConst_sub_aSeq_le_pred (by omega : 1 ≤ 44))
  constructor <;> linarith

/-- Certification of `2 * limitConst ≈ 0.5988890438` to ten decimal places. -/
theorem two_mul_limitConst_approx_ten : |2 * limitConst - (0.5988890438 : ℝ)| < 5e-11 := by
  have hb := limitConst_bounds
  rw [abs_lt]
  constructor <;> linarith

/-- Narrow ten-decimal-place interval for `2 * limitConst`. -/
theorem two_mul_limitConst_interval_ten :
    (0.59888904375 : ℝ) < 2 * limitConst ∧ 2 * limitConst < (0.59888904385 : ℝ) := by
  have hb := limitConst_bounds
  constructor <;> linarith

/-- Certification of `2 * limitConst ≈ 0.598889043819423` to fifteen decimal places. -/
theorem two_mul_limitConst_approx_fifteen :
    |2 * limitConst - (0.598889043819423 : ℝ)| < 5e-16 := by
  have hb := limitConst_bounds
  rw [abs_lt]
  constructor <;> linarith

/-- Refutation of the appendix floating-point lower bound `0.299444521909712 < limitConst`. -/
theorem limitConst_lt_appendix : limitConst < (0.299444521909712 : ℝ) := by
  linarith [limitConst_bounds.2]

/-- Refutation of the appendix floating-point 15-decimal approximation `0.598889043819424` for
`2 * limitConst`. -/
theorem not_two_mul_limitConst_approx_fifteen_appendix :
    ¬ (|2 * limitConst - (0.598889043819424 : ℝ)| < 5e-16) := by
  have hb := limitConst_bounds
  rw [abs_lt]
  push Not
  intro _
  linarith

end Papers.arxiv_2411_10502
