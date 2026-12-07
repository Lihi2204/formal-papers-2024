module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Maria Montanucci, Ferdinando
   Zullo, "The Geometry of Codes for Random Access in DNA Storage", arXiv:2411.08924 (v2),
   https://arxiv.org/abs/2411.08924v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2411_08924.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Rate-$1/2$ Pascal Reduction, Chu-Vandermonde Ratios, and Appendix A Asymptotics

This module establishes the Pascal-identity reduction (both on $\mathbb{N}$ and on the guarded
combinatorial binomial `chooseSub`), the Chu-Vandermonde convolution and exact evaluation of
$\sum_{s=\ell}^{N-\ell} \binom{N - 2\ell}{s - \ell} / \binom{N}{s}$, the ten asymptotic estimates
of Claim B proved in Appendix A, and the resulting rational
constants for Section 5 of Anina Gruica, Maria Montanucci, and Ferdinando Zullo, *The Geometry of
Codes for Random Access in DNA Storage* (`arXiv:2411.08924v2`).

## Main declarations

* `Papers.arxiv_2411_08924.rateHalf_pascal_reduction`,
  `Papers.arxiv_2411_08924.rateHalf_chooseSub_pascal_reduction`: Pascal recurrence reduction
  inequality for $\beta_N(\mathcal{G}_k, s) - \beta_F(\mathcal{G}_k, s)$.
* `Papers.arxiv_2411_08924.sum_choose_mul_choose_sub`,
  `Papers.arxiv_2411_08924.choose_two_mul_mul_choose_sub`,
  `Papers.arxiv_2411_08924.sum_choose_sub_div_choose`,
  `Papers.arxiv_2411_08924.tendsto_one_div_mul_sum_choose_ratio`: Chu-Vandermonde convolution,
  triple binomial product identity, exact closed-form ratio sum, and general asymptotic limit
  $2 / ((2(j + 2) + 1) \binom{2(j + 2)}{j + 2})$.
* `Papers.arxiv_2411_08924.tendsto_claim_est_zero` ..
  `Papers.arxiv_2411_08924.tendsto_claim_est_nine`,
  `Papers.arxiv_2411_08924.isEquivalent_claim_est_zero` ..
  `Papers.arxiv_2411_08924.isEquivalent_claim_est_nine`: the ten asymptotic evaluations of
  Claim B / Appendix A.
* `Papers.arxiv_2411_08924.rateHalf_weighted_constants_sum`,
  `Papers.arxiv_2411_08924.rateHalf_upper_bound_const_eq`,
  `Papers.arxiv_2411_08924.rateHalf_upper_bound_const_lt`: exact rational identities
  $\sum_{j=0}^9 (j + 1) c_j = 4045443 / 37182145$ and
  $1 - 4045443 / (2 \cdot 37182145) = 70318847 / 74364290 < 0.9456$.

## Source correspondence

* Section 5: Pascal reduction in proof of Theorem 5.8 (`\label{thm:bb}`,
  `main.tex:1139-1146`), Claim B (`\label{cl:est}`, `main.tex:1156-1167`), weighted constant sum
  (`main.tex:1192-1194`), Corollary 5.9 constant (`\label{cor:proof}`, `main.tex:1211-1216`).
* Appendix A: Proof of Claim B (`main.tex:1299-1532`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_08924

private lemma tendsto_linear_div_linear (a b c d : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun x : ℕ ↦ (a * (x : ℝ) + b) / (c * (x : ℝ) + d))
      Filter.atTop (nhds (a / c)) := by
  have hatTop : Filter.Tendsto (fun x : ℕ ↦ c * (x : ℝ) + d) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop d
      (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)
  have hcomb :
      Filter.Tendsto (fun x : ℕ ↦ a / c + (b - a * d / c) * (c * (x : ℝ) + d)⁻¹)
        Filter.atTop (nhds (a / c + (b - a * d / c) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hatTop))
  rw [mul_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hatTop.eventually_gt_atTop 0] with x hx
  have hne : c * (x : ℝ) + d ≠ 0 := hx.ne'
  have hcne : c ≠ 0 := hc.ne'
  field_simp; ring

private lemma choose_sub_five_le_pascal (k s j : ℕ) (hj : j < s - 3) :
    (Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℤ) ≤
      (Nat.choose (2 * k - 2 * j - 7) (s - j - 2) : ℤ) +
        2 * (Nat.choose (2 * k - 2 * j - 7) (s - j - 3) : ℤ) +
        (Nat.choose (2 * k - 2 * j - 7) (s - j - 4) : ℤ) := by
  by_cases h7 : 7 ≤ 2 * k - 2 * j
  · have hm1 : 2 * k - 2 * j - 5 = (2 * k - 2 * j - 7) + 1 + 1 := by omega
    have hr1 : s - j - 2 = (s - j - 4) + 1 + 1 := by omega
    have hr2 : s - j - 3 = (s - j - 4) + 1 := by omega
    have hnat :
        Nat.choose (2 * k - 2 * j - 5) (s - j - 2) =
          Nat.choose (2 * k - 2 * j - 7) (s - j - 2) +
            2 * Nat.choose (2 * k - 2 * j - 7) (s - j - 3) +
            Nat.choose (2 * k - 2 * j - 7) (s - j - 4) := by
      rw [hm1, hr1, hr2, Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_succ_succ]; ring
    exact_mod_cast hnat.le
  · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * k - 2 * j - 5 < s - j - 2)]
    positivity

/-- Pascal reduction inequality on `Nat.choose` for $k \ge 4$. -/
theorem rateHalf_pascal_reduction (k s : ℕ) (hk : 4 ≤ k) :
    (Nat.choose (2 * k - 3) s : ℤ) +
      (∑ j ∈ Finset.range s, (Nat.choose (2 * k - 2 * j - 5) (s - j - 1) : ℤ)) +
      (∑ j ∈ Finset.range (s - 1), (Nat.choose (2 * k - 2 * j - 7) (s - j - 2) : ℤ)) +
      2 * (∑ j ∈ Finset.range (s - 2), (Nat.choose (2 * k - 2 * j - 7) (s - j - 3) : ℤ)) +
      (∑ j ∈ Finset.range (s - 3), (Nat.choose (2 * k - 2 * j - 7) (s - j - 4) : ℤ)) -
      (∑ j ∈ Finset.range (s + 1), (Nat.choose (2 * k - 2 * j - 3) (s - j) : ℤ)) -
      (if s = k - 1 then 1 else 0) ≥
    ∑ j ∈ Finset.range (s - 3), (Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℤ) := by
  have hcancel :
      (∑ j ∈ Finset.range (s + 1), (Nat.choose (2 * k - 2 * j - 3) (s - j) : ℤ)) =
        (Nat.choose (2 * k - 3) s : ℤ) +
          ∑ j ∈ Finset.range s, (Nat.choose (2 * k - 2 * j - 5) (s - j - 1) : ℤ) := by
    rw [Finset.sum_range_succ', add_comm]
    simp only [Nat.mul_zero, Nat.sub_zero, add_right_inj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : 2 * k - 2 * (j + 1) - 3 = 2 * k - 2 * j - 5 := by omega
    have h2 : s - (j + 1) = s - j - 1 := by omega
    rw [h1, h2]
  have hpascal :
      ∑ j ∈ Finset.range (s - 3), (Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℤ) ≤
        (∑ j ∈ Finset.range (s - 3), (Nat.choose (2 * k - 2 * j - 7) (s - j - 2) : ℤ)) +
          2 * (∑ j ∈ Finset.range (s - 3), (Nat.choose (2 * k - 2 * j - 7) (s - j - 3) : ℤ)) +
          (∑ j ∈ Finset.range (s - 3), (Nat.choose (2 * k - 2 * j - 7) (s - j - 4) : ℤ)) := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
      Finset.sum_le_sum fun j hj ↦ choose_sub_five_le_pascal k s j (Finset.mem_range.mp hj)
  have hmono1 :
      ∑ j ∈ Finset.range (s - 3), (Nat.choose (2 * k - 2 * j - 7) (s - j - 2) : ℤ) ≤
        ∑ j ∈ Finset.range (s - 1), (Nat.choose (2 * k - 2 * j - 7) (s - j - 2) : ℤ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ by positivity
  have hextra :
      (if s = k - 1 then (1 : ℤ) else 0) +
        2 * (∑ j ∈ Finset.range (s - 3), (Nat.choose (2 * k - 2 * j - 7) (s - j - 3) : ℤ)) ≤
      2 * (∑ j ∈ Finset.range (s - 2), (Nat.choose (2 * k - 2 * j - 7) (s - j - 3) : ℤ)) := by
    split_ifs with hsk
    · have hs3 : s - 2 = (s - 3) + 1 := by omega
      rw [hs3, Finset.sum_range_succ, mul_add]
      have hterm : Nat.choose (2 * k - 2 * (s - 3) - 7) (s - (s - 3) - 3) = 1 := by
        have h1 : 2 * k - 2 * (s - 3) - 7 = 1 := by omega
        have h2 : s - (s - 3) - 3 = 0 := by omega
        rw [h1, h2]; rfl
      rw [hterm]; push_cast; linarith
    · rw [zero_add]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun j ↦ (Nat.choose (2 * k - 2 * j - 7) (s - j - 3) : ℤ))
        (Finset.range_mono (by omega : s - 3 ≤ s - 2)) fun _ _ _ ↦ by positivity
      linarith
  linarith

private lemma chooseSub_five_le_pascal (k s j : ℕ) (hj : j < s - 3) :
    (chooseSub (2 * k) (2 * j + 5) (s - j - 2) : ℤ) ≤
      (chooseSub (2 * k) (2 * j + 7) (s - j - 2) : ℤ) +
        2 * (chooseSub (2 * k) (2 * j + 7) (s - j - 3) : ℤ) +
        (chooseSub (2 * k) (2 * j + 7) (s - j - 4) : ℤ) := by
  by_cases h7 : 2 * j + 7 ≤ 2 * k
  · rw [chooseSub_of_le (by omega), chooseSub_of_le h7, chooseSub_of_le h7, chooseSub_of_le h7]
    have h1 : 2 * k - (2 * j + 5) = 2 * k - 2 * j - 5 := by omega
    have h2 : 2 * k - (2 * j + 7) = 2 * k - 2 * j - 7 := by omega
    rw [h1, h2]
    exact choose_sub_five_le_pascal k s j hj
  · rw [chooseSub_eq_choose_of_pos (by omega : 1 ≤ s - j - 2),
      Nat.choose_eq_zero_of_lt (by omega : 2 * k - (2 * j + 5) < s - j - 2)]
    positivity

/-- Guarded Pascal reduction inequality on `chooseSub` for $k \ge 4$, matching the exact
combinatorial subset-counting recurrences of Propositions 5.6 and 5.7. -/
theorem rateHalf_chooseSub_pascal_reduction (k s : ℕ) (hk : 4 ≤ k) :
    (chooseSub (2 * k) 3 s : ℤ) +
      (∑ j ∈ Finset.range s, (chooseSub (2 * k) (2 * j + 5) (s - j - 1) : ℤ)) +
      (∑ j ∈ Finset.range (s - 1), (chooseSub (2 * k) (2 * j + 7) (s - j - 2) : ℤ)) +
      2 * (∑ j ∈ Finset.range (s - 2), (chooseSub (2 * k) (2 * j + 7) (s - j - 3) : ℤ)) +
      (∑ j ∈ Finset.range (s - 3), (chooseSub (2 * k) (2 * j + 7) (s - j - 4) : ℤ)) -
      (∑ j ∈ Finset.range (s + 1), (chooseSub (2 * k) (2 * j + 3) (s - j) : ℤ)) -
      (if s = k - 1 then 1 else 0) ≥
    ∑ j ∈ Finset.range (s - 3), (Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℤ) := by
  have hcancel :
      (∑ j ∈ Finset.range (s + 1), (chooseSub (2 * k) (2 * j + 3) (s - j) : ℤ)) =
        (chooseSub (2 * k) 3 s : ℤ) +
          ∑ j ∈ Finset.range s, (chooseSub (2 * k) (2 * j + 5) (s - j - 1) : ℤ) := by
    rw [Finset.sum_range_succ', add_comm]
    simp only [Nat.mul_zero, zero_add, Nat.sub_zero, add_right_inj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : 2 * (j + 1) + 3 = 2 * j + 5 := by omega
    have h2 : s - (j + 1) = s - j - 1 := by omega
    rw [h1, h2]
  have hrhs_eq :
      ∑ j ∈ Finset.range (s - 3), (Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℤ) =
        ∑ j ∈ Finset.range (s - 3), (chooseSub (2 * k) (2 * j + 5) (s - j - 2) : ℤ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [chooseSub_eq_choose_of_pos (by omega : 1 ≤ s - j - 2)]
    have h1 : 2 * k - (2 * j + 5) = 2 * k - 2 * j - 5 := by omega
    rw [h1]
  have hpascal :
      ∑ j ∈ Finset.range (s - 3), (chooseSub (2 * k) (2 * j + 5) (s - j - 2) : ℤ) ≤
        (∑ j ∈ Finset.range (s - 3), (chooseSub (2 * k) (2 * j + 7) (s - j - 2) : ℤ)) +
          2 * (∑ j ∈ Finset.range (s - 3), (chooseSub (2 * k) (2 * j + 7) (s - j - 3) : ℤ)) +
          (∑ j ∈ Finset.range (s - 3), (chooseSub (2 * k) (2 * j + 7) (s - j - 4) : ℤ)) := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
      Finset.sum_le_sum fun j hj ↦ chooseSub_five_le_pascal k s j (Finset.mem_range.mp hj)
  have hmono1 :
      ∑ j ∈ Finset.range (s - 3), (chooseSub (2 * k) (2 * j + 7) (s - j - 2) : ℤ) ≤
        ∑ j ∈ Finset.range (s - 1), (chooseSub (2 * k) (2 * j + 7) (s - j - 2) : ℤ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ by positivity
  have hextra :
      (if s = k - 1 then (1 : ℤ) else 0) +
        2 * (∑ j ∈ Finset.range (s - 3), (chooseSub (2 * k) (2 * j + 7) (s - j - 3) : ℤ)) ≤
      2 * (∑ j ∈ Finset.range (s - 2), (chooseSub (2 * k) (2 * j + 7) (s - j - 3) : ℤ)) := by
    split_ifs with hsk
    · have hs3 : s - 2 = (s - 3) + 1 := by omega
      rw [hs3, Finset.sum_range_succ, mul_add]
      have hterm : chooseSub (2 * k) (2 * (s - 3) + 7) (s - (s - 3) - 3) = 1 := by
        rw [chooseSub_of_le (by omega)]
        have h1 : 2 * k - (2 * (s - 3) + 7) = 1 := by omega
        have h2 : s - (s - 3) - 3 = 0 := by omega
        rw [h1, h2]; rfl
      rw [hterm]; push_cast; linarith
    · rw [zero_add]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun j ↦ (chooseSub (2 * k) (2 * j + 7) (s - j - 3) : ℤ))
        (Finset.range_mono (by omega : s - 3 ≤ s - 2)) fun _ _ _ ↦ by positivity
      linarith
  linarith

/-- Chu-Vandermonde / hockey-stick convolution identity for binomial coefficients:
$\sum_{s=0}^N \binom{s}{a} \binom{N - s}{b} = \binom{N + 1}{a + b + 1}$. -/
theorem sum_choose_mul_choose_sub (a b N : ℕ) :
    ∑ s ∈ Finset.range (N + 1), Nat.choose s a * Nat.choose (N - s) b =
      Nat.choose (N + 1) (a + b + 1) := by
  induction N generalizing b with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, Nat.zero_sub, zero_add]
    rcases a with _ | a <;> rcases b with _ | b <;> simp [Nat.choose_eq_zero_of_lt]
  | succ N ih =>
    rcases b with _ | b
    · simp only [Nat.choose_zero_right, mul_one, add_zero]
      rw [Finset.sum_range_succ]
      have ih0 := ih 0
      simp only [Nat.choose_zero_right, mul_one, add_zero] at ih0
      rw [ih0, add_comm, Nat.choose_succ_succ (N + 1) a]
    · rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have hstep :
          ∑ s ∈ Finset.range (N + 1), Nat.choose s a * Nat.choose (N + 1 - s) (b + 1) =
            (∑ s ∈ Finset.range (N + 1), Nat.choose s a * Nat.choose (N - s) b) +
              ∑ s ∈ Finset.range (N + 1), Nat.choose s a * Nat.choose (N - s) (b + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_range] at hs
        have hsub : N + 1 - s = (N - s) + 1 := by omega
        rw [hsub, Nat.choose_succ_succ, mul_add]
      rw [hstep, ih b, ih (b + 1)]
      have hidx : a + b + 1 + 1 = a + (b + 1) + 1 := by omega
      rw [← hidx, Nat.choose_succ_succ (N + 1) (a + b + 1)]

/-- Triple product restructuring identity for binomial coefficients: for $2\ell \le N$ and
$\ell \le s \le N - \ell$,
$\binom{N}{2\ell} \binom{2\ell}{\ell} \binom{N - 2\ell}{s - \ell} =
\binom{N}{s} \binom{s}{\ell} \binom{N - s}{\ell}$. -/
theorem choose_two_mul_mul_choose_sub (N ℓ s : ℕ) (hN : 2 * ℓ ≤ N) (hs1 : ℓ ≤ s)
    (hs2 : s ≤ N - ℓ) :
    Nat.choose N (2 * ℓ) * Nat.choose (2 * ℓ) ℓ * Nat.choose (N - 2 * ℓ) (s - ℓ) =
      Nat.choose N s * (Nat.choose s ℓ * Nat.choose (N - s) ℓ) := by
  have h1 : Nat.choose N (2 * ℓ) * Nat.choose (2 * ℓ) ℓ =
      Nat.choose N ℓ * Nat.choose (N - ℓ) ℓ := by
    have h := Nat.choose_mul (by omega : ℓ ≤ 2 * ℓ) (n := N)
    have hsub : 2 * ℓ - ℓ = ℓ := by omega
    rw [hsub] at h; exact h
  have h2 : Nat.choose (N - ℓ) s * Nat.choose s ℓ =
      Nat.choose (N - ℓ) ℓ * Nat.choose (N - 2 * ℓ) (s - ℓ) := by
    have h := Nat.choose_mul hs1 (n := N - ℓ)
    have hsub : N - ℓ - ℓ = N - 2 * ℓ := by omega
    rw [hsub] at h; exact h
  have h3 : Nat.choose N ℓ * Nat.choose (N - ℓ) s =
      Nat.choose N s * Nat.choose (N - s) ℓ := by
    have h := Nat.choose_mul hs2 (n := N)
    have hsymm1 : Nat.choose N (N - ℓ) = Nat.choose N ℓ := Nat.choose_symm (by omega)
    have hsub : N - ℓ - s = N - s - ℓ := by omega
    have hsymm2 : Nat.choose (N - s) (N - s - ℓ) = Nat.choose (N - s) ℓ :=
      Nat.choose_symm (by omega)
    rw [hsymm1, hsub, hsymm2] at h; exact h
  calc
    Nat.choose N (2 * ℓ) * Nat.choose (2 * ℓ) ℓ * Nat.choose (N - 2 * ℓ) (s - ℓ) =
        Nat.choose N ℓ * (Nat.choose (N - ℓ) ℓ * Nat.choose (N - 2 * ℓ) (s - ℓ)) := by
      rw [h1, mul_assoc]
    _ = (Nat.choose N ℓ * Nat.choose (N - ℓ) s) * Nat.choose s ℓ := by rw [← h2, mul_assoc]
    _ = Nat.choose N s * (Nat.choose s ℓ * Nat.choose (N - s) ℓ) := by rw [h3]; ring

/-- Exact closed-form evaluation of the binomial ratio sum
$\sum_{s=\ell}^{N-\ell} \binom{N - 2\ell}{s - \ell} / \binom{N}{s} =
(N + 1) / ((2\ell + 1) \binom{2\ell}{\ell})$. -/
theorem sum_choose_sub_div_choose (N ℓ : ℕ) (hN : 2 * ℓ ≤ N) :
    ∑ s ∈ Finset.Icc ℓ (N - ℓ), (Nat.choose (N - 2 * ℓ) (s - ℓ) : ℝ) / (Nat.choose N s : ℝ) =
      ((N + 1 : ℕ) : ℝ) / (((2 * ℓ + 1 : ℕ) : ℝ) * (Nat.choose (2 * ℓ) ℓ : ℝ)) := by
  have hN2l : (Nat.choose N (2 * ℓ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hN).ne'
  have h2ll : (Nat.choose (2 * ℓ) ℓ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : ℓ ≤ 2 * ℓ)).ne'
  have hterm (s : ℕ) (hs : s ∈ Finset.Icc ℓ (N - ℓ)) :
      (Nat.choose (N - 2 * ℓ) (s - ℓ) : ℝ) / (Nat.choose N s : ℝ) =
        ((Nat.choose s ℓ * Nat.choose (N - s) ℓ : ℕ) : ℝ) /
          ((Nat.choose N (2 * ℓ) : ℝ) * (Nat.choose (2 * ℓ) ℓ : ℝ)) := by
    rw [Finset.mem_Icc] at hs
    have hid_real :
        (Nat.choose N (2 * ℓ) : ℝ) * (Nat.choose (2 * ℓ) ℓ : ℝ) *
          (Nat.choose (N - 2 * ℓ) (s - ℓ) : ℝ) =
        (Nat.choose N s : ℝ) * ((Nat.choose s ℓ * Nat.choose (N - s) ℓ : ℕ) : ℝ) := by
      exact_mod_cast choose_two_mul_mul_choose_sub N ℓ s hN hs.1 hs.2
    have hNs : (Nat.choose N s : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : s ≤ N)).ne'
    rw [div_eq_div_iff hNs (mul_ne_zero hN2l h2ll)]
    linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum]
  have hsum_eq :
      ∑ s ∈ Finset.Icc ℓ (N - ℓ), Nat.choose s ℓ * Nat.choose (N - s) ℓ =
        Nat.choose (N + 1) (2 * ℓ + 1) := by
    have hsub : Finset.Icc ℓ (N - ℓ) ⊆ Finset.range (N + 1) := by
      intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
    rw [Finset.sum_subset hsub]
    · have h2l : ℓ + ℓ + 1 = 2 * ℓ + 1 := by omega
      simpa [h2l] using sum_choose_mul_choose_sub ℓ ℓ N
    · intro s hs1 hs2
      rw [Finset.mem_range] at hs1; rw [Finset.mem_Icc] at hs2
      by_cases hsl : s < ℓ
      · simp [Nat.choose_eq_zero_of_lt hsl]
      · simp [Nat.choose_eq_zero_of_lt (by omega : N - s < ℓ)]
  rw [hsum_eq]
  have habs_real :
      ((2 * ℓ + 1 : ℕ) : ℝ) * (Nat.choose (N + 1) (2 * ℓ + 1) : ℝ) =
        ((N + 1 : ℕ) : ℝ) * (Nat.choose N (2 * ℓ) : ℝ) := by
    have habs :
        (2 * ℓ + 1) * Nat.choose (N + 1) (2 * ℓ + 1) = (N + 1) * Nat.choose N (2 * ℓ) := by
      linarith [Nat.add_one_mul_choose_eq N (2 * ℓ)]
    exact_mod_cast habs
  have h2l1 : ((2 * ℓ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff (mul_ne_zero hN2l h2ll) (mul_ne_zero h2l1 h2ll)]
  linear_combination (Nat.choose (2 * ℓ) ℓ : ℝ) * habs_real

private lemma choose_le_choose_add (m r d : ℕ) :
    Nat.choose m r ≤ Nat.choose (m + d) (r + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : Nat.choose (m + d) (r + d) ≤ Nat.choose (m + (d + 1)) (r + (d + 1)) := by
      rw [← add_assoc, ← add_assoc, Nat.choose_succ_succ]; omega
    exact ih.trans h

private lemma tendsto_sum_zero {S : Finset ℕ} {f : ℕ → ℕ → ℝ}
    (h : ∀ s ∈ S, Filter.Tendsto (f s) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ ∑ s ∈ S, f s k) Filter.atTop (nhds 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (h a (Finset.mem_insert_self a S)).add
      (ih fun s hs ↦ h s (Finset.mem_insert_of_mem hs))

private lemma tendsto_one_div_mul_single_choose_ratio (j s : ℕ) (hs : 1 ≤ s) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (1 / (k : ℝ)) *
          ((Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ)))
      Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / (k : ℝ)) Filter.atTop (nhds 0) := by
    simpa using tendsto_linear_div_linear 0 1 1 0 (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop (s + j + 3)] with k hk
  have hle_nat : Nat.choose (2 * k - 2 * j - 5) (s - j - 2) ≤ Nat.choose (2 * k - 1) s := by
    by_cases hsj : j + 2 ≤ s
    · have h1 := choose_le_choose_add (2 * k - 2 * j - 5) (s - j - 2) (j + 2)
      have hr : s - j - 2 + (j + 2) = s := by omega
      rw [hr] at h1
      exact h1.trans (Nat.choose_le_choose s (by omega))
    · have hr : s - j - 2 = 0 := by omega
      rw [hr, Nat.choose_zero_right]
      exact Nat.choose_pos (by omega)
  have hpos : 0 < (Nat.choose (2 * k - 1) s : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : s ≤ 2 * k - 1)
  have hratio :
      (Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ) ≤ 1 :=
    (div_le_one hpos).mpr (by exact_mod_cast hle_nat)
  simpa using mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))

/-- For every $j \in \mathbb{N}$, the normalized binomial ratio sum
$(1 / k) \sum_{s=13}^{2k-3} \binom{2k - 2j - 5}{s - j - 2} / \binom{2k - 1}{s}$ converges to
$2 / ((2(j + 2) + 1) \binom{2(j + 2)}{j + 2})$ as $k \to \infty$. -/
theorem tendsto_one_div_mul_sum_choose_ratio (j : ℕ) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (1 / (k : ℝ)) *
          ∑ s ∈ Finset.Icc 13 (2 * k - 3),
            (Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      Filter.atTop
      (nhds (2 / ((2 * ((j : ℝ) + 2) + 1) * (Nat.choose (2 * (j + 2)) (j + 2) : ℝ)))) := by
  let ℓ := j + 2
  have hpre1 :
      Filter.Tendsto
        (fun k : ℕ ↦
          ∑ s ∈ Finset.Ico 13 (max 13 ℓ),
            (1 / (k : ℝ)) *
              ((Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ)))
        Filter.atTop (nhds 0) :=
    tendsto_sum_zero fun s hs ↦
      tendsto_one_div_mul_single_choose_ratio j s (by rw [Finset.mem_Ico] at hs; omega)
  have hpre2 :
      Filter.Tendsto
        (fun k : ℕ ↦
          ∑ s ∈ Finset.Ico ℓ (max 13 ℓ),
            (1 / (k : ℝ)) *
              ((Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ)))
        Filter.atTop (nhds 0) :=
    tendsto_sum_zero fun s hs ↦
      tendsto_one_div_mul_single_choose_ratio j s (by rw [Finset.mem_Ico] at hs; omega)
  have hmain :
      Filter.Tendsto
        (fun _k : ℕ ↦ 2 / ((2 * ((j : ℝ) + 2) + 1) * (Nat.choose (2 * (j + 2)) (j + 2) : ℝ)))
        Filter.atTop
        (nhds (2 / ((2 * ((j : ℝ) + 2) + 1) * (Nat.choose (2 * (j + 2)) (j + 2) : ℝ)))) :=
    tendsto_const_nhds
  have hcomb := (hmain.add hpre1).sub hpre2
  rw [add_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (ℓ + 14)] with k hk
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hfull := sum_choose_sub_div_choose (2 * k - 1) ℓ (by omega)
  have hN1 : (2 * k - 1 + 1 : ℕ) = 2 * k := by omega
  have hN2l : 2 * k - 1 - 2 * ℓ = 2 * k - 2 * j - 5 := by omega
  rw [hN1, hN2l] at hfull
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < k).ne'
  have hmain_eq :
      2 / ((2 * ((j : ℝ) + 2) + 1) * (Nat.choose (2 * (j + 2)) (j + 2) : ℝ)) =
        (1 / (k : ℝ)) *
          ∑ s ∈ Finset.Icc ℓ (2 * k - 1 - ℓ),
            (Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ) := by
    have hsub_eq :
        ∑ s ∈ Finset.Icc ℓ (2 * k - 1 - ℓ),
          (Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ) =
        ∑ s ∈ Finset.Icc ℓ (2 * k - 1 - ℓ),
          (Nat.choose (2 * k - 2 * j - 5) (s - ℓ) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [Nat.sub_sub s j 2]
    rw [hsub_eq, hfull]
    have hcast : ((2 * ℓ + 1 : ℕ) : ℝ) = 2 * ((j : ℝ) + 2) + 1 := by
      change ((2 * (j + 2) + 1 : ℕ) : ℝ) = _; push_cast; ring
    rw [hcast]; push_cast
    rw [one_div_mul_eq_div, div_right_comm, mul_div_cancel_right₀ _ hk_ne]
  rw [hmain_eq]
  have hsplit (a b : ℕ) (hab : a ≤ max 13 ℓ) (hmb : max 13 ℓ ≤ b + 1) :
      ∑ s ∈ Finset.Icc a b,
        (Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ) =
      (∑ s ∈ Finset.Ico a (max 13 ℓ),
        (Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ)) +
      ∑ s ∈ Finset.Icc (max 13 ℓ) b,
        (Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ) := by
    have h1 : Finset.Icc a b = Finset.Ico a (b + 1) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have h2 : Finset.Icc (max 13 ℓ) b = Finset.Ico (max 13 ℓ) (b + 1) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [h1, h2, ← Finset.sum_Ico_consecutive _ hab hmb]
  have htail_eq :
      ∑ s ∈ Finset.Icc (max 13 ℓ) (2 * k - 3),
        (Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ) =
      ∑ s ∈ Finset.Icc (max 13 ℓ) (2 * k - 1 - ℓ),
        (Nat.choose (2 * k - 2 * j - 5) (s - j - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ) := by
    have hsub : Finset.Icc (max 13 ℓ) (2 * k - 1 - ℓ) ⊆ Finset.Icc (max 13 ℓ) (2 * k - 3) :=
      Finset.Icc_subset_Icc_right (by omega)
    rw [← Finset.sum_subset hsub]
    intro s hs1 hs2
    rw [Finset.mem_Icc] at hs1 hs2
    simp [Nat.choose_eq_zero_of_lt (by omega : 2 * k - 2 * j - 5 < s - j - 2)]
  rw [hsplit 13 (2 * k - 3) (le_max_left 13 ℓ) (by omega),
    hsplit ℓ (2 * k - 1 - ℓ) (le_max_right 13 ℓ) (by omega), htail_eq]
  ring

private lemma isEquivalent_of_tendsto_one_div_mul {u : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * u k) Filter.atTop (nhds (1 / c))) :
    Asymptotics.IsEquivalent Filter.atTop u (fun k : ℕ ↦ (k : ℝ) / c) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hmul := (tendsto_const_nhds (x := c)).mul h
    rw [mul_one_div_cancel hc] at hmul
    refine hmul.congr fun k ↦ ?_
    simp only [Pi.div_apply, div_div_eq_mul_div]; ring
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < k).ne'
    exact div_ne_zero hk0 hc

private lemma tendsto_claim_est_of_eq (j a b : ℕ) {c : ℝ} (ha : a = 2 * j + 5) (hb : b = j + 2)
    (hc : (2 : ℝ) / ((2 * ((j : ℝ) + 2) + 1) * (Nat.choose (2 * (j + 2)) (j + 2) : ℝ)) = 1 / c) :
    Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - a) (s - b) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      Filter.atTop (nhds (1 / c)) := by
  have h := tendsto_one_div_mul_sum_choose_ratio j
  rw [hc] at h; refine h.congr fun k ↦ ?_; subst ha hb; simp only [Nat.sub_sub]

/-- The normalized binomial ratio sum for $j = 0$ converges to $1 / 15$ as $k \to \infty$. -/
theorem tendsto_claim_est_zero :
    Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 5) (s - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      Filter.atTop (nhds (1 / 15 : ℝ)) :=
  tendsto_claim_est_of_eq 0 5 2 rfl rfl (by norm_num [Nat.choose])

/-- Asymptotic equivalence $\sum_{s=13}^{2k-3} \binom{2k - 5}{s - 2} / \binom{2k - 1}{s} \sim
k / 15$. -/
theorem isEquivalent_claim_est_zero :
    Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ ↦ ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 5) (s - 2) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      (fun k : ℕ ↦ (k : ℝ) / 15) :=
  isEquivalent_of_tendsto_one_div_mul (by norm_num) tendsto_claim_est_zero

/-- The normalized binomial ratio sum for $j = 1$ converges to $1 / 70$ as $k \to \infty$. -/
theorem tendsto_claim_est_one :
    Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 7) (s - 3) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      Filter.atTop (nhds (1 / 70 : ℝ)) :=
  tendsto_claim_est_of_eq 1 7 3 rfl rfl (by norm_num [Nat.choose])

/-- Asymptotic equivalence $\sum_{s=13}^{2k-3} \binom{2k - 7}{s - 3} / \binom{2k - 1}{s} \sim
k / 70$. -/
theorem isEquivalent_claim_est_one :
    Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ ↦ ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 7) (s - 3) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      (fun k : ℕ ↦ (k : ℝ) / 70) :=
  isEquivalent_of_tendsto_one_div_mul (by norm_num) tendsto_claim_est_one

/-- The normalized binomial ratio sum for $j = 2$ converges to $1 / 315$ as $k \to \infty$. -/
theorem tendsto_claim_est_two :
    Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 9) (s - 4) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      Filter.atTop (nhds (1 / 315 : ℝ)) :=
  tendsto_claim_est_of_eq 2 9 4 rfl rfl (by norm_num [Nat.choose])

/-- Asymptotic equivalence $\sum_{s=13}^{2k-3} \binom{2k - 9}{s - 4} / \binom{2k - 1}{s} \sim
k / 315$. -/
theorem isEquivalent_claim_est_two :
    Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ ↦ ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 9) (s - 4) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      (fun k : ℕ ↦ (k : ℝ) / 315) :=
  isEquivalent_of_tendsto_one_div_mul (by norm_num) tendsto_claim_est_two

/-- The normalized binomial ratio sum for $j = 3$ converges to $1 / 1386$ as $k \to \infty$. -/
theorem tendsto_claim_est_three :
    Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 11) (s - 5) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      Filter.atTop (nhds (1 / 1386 : ℝ)) :=
  tendsto_claim_est_of_eq 3 11 5 rfl rfl (by norm_num [Nat.choose])

/-- Asymptotic equivalence $\sum_{s=13}^{2k-3} \binom{2k - 11}{s - 5} / \binom{2k - 1}{s} \sim
k / 1386$. -/
theorem isEquivalent_claim_est_three :
    Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ ↦ ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 11) (s - 5) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      (fun k : ℕ ↦ (k : ℝ) / 1386) :=
  isEquivalent_of_tendsto_one_div_mul (by norm_num) tendsto_claim_est_three

/-- The normalized binomial ratio sum for $j = 4$ converges to $1 / 6006$ as $k \to \infty$. -/
theorem tendsto_claim_est_four :
    Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 13) (s - 6) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      Filter.atTop (nhds (1 / 6006 : ℝ)) :=
  tendsto_claim_est_of_eq 4 13 6 rfl rfl (by norm_num [Nat.choose])

/-- Asymptotic equivalence $\sum_{s=13}^{2k-3} \binom{2k - 13}{s - 6} / \binom{2k - 1}{s} \sim
k / 6006$. -/
theorem isEquivalent_claim_est_four :
    Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ ↦ ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 13) (s - 6) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      (fun k : ℕ ↦ (k : ℝ) / 6006) :=
  isEquivalent_of_tendsto_one_div_mul (by norm_num) tendsto_claim_est_four

/-- The normalized binomial ratio sum for $j = 5$ converges to $1 / 25740$ as $k \to \infty$. -/
theorem tendsto_claim_est_five :
    Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 15) (s - 7) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      Filter.atTop (nhds (1 / 25740 : ℝ)) :=
  tendsto_claim_est_of_eq 5 15 7 rfl rfl (by norm_num [Nat.choose])

/-- Asymptotic equivalence $\sum_{s=13}^{2k-3} \binom{2k - 15}{s - 7} / \binom{2k - 1}{s} \sim
k / 25740$. -/
theorem isEquivalent_claim_est_five :
    Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ ↦ ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 15) (s - 7) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      (fun k : ℕ ↦ (k : ℝ) / 25740) :=
  isEquivalent_of_tendsto_one_div_mul (by norm_num) tendsto_claim_est_five

/-- The normalized binomial ratio sum for $j = 6$ converges to $1 / 109395$ as $k \to \infty$. -/
theorem tendsto_claim_est_six :
    Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 17) (s - 8) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      Filter.atTop (nhds (1 / 109395 : ℝ)) :=
  tendsto_claim_est_of_eq 6 17 8 rfl rfl (by norm_num [Nat.choose])

/-- Asymptotic equivalence $\sum_{s=13}^{2k-3} \binom{2k - 17}{s - 8} / \binom{2k - 1}{s} \sim
k / 109395$. -/
theorem isEquivalent_claim_est_six :
    Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ ↦ ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 17) (s - 8) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      (fun k : ℕ ↦ (k : ℝ) / 109395) :=
  isEquivalent_of_tendsto_one_div_mul (by norm_num) tendsto_claim_est_six

/-- The normalized binomial ratio sum for $j = 7$ converges to $1 / 461890$ as $k \to \infty$. -/
theorem tendsto_claim_est_seven :
    Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 19) (s - 9) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      Filter.atTop (nhds (1 / 461890 : ℝ)) :=
  tendsto_claim_est_of_eq 7 19 9 rfl rfl (by norm_num [Nat.choose])

/-- Asymptotic equivalence $\sum_{s=13}^{2k-3} \binom{2k - 19}{s - 9} / \binom{2k - 1}{s} \sim
k / 461890$. -/
theorem isEquivalent_claim_est_seven :
    Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ ↦ ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 19) (s - 9) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      (fun k : ℕ ↦ (k : ℝ) / 461890) :=
  isEquivalent_of_tendsto_one_div_mul (by norm_num) tendsto_claim_est_seven

/-- The normalized binomial ratio sum for $j = 8$ converges to $1 / 1939938$ as $k \to \infty$. -/
theorem tendsto_claim_est_eight :
    Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 21) (s - 10) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      Filter.atTop (nhds (1 / 1939938 : ℝ)) :=
  tendsto_claim_est_of_eq 8 21 10 rfl rfl (by norm_num [Nat.choose])

/-- Asymptotic equivalence $\sum_{s=13}^{2k-3} \binom{2k - 21}{s - 10} / \binom{2k - 1}{s} \sim
k / 1939938$. -/
theorem isEquivalent_claim_est_eight :
    Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ ↦ ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 21) (s - 10) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      (fun k : ℕ ↦ (k : ℝ) / 1939938) :=
  isEquivalent_of_tendsto_one_div_mul (by norm_num) tendsto_claim_est_eight

/-- The normalized binomial ratio sum for $j = 9$ converges to $1 / 8112468$ as $k \to \infty$. -/
theorem tendsto_claim_est_nine :
    Filter.Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 23) (s - 11) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      Filter.atTop (nhds (1 / 8112468 : ℝ)) :=
  tendsto_claim_est_of_eq 9 23 11 rfl rfl (by norm_num [Nat.choose])

/-- Asymptotic equivalence $\sum_{s=13}^{2k-3} \binom{2k - 23}{s - 11} / \binom{2k - 1}{s} \sim
k / 8112468$. -/
theorem isEquivalent_claim_est_nine :
    Asymptotics.IsEquivalent Filter.atTop (fun k : ℕ ↦ ∑ s ∈ Finset.Icc 13 (2 * k - 3),
      (Nat.choose (2 * k - 23) (s - 11) : ℝ) / (Nat.choose (2 * k - 1) s : ℝ))
      (fun k : ℕ ↦ (k : ℝ) / 8112468) :=
  isEquivalent_of_tendsto_one_div_mul (by norm_num) tendsto_claim_est_nine

/-- The $10$-step weighted sum of the asymptotic constants equals $4045443 / 37182145$. -/
theorem rateHalf_weighted_constants_sum :
    (1 : ℝ) / 15 + 2 / 70 + 3 / 315 + 4 / 1386 + 5 / 6006 + 6 / 25740 + 7 / 109395 +
      8 / 461890 + 9 / 1939938 + 10 / 8112468 = 4045443 / 37182145 := by norm_num

/-- The rate-$1/2$ asymptotic expectation ratio upper-bound constant equals
$1 - 4045443 / (2 \cdot 37182145) = 70318847 / 74364290$. -/
theorem rateHalf_upper_bound_const_eq :
    1 - (4045443 : ℝ) / (2 * 37182145) = 70318847 / 74364290 := by norm_num

/-- The rate-$1/2$ asymptotic expectation ratio upper-bound constant $70318847 / 74364290$ is
strictly less than $0.9456 = 9456 / 10000$. -/
theorem rateHalf_upper_bound_const_lt :
    (70318847 : ℝ) / 74364290 < 9456 / 10000 := by norm_num

end Papers.arxiv_2411_08924

end
