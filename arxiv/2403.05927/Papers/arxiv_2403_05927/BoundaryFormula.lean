module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Miralaei, Ali Mohammadian, Behruz
   Tayfeh-Rezaie, "Bootstrap percolation on the Hamming graphs", arXiv:2403.05927,
   https://arxiv.org/abs/2403.05927, DOI: https://doi.org/10.1016/j.disc.2025.114713. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_05927/README.md.
-/

public import Papers.arxiv_2403_05927.ColoringExtension
public import PaperLib.Combinatorics.SimpleGraph.EdgeBootstrap
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Saturated-Degree and Boundary Formulas for Hamming Graph Edge Bootstrap Percolation

This module formalizes the saturated-degree formula (`main.tex` line 184) and the boundary-strip
formula Lemma `\ref{extra}` (`\eqref{extra}`) of Miralaei--Mohammadian--Tayfeh-Rezaie
(`arXiv:2403.05927`):

- `Papers.arxiv_2403_05927.two_mul_edgeBootstrapNumber_uniformHammingGraph_of_le` and
  `Papers.arxiv_2403_05927.edgeBootstrapNumber_uniformHammingGraph_of_le_real`: when
  $(n - 1)d \le r$, $m_e(K_n^d, r) = |E(K_n^d)| = \frac{(n-1)d}{2} n^d$.
- `Papers.arxiv_2403_05927.sum_Icc_choose_eq` and
  `Papers.arxiv_2403_05927.sum_Ico_choose_eq`: hockey-stick binomial summation identities.
- `Papers.arxiv_2403_05927.two_mul_edgeBootstrapNumber_uniformHammingGraph_boundary_int` and
  `Papers.arxiv_2403_05927.edgeBootstrapNumber_uniformHammingGraph_boundary_real`:
  Lemma `\ref{extra}` (`\eqref{extra}`), proving that for $n \ge 2$ and
  $(n - 1)(d - 1) \le r \le (n - 1)d$,
  $$m_e(K_n^d, r) = \binom{nd - r}{d + 1} + \left(r - \frac{(n - 1)d}{2}\right) n^d.$$

## Source correspondence

Corresponds to `main.tex`:
- Saturated-degree formula (line 184):
  `two_mul_edgeBootstrapNumber_uniformHammingGraph_of_le`,
  `edgeBootstrapNumber_uniformHammingGraph_of_le_real`.
- Lemma `\ref{extra}` (`\eqref{extra}`, lines 517--543):
  `two_mul_edgeBootstrapNumber_uniformHammingGraph_boundary_int`,
  `edgeBootstrapNumber_uniformHammingGraph_boundary_real`.

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2403_05927

section SaturatedCase

/-- Exact doubled saturated-degree formula: whenever every vertex of $K_n^d$ has degree
$(n - 1)d \le r$, $2\,m_e(K_n^d, r) = n^d ((n - 1) d)$. -/
theorem two_mul_edgeBootstrapNumber_uniformHammingGraph_of_le (n d r : ℕ)
    (hdeg : (n - 1) * d ≤ r) :
    2 * (uniformHammingGraph d n).edgeBootstrapNumber r = n ^ d * ((n - 1) * d) := by
  have hv : ∀ v : Fin d → Fin n, (uniformHammingGraph d n).degree v ≤ r := fun v ↦ by
    rw [degree_uniformHammingGraph]
    exact hdeg
  rw [edgeBootstrapNumber_eq_card_edgeFinset_of_forall_degree_le hv,
    two_mul_card_edgeFinset_uniformHammingGraph]

/-- Real-valued saturated-degree formula: whenever $(n - 1) d \le r$,
$$m_e(K_n^d, r) = \frac{(n - 1)d}{2} n^d.$$ -/
theorem edgeBootstrapNumber_uniformHammingGraph_of_le_real (n d r : ℕ)
    (hdeg : (n - 1) * d ≤ r) :
    ((uniformHammingGraph d n).edgeBootstrapNumber r : ℝ) =
      ((n : ℝ) - 1) * d / 2 * (n : ℝ) ^ d := by
  have h2 : (2 : ℝ) * ((uniformHammingGraph d n).edgeBootstrapNumber r : ℝ) =
      ((n : ℝ) - 1) * d * (n : ℝ) ^ d := by
    have hnat := two_mul_edgeBootstrapNumber_uniformHammingGraph_of_le n d r hdeg
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.zero_sub, zero_mul, mul_zero] at hnat
      have hm : (uniformHammingGraph d 0).edgeBootstrapNumber r = 0 := by omega
      rw [hm]
      rcases d with _ | d <;> simp
    · have hcast := congrArg (Nat.cast : ℕ → ℝ) hnat
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      push_cast at hcast
      rw [hn1] at hcast
      linarith
  linarith

end SaturatedCase

section CombinatorialHelpers

/-- Hockey-stick identity over half-open intervals: for `m ≤ M`,
$\sum_{i=m}^{M-1} \binom{i}{m} = \binom{M}{m+1}$. -/
theorem sum_Ico_choose_eq (m M : ℕ) (hm : m ≤ M) :
    ∑ i ∈ Finset.Ico m M, i.choose m = M.choose (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih (by omega),
      Nat.choose_succ_succ, add_comm ((m + k).choose m)]

/-- Hockey-stick identity over closed intervals:
$\sum_{i=m}^{m+k} \binom{i}{m} = \binom{m+k+1}{m+1}$. -/
theorem sum_Icc_choose_eq (m k : ℕ) :
    ∑ i ∈ Finset.Icc m (m + k), i.choose m = (m + k + 1).choose (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), ih,
      Nat.choose_succ_succ (m + k + 1) m, add_comm ((m + k + 1).choose m)]

private lemma two_mul_choose_two_int (m : ℕ) :
    2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

private lemma sum_Ico_two_mul_int (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (2 * (i : ℤ)) =
      (b : ℤ) * ((b : ℤ) - 1) - (a : ℤ) * ((a : ℤ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih (by omega)]
    push_cast
    ring

end CombinatorialHelpers

section BoundaryCase

/-- Exact doubled integer boundary-strip identity: for `2 ≤ n` and
`(n - 1) * (d - 1) ≤ r ≤ (n - 1) * d`,
$$2\,m_e(K_n^d, r) = 2\binom{nd - r}{d + 1} + (2r - (n - 1)d) n^d.$$ -/
theorem two_mul_edgeBootstrapNumber_uniformHammingGraph_boundary_int
    (n d r : ℕ) (hn : 2 ≤ n) (hlo : (n - 1) * (d - 1) ≤ r) (hhi : r ≤ (n - 1) * d) :
    2 * ((uniformHammingGraph d n).edgeBootstrapNumber r : ℤ) =
      2 * ((n * d - r).choose (d + 1) : ℤ) +
        (2 * (r : ℤ) - ((n : ℤ) - 1) * d) * (n : ℤ) ^ d := by
  induction d generalizing r with
  | zero =>
    obtain rfl : r = 0 := by omega
    rw [edgeBootstrapNumber_zero]
    simp
  | succ d' ih =>
    rcases Nat.eq_zero_or_pos d' with rfl | hd'
    · have hr_le : r ≤ n - 1 := by simpa using hhi
      have heq := edgeBootstrapNumber_uniformHammingGraph_eq n 1 r (by omega) (by omega)
      have hsum0 :
          ∑ i ∈ Finset.range n, (uniformHammingGraph 0 n).edgeBootstrapNumber (r - i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hsat := two_mul_edgeBootstrapNumber_uniformHammingGraph_of_le n 0 (r - i) (by simp)
        simp only [pow_zero, mul_zero] at hsat
        omega
      have hgapF : gapF n 1 r = (r : ℤ) - 1 := by
        rw [gapF_apply]
        simp
      have hgapG : gapG n 1 r = r + 1 := by
        rw [gapG_of_mem_Icc (by omega) (by omega), hgapF]
        omega
      rw [hsum0, zero_add, hgapG, pow_zero, mul_one] at heq
      have hcast_lhs :
          2 * ((uniformHammingGraph 1 n).edgeBootstrapNumber r : ℤ) =
            ((r : ℤ) + 1) * (r : ℤ) := by
        rw [heq]
        simpa [Nat.cast_add] using two_mul_choose_two_int (r + 1)
      have hch : 2 * ((n * 1 - r).choose 2 : ℤ) =
          ((n : ℤ) - (r : ℤ)) * ((n : ℤ) - (r : ℤ) - 1) := by
        have hnr : ((n * 1 - r : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) := by omega
        rw [two_mul_choose_two_int, hnr]
      rw [hcast_lhs, Nat.cast_one, pow_one, hch]
      ring
    · have hlo' : (n - 1) * d' ≤ r := by simpa using hlo
      let k : ℕ := r - (n - 1) * d'
      have hr_eq : r = (n - 1) * d' + k := by omega
      have hk_le : k ≤ n - 1 := by
        have hmul : (n - 1) * (d' + 1) = (n - 1) * d' + (n - 1) := by rw [mul_add, mul_one]
        omega
      have hzn : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hr_z : (r : ℤ) = ((n : ℤ) - 1) * (d' : ℤ) + (k : ℤ) := by
        have hcast := congrArg (Nat.cast : ℕ → ℤ) hr_eq
        push_cast at hcast
        rw [hzn] at hcast
        exact hcast
      have hgapF : gapF n (d' + 1) r = (k : ℤ) - 1 := by
        rw [gapF_apply]
        push_cast
        linarith
      have hgapG : gapG n (d' + 1) r = k + 1 := by
        rw [gapG_of_mem_Icc (by omega) (by omega), hgapF]
        omega
      have heq :=
        edgeBootstrapNumber_uniformHammingGraph_eq n (d' + 1) r (by omega) (Nat.succ_pos d')
      rw [hgapG, Nat.add_sub_cancel] at heq
      have heq_z : 2 * ((uniformHammingGraph (d' + 1) n).edgeBootstrapNumber r : ℤ) =
          (∑ i ∈ Finset.range n,
              2 * ((uniformHammingGraph d' n).edgeBootstrapNumber (r - i) : ℤ)) +
            2 * ((k + 1).choose 2 : ℤ) * (n : ℤ) ^ d' := by
        have hcast := congrArg (Nat.cast : ℕ → ℤ) heq
        push_cast at hcast
        rw [hcast, ← Finset.mul_sum]
        ring
      have hsplit : ∑ i ∈ Finset.range n,
            2 * ((uniformHammingGraph d' n).edgeBootstrapNumber (r - i) : ℤ) =
          (∑ i ∈ Finset.range (k + 1),
              2 * ((uniformHammingGraph d' n).edgeBootstrapNumber (r - i) : ℤ)) +
            ∑ i ∈ Finset.Ico (k + 1) n,
              2 * ((uniformHammingGraph d' n).edgeBootstrapNumber (r - i) : ℤ) := by
        rw [Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ n)]
      have hsat_sum : ∑ i ∈ Finset.range (k + 1),
            2 * ((uniformHammingGraph d' n).edgeBootstrapNumber (r - i) : ℤ) =
          ((k : ℤ) + 1) * ((n : ℤ) - 1) * (d' : ℤ) * (n : ℤ) ^ d' := by
        have hterm : ∀ i ∈ Finset.range (k + 1),
            2 * ((uniformHammingGraph d' n).edgeBootstrapNumber (r - i) : ℤ) =
              ((n : ℤ) - 1) * (d' : ℤ) * (n : ℤ) ^ d' := by
          intro i hi
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hsat :=
            two_mul_edgeBootstrapNumber_uniformHammingGraph_of_le n d' (r - i) (by omega)
          have hcast := congrArg (Nat.cast : ℕ → ℤ) hsat
          push_cast at hcast
          rw [hzn] at hcast
          linarith
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
      let M : ℕ := (n - 1) * d'
      have hnd_eq : n * d' = M + d' := by
        dsimp only [M]
        conv_lhs => rw [show n = (n - 1) + 1 by omega, add_mul, one_mul]
      have hnd1_eq : n * (d' + 1) = M + d' + n := by
        rw [mul_add, mul_one, hnd_eq]
      have hM_ge : n - 1 ≤ M := Nat.le_mul_of_pos_right (n - 1) hd'
      have hM_pred : M = (n - 1) * (d' - 1) + (n - 1) := by
        dsimp only [M]
        conv_lhs => rw [show d' = (d' - 1) + 1 by omega, mul_add, mul_one]
      have hr_M : r = M + k := hr_eq
      have hind_term : ∀ i ∈ Finset.Ico (k + 1) n,
          2 * ((uniformHammingGraph d' n).edgeBootstrapNumber (r - i) : ℤ) =
            2 * ((n * d' - (r - i)).choose (d' + 1) : ℤ) +
              (2 * ((r - i : ℕ) : ℤ) - ((n : ℤ) - 1) * (d' : ℤ)) * (n : ℤ) ^ d' := by
        intro i hi
        have hi' := Finset.mem_Ico.mp hi
        exact ih (r - i) (by omega) (by omega)
      have hbinom_sum :
          ∑ i ∈ Finset.Ico (k + 1) n, ((n * d' - (r - i)).choose (d' + 1) : ℤ) =
            ((n * (d' + 1) - r).choose (d' + 2) : ℤ) := by
        have hnat :
            ∑ i ∈ Finset.Ico (k + 1) n, (n * d' - (r - i)).choose (d' + 1) =
              (n * (d' + 1) - r).choose (d' + 2) := by
          have hbij :
              ∑ i ∈ Finset.Ico (k + 1) n, (n * d' - (r - i)).choose (d' + 1) =
                ∑ j ∈ Finset.Ico (d' + 1) (n * (d' + 1) - r), j.choose (d' + 1) := by
            refine Finset.sum_bij (fun i _ ↦ n * d' + i - r) ?_ ?_ ?_ ?_
            · intro i hi
              have hi' := Finset.mem_Ico.mp hi
              exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro i₁ hi₁ i₂ hi₂ heq_ij
              have h1 := Finset.mem_Ico.mp hi₁
              have h2 := Finset.mem_Ico.mp hi₂
              omega
            · intro j hj
              have hj' := Finset.mem_Ico.mp hj
              refine ⟨j + r - n * d', Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro i hi
              have hi' := Finset.mem_Ico.mp hi
              have hind : n * d' - (r - i) = n * d' + i - r := by omega
              rw [hind]
          rw [hbij]
          exact sum_Ico_choose_eq (d' + 1) (n * (d' + 1) - r) (by omega)
        exact_mod_cast hnat
      have hpoly_sum :
          ∑ i ∈ Finset.Ico (k + 1) n,
              (2 * ((r - i : ℕ) : ℤ) - ((n : ℤ) - 1) * (d' : ℤ)) * (n : ℤ) ^ d' =
            (((n : ℤ) - ((k : ℤ) + 1)) * (((n : ℤ) - 1) * (d' : ℤ) + 2 * (k : ℤ)) -
              ((n : ℤ) * ((n : ℤ) - 1) - ((k : ℤ) + 1) * (k : ℤ))) * (n : ℤ) ^ d' := by
        rw [← Finset.sum_mul]
        congr 1
        have hterm : ∀ i ∈ Finset.Ico (k + 1) n,
            2 * ((r - i : ℕ) : ℤ) - ((n : ℤ) - 1) * (d' : ℤ) =
              (((n : ℤ) - 1) * (d' : ℤ) + 2 * (k : ℤ)) - 2 * (i : ℤ) := by
          intro i hi
          have hi' := Finset.mem_Ico.mp hi
          have hsub : ((r - i : ℕ) : ℤ) = (r : ℤ) - (i : ℤ) := by omega
          rw [hsub, hr_z]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
          Nat.card_Ico, nsmul_eq_mul, sum_Ico_two_mul_int (k + 1) n (by omega)]
        have hcard : ((n - (k + 1) : ℕ) : ℤ) = (n : ℤ) - ((k : ℤ) + 1) := by omega
        rw [hcard]
        push_cast
        ring
      have hind_sum :
          ∑ i ∈ Finset.Ico (k + 1) n,
              2 * ((uniformHammingGraph d' n).edgeBootstrapNumber (r - i) : ℤ) =
            2 * ((n * (d' + 1) - r).choose (d' + 2) : ℤ) +
              (((n : ℤ) - ((k : ℤ) + 1)) * (((n : ℤ) - 1) * (d' : ℤ) + 2 * (k : ℤ)) -
                ((n : ℤ) * ((n : ℤ) - 1) - ((k : ℤ) + 1) * (k : ℤ))) * (n : ℤ) ^ d' := by
        rw [Finset.sum_congr rfl hind_term, Finset.sum_add_distrib, ← Finset.mul_sum,
          hbinom_sum, hpoly_sum]
      have hgap_choose : 2 * ((k + 1).choose 2 : ℤ) = ((k : ℤ) + 1) * (k : ℤ) := by
        simpa [Nat.cast_add] using two_mul_choose_two_int (k + 1)
      rw [heq_z, hsplit, hsat_sum, hind_sum, hgap_choose, hr_z, pow_succ]
      push_cast
      ring

/-- **Boundary-strip formula for edge bootstrap percolation on Hamming graphs**: for `2 ≤ n` and
`(n - 1) * (d - 1) ≤ r ≤ (n - 1) * d`,
$$m_e(K_n^d, r) = \binom{nd - r}{d + 1} + \left(r - \frac{(n - 1) d}{2}\right) n^d.$$ -/
theorem edgeBootstrapNumber_uniformHammingGraph_boundary_real
    (n d r : ℕ) (hn : 2 ≤ n) (hlo : (n - 1) * (d - 1) ≤ r) (hhi : r ≤ (n - 1) * d) :
    ((uniformHammingGraph d n).edgeBootstrapNumber r : ℝ) =
      (((n * d - r).choose (d + 1) : ℕ) : ℝ) +
        ((r : ℝ) - ((n : ℝ) - 1) * d / 2) * (n : ℝ) ^ d := by
  have h2 := congrArg (Int.cast : ℤ → ℝ)
    (two_mul_edgeBootstrapNumber_uniformHammingGraph_boundary_int n d r hn hlo hhi)
  push_cast at h2
  linarith

end BoundaryCase

end Papers.arxiv_2403_05927
