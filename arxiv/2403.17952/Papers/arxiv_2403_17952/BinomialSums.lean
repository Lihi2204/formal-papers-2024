module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "Mneimneh-type Binomial
   Sums of Multiple Harmonic-type Sums", arXiv:2403.17952, https://arxiv.org/abs/2403.17952.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_17952.Bell
public import Papers.arxiv_2403_17952.Defs
public import Papers.arxiv_2403_17952.LogIntegrals
public import Papers.arxiv_2403_17952.Stirling

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Mneimneh-type Binomial Sums for $\zeta_k^\star(\{1\}_p; z)$ (Section 3.2; Theorem 1.1)

This module formalizes the first part of Section 3.2 and Theorem 1.1 of Ende Pan and Ce Xu,
*Mneimneh-type Binomial Sums of Multiple Harmonic-type Sums* (`arXiv:2403.17952`):

- Equation `(444)`: inversion formula expressing
  $\zeta_n^\star(\{1\}_p; z) - \zeta_n^\star(\{1\}_p)$ as a linear combination of
  $\log^{p-j}(1 - z) \int_1^z t^{n-1} \log^j(1 - t)\,dt$;
- Equations `(466)`, `(469)`, and `\label{equ-mhn-1-z-mhss-2}`: Mneimneh-type binomial sum
  reductions for $\zeta_k^\star(\{1\}_p; z)$ and $\zeta_k^\star(\{1\}_p)$ proved by affine
  change of variables, trinomial cancellation, and polynomial identity extension;
- Theorem 1.1: finite Bell–Stirling evaluation of
  $\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(\{1\}_p; z)$.

## Main declarations

- `Papers.arxiv_2403_17952.mhtss_replicate_one_sub_eq_sum_integral`
- `Papers.arxiv_2403_17952.binomial_sum_mhtss_replicate_one_eq_cleared`
- `Papers.arxiv_2403_17952.binomial_sum_mhtss_replicate_one_eq_diff`
- `Papers.arxiv_2403_17952.binomial_sum_unsignedHarmonicStar_replicate_one_eq`
- `Papers.arxiv_2403_17952.binomial_sum_mhtss_replicate_one_sub_eq`
- `Papers.arxiv_2403_17952.antitone_last_weighted_eq_bell_stirling`
- `Papers.arxiv_2403_17952.binomial_sum_mhtss_replicate_one_eq`

## Source correspondence

- Equation `(444)`: `mhtss_replicate_one_sub_eq_sum_integral`
- Equations `(466)`, `(469)`: `binomial_sum_mhtss_replicate_one_sub_eq`,
  `binomial_sum_unsignedHarmonicStar_replicate_one_eq`
- Equation `\label{equ-mhn-1-z-mhss-2}`: `binomial_sum_mhtss_replicate_one_eq_diff`
- Theorem 1.1: `binomial_sum_mhtss_replicate_one_eq`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17952

open Finset MeasureTheory Set

section PolynomialExtension

private lemma poly_eval_eq_of_eq_on_Ioi {P Q : Polynomial ℝ}
    (h : ∀ x : ℝ, 0 < x → P.eval x = Q.eval x) (x : ℝ) : P.eval x = Q.eval x := by
  suffices P = Q by rw [this]
  by_contra hne
  have hsub : Ioi (0 : ℝ) ⊆ ((P - Q).roots.toFinset : Set ℝ) := fun t ht ↦ by
    simp [Polynomial.mem_roots (sub_ne_zero.mpr hne), h t ht]
  exact (Ioi_infinite (0 : ℝ)) ((P - Q).roots.toFinset.finite_toSet.subset hsub)

private lemma poly_eval_eq_of_eq_on_Iio {P Q : Polynomial ℝ}
    (h : ∀ x : ℝ, x < 1 → P.eval x = Q.eval x) (x : ℝ) : P.eval x = Q.eval x := by
  suffices P = Q by rw [this]
  by_contra hne
  have hsub : Iio (1 : ℝ) ⊆ ((P - Q).roots.toFinset : Set ℝ) := fun t ht ↦ by
    simp [Polynomial.mem_roots (sub_ne_zero.mpr hne), h t ht]
  exact (Iio_infinite (1 : ℝ)) ((P - Q).roots.toFinset.finite_toSet.subset hsub)

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (t : ℝ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t :=
  map_sum (Polynomial.evalRingHom t) f s

end PolynomialExtension

section Theorem11

private lemma integral_one_to_z_pow_mul_log_one_sub {n : ℕ} (hn : 1 ≤ n) (j : ℕ) {z : ℝ}
    (hz : z < 1) :
    (∫ t in (1 : ℝ)..z, t ^ (n - 1) * Real.log (1 - t) ^ j) =
      (1 / (n : ℝ)) * ∑ l ∈ range (j + 1), (-1 : ℝ) ^ l * (l.factorial : ℝ) * (j.choose l : ℝ) *
        Real.log (1 - z) ^ (j - l) *
          (mhtss n (List.replicate l 1) z -
            MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) := by
  have hint0z : IntervalIntegrable (fun t : ℝ ↦ t ^ (n - 1) * Real.log (1 - t) ^ j) volume 0 z := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    have ht1 : t < 1 := by
      rcases le_or_gt 0 z with hz0 | hz0
      · rw [uIcc_of_le hz0] at ht; exact ht.2.trans_lt hz
      · rw [uIcc_of_ge hz0.le] at ht; exact ht.2.trans_lt zero_lt_one
    exact (continuous_pow (n - 1)).continuousWithinAt.mul
      (((Real.continuousAt_log (sub_pos.mpr ht1).ne').comp
        (continuous_const.sub continuous_id).continuousAt).pow j).continuousWithinAt
  have hint01 : IntervalIntegrable (fun t : ℝ ↦ t ^ (n - 1) * Real.log (1 - t) ^ j) volume 0 1 :=
    intervalIntegrable_pow_mul_log_one_sub (n - 1) j
  have hsplit : (∫ t in (1 : ℝ)..z, t ^ (n - 1) * Real.log (1 - t) ^ j) =
      (∫ t in (0 : ℝ)..z, t ^ (n - 1) * Real.log (1 - t) ^ j) -
        (∫ t in (0 : ℝ)..1, t ^ (n - 1) * Real.log (1 - t) ^ j) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint01.symm hint0z
    rw [intervalIntegral.integral_symm 0 1] at hadd
    linarith
  rw [hsplit, integral_pow_mul_log_one_sub_eq_mhtss hn j hz,
    integral_pow_mul_log_one_sub_eq hn j, sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one]
  ring

private lemma sum_trinomial_div_factorial (A B C : ℝ) (d : ℕ) :
    (∑ j ∈ range (d + 1), ∑ i ∈ range (j + 1),
        A ^ (d - j) * B ^ (j - i) * C ^ i /
          (((d - j).factorial : ℝ) * ((j - i).factorial : ℝ) * (i.factorial : ℝ))) =
      (A + B + C) ^ d / (d.factorial : ℝ) := by
  have hd0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [eq_div_iff hd0, sum_mul]
  have hinner : ∀ j ∈ range (d + 1),
      (∑ i ∈ range (j + 1),
          A ^ (d - j) * B ^ (j - i) * C ^ i /
            (((d - j).factorial : ℝ) * ((j - i).factorial : ℝ) * (i.factorial : ℝ))) *
          (d.factorial : ℝ) =
        (d.choose j : ℝ) * A ^ (d - j) * (B + C) ^ j := fun j hj ↦ by
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hcd : (d.factorial : ℝ) =
        (d.choose j : ℝ) * (j.factorial : ℝ) * ((d - j).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjd).symm
    have hdj_ne : ((d - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [add_comm B C, add_pow, mul_sum, sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hcj : (j.factorial : ℝ) =
        (j.choose i : ℝ) * (i.factorial : ℝ) * ((j - i).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hij).symm
    have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hji_ne : ((j - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hcd, hcj]
    field_simp [hdj_ne, hji_ne, hi_ne]
  rw [sum_congr rfl hinner, add_assoc A B C, add_comm A (B + C), add_pow]
  exact sum_congr rfl fun _ _ ↦ by ring

private lemma sum_binomial_div_factorial (A B : ℝ) (d : ℕ) :
    (∑ j ∈ range (d + 1), A ^ (d - j) * B ^ j / (((d - j).factorial : ℝ) * (j.factorial : ℝ))) =
      (A + B) ^ d / (d.factorial : ℝ) := by
  have h := sum_trinomial_div_factorial A B 0 d
  rw [add_zero] at h
  rw [← h]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_range_succ']
  have h0 : (∑ i ∈ range j, A ^ (d - j) * B ^ (j - (i + 1)) * (0 : ℝ) ^ (i + 1) /
      (((d - j).factorial : ℝ) * ((j - (i + 1)).factorial : ℝ) * ((i + 1).factorial : ℝ))) = 0 :=
    sum_eq_zero fun i _ ↦ by simp [zero_pow (Nat.succ_ne_zero i)]
  rw [h0, zero_add]
  simp

/-- Logarithmic-integral inversion formula for $z$-weighted multiple harmonic star sums of
repeated ones: for $1 \le n$, $p \in \mathbb{N}_0$, and $z < 1$,
$\zeta_n^\star(\{1\}_p; z) - \zeta_n^\star(\{1\}_p)
  = \frac{n}{p!} \sum_{j=0}^p (-1)^j \binom{p}{j} \log^{p-j}(1 - z)
      \int_1^z t^{n-1} \log^j(1 - t)\,dt$. -/
theorem mhtss_replicate_one_sub_eq_sum_integral {n : ℕ} (hn : 1 ≤ n) (p : ℕ) {z : ℝ} (hz : z < 1) :
    mhtss n (List.replicate p 1) z - MultipleZeta.unsignedHarmonicStar n (List.replicate p 1) =
      ((n : ℝ) / (p.factorial : ℝ)) *
        ∑ j ∈ range (p + 1), (-1 : ℝ) ^ j * (p.choose j : ℝ) * Real.log (1 - z) ^ (p - j) *
          ∫ t in (1 : ℝ)..z, t ^ (n - 1) * Real.log (1 - t) ^ j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  simp_rw [integral_one_to_z_pow_mul_log_one_sub hn _ hz]
  have hstep1 :
      ((n : ℝ) / (p.factorial : ℝ)) *
        ∑ j ∈ range (p + 1), (-1 : ℝ) ^ j * (p.choose j : ℝ) * Real.log (1 - z) ^ (p - j) *
          ((1 / (n : ℝ)) * ∑ l ∈ range (j + 1), (-1 : ℝ) ^ l * (l.factorial : ℝ) *
            (j.choose l : ℝ) * Real.log (1 - z) ^ (j - l) *
            (mhtss n (List.replicate l 1) z -
              MultipleZeta.unsignedHarmonicStar n (List.replicate l 1))) =
      ∑ j ∈ range (p + 1), ∑ l ∈ range (j + 1),
        (mhtss n (List.replicate l 1) z -
            MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
          ((-1 : ℝ) ^ (j - l) * Real.log (1 - z) ^ (p - l) /
            (((p - j).factorial : ℝ) * ((j - l).factorial : ℝ))) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjp : j ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hcp : (p.factorial : ℝ) =
        (p.choose j : ℝ) * (j.factorial : ℝ) * ((p - j).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjp).symm
    have hpj_ne : ((p - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun l hl ↦ ?_
    have hlj : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hcj : (j.factorial : ℝ) =
        (j.choose l : ℝ) * (l.factorial : ℝ) * ((j - l).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hlj).symm
    have hjl_ne : ((j - l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hl_ne : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ l = (-1 : ℝ) ^ (j - l) := by
      rw [← pow_add, show j + l = (j - l) + 2 * l by omega, pow_add]; simp
    have hlog : Real.log (1 - z) ^ (p - j) * Real.log (1 - z) ^ (j - l) =
        Real.log (1 - z) ^ (p - l) := by
      rw [← pow_add, show p - j + (j - l) = p - l by omega]
    have hchoose_simp :
        (p.choose j : ℝ) * (l.factorial : ℝ) * (j.choose l : ℝ) / (p.factorial : ℝ) =
          1 / (((p - j).factorial : ℝ) * ((j - l).factorial : ℝ)) := by
      have hpj_pos : (p.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjp).ne'
      have hjl_pos : (j.choose l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hlj).ne'
      rw [hcp, hcj]
      field_simp [hpj_pos, hjl_pos, hpj_ne, hjl_ne, hl_ne]
    calc ((n : ℝ) / (p.factorial : ℝ)) *
            ((-1 : ℝ) ^ j * (p.choose j : ℝ) * Real.log (1 - z) ^ (p - j) *
              ((1 / (n : ℝ)) * ((-1 : ℝ) ^ l * (l.factorial : ℝ) * (j.choose l : ℝ) *
                Real.log (1 - z) ^ (j - l) *
                (mhtss n (List.replicate l 1) z -
                  MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)))))
        = (mhtss n (List.replicate l 1) z -
              MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
            (((-1 : ℝ) ^ j * (-1 : ℝ) ^ l) *
              (Real.log (1 - z) ^ (p - j) * Real.log (1 - z) ^ (j - l)) *
              ((p.choose j : ℝ) * (l.factorial : ℝ) * (j.choose l : ℝ) / (p.factorial : ℝ)) *
              ((n : ℝ) * (1 / (n : ℝ)))) := by ring
      _ = (mhtss n (List.replicate l 1) z -
              MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
            ((-1 : ℝ) ^ (j - l) * Real.log (1 - z) ^ (p - l) /
              (((p - j).factorial : ℝ) * ((j - l).factorial : ℝ))) := by
            rw [hsign, hlog, hchoose_simp, mul_one_div_cancel hn0]; ring
  rw [hstep1]
  -- Swap sums `(j, l)` with `l ≤ j ≤ p` to `(l, k = j - l)`
  have hswap :
      (∑ j ∈ range (p + 1), ∑ l ∈ range (j + 1),
          (mhtss n (List.replicate l 1) z -
              MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
            ((-1 : ℝ) ^ (j - l) * Real.log (1 - z) ^ (p - l) /
              (((p - j).factorial : ℝ) * ((j - l).factorial : ℝ)))) =
      ∑ l ∈ range (p + 1),
        (mhtss n (List.replicate l 1) z -
            MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
          ∑ k ∈ range (p - l + 1),
            Real.log (1 - z) ^ (p - l - k) * (-Real.log (1 - z)) ^ k /
              (((p - l - k).factorial : ℝ) * (k.factorial : ℝ)) := by
    let S := (range (p + 1)).sigma fun j ↦ range (j + 1)
    let T := (range (p + 1)).sigma fun l ↦ range (p - l + 1)
    have h1 : (∑ j ∈ range (p + 1), ∑ l ∈ range (j + 1),
        (mhtss n (List.replicate l 1) z -
            MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
          ((-1 : ℝ) ^ (j - l) * Real.log (1 - z) ^ (p - l) /
            (((p - j).factorial : ℝ) * ((j - l).factorial : ℝ)))) =
        ∑ q ∈ S, (mhtss n (List.replicate q.2 1) z -
            MultipleZeta.unsignedHarmonicStar n (List.replicate q.2 1)) *
          ((-1 : ℝ) ^ (q.1 - q.2) * Real.log (1 - z) ^ (p - q.2) /
            (((p - q.1).factorial : ℝ) * ((q.1 - q.2).factorial : ℝ))) := by
      dsimp only [S]
      rw [sum_sigma]
    have h2 : (∑ l ∈ range (p + 1),
        (mhtss n (List.replicate l 1) z -
            MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
          ∑ k ∈ range (p - l + 1),
            Real.log (1 - z) ^ (p - l - k) * (-Real.log (1 - z)) ^ k /
              (((p - l - k).factorial : ℝ) * (k.factorial : ℝ))) =
        ∑ q ∈ T, (mhtss n (List.replicate q.1 1) z -
            MultipleZeta.unsignedHarmonicStar n (List.replicate q.1 1)) *
          (Real.log (1 - z) ^ (p - q.1 - q.2) * (-Real.log (1 - z)) ^ q.2 /
            (((p - q.1 - q.2).factorial : ℝ) * (q.2.factorial : ℝ))) := by
      simp_rw [mul_sum]
      dsimp only [T]
      rw [sum_sigma]
    rw [h1, h2]
    refine sum_bij (fun q _ ↦ ⟨q.2, q.1 - q.2⟩)
      (fun q hq ↦ by
        simp only [S, T, mem_sigma, Finset.mem_range] at hq ⊢; omega)
      (fun q₁ hq₁ q₂ hq₂ h ↦ by
        rcases q₁ with ⟨j₁, l₁⟩; rcases q₂ with ⟨j₂, l₂⟩
        simp only [S, mem_sigma, Finset.mem_range] at hq₁ hq₂
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        obtain ⟨hl, hj⟩ := h
        subst hl
        have hj' : j₁ = j₂ := by omega
        subst hj'; rfl)
      (fun r hr ↦ ⟨⟨r.1 + r.2, r.1⟩,
        by simp only [S, T, mem_sigma, Finset.mem_range] at hr ⊢; omega, by simp⟩)
      fun q hq ↦ by
        simp only [S, mem_sigma, Finset.mem_range] at hq
        have hsub : p - q.2 - (q.1 - q.2) = p - q.1 := by omega
        have hpow : Real.log (1 - z) ^ (p - q.1) * (-Real.log (1 - z)) ^ (q.1 - q.2) =
            (-1 : ℝ) ^ (q.1 - q.2) * Real.log (1 - z) ^ (p - q.2) := by
          rw [neg_eq_neg_one_mul, mul_pow, ← mul_assoc, mul_comm (Real.log (1 - z) ^ (p - q.1)),
            mul_assoc, ← pow_add, show p - q.1 + (q.1 - q.2) = p - q.2 by omega]
        rw [hsub, hpow]
  rw [hswap]
  simp_rw [sum_binomial_div_factorial, add_neg_cancel]
  rw [sum_range_succ]
  have hprev : (∑ l ∈ range p,
      (mhtss n (List.replicate l 1) z -
          MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
        ((0 : ℝ) ^ (p - l) / ((p - l).factorial : ℝ))) = 0 :=
    sum_eq_zero fun l hl ↦ by
      have hne : p - l ≠ 0 := by have := mem_range.mp hl; omega
      simp [zero_pow hne]
  rw [hprev, zero_add]
  simp

private lemma binomial_sum_mhtss_replicate_one_sub_of_pos {n : ℕ} (hn : 1 ≤ n) (p : ℕ)
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : z < 1) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        (mhtss k (List.replicate p 1) z -
          MultipleZeta.unsignedHarmonicStar k (List.replicate p 1))) =
      (x + y) ^ n * (mhtss n (List.replicate p 1) ((x * z + y) / (x + y)) -
        MultipleZeta.unsignedHarmonicStar n (List.replicate p 1)) := by
  have hxy : 0 < x + y := by linarith
  have hw_lt : (x * z + y) / (x + y) < 1 := by
    rw [div_lt_one hxy]; nlinarith
  have h1z : 0 < 1 - z := sub_pos.mpr hz
  have hxy_x : 0 < (x + y) / x := div_pos hxy hx
  have h1w : 1 - (x * z + y) / (x + y) = (1 - z) * x / (x + y) := by
    field_simp [hxy.ne']; ring
  -- Step 1: substitute eq (444) for k ≥ 1 (k = 0 term vanishes)
  have hstep1 :
      (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
          (mhtss k (List.replicate p 1) z -
            MultipleZeta.unsignedHarmonicStar k (List.replicate p 1))) =
      (n : ℝ) * x * ∑ j ∈ range (p + 1),
        ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
          (Real.log (1 - z) ^ (p - j) / ((p - j).factorial : ℝ)) *
          ∫ t in (1 : ℝ)..z, Real.log (1 - t) ^ j * (x * t + y) ^ (n - 1) := by
    rw [sum_range_succ']
    have h0 : x ^ 0 * y ^ (n - 0) * (n.choose 0 : ℝ) *
        (mhtss 0 (List.replicate p 1) z -
          MultipleZeta.unsignedHarmonicStar 0 (List.replicate p 1)) = 0 := by
      cases p with
      | zero => simp
      | succ p =>
        rw [List.replicate_succ, mhtss_zero_of_ne_nil (List.cons_ne_nil _ _),
          MultipleZeta.unsignedHarmonicStar_zero_of_ne_nil (List.cons_ne_nil _ _)]
        simp
    rw [h0, add_zero]
    have hrew_k : ∀ k ∈ range n,
        x ^ (k + 1) * y ^ (n - (k + 1)) * (n.choose (k + 1) : ℝ) *
            (mhtss (k + 1) (List.replicate p 1) z -
              MultipleZeta.unsignedHarmonicStar (k + 1) (List.replicate p 1)) =
          ∑ j ∈ range (p + 1),
            (n : ℝ) * x * (((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
              (Real.log (1 - z) ^ (p - j) / ((p - j).factorial : ℝ))) *
              (((n - 1).choose k : ℝ) * (x ^ k * y ^ (n - 1 - k)) *
                ∫ t in (1 : ℝ)..z, t ^ k * Real.log (1 - t) ^ j) := fun k hk ↦ by
      rw [mhtss_replicate_one_sub_eq_sum_integral (Nat.succ_pos k) p hz, Nat.succ_sub_one,
        mul_sum, mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjp : j ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hcp : (p.factorial : ℝ) =
          (p.choose j : ℝ) * (j.factorial : ℝ) * ((p - j).factorial : ℝ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjp).symm
      have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hpj_ne : ((p - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hch : (k + 1 : ℕ) * n.choose (k + 1) = n * (n - 1).choose k := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [Nat.add_sub_cancel, Nat.choose_succ_succ, mul_add]
        have h1 := Nat.choose_succ_right_eq m k
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        zify [hk_le] at h1 ⊢
        linarith
      have hch_r : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
          (n : ℝ) * ((n - 1).choose k : ℝ) := by exact_mod_cast hch
      have hsub : n - (k + 1) = n - 1 - k := by omega
      rw [hsub, pow_succ, hcp]
      have hchoose_j : (p.choose j : ℝ) / ((p.choose j : ℝ) * (j.factorial : ℝ) *
          ((p - j).factorial : ℝ)) = 1 / ((j.factorial : ℝ) * ((p - j).factorial : ℝ)) := by
        have hpos : (p.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjp).ne'
        field_simp [hpos, hj_ne, hpj_ne]
      calc x ^ k * x * y ^ (n - 1 - k) * (n.choose (k + 1) : ℝ) *
              (((k + 1 : ℕ) : ℝ) / ((p.choose j : ℝ) * (j.factorial : ℝ) *
                ((p - j).factorial : ℝ)) *
                ((-1 : ℝ) ^ j * (p.choose j : ℝ) * Real.log (1 - z) ^ (p - j) *
                  ∫ t in (1 : ℝ)..z, t ^ k * Real.log (1 - t) ^ j))
          = (((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ)) *
              ((p.choose j : ℝ) / ((p.choose j : ℝ) * (j.factorial : ℝ) *
                ((p - j).factorial : ℝ))) *
              (x * (x ^ k * y ^ (n - 1 - k)) * (-1 : ℝ) ^ j * Real.log (1 - z) ^ (p - j) *
                ∫ t in (1 : ℝ)..z, t ^ k * Real.log (1 - t) ^ j) := by ring
        _ = (n : ℝ) * ((n - 1).choose k : ℝ) *
              (1 / ((j.factorial : ℝ) * ((p - j).factorial : ℝ))) *
              (x * (x ^ k * y ^ (n - 1 - k)) * (-1 : ℝ) ^ j * Real.log (1 - z) ^ (p - j) *
                ∫ t in (1 : ℝ)..z, t ^ k * Real.log (1 - t) ^ j) := by rw [hch_r, hchoose_j]
        _ = (n : ℝ) * x * (((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
              (Real.log (1 - z) ^ (p - j) / ((p - j).factorial : ℝ))) *
              (((n - 1).choose k : ℝ) * (x ^ k * y ^ (n - 1 - k)) *
                ∫ t in (1 : ℝ)..z, t ^ k * Real.log (1 - t) ^ j) := by ring
    rw [sum_congr rfl hrew_k, sum_comm, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sum, mul_assoc]
    congr 2
    have hint_k : ∀ k ∈ range n,
        IntervalIntegrable
          (fun t : ℝ ↦ ((n - 1).choose k : ℝ) * (x ^ k * y ^ (n - 1 - k)) *
            (t ^ k * Real.log (1 - t) ^ j)) volume 1 z := fun k _ ↦ by
      refine ((intervalIntegrable_pow_mul_log_one_sub k j).symm.trans ?_).const_mul _
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      have ht1 : t < 1 := by
        rcases le_or_gt 0 z with hz0 | hz0
        · rw [uIcc_of_le hz0] at ht; exact ht.2.trans_lt hz
        · rw [uIcc_of_ge hz0.le] at ht; exact ht.2.trans_lt zero_lt_one
      exact (continuous_pow k).continuousWithinAt.mul
        (((Real.continuousAt_log (sub_pos.mpr ht1).ne').comp
          (continuous_const.sub continuous_id).continuousAt).pow j).continuousWithinAt
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum hint_k]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show n = n - 1 + 1 by omega, add_pow, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]; ring
  -- Step 2: affine substitution v = (x t + y) / (x + y)
  have hsubst : ∀ j : ℕ,
      (n : ℝ) * x * (∫ t in (1 : ℝ)..z, Real.log (1 - t) ^ j * (x * t + y) ^ (n - 1)) =
        (n : ℝ) * (x + y) ^ n * ∑ i ∈ range (j + 1),
          (j.choose i : ℝ) * Real.log ((x + y) / x) ^ (j - i) *
            ∫ v in (1 : ℝ)..((x * z + y) / (x + y)), v ^ (n - 1) * Real.log (1 - v) ^ i := by
    intro j
    let c : ℝ := x / (x + y)
    let d : ℝ := y / (x + y)
    have hc_pos : 0 < c := div_pos hx hxy
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun v : ℝ ↦ Real.log ((x + y) / x * (1 - v)) ^ j * v ^ (n - 1)) hc_pos.ne' d
      (a := (1 : ℝ)) (b := z)
    have hcd1 : c * 1 + d = 1 := by dsimp only [c, d]; field_simp [hxy.ne']
    have hcdz : c * z + d = (x * z + y) / (x + y) := by dsimp only [c, d]; field_simp [hxy.ne']
    rw [hcd1, hcdz] at hcomp
    have hcongr_t : (∫ t in (1 : ℝ)..z, Real.log (1 - t) ^ j * (x * t + y) ^ (n - 1)) =
        (x + y) ^ (n - 1) * ∫ t in (1 : ℝ)..z,
          Real.log ((x + y) / x * (1 - (c * t + d))) ^ j * (c * t + d) ^ (n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have harg : (x + y) / x * (1 - (c * t + d)) = 1 - t := by
        dsimp only [c, d]; field_simp [hx.ne', hxy.ne']; ring
      have hlin : x * t + y = (x + y) * (c * t + d) := by
        dsimp only [c, d]; field_simp [hxy.ne']
      rw [harg, hlin, mul_pow]; ring
    rw [hcongr_t, hcomp, smul_eq_mul]
    have hpref : (n : ℝ) * x * ((x + y) ^ (n - 1) * (c⁻¹ *
        ∫ v in (1 : ℝ)..((x * z + y) / (x + y)),
          Real.log ((x + y) / x * (1 - v)) ^ j * v ^ (n - 1))) =
        (n : ℝ) * (x + y) ^ n * ∫ v in (1 : ℝ)..((x * z + y) / (x + y)),
          Real.log ((x + y) / x * (1 - v)) ^ j * v ^ (n - 1) := by
      dsimp only [c]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hx.ne', hxy.ne']
    rw [hpref]
    congr 1
    have hlog_exp : (∫ v in (1 : ℝ)..((x * z + y) / (x + y)),
          Real.log ((x + y) / x * (1 - v)) ^ j * v ^ (n - 1)) =
        ∫ v in (1 : ℝ)..((x * z + y) / (x + y)),
          ∑ i ∈ range (j + 1), (j.choose i : ℝ) * Real.log ((x + y) / x) ^ (j - i) *
            (v ^ (n - 1) * Real.log (1 - v) ^ i) := by
      conv_lhs => rw [intervalIntegral.integral_symm]
      conv_rhs => rw [intervalIntegral.integral_symm]
      rw [intervalIntegral.integral_of_le hw_lt.le, intervalIntegral.integral_of_le hw_lt.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      rw [Real.log_mul hxy_x.ne' (sub_pos.mpr hv.2).ne', add_comm, add_pow, sum_mul]
      exact sum_congr rfl fun _ _ ↦ by ring
    have hint_v : ∀ i ∈ range (j + 1),
        IntervalIntegrable (fun v : ℝ ↦ (j.choose i : ℝ) * Real.log ((x + y) / x) ^ (j - i) *
          (v ^ (n - 1) * Real.log (1 - v) ^ i)) volume 1 ((x * z + y) / (x + y)) := fun i _ ↦ by
      refine ((intervalIntegrable_pow_mul_log_one_sub (n - 1) i).symm.trans ?_).const_mul _
      refine ContinuousOn.intervalIntegrable fun v hv ↦ ?_
      have hv1 : v < 1 := by
        rcases le_or_gt 0 ((x * z + y) / (x + y)) with hw0 | hw0
        · rw [uIcc_of_le hw0] at hv; exact hv.2.trans_lt hw_lt
        · rw [uIcc_of_ge hw0.le] at hv; exact hv.2.trans_lt zero_lt_one
      exact (continuous_pow (n - 1)).continuousWithinAt.mul
        (((Real.continuousAt_log (sub_pos.mpr hv1).ne').comp
          (continuous_const.sub continuous_id).continuousAt).pow i).continuousWithinAt
    rw [hlog_exp, intervalIntegral.integral_finsetSum hint_v]
    simp_rw [intervalIntegral.integral_const_mul]
  -- Step 3: apply integral_one_to_z_pow_mul_log_one_sub and trinomial cancellation
  rw [hstep1, mul_sum]
  have hstep2 :
      (∑ j ∈ range (p + 1), (n : ℝ) * x *
          (((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
            (Real.log (1 - z) ^ (p - j) / ((p - j).factorial : ℝ)) *
            ∫ t in (1 : ℝ)..z, Real.log (1 - t) ^ j * (x * t + y) ^ (n - 1))) =
      (x + y) ^ n * ∑ j ∈ range (p + 1), ∑ i ∈ range (j + 1), ∑ l ∈ range (i + 1),
        (mhtss n (List.replicate l 1) ((x * z + y) / (x + y)) -
          MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
        ((-1 : ℝ) ^ (j - i) * (-1 : ℝ) ^ (i - l) *
          Real.log (1 - z) ^ (p - j) * Real.log ((x + y) / x) ^ (j - i) *
          Real.log ((1 - z) * x / (x + y)) ^ (i - l) /
          (((p - j).factorial : ℝ) * ((j - i).factorial : ℝ) * ((i - l).factorial : ℝ))) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hrearr : (n : ℝ) * x *
        (((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
          (Real.log (1 - z) ^ (p - j) / ((p - j).factorial : ℝ)) *
          ∫ t in (1 : ℝ)..z, Real.log (1 - t) ^ j * (x * t + y) ^ (n - 1)) =
        (((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
          (Real.log (1 - z) ^ (p - j) / ((p - j).factorial : ℝ))) *
          ((n : ℝ) * x * ∫ t in (1 : ℝ)..z, Real.log (1 - t) ^ j * (x * t + y) ^ (n - 1)) := by
      ring
    rw [hrearr, hsubst j, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hcj : (j.factorial : ℝ) =
        (j.choose i : ℝ) * (i.factorial : ℝ) * ((j - i).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hij).symm
    have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hji_ne : ((j - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpj_ne : ((p - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [integral_one_to_z_pow_mul_log_one_sub hn i hw_lt, h1w, mul_sum, mul_sum, mul_sum,
      mul_sum, mul_sum]
    refine sum_congr rfl fun l hl ↦ ?_
    have hli : l ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hl)
    have hci : (i.factorial : ℝ) =
        (i.choose l : ℝ) * (l.factorial : ℝ) * ((i - l).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hli).symm
    have hl_ne : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hil_ne : ((i - l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ l = (-1 : ℝ) ^ (j - i) * (-1 : ℝ) ^ (i - l) := by
      rw [← pow_add, ← pow_add, show j + l = (j - i) + (i - l) + 2 * l by omega, pow_add]; simp
    have hch_pos1 : (j.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hij).ne'
    have hch_pos2 : (i.choose l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hli).ne'
    have hcomb : (j.choose i : ℝ) * ((l.factorial : ℝ) * (i.choose l : ℝ)) / (j.factorial : ℝ) =
        1 / (((j - i).factorial : ℝ) * ((i - l).factorial : ℝ)) := by
      rw [hcj, hci]; field_simp [hch_pos1, hch_pos2, hl_ne, hil_ne, hji_ne]
    calc (((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
            (Real.log (1 - z) ^ (p - j) / ((p - j).factorial : ℝ))) *
          ((n : ℝ) * (x + y) ^ n *
            ((j.choose i : ℝ) * Real.log ((x + y) / x) ^ (j - i) *
              ((1 / (n : ℝ)) * ((-1 : ℝ) ^ l * (l.factorial : ℝ) * (i.choose l : ℝ) *
                Real.log ((1 - z) * x / (x + y)) ^ (i - l) *
                (mhtss n (List.replicate l 1) ((x * z + y) / (x + y)) -
                  MultipleZeta.unsignedHarmonicStar n (List.replicate l 1))))))
        = (x + y) ^ n *
          ((mhtss n (List.replicate l 1) ((x * z + y) / (x + y)) -
              MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
            (((-1 : ℝ) ^ j * (-1 : ℝ) ^ l) *
              ((j.choose i : ℝ) * ((l.factorial : ℝ) * (i.choose l : ℝ)) / (j.factorial : ℝ)) *
              ((n : ℝ) * (1 / (n : ℝ))) *
              Real.log (1 - z) ^ (p - j) * Real.log ((x + y) / x) ^ (j - i) *
              Real.log ((1 - z) * x / (x + y)) ^ (i - l) / ((p - j).factorial : ℝ))) := by ring
      _ = (x + y) ^ n *
          ((mhtss n (List.replicate l 1) ((x * z + y) / (x + y)) -
              MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
            ((-1 : ℝ) ^ (j - i) * (-1 : ℝ) ^ (i - l) *
              Real.log (1 - z) ^ (p - j) * Real.log ((x + y) / x) ^ (j - i) *
              Real.log ((1 - z) * x / (x + y)) ^ (i - l) /
              (((p - j).factorial : ℝ) * ((j - i).factorial : ℝ) * ((i - l).factorial : ℝ)))) := by
            rw [hsign, hcomb, mul_one_div_cancel hn0]; ring
  rw [hstep2]
  congr 1
  -- Reindex triple sum `(j, i, l)` with `l ≤ i ≤ j ≤ p` to `(l, j' = j - l, i' = i - l)`
  let A : ℝ := Real.log (1 - z)
  let B : ℝ := -Real.log ((x + y) / x)
  let C : ℝ := -Real.log ((1 - z) * x / (x + y))
  have hABC : A + B + C = 0 := by
    dsimp only [A, B, C]
    have hprod : ((x + y) / x) * ((1 - z) * x / (x + y)) = 1 - z := by
      field_simp [hx.ne', hxy.ne']
    have hlog := Real.log_mul hxy_x.ne' (div_pos (mul_pos h1z hx) hxy).ne'
    rw [hprod] at hlog
    linarith
  have hreindex :
      (∑ j ∈ range (p + 1), ∑ i ∈ range (j + 1), ∑ l ∈ range (i + 1),
          (mhtss n (List.replicate l 1) ((x * z + y) / (x + y)) -
            MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
          ((-1 : ℝ) ^ (j - i) * (-1 : ℝ) ^ (i - l) *
            Real.log (1 - z) ^ (p - j) * Real.log ((x + y) / x) ^ (j - i) *
            Real.log ((1 - z) * x / (x + y)) ^ (i - l) /
            (((p - j).factorial : ℝ) * ((j - i).factorial : ℝ) * ((i - l).factorial : ℝ)))) =
      ∑ l ∈ range (p + 1),
        (mhtss n (List.replicate l 1) ((x * z + y) / (x + y)) -
          MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
        ∑ j' ∈ range (p - l + 1), ∑ i' ∈ range (j' + 1),
          A ^ ((p - l) - j') * B ^ (j' - i') * C ^ i' /
            ((((p - l) - j').factorial : ℝ) * ((j' - i').factorial : ℝ) * (i'.factorial : ℝ)) := by
    let S := ((range (p + 1)).sigma fun j ↦ range (j + 1)).sigma fun ji ↦ range (ji.2 + 1)
    let T := ((range (p + 1)).sigma fun l ↦ range (p - l + 1)).sigma fun lj ↦ range (lj.2 + 1)
    have h1 : (∑ j ∈ range (p + 1), ∑ i ∈ range (j + 1), ∑ l ∈ range (i + 1),
          (mhtss n (List.replicate l 1) ((x * z + y) / (x + y)) -
            MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
          ((-1 : ℝ) ^ (j - i) * (-1 : ℝ) ^ (i - l) *
            Real.log (1 - z) ^ (p - j) * Real.log ((x + y) / x) ^ (j - i) *
            Real.log ((1 - z) * x / (x + y)) ^ (i - l) /
            (((p - j).factorial : ℝ) * ((j - i).factorial : ℝ) * ((i - l).factorial : ℝ)))) =
        ∑ q ∈ S,
          (mhtss n (List.replicate q.2 1) ((x * z + y) / (x + y)) -
            MultipleZeta.unsignedHarmonicStar n (List.replicate q.2 1)) *
          ((-1 : ℝ) ^ (q.1.1 - q.1.2) * (-1 : ℝ) ^ (q.1.2 - q.2) *
            Real.log (1 - z) ^ (p - q.1.1) * Real.log ((x + y) / x) ^ (q.1.1 - q.1.2) *
            Real.log ((1 - z) * x / (x + y)) ^ (q.1.2 - q.2) /
            (((p - q.1.1).factorial : ℝ) * ((q.1.1 - q.1.2).factorial : ℝ) *
              ((q.1.2 - q.2).factorial : ℝ))) := by
      rw [sum_sigma, sum_sigma]
    have h2 : (∑ l ∈ range (p + 1),
        (mhtss n (List.replicate l 1) ((x * z + y) / (x + y)) -
          MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
        ∑ j' ∈ range (p - l + 1), ∑ i' ∈ range (j' + 1),
          A ^ ((p - l) - j') * B ^ (j' - i') * C ^ i' /
            ((((p - l) - j').factorial : ℝ) * ((j' - i').factorial : ℝ) * (i'.factorial : ℝ))) =
        ∑ q ∈ T,
          (mhtss n (List.replicate q.1.1 1) ((x * z + y) / (x + y)) -
            MultipleZeta.unsignedHarmonicStar n (List.replicate q.1.1 1)) *
          (A ^ ((p - q.1.1) - q.1.2) * B ^ (q.1.2 - q.2) * C ^ q.2 /
            ((((p - q.1.1) - q.1.2).factorial : ℝ) * ((q.1.2 - q.2).factorial : ℝ) *
              (q.2.factorial : ℝ))) := by
      simp_rw [mul_sum]
      rw [sum_sigma, sum_sigma]
    rw [h1, h2]
    refine sum_bij (fun q _ ↦ ⟨⟨q.2, q.1.1 - q.2⟩, q.1.2 - q.2⟩)
      (fun q hq ↦ by simp only [S, T, mem_sigma, Finset.mem_range] at hq ⊢; omega)
      (fun q₁ hq₁ q₂ hq₂ h ↦ by
        rcases q₁ with ⟨⟨j₁, i₁⟩, l₁⟩; rcases q₂ with ⟨⟨j₂, i₂⟩, l₂⟩
        simp only [S, mem_sigma, Finset.mem_range] at hq₁ hq₂
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        obtain ⟨⟨hl, hj⟩, hi⟩ := h
        subst hl
        have hj' : j₁ = j₂ := by omega
        have hi' : i₁ = i₂ := by omega
        subst hj'; subst hi'; rfl)
      (fun r hr ↦ ⟨⟨⟨r.1.1 + r.1.2, r.1.1 + r.2⟩, r.1.1⟩,
        by simp only [S, T, mem_sigma, Finset.mem_range] at hr ⊢; omega,
        by simp⟩)
      fun q hq ↦ by
        simp only [S, mem_sigma, Finset.mem_range] at hq
        have hs1 : p - q.2 - (q.1.1 - q.2) = p - q.1.1 := by omega
        have hs2 : q.1.1 - q.2 - (q.1.2 - q.2) = q.1.1 - q.1.2 := by omega
        rw [hs1, hs2]
        dsimp only [A, B, C]
        rw [neg_eq_neg_one_mul (Real.log ((x + y) / x)),
          neg_eq_neg_one_mul (Real.log ((1 - z) * x / (x + y))), mul_pow, mul_pow]
        ring
  rw [hreindex]
  simp_rw [sum_trinomial_div_factorial A B C, hABC]
  rw [sum_range_succ]
  have hprev : (∑ l ∈ range p,
      (mhtss n (List.replicate l 1) ((x * z + y) / (x + y)) -
        MultipleZeta.unsignedHarmonicStar n (List.replicate l 1)) *
      ((0 : ℝ) ^ (p - l) / ((p - l).factorial : ℝ))) = 0 :=
    sum_eq_zero fun l hl ↦ by
      have hne : p - l ≠ 0 := by have := Finset.mem_range.mp hl; omega
      simp [zero_pow hne]
  rw [hprev, zero_add]
  simp

private lemma mhtss_replicate_one_eq_poly (n p : ℕ) :
    ∃ P : Polynomial ℝ, ∀ z : ℝ, mhtss n (List.replicate p 1) z = P.eval z := by
  induction p generalizing n with
  | zero => exact ⟨Polynomial.X ^ n, fun z ↦ by simp⟩
  | succ p ih =>
    choose Q hQ using fun m : ℕ ↦ ih m
    refine ⟨∑ m ∈ Icc 1 n, Polynomial.C (1 / (m : ℝ)) * Q m, fun z ↦ ?_⟩
    rw [List.replicate_succ, mhtss_cons, eval_finset_sum]
    refine sum_congr rfl fun m _ ↦ by simp [hQ m]

/-- Cleared-denominator polynomial form of the Mneimneh-type binomial sum identity for
$\zeta_k^\star(\{1\}_p; z)$: for all $x, y, z \in \mathbb{R}$, $n \in \mathbb{N}_0$, and
$1 \le p$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(\{1\}_p; z)
  = \sum_{n \ge n_1 \ge \cdots \ge n_p \ge 1}
      \frac{(x + y)^{n - n_p} \bigl((x z + y)^{n_p} - y^{n_p}\bigr)}{n_1 \cdots n_p}$. -/
theorem binomial_sum_mhtss_replicate_one_eq_cleared (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (x y z : ℝ) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        mhtss k (List.replicate p 1) z) =
      ∑ u : {u : Fin p → Fin n // Antitone u},
        (x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
          ((x * z + y) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
            y ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℝ)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simp only [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [List.replicate_succ]
  · have hpos : ∀ a b c : ℝ, 0 < a → 0 < b → c < 1 →
        (∑ k ∈ range (n + 1), a ^ k * b ^ (n - k) * (n.choose k : ℝ) *
            mhtss k (List.replicate (q + 1) 1) c) =
          ∑ u : {u : Fin (q + 1) → Fin n // Antitone u},
            (a + b) ^ (n - ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) *
              ((a * c + b) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) -
                b ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) /
              ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ)) := fun a b c ha hb hc ↦ by
      have h1 := binomial_sum_mhtss_replicate_one_sub_of_pos hn (q + 1) ha hb hc
      have h0 := binomial_sum_mhtss_replicate_one_sub_of_pos hn (q + 1) ha hb zero_lt_one
      have hm0 : ∀ k : ℕ, mhtss k (List.replicate (q + 1) 1) 0 = 0 := fun k ↦ by
        rw [List.replicate_succ]; exact mhtss_zero_right k (List.cons_ne_nil _ _)
      have hdiff : (∑ k ∈ range (n + 1), a ^ k * b ^ (n - k) * (n.choose k : ℝ) *
            mhtss k (List.replicate (q + 1) 1) c) =
          (a + b) ^ n * (mhtss n (List.replicate (q + 1) 1) ((a * c + b) / (a + b)) -
            mhtss n (List.replicate (q + 1) 1) (b / (a + b))) := by
        simp_rw [hm0, zero_sub, mul_zero, zero_add] at h0
        have hsub : (∑ k ∈ range (n + 1), a ^ k * b ^ (n - k) * (n.choose k : ℝ) *
              mhtss k (List.replicate (q + 1) 1) c) =
            (∑ k ∈ range (n + 1), a ^ k * b ^ (n - k) * (n.choose k : ℝ) *
              (mhtss k (List.replicate (q + 1) 1) c -
                MultipleZeta.unsignedHarmonicStar k (List.replicate (q + 1) 1))) -
            (∑ k ∈ range (n + 1), a ^ k * b ^ (n - k) * (n.choose k : ℝ) *
              (-MultipleZeta.unsignedHarmonicStar k (List.replicate (q + 1) 1))) := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun _ _ ↦ by ring
        rw [hsub, h1, h0]
        ring
      rw [hdiff, List.replicate_succ, mhtss_cons_eq_sum_antitone, mhtss_cons_eq_sum_antitone,
        ← sum_sub_distrib, mul_sum]
      have hlen : (1 :: List.replicate q 1).length = q + 1 := by simp
      let e : {u : Fin (1 :: List.replicate q 1).length → Fin n // Antitone u} ≃
          {u : Fin (q + 1) → Fin n // Antitone u} :=
        ⟨fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen.symm), fun _ _ h ↦ u.2 h⟩,
         fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen), fun _ _ h ↦ u.2 h⟩,
         fun _ ↦ Subtype.ext (funext fun _ ↦ rfl), fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)⟩
      rw [← e.symm.sum_comp]
      refine sum_congr rfl fun u _ ↦ ?_
      have hab : a + b ≠ 0 := (add_pos ha hb).ne'
      have hle : (u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1 ≤ n := (u.1 ⟨q, Nat.lt_succ_self q⟩).2
      have hprod : (∏ i : Fin (1 :: List.replicate q 1).length,
            1 / (((((e.symm u).1 i : ℕ) : ℝ) + 1) ^ (1 :: List.replicate q 1)[i])) =
          1 / ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ)) := by
        rw [← (finCongr hlen.symm).prod_comp, prod_div_distrib, prod_const_one]
        congr 1
        refine prod_congr rfl fun i _ ↦ ?_
        have hget : (1 :: List.replicate q 1)[(finCongr hlen.symm i : Fin _)] = 1 := by
          have hmem : (1 :: List.replicate q 1)[(finCongr hlen.symm i : Fin _)] ∈
              1 :: List.replicate q 1 := List.getElem_mem _
          simp only [List.mem_cons, List.mem_replicate] at hmem
          rcases hmem with h | ⟨_, h⟩ <;> exact h
        rw [hget, pow_one]
        simp only [e, Equiv.coe_fn_symm_mk, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
      have hlast : (((e.symm u).1 ⟨(List.replicate q 1).length, by simp⟩ : ℕ) + 1) =
          (u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1 := by
        simp [e]
      rw [hprod, hlast]
      have hpow_c :
          (a + b) ^ n * ((a * c + b) / (a + b)) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) =
          (a + b) ^ (n - ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) *
            (a * c + b) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) := by
        rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hab), mul_right_comm, ← pow_add,
          Nat.sub_add_cancel hle]
      have hpow_b : (a + b) ^ n * (b / (a + b)) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) =
          (a + b) ^ (n - ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) *
            b ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) := by
        rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hab), mul_right_comm, ← pow_add,
          Nat.sub_add_cancel hle]
      calc (a + b) ^ n * (((a * c + b) / (a + b)) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) *
              (1 / ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ))) -
            (b / (a + b)) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) *
              (1 / ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ))))
          = ((a + b) ^ n * ((a * c + b) / (a + b)) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) -
              (a + b) ^ n * (b / (a + b)) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) /
            ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ)) := by ring
        _ = (a + b) ^ (n - ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) *
              ((a * c + b) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) -
                b ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) /
            ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ)) := by rw [hpow_c, hpow_b]; ring
    -- Extend in z from z < 1 to all z ∈ ℝ
    have h_all_z : ∀ a b c : ℝ, 0 < a → 0 < b →
        (∑ k ∈ range (n + 1), a ^ k * b ^ (n - k) * (n.choose k : ℝ) *
            mhtss k (List.replicate (q + 1) 1) c) =
          ∑ u : {u : Fin (q + 1) → Fin n // Antitone u},
            (a + b) ^ (n - ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) *
              ((a * c + b) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) -
                b ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) /
              ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ)) := fun a b c ha hb ↦ by
      choose P hP using fun k : ℕ ↦ mhtss_replicate_one_eq_poly k (q + 1)
      let PL : Polynomial ℝ := ∑ k ∈ range (n + 1),
        Polynomial.C (a ^ k * b ^ (n - k) * (n.choose k : ℝ)) * P k
      let PR : Polynomial ℝ := ∑ u : {u : Fin (q + 1) → Fin n // Antitone u},
        Polynomial.C ((a + b) ^ (n - ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) /
            ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ))) *
          ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^
              ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) -
            Polynomial.C (b ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)))
      have heval : ∀ t : ℝ, PL.eval t =
          ∑ k ∈ range (n + 1), a ^ k * b ^ (n - k) * (n.choose k : ℝ) *
            mhtss k (List.replicate (q + 1) 1) t := fun t ↦ by
        simp [PL, eval_finset_sum, hP]
      have hevalR : ∀ t : ℝ, PR.eval t =
          ∑ u : {u : Fin (q + 1) → Fin n // Antitone u},
            (a + b) ^ (n - ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) *
              ((a * t + b) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) -
                b ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) /
              ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ)) := fun t ↦ by
        simp only [PR, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
        exact sum_congr rfl fun _ _ ↦ by ring
      rw [← heval c, ← hevalR c]
      exact poly_eval_eq_of_eq_on_Iio
        (fun t ht ↦ by rw [heval, hevalR]; exact hpos a b t ha hb ht) c
    -- Extend in y from 0 < y to all y ∈ ℝ
    have h_all_yz : ∀ a b c : ℝ, 0 < a →
        (∑ k ∈ range (n + 1), a ^ k * b ^ (n - k) * (n.choose k : ℝ) *
            mhtss k (List.replicate (q + 1) 1) c) =
          ∑ u : {u : Fin (q + 1) → Fin n // Antitone u},
            (a + b) ^ (n - ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) *
              ((a * c + b) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) -
                b ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) /
              ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ)) := fun a b c ha ↦ by
      let PL : Polynomial ℝ := ∑ k ∈ range (n + 1),
        Polynomial.C (a ^ k * (n.choose k : ℝ) * mhtss k (List.replicate (q + 1) 1) c) *
          Polynomial.X ^ (n - k)
      let PR : Polynomial ℝ := ∑ u : {u : Fin (q + 1) → Fin n // Antitone u},
        Polynomial.C (1 / ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ))) *
          ((Polynomial.C a + Polynomial.X) ^ (n - ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) *
            ((Polynomial.C (a * c) + Polynomial.X) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) -
              Polynomial.X ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)))
      have hevalL : ∀ t : ℝ, PL.eval t =
          ∑ k ∈ range (n + 1), a ^ k * t ^ (n - k) * (n.choose k : ℝ) *
            mhtss k (List.replicate (q + 1) 1) c := fun t ↦ by
        simp only [PL, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        exact sum_congr rfl fun _ _ ↦ by ring
      have hevalR : ∀ t : ℝ, PR.eval t =
          ∑ u : {u : Fin (q + 1) → Fin n // Antitone u},
            (a + t) ^ (n - ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) *
              ((a * c + t) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) -
                t ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) /
              ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ)) := fun t ↦ by
        simp only [PR, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
        exact sum_congr rfl fun _ _ ↦ by ring
      rw [← hevalL b, ← hevalR b]
      exact poly_eval_eq_of_eq_on_Ioi
        (fun t ht ↦ by rw [hevalL, hevalR]; exact h_all_z a t c ha ht) b
    -- Extend in x from 0 < x to all x ∈ ℝ
    let PL : Polynomial ℝ := ∑ k ∈ range (n + 1),
      Polynomial.C (y ^ (n - k) * (n.choose k : ℝ) * mhtss k (List.replicate (q + 1) 1) z) *
        Polynomial.X ^ k
    let PR : Polynomial ℝ := ∑ u : {u : Fin (q + 1) → Fin n // Antitone u},
      Polynomial.C (1 / ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ))) *
        ((Polynomial.X + Polynomial.C y) ^ (n - ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) *
          ((Polynomial.X * Polynomial.C z + Polynomial.C y) ^
              ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) -
            Polynomial.C (y ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1))))
    have hevalL : ∀ t : ℝ, PL.eval t =
        ∑ k ∈ range (n + 1), t ^ k * y ^ (n - k) * (n.choose k : ℝ) *
          mhtss k (List.replicate (q + 1) 1) z := fun t ↦ by
      simp only [PL, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact sum_congr rfl fun _ _ ↦ by ring
    have hevalR : ∀ t : ℝ, PR.eval t =
        ∑ u : {u : Fin (q + 1) → Fin n // Antitone u},
          (t + y) ^ (n - ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) *
            ((t * z + y) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) -
              y ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) /
            ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ)) := fun t ↦ by
      simp only [PR, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [← hevalL x, ← hevalR x]
    exact poly_eval_eq_of_eq_on_Ioi (fun t ht ↦ by rw [hevalL, hevalR]; exact h_all_yz t y z ht) x

/-- Difference evaluation for Mneimneh-type binomial sums of $\zeta_k^\star(\{1\}_p; z)$:
for $x + y \ne 0$, $z \in \mathbb{R}$, $n \in \mathbb{N}_0$, and $1 \le p$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(\{1\}_p; z)
  = (x + y)^n \left(\zeta_n^\star\Big(\{1\}_p; \frac{x z + y}{x + y}\Big) -
      \zeta_n^\star\Big(\{1\}_p; \frac{y}{x + y}\Big)\right)$. -/
theorem binomial_sum_mhtss_replicate_one_eq_diff (n : ℕ) {p : ℕ} (hp : 1 ≤ p)
    {x y : ℝ} (hxy : x + y ≠ 0) (z : ℝ) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        mhtss k (List.replicate p 1) z) =
      (x + y) ^ n * (mhtss n (List.replicate p 1) ((x * z + y) / (x + y)) -
        mhtss n (List.replicate p 1) (y / (x + y))) := by
  rw [binomial_sum_mhtss_replicate_one_eq_cleared n hp x y z]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simp only [Nat.add_sub_cancel, List.replicate_succ]
  rw [mhtss_cons_eq_sum_antitone, mhtss_cons_eq_sum_antitone, ← sum_sub_distrib, mul_sum]
  have hlen : (1 :: List.replicate q 1).length = q + 1 := by simp
  let e : {u : Fin (1 :: List.replicate q 1).length → Fin n // Antitone u} ≃
      {u : Fin (q + 1) → Fin n // Antitone u} :=
    ⟨fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen.symm), fun _ _ h ↦ u.2 h⟩,
     fun u ↦ ⟨fun i ↦ u.1 (i.cast hlen), fun _ _ h ↦ u.2 h⟩,
     fun _ ↦ Subtype.ext (funext fun _ ↦ rfl), fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)⟩
  rw [← e.symm.sum_comp]
  refine sum_congr rfl fun u _ ↦ ?_
  have hle : (u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1 ≤ n := (u.1 ⟨q, Nat.lt_succ_self q⟩).2
  have hprod : (∏ i : Fin (1 :: List.replicate q 1).length,
        1 / (((((e.symm u).1 i : ℕ) : ℝ) + 1) ^ (1 :: List.replicate q 1)[i])) =
      1 / ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ)) := by
    rw [← (finCongr hlen.symm).prod_comp, prod_div_distrib, prod_const_one]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    have hget : (1 :: List.replicate q 1)[(finCongr hlen.symm i : Fin _)] = 1 := by
      have hmem : (1 :: List.replicate q 1)[(finCongr hlen.symm i : Fin _)] ∈
          1 :: List.replicate q 1 := List.getElem_mem _
      simp only [List.mem_cons, List.mem_replicate] at hmem
      rcases hmem with h | ⟨_, h⟩ <;> exact h
    rw [hget, pow_one]
    simp only [e, Equiv.coe_fn_symm_mk, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
  have hlast : (((e.symm u).1 ⟨(List.replicate q 1).length, by simp⟩ : ℕ) + 1) =
      (u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1 := by simp [e]
  rw [hprod, hlast]
  have hpow1 : (x + y) ^ n * ((x * z + y) / (x + y)) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) =
      (x + y) ^ (n - ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) *
        (x * z + y) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) := by
    rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hxy), mul_right_comm, ← pow_add,
      Nat.sub_add_cancel hle]
  have hpow2 : (x + y) ^ n * (y / (x + y)) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) =
      (x + y) ^ (n - ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) *
        y ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) := by
    rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hxy), mul_right_comm, ← pow_add,
      Nat.sub_add_cancel hle]
  calc (x + y) ^ (n - ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) *
          ((x * z + y) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) -
            y ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) /
        ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ))
      = ((x + y) ^ n * ((x * z + y) / (x + y)) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) -
          (x + y) ^ n * (y / (x + y)) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1)) /
        ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ)) := by rw [hpow1, hpow2]; ring
    _ = (x + y) ^ n * (((x * z + y) / (x + y)) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) *
          (1 / ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ))) -
        (y / (x + y)) ^ ((u.1 ⟨q, Nat.lt_succ_self q⟩ : ℕ) + 1) *
          (1 / ∏ i : Fin (q + 1), (((u.1 i : ℕ) + 1 : ℝ)))) := by ring

/-- Specialization at $z = 1$ of the Mneimneh-type binomial sum for repeated ones:
for $x + y \ne 0$, $n \in \mathbb{N}_0$, and $1 \le p$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(\{1\}_p)
  = (x + y)^n \left(\zeta_n^\star(\{1\}_p) -
      \zeta_n^\star\Big(\{1\}_p; \frac{y}{x + y}\Big)\right)$. -/
theorem binomial_sum_unsignedHarmonicStar_replicate_one_eq (n : ℕ) {p : ℕ} (hp : 1 ≤ p)
    {x y : ℝ} (hxy : x + y ≠ 0) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        MultipleZeta.unsignedHarmonicStar k (List.replicate p 1)) =
      (x + y) ^ n * (MultipleZeta.unsignedHarmonicStar n (List.replicate p 1) -
        mhtss n (List.replicate p 1) (y / (x + y))) := by
  have h := binomial_sum_mhtss_replicate_one_eq_diff n hp hxy 1
  simp only [mhtss_one_right, mul_one, div_self hxy] at h
  exact h

/-- Difference identity subtracting the $z = 1$ Mneimneh-type binomial sum: for
$x + y \ne 0$, $z \in \mathbb{R}$, $n \in \mathbb{N}_0$, and $1 \le p$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k}
    \bigl(\zeta_k^\star(\{1\}_p; z) - \zeta_k^\star(\{1\}_p)\bigr)
  = (x + y)^n \left(\zeta_n^\star\Big(\{1\}_p; \frac{x z + y}{x + y}\Big) -
      \zeta_n^\star(\{1\}_p)\right)$. -/
theorem binomial_sum_mhtss_replicate_one_sub_eq (n : ℕ) {p : ℕ} (hp : 1 ≤ p)
    {x y : ℝ} (hxy : x + y ≠ 0) (z : ℝ) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        (mhtss k (List.replicate p 1) z -
          MultipleZeta.unsignedHarmonicStar k (List.replicate p 1))) =
      (x + y) ^ n * (mhtss n (List.replicate p 1) ((x * z + y) / (x + y)) -
        MultipleZeta.unsignedHarmonicStar n (List.replicate p 1)) := by
  have h1 := binomial_sum_mhtss_replicate_one_eq_diff n hp hxy z
  have h2 := binomial_sum_unsignedHarmonicStar_replicate_one_eq n hp hxy
  have hsplit :
      (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
          (mhtss k (List.replicate p 1) z -
            MultipleZeta.unsignedHarmonicStar k (List.replicate p 1))) =
        (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
            mhtss k (List.replicate p 1) z) -
        (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
            MultipleZeta.unsignedHarmonicStar k (List.replicate p 1)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, h1, h2]
  ring

/-- Rewrite a last-coordinate-weighted antitone harmonic sum in terms of Bell numbers and
unsigned Stirling numbers of the first kind. -/
theorem antitone_last_weighted_eq_bell_stirling (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (w : ℕ → ℝ) :
    (∑ u : {u : Fin p → Fin n // Antitone u},
        w ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) / ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℝ))) =
      (-1 : ℝ) ^ (p - 1) * ∑ j ∈ Icc 1 n, w j *
        ∑ i ∈ range p, (-1 : ℝ) ^ i * (bellHarmonic i n / (i.factorial : ℝ)) *
          ((Nat.stirlingFirst j (p - i) : ℝ) / (j.factorial : ℝ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simp only [Nat.add_sub_cancel]
  let T := Σ j : Fin n, {v : Fin d → Fin (n - (j : ℕ)) // Antitone v}
  let e : {u : Fin (d + 1) → Fin n // Antitone u} ≃ T :=
    { toFun := fun u ↦
        ⟨u.1 (Fin.last d),
         ⟨fun i ↦ ⟨(u.1 i.castSucc : ℕ) - (u.1 (Fin.last d) : ℕ), by
            have := (u.1 i.castSucc).2
            have : (u.1 (Fin.last d) : ℕ) ≤ (u.1 i.castSucc : ℕ) :=
              u.2 (Fin.le_last i.castSucc)
            omega⟩,
          fun _ _ h ↦ Fin.mk_le_mk.mpr
            (Nat.sub_le_sub_right (u.2 (Fin.castSucc_le_castSucc_iff.mpr h)) _)⟩⟩
      invFun := fun q ↦
        ⟨Fin.snoc (fun i ↦ ⟨(q.2.1 i : ℕ) + (q.1 : ℕ), by have := (q.2.1 i).2; omega⟩) q.1,
         fun a b hab ↦ by
          revert hab
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;>
            intro hab
          · exact le_rfl
          · exact absurd hab (not_le_of_gt (Fin.castSucc_lt_last b'))
          · simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact Fin.le_def.mpr (by dsimp; omega)
          · simp only [Fin.snoc_castSucc, Fin.mk_le_mk]
            have hv := q.2.2 (Fin.castSucc_le_castSucc_iff.mp hab); omega⟩
      left_inv := fun u ↦ Subtype.ext (funext fun i ↦ Fin.lastCases (by simp) (fun i' ↦ by
        simp only [Fin.snoc_castSucc]
        apply Fin.ext
        have : (u.1 (Fin.last d) : ℕ) ≤ (u.1 i'.castSucc : ℕ) :=
          u.2 (Fin.le_last i'.castSucc)
        dsimp; omega) i)
      right_inv := fun ⟨j, v⟩ ↦ by
        have hq : ∀ (j' : Fin n) (hj : j' = j)
            (w : {w : Fin d → Fin (n - (j' : ℕ)) // Antitone w}),
            (∀ i, (w.1 i : ℕ) = (v.1 i : ℕ)) → (⟨j', w⟩ : T) = ⟨j, v⟩ := by
          rintro _ rfl w hw
          exact congrArg (Sigma.mk _) (Subtype.ext (funext fun i ↦ Fin.ext (hw i)))
        exact hq _ (by simp) _ fun i ↦ by simp }
  rw [← e.symm.sum_comp, Fintype.sum_sigma, mul_sum]
  refine sum_bij (fun j _ ↦ (j : ℕ) + 1)
    (fun j _ ↦ mem_Icc.mpr ⟨Nat.succ_pos _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun j hj ↦ ⟨⟨j - 1, by have := mem_Icc.mp hj; omega⟩, mem_univ _,
      Nat.sub_add_cancel (mem_Icc.mp hj).1⟩)
    fun j _ ↦ ?_
  have hsub : n - (j : ℕ) = n - ((j : ℕ) + 1) + 1 := by have := j.2; omega
  let ev : {v : Fin d → Fin (n - (j : ℕ)) // Antitone v} ≃
      {v : Fin d → Fin (n - ((j : ℕ) + 1) + 1) // Antitone v} :=
    ⟨fun v ↦ ⟨fun i ↦ (v.1 i).cast hsub, fun _ _ h ↦ v.2 h⟩,
     fun v ↦ ⟨fun i ↦ (v.1 i).cast hsub.symm, fun _ _ h ↦ v.2 h⟩,
     fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl),
     fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl)⟩
  rw [← ev.symm.sum_comp]
  have hrew : (∑ v : {v : Fin d → Fin (n - ((j : ℕ) + 1) + 1) // Antitone v},
        w (((e.symm ⟨j, ev.symm v⟩).1 ⟨d, Nat.lt_succ_self d⟩ : ℕ) + 1) /
          ∏ i : Fin (d + 1), ((((e.symm ⟨j, ev.symm v⟩).1 i : ℕ) + 1 : ℝ))) =
      (w ((j : ℕ) + 1) / ((j : ℕ) + 1 : ℝ)) *
        ∑ v : {v : Fin d → Fin (n - ((j : ℕ) + 1) + 1) // Antitone v},
          ∏ i : Fin d, 1 / (((v.1 i : ℕ) + ((j : ℕ) + 1) : ℝ)) := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
    rw [Fin.prod_univ_castSucc, hlast]
    simp only [e, ev, Equiv.coe_fn_symm_mk, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_cast,
      prod_div_distrib, prod_const_one]
    have hp_eq : (∏ i : Fin d, (((v.1 i : ℕ) + (j : ℕ) : ℕ) + 1 : ℝ)) =
        ∏ i : Fin d, (((v.1 i : ℕ) + ((j : ℕ) + 1) : ℝ)) :=
      prod_congr rfl fun _ _ ↦ by push_cast; ring
    rw [hp_eq, div_mul_div_comm, mul_one, mul_comm (((j : ℕ) + 1 : ℝ))]
  rw [hrew]
  have hshift := shifted_replicate_one_harmonic_star_eq (j := n) (l := (j : ℕ) + 1)
    (Nat.succ_pos _) j.2 d
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hshift
  rw [hshift]
  have hj1 : ((j : ℕ) + 1 : ℝ) ≠ 0 := by positivity
  have hfac : (((j : ℕ) + 1).factorial : ℝ) = ((j : ℕ) + 1 : ℝ) * ((j : ℕ).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [mul_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hfac]
  field_simp [hj1]

/-- Bell–Stirling evaluation of the Mneimneh-type binomial sum for $\zeta_k^\star(\{1\}_p; z)$:
for all $x, y, z \in \mathbb{R}$ with $x + y \ne 0$, $n \in \mathbb{N}_0$, and $1 \le p$,
$\sum_{k=0}^n x^k y^{n-k} \binom{n}{k} \zeta_k^\star(\{1\}_p; z)
  = (-1)^{p-1} (x + y)^n \sum_{j=1}^n
      \left(\Big(\frac{x z + y}{x + y}\Big)^j - \Big(\frac{y}{x + y}\Big)^j\right)
      \sum_{i=0}^{p-1} (-1)^i \frac{Y_i(n)}{i!} \frac{s(j, p - i)}{j!}$. -/
theorem binomial_sum_mhtss_replicate_one_eq (n : ℕ) {p : ℕ} (hp : 1 ≤ p)
    {x y : ℝ} (hxy : x + y ≠ 0) (z : ℝ) :
    (∑ k ∈ range (n + 1), x ^ k * y ^ (n - k) * (n.choose k : ℝ) *
        mhtss k (List.replicate p 1) z) =
      (-1 : ℝ) ^ (p - 1) * (x + y) ^ n *
        ∑ j ∈ Icc 1 n, (((x * z + y) / (x + y)) ^ j - (y / (x + y)) ^ j) *
          ∑ i ∈ range p, (-1 : ℝ) ^ i * (bellHarmonic i n / (i.factorial : ℝ)) *
            ((Nat.stirlingFirst j (p - i) : ℝ) / (j.factorial : ℝ)) := by
  rw [binomial_sum_mhtss_replicate_one_eq_cleared n hp x y z]
  have hrew : (∑ u : {u : Fin p → Fin n // Antitone u},
        (x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
          ((x * z + y) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
            y ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℝ))) =
      (x + y) ^ n * ∑ u : {u : Fin p → Fin n // Antitone u},
        (((x * z + y) / (x + y)) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
          (y / (x + y)) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℝ)) := by
    rw [mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    have hle : (u.1 ⟨p - 1, by omega⟩ : ℕ) + 1 ≤ n := (u.1 ⟨p - 1, by omega⟩).2
    have hp1 : (x + y) ^ n * ((x * z + y) / (x + y)) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) =
        (x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
          (x * z + y) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) := by
      rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hxy), mul_right_comm, ← pow_add,
        Nat.sub_add_cancel hle]
    have hp2 : (x + y) ^ n * (y / (x + y)) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) =
        (x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
          y ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) := by
      rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hxy), mul_right_comm, ← pow_add,
        Nat.sub_add_cancel hle]
    calc (x + y) ^ (n - ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) *
            ((x * z + y) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
              y ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℝ))
        = ((x + y) ^ n * ((x * z + y) / (x + y)) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
            (x + y) ^ n * (y / (x + y)) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℝ)) := by rw [hp1, hp2]; ring
      _ = (x + y) ^ n * ((((x * z + y) / (x + y)) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1) -
            (y / (x + y)) ^ ((u.1 ⟨p - 1, by omega⟩ : ℕ) + 1)) /
          ∏ i : Fin p, (((u.1 i : ℕ) + 1 : ℝ))) := by ring
  rw [hrew, antitone_last_weighted_eq_bell_stirling n hp
    (w := fun j ↦ ((x * z + y) / (x + y)) ^ j - (y / (x + y)) ^ j)]
  ring

end Theorem11

end Papers.arxiv_2403_17952
