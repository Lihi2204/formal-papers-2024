module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iaroslav V. Blagouchine, "On a
   generalization of Watson's trigonometric sum (on Dowker's sum of order one half)",
   arXiv:2407.19223, https://arxiv.org/abs/2407.19223, DOI:
   https://doi.org/10.5281/zenodo.15091086. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2407_19223.Defs

import PaperLib.Analysis.SpecialFunctions.FermiDiracMoments
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues
import Papers.arxiv_2407_19223.IntegralRepresentations

/-!
# Asymptotic Expansions and Sharp Bounds for Generalized and Alternating Watson Sums

This module formalizes Theorems 4–5 and Corollaries 1–4 of Blagouchine (2024/2025),
`arXiv:2407.19223`:

1. **Odd cotangent derivative representations**: polygamma reflection formula,
   discrete Bernoulli-polynomial cosine sum, strict negativity on `(0, 1)`, and midpoint evaluation
   at `1 / 2`.
2. **Theorem 4**: strict enveloping asymptotic expansion (`0 < λ < 1`) of
   $C_n(\nu)$ in Bernoulli numbers and odd cotangent derivatives, its zeta-function form
   (`\eqref{392u8rcm2190}`), and the alternating sign of successive expansion terms.
3. **Theorem 5 and Corollary 3**: sharp two-sided bounds
   for $C_n(\nu)$ via $A(n, \nu)$ and $B(n, \nu)$, and the midpoint specialization for $C_{2m}$.
4. **Corollary 1**: asymptotic equivalence
   $C_n(\nu) \sim -\frac{2n}{\pi}\ln(2\sin(\pi\nu/n))$ both along arbitrary admissible sequences
   avoiding $\nu \in \{n/6, 5n/6\}$ and for any fixed $\nu \ge 1$.
5. **Corollary 2**: complete enveloping and $O(n^{1-2N})$ asymptotics of the
   alternating Watson sum $C_{2m}$, including the explicit four-term expansion through $O(n^{-9})$.
6. **Corollary 4**: strict negativity of $C_{6k}(k)$ and convergence to $0$ of
   $C_{6k}(k)$, $C_{6k}(5k)$, and $\sum_{l=1}^{6k-1} \cos(\pi l / 3) \csc(\pi l / (6k))$.

## Main declarations

* `cotOddDeriv_eq_polygamma`, `cotOddDeriv_eq_bernoulli_sum`, `cotOddDeriv_neg`,
  `cotOddDeriv_half`: identities and strict negativity for $\mathscr{H}_{2r-1}(\nu / n)$.
* `exists_genWatsonSum_expansion`, `exists_genWatsonSum_expansion_zeta`, `sign_expansion_term`:
  Theorem 4 enveloping expansions and sign alternation.
* `genWatsonSum_bounds`, `altWatsonSum_two_mul_bounds`: Theorem 5 and Corollary 3 sharp bounds.
* `genWatsonSum_isEquivalent_seq`, `genWatsonSum_isEquivalent_fixed`: Corollary 1 asymptotic
  equivalences.
* `exists_altWatsonSum_two_mul_expansion`, `altWatsonSum_two_mul_asymptotics`,
  `altWatsonSum_two_mul_asymptotics_four_terms`: Corollary 2 complete asymptotics for $C_{2m}$.
* `genWatsonSum_six_mul_neg`, `tendsto_genWatsonSum_six_mul_left`,
  `tendsto_genWatsonSum_six_mul_right`, `tendsto_sum_cos_pi_div_three_csc`: Corollary 4 vanishing
  at $\nu = n / 6$ and $\nu = 5n / 6$.

## Source correspondence

* `article.tex`:
  - Section V, Eq. `\eqref{93402s}` and `article.tex:1339-1340`: `cotOddDeriv_eq_polygamma`,
    `cotOddDeriv_eq_bernoulli_sum`, `cotOddDeriv_neg`, `cotOddDeriv_half`.
  - Section V, Theorem 4 (`\label{ejbhw08}`, `\eqref{8943ycn9438}`, `\eqref{392u8rcm2190}`) and
    Section VI (`article.tex:1510-1511`): `exists_genWatsonSum_expansion`,
    `exists_genWatsonSum_expansion_zeta`, `sign_expansion_term`.
  - Section VI, Theorem 5 and Corollary 3:
    `genWatsonSum_bounds`, `altWatsonSum_two_mul_bounds`.
  - Section V, Corollary 1: `genWatsonSum_isEquivalent_seq`,
    `genWatsonSum_isEquivalent_fixed`.
  - Section V, Corollary 2: `exists_altWatsonSum_two_mul_expansion`,
    `altWatsonSum_two_mul_asymptotics`, `altWatsonSum_two_mul_asymptotics_four_terms`.
  - Section VI, Corollary 4: `genWatsonSum_six_mul_neg`,
    `tendsto_genWatsonSum_six_mul_left`, `tendsto_genWatsonSum_six_mul_right`,
    `tendsto_sum_cos_pi_div_three_csc`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2407_19223

/-! ### Private arithmetic, Bernoulli, and elementary analytic helpers -/

private lemma rat_div_mem_Ioo {n ν : ℕ} (hν1 : 1 ≤ ν) (hνn : ν < n) :
    (ν : ℝ) / (n : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hν_pos : (0 : ℝ) < ν := Nat.cast_pos.mpr (by omega)
  exact ⟨div_pos hν_pos hn_pos, (div_lt_one hn_pos).mpr (by exact_mod_cast hνn)⟩

private lemma not_eq_intCast_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (k : ℤ) :
    x ≠ (k : ℝ) := by
  intro hk
  rw [hk] at hx
  have h0 : (0 : ℤ) < k := Int.cast_pos.mp hx.1
  have h1 : k < 1 := by exact_mod_cast hx.2
  omega

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have h5 := sum_bernoulli 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by omega)] at h5
  norm_num at h5; linarith

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h7 := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq,
    bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by omega),
    bernoulli_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by omega)] at h7
  norm_num at h7; linarith

private lemma bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h9 := sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eq_zero_of_odd (⟨1, rfl⟩ : Odd 3) (by omega),
    bernoulli_eq_zero_of_odd (⟨2, rfl⟩ : Odd 5) (by omega),
    bernoulli_eq_zero_of_odd (⟨3, rfl⟩ : Odd 7) (by omega)] at h9
  norm_num at h9; linarith

private lemma neg_one_pow_succ_mul_bernoulli_pos {r : ℕ} (hr : 1 ≤ r) :
    0 < (-1 : ℝ) ^ (r + 1) * (bernoulli (2 * r) : ℝ) := by
  have hs := hasSum_zeta_nat (by omega : r ≠ 0)
  have hsum_pos :
      0 < (-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) *
        (bernoulli (2 * r) : ℝ) / ((2 * r).factorial : ℝ) := by
    rw [← hs.tsum_eq]
    exact hs.summable.tsum_pos (fun n ↦ by positivity) 1 (by norm_num)
  have hfac_pos :
      0 < (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) / ((2 * r).factorial : ℝ) := by
    have hf : (0 : ℝ) < ((2 * r).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hrew :
      (-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) *
          (bernoulli (2 * r) : ℝ) / ((2 * r).factorial : ℝ) =
        ((-1 : ℝ) ^ (r + 1) * (bernoulli (2 * r) : ℝ)) *
          ((2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) / ((2 * r).factorial : ℝ)) := by
    ring
  rw [hrew] at hsum_pos
  exact (mul_pos_iff_of_pos_right hfac_pos).mp hsum_pos

private lemma riemannZeta_two_mul_re {r : ℕ} (hr : 1 ≤ r) :
    (riemannZeta (2 * (r : ℂ))).re =
      (-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) *
        (bernoulli (2 * r) : ℝ) / ((2 * r).factorial : ℝ) := by
  have hz := riemannZeta_two_mul_nat (by omega : r ≠ 0)
  have hcast :
      ((-1 : ℂ) ^ (r + 1) * (2 : ℂ) ^ (2 * r - 1) * (Real.pi : ℂ) ^ (2 * r) *
          ((bernoulli (2 * r) : ℚ) : ℂ) / ((2 * r).factorial : ℂ)) =
        (((-1 : ℝ) ^ (r + 1) * (2 : ℝ) ^ (2 * r - 1) * Real.pi ^ (2 * r) *
          (bernoulli (2 * r) : ℝ) / ((2 * r).factorial : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hz, hcast, Complex.ofReal_re]

/-! ### Section V: Representations and strict negativity of `cotOddDeriv` -/

/-- Polygamma reflection formula for the scaled odd cotangent derivative
`ℋ_{2r - 1}(ν / n) = -(1 / π^(2r)) (ψ_{2r - 1}(ν / n) + ψ_{2r - 1}(1 - ν / n))`
(`article.tex`, Eq. `\eqref{93402s}`). -/
theorem cotOddDeriv_eq_polygamma {r n ν : ℕ} (hr : 1 ≤ r) (hν1 : 1 ≤ ν) (hνn : ν < n) :
    cotOddDeriv r ((ν : ℝ) / (n : ℝ)) =
      -(1 / Real.pi ^ (2 * r)) *
        (Real.polygamma (2 * r - 1) ((ν : ℝ) / (n : ℝ)) +
          Real.polygamma (2 * r - 1) (1 - (ν : ℝ) / (n : ℝ))) := by
  have hx := not_eq_intCast_of_mem_Ioo (rat_div_mem_Ioo hν1 hνn)
  rw [cotOddDeriv_def, Real.polygamma_odd_reflection hr hx,
    show -2 * (r : ℤ) = -((2 * r : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, one_div]

/-- Bernoulli-polynomial discrete cosine representation of `ℋ_{2r - 1}(ν / n)`
(`article.tex`, Eq. `\eqref{93402s}`). -/
theorem cotOddDeriv_eq_bernoulli_sum {r n ν : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) (hν1 : 1 ≤ ν)
    (hνn : ν < n) :
    cotOddDeriv r ((ν : ℝ) / (n : ℝ)) =
      (-1 : ℝ) ^ r * (2 * (n : ℝ)) ^ (2 * r - 1) / (r : ℝ) *
        ∑ s ∈ Finset.Icc 1 n,
          (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * r))).eval
            ((s : ℝ) / (n : ℝ)) *
            Real.cos (2 * Real.pi * (s : ℝ) * (ν : ℝ) / (n : ℝ)) := by
  rw [cotOddDeriv_def, ← mul_div_assoc]
  exact Real.iteratedDeriv_cot_odd_eq_sum_bernoulli hr hn hν1 hνn

/-- Strict negativity `ℋ_{2r - 1}(ν / n) < 0` for `r ≥ 1`, `n ≥ 2`, and `1 ≤ ν < n`
(`article.tex:1150, 1506`). -/
theorem cotOddDeriv_neg {r n ν : ℕ} (hr : 1 ≤ r) (hν1 : 1 ≤ ν) (hνn : ν < n) :
    cotOddDeriv r ((ν : ℝ) / (n : ℝ)) < 0 := by
  have hx := rat_div_mem_Ioo hν1 hνn
  rw [cotOddDeriv_def]
  exact Real.iteratedDeriv_cot_odd_neg hr hx.1 hx.2

/-- Midpoint evaluation `ℋ_{2r - 1}(1 / 2) = (-1)^r 2^(2r - 1) (2^(2r) - 1) B_{2r} / r`
(`article.tex:1339-1340`). -/
theorem cotOddDeriv_half {r : ℕ} (hr : 1 ≤ r) :
    cotOddDeriv r (1 / 2) =
      (-1 : ℝ) ^ r * (2 : ℝ) ^ (2 * r - 1) * ((2 : ℝ) ^ (2 * r) - 1) *
        (bernoulli (2 * r) : ℝ) / (r : ℝ) := by
  rw [cotOddDeriv_def, mul_one_div]
  exact Real.iteratedDeriv_cot_odd_pi_div_two hr

/-! ### Section V: Theorem 4 — Almost asymptotic expansion of `C_n(ν)` -/

/-- **Theorem 4 (`\label{ejbhw08}`, Eq. `\eqref{8943ycn9438}`)**: for every `n ≥ 2`, `1 ≤ ν < n`,
and `N ≥ 1`, there exists `λ ∈ (0, 1)` giving the enveloping expansion of `C_n(ν)` in Bernoulli
numbers and odd cotangent derivatives `ℋ_{2r - 1}(ν / n)`. -/
theorem exists_genWatsonSum_expansion {n ν N : ℕ} (hn : 2 ≤ n) (hν1 : 1 ≤ ν) (hνn : ν < n)
    (hN : 1 ≤ N) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      genWatsonSum n (ν : ℤ) =
        -(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) +
          2 * ∑ r ∈ Finset.Ico 1 N,
            (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * Real.pi ^ (2 * r - 1) *
              (bernoulli (2 * r) : ℝ) / (((2 * r).factorial : ℝ) * (n : ℝ) ^ (2 * r - 1)) *
              cotOddDeriv r ((ν : ℝ) / (n : ℝ)) +
          2 * lam *
            ((1 - (2 : ℝ) ^ (1 - 2 * (N : ℤ))) * Real.pi ^ (2 * N - 1) *
              (bernoulli (2 * N) : ℝ) / (((2 * N).factorial : ℝ) * (n : ℝ) ^ (2 * N - 1)) *
              cotOddDeriv N ((ν : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hx := rat_div_mem_Ioo hν1 hνn
  obtain ⟨lam, hlam, hexp⟩ :=
    Real.exists_fermiDirac_sinh_div_cosh_sub_cos_expansion hN hn_pos hx
  refine ⟨lam, hlam, ?_⟩
  rw [genWatsonSum_eq_neg_log_sub_fermiDirac hn hν1 hνn]
  have harg : 2 * Real.pi * ((ν : ℝ) / (n : ℝ)) = 2 * Real.pi * (ν : ℝ) / (n : ℝ) := by ring
  rw [harg] at hexp
  simp_rw [cotOddDeriv_def]
  linarith

private lemma expansion_term_eq_zeta {r n ν : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) :
    (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * Real.pi ^ (2 * r - 1) *
        (bernoulli (2 * r) : ℝ) / (((2 * r).factorial : ℝ) * (n : ℝ) ^ (2 * r - 1)) *
        cotOddDeriv r ((ν : ℝ) / (n : ℝ)) =
      (1 / Real.pi) *
        ((-1 : ℝ) ^ (r - 1) * (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) *
          (riemannZeta (2 * (r : ℂ))).re / (2 * (n : ℝ)) ^ (2 * r - 1) *
          cotOddDeriv r ((ν : ℝ) / (n : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : ((2 * r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsign : (-1 : ℝ) ^ (r - 1) * (-1 : ℝ) ^ (r + 1) = 1 := by
    rw [← pow_add, show r - 1 + (r + 1) = 2 * r by omega, pow_mul]; norm_num
  have hpi : Real.pi ^ (2 * r) = Real.pi * Real.pi ^ (2 * r - 1) := by
    rw [← pow_succ', show 2 * r - 1 + 1 = 2 * r by omega]
  have hzpow : (2 : ℝ) ^ (1 - 2 * (r : ℤ)) = ((2 : ℝ) ^ (2 * r - 1))⁻¹ := by
    rw [show 1 - 2 * (r : ℤ) = -((2 * r - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  rw [riemannZeta_two_mul_re hr, mul_pow, hpi, hzpow]
  have h2_ne : (2 : ℝ) ^ (2 * r - 1) ≠ 0 := by positivity
  have hn_pow_ne : (n : ℝ) ^ (2 * r - 1) ≠ 0 := pow_ne_zero _ hn0
  field_simp [Real.pi_ne_zero, hf0, h2_ne, hn_pow_ne]
  rw [mul_assoc _ ((-1 : ℝ) ^ (r - 1)) ((-1 : ℝ) ^ (r + 1)), hsign, mul_one]

/-- **Theorem 4, zeta form (Eq. `\eqref{392u8rcm2190}`)**: rewriting the Bernoulli coefficients in
`exists_genWatsonSum_expansion` via Euler's formula for `ζ(2r)`. -/
theorem exists_genWatsonSum_expansion_zeta {n ν N : ℕ} (hn : 2 ≤ n) (hν1 : 1 ≤ ν) (hνn : ν < n)
    (hN : 1 ≤ N) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      genWatsonSum n (ν : ℤ) =
        -(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) +
          (2 / Real.pi) * ∑ r ∈ Finset.Ico 1 N,
            (-1 : ℝ) ^ (r - 1) * (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) *
              (riemannZeta (2 * (r : ℂ))).re / (2 * (n : ℝ)) ^ (2 * r - 1) *
              cotOddDeriv r ((ν : ℝ) / (n : ℝ)) +
          2 * lam *
            ((-1 : ℝ) ^ (N - 1) * (1 - (2 : ℝ) ^ (1 - 2 * (N : ℤ))) *
              (riemannZeta (2 * (N : ℂ))).re / (Real.pi * (2 * (n : ℝ)) ^ (2 * N - 1)) *
              cotOddDeriv N ((ν : ℝ) / (n : ℝ))) := by
  obtain ⟨lam, hlam, hexp⟩ := exists_genWatsonSum_expansion hn hν1 hνn hN
  refine ⟨lam, hlam, ?_⟩
  rw [hexp]
  have hsum :
      2 * ∑ r ∈ Finset.Ico 1 N,
          (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * Real.pi ^ (2 * r - 1) *
            (bernoulli (2 * r) : ℝ) / (((2 * r).factorial : ℝ) * (n : ℝ) ^ (2 * r - 1)) *
            cotOddDeriv r ((ν : ℝ) / (n : ℝ)) =
        (2 / Real.pi) * ∑ r ∈ Finset.Ico 1 N,
          (-1 : ℝ) ^ (r - 1) * (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) *
            (riemannZeta (2 * (r : ℂ))).re / (2 * (n : ℝ)) ^ (2 * r - 1) *
            cotOddDeriv r ((ν : ℝ) / (n : ℝ)) := by
    have hcongr :
        (∑ r ∈ Finset.Ico 1 N,
            (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * Real.pi ^ (2 * r - 1) *
              (bernoulli (2 * r) : ℝ) / (((2 * r).factorial : ℝ) * (n : ℝ) ^ (2 * r - 1)) *
              cotOddDeriv r ((ν : ℝ) / (n : ℝ))) =
          ∑ r ∈ Finset.Ico 1 N,
            (1 / Real.pi) *
              ((-1 : ℝ) ^ (r - 1) * (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) *
                (riemannZeta (2 * (r : ℂ))).re / (2 * (n : ℝ)) ^ (2 * r - 1) *
                cotOddDeriv r ((ν : ℝ) / (n : ℝ))) :=
      Finset.sum_congr rfl fun r hr ↦ expansion_term_eq_zeta (Finset.mem_Ico.mp hr).1 hn
    rw [hcongr, ← Finset.mul_sum]; ring
  have hrem := expansion_term_eq_zeta (ν := ν) hN hn
  rw [hsum, hrem]
  ring

/-- Alternating sign of the `r`-th term in Theorem 4 (`article.tex:1510-1511`): the sign of
`((1 - 2^(1 - 2r)) π^(2r - 1) B_{2r} / ((2r)! n^(2r - 1))) ℋ_{2r - 1}(ν / n)` is `(-1)^r`. -/
theorem sign_expansion_term {r n ν : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) (hν1 : 1 ≤ ν) (hνn : ν < n) :
    0 < (-1 : ℝ) ^ r *
      ((1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * Real.pi ^ (2 * r - 1) * (bernoulli (2 * r) : ℝ) /
        (((2 * r).factorial : ℝ) * (n : ℝ) ^ (2 * r - 1)) *
        cotOddDeriv r ((ν : ℝ) / (n : ℝ))) := by
  have h1 : 0 < 1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ)) := Real.one_sub_two_zpow_pos hr
  have h2 : 0 < (-1 : ℝ) ^ (r + 1) * (bernoulli (2 * r) : ℝ) :=
    neg_one_pow_succ_mul_bernoulli_pos hr
  have h3 : 0 < -cotOddDeriv r ((ν : ℝ) / (n : ℝ)) :=
    neg_pos.mpr (cotOddDeriv_neg hr hν1 hνn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hf_pos : (0 : ℝ) < ((2 * r).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hrew :
      (-1 : ℝ) ^ r *
          ((1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * Real.pi ^ (2 * r - 1) * (bernoulli (2 * r) : ℝ) /
            (((2 * r).factorial : ℝ) * (n : ℝ) ^ (2 * r - 1)) *
            cotOddDeriv r ((ν : ℝ) / (n : ℝ))) =
        (1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * Real.pi ^ (2 * r - 1) /
          (((2 * r).factorial : ℝ) * (n : ℝ) ^ (2 * r - 1)) *
          (((-1 : ℝ) ^ (r + 1) * (bernoulli (2 * r) : ℝ)) *
            (-cotOddDeriv r ((ν : ℝ) / (n : ℝ)))) := by
    rw [pow_succ (-1 : ℝ) r]; ring
  rw [hrew]
  positivity

/-! ### Section VI: Theorem 5 and Corollary 3 — Sharp bounds for `C_n(ν)` and `C_{2m}` -/

private lemma first_expansion_term_eq {n ν : ℕ} (hn : 2 ≤ n) (hν1 : 1 ≤ ν) (hνn : ν < n) :
    2 * ((1 - (2 : ℝ) ^ (1 - 2 * (1 : ℤ))) * Real.pi ^ (2 * 1 - 1) *
        (bernoulli (2 * 1) : ℝ) / (((2 * 1).factorial : ℝ) * (n : ℝ) ^ (2 * 1 - 1)) *
        cotOddDeriv 1 ((ν : ℝ) / (n : ℝ))) =
      lowerBoundTermA n (ν : ℤ) := by
  have hsin : Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ≠ 0 :=
    (sin_pi_mul_div_pos hν1 (by omega)).ne'
  have hcot1 : cotOddDeriv 1 ((ν : ℝ) / (n : ℝ)) =
      -(Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2)⁻¹ := by
    rw [cotOddDeriv_def, show 2 * 1 - 1 = 1 by rfl, ← mul_div_assoc,
      Real.iteratedDeriv_cot_one hsin, show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg,
      zpow_natCast]
  rw [hcot1, lowerBoundTermA_def, Int.cast_natCast, show 2 * 1 = 2 by rfl, bernoulli_two]
  norm_num
  ring

private lemma second_expansion_term_eq {n ν : ℕ} (hn : 2 ≤ n) (hν1 : 1 ≤ ν) (hνn : ν < n) :
    2 * ((1 - (2 : ℝ) ^ (1 - 2 * (2 : ℤ))) * Real.pi ^ (2 * 2 - 1) *
        (bernoulli (2 * 2) : ℝ) / (((2 * 2).factorial : ℝ) * (n : ℝ) ^ (2 * 2 - 1)) *
        cotOddDeriv 2 ((ν : ℝ) / (n : ℝ))) =
      upperBoundTermB n (ν : ℤ) - lowerBoundTermA n (ν : ℤ) := by
  have hsin : Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ≠ 0 :=
    (sin_pi_mul_div_pos hν1 (by omega)).ne'
  have hcot2 : cotOddDeriv 2 ((ν : ℝ) / (n : ℝ)) =
      -2 * (1 + 2 * Real.cos (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2) /
        Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 4 := by
    rw [cotOddDeriv_def, show 2 * 2 - 1 = 3 by rfl, ← mul_div_assoc,
      Real.iteratedDeriv_cot_three hsin]
  rw [hcot2, upperBoundTermB_sub_lowerBoundTermA, Int.cast_natCast, show 2 * 2 = 4 by rfl,
    bernoulli_four_eq]
  have hfac : ((4).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac]
  norm_num
  ring

/-- **Theorem 5**: sharp two-sided bounds
`-(2n / π) log (2 sin (π ν / n)) + A(n, ν) < C_n(ν) < -(2n / π) log (2 sin (π ν / n)) + B(n, ν)`
for all `n ≥ 2` and `1 ≤ ν < n`. -/
theorem genWatsonSum_bounds {n ν : ℕ} (hn : 2 ≤ n) (hν1 : 1 ≤ ν) (hνn : ν < n) :
    -(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) +
        lowerBoundTermA n (ν : ℤ) <
      genWatsonSum n (ν : ℤ) ∧
    genWatsonSum n (ν : ℤ) <
      -(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) +
        upperBoundTermB n (ν : ℤ) := by
  obtain ⟨lam, ⟨hlam0, hlam1⟩, hexp⟩ :=
    exists_genWatsonSum_expansion hn hν1 hνn (N := 2) (by decide)
  rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton] at hexp
  have h1 := first_expansion_term_eq hn hν1 hνn
  have h2 := second_expansion_term_eq hn hν1 hνn
  have hgap : 0 < upperBoundTermB n (ν : ℤ) - lowerBoundTermA n (ν : ℤ) :=
    sub_pos.mpr (lowerBoundTermA_lt_upperBoundTermB hν1 (by omega))
  have hexp' :
      genWatsonSum n (ν : ℤ) =
        -(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) +
          lowerBoundTermA n (ν : ℤ) +
          lam * (upperBoundTermB n (ν : ℤ) - lowerBoundTermA n (ν : ℤ)) := by
    have h1' :
        2 * ((1 - (2 : ℝ) ^ (1 - 2 * ((1 : ℕ) : ℤ))) * Real.pi ^ (2 * 1 - 1) *
            (bernoulli (2 * 1) : ℝ) / (((2 * 1).factorial : ℝ) * (n : ℝ) ^ (2 * 1 - 1)) *
            cotOddDeriv 1 ((ν : ℝ) / (n : ℝ))) =
          lowerBoundTermA n (ν : ℤ) := by
      simpa using h1
    have h2' :
        2 * ((1 - (2 : ℝ) ^ (1 - 2 * ((2 : ℕ) : ℤ))) * Real.pi ^ (2 * 2 - 1) *
            (bernoulli (2 * 2) : ℝ) / (((2 * 2).factorial : ℝ) * (n : ℝ) ^ (2 * 2 - 1)) *
            cotOddDeriv 2 ((ν : ℝ) / (n : ℝ))) =
          upperBoundTermB n (ν : ℤ) - lowerBoundTermA n (ν : ℤ) := by
      simpa using h2
    rw [hexp, mul_comm 2 lam, mul_assoc lam 2, h1', h2']
  rw [hexp']
  constructor
  · nlinarith
  · nlinarith

/-- **Corollary 3**: sharp two-sided bounds for the alternating Watson sum
`C_{2m}` for every `m ≥ 1` (for odd `n`, `altWatsonSum n = 0` by `altWatsonSum_odd_eq_zero`). -/
theorem altWatsonSum_two_mul_bounds {m : ℕ} (hm : 1 ≤ m) :
    2 * ((2 * m : ℕ) : ℝ) * Real.log 2 / Real.pi + Real.pi / (12 * ((2 * m : ℕ) : ℝ)) -
        7 * Real.pi ^ 3 / (1440 * ((2 * m : ℕ) : ℝ) ^ 3) <
      altWatsonSum (2 * m) ∧
    altWatsonSum (2 * m) <
      2 * ((2 * m : ℕ) : ℝ) * Real.log 2 / Real.pi + Real.pi / (12 * ((2 * m : ℕ) : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast; field_simp [hm0]
  have hb := genWatsonSum_bounds (n := 2 * m) (ν := m) (by omega) hm (by omega)
  rw [genWatsonSum_two_mul_half m, lowerBoundTermA_def, upperBoundTermB_def, lowerBoundTermA_def,
    Int.cast_natCast, harg, Real.sin_pi_div_two, Real.cos_pi_div_two] at hb
  simp only [mul_one, one_pow, inv_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hb
  have hlo_eq :
      -(2 * ((2 * m : ℕ) : ℝ) / Real.pi) * Real.log 2 + -Real.pi / (12 * ((2 * m : ℕ) : ℝ)) =
        -(2 * ((2 * m : ℕ) : ℝ) * Real.log 2 / Real.pi + Real.pi / (12 * ((2 * m : ℕ) : ℝ))) := by
    ring
  have hhi_eq :
      -(2 * ((2 * m : ℕ) : ℝ) / Real.pi) * Real.log 2 +
          (-Real.pi / (12 * ((2 * m : ℕ) : ℝ)) +
            7 * Real.pi ^ 3 / (1440 * ((2 * m : ℕ) : ℝ) ^ 3)) =
        -(2 * ((2 * m : ℕ) : ℝ) * Real.log 2 / Real.pi + Real.pi / (12 * ((2 * m : ℕ) : ℝ)) -
          7 * Real.pi ^ 3 / (1440 * ((2 * m : ℕ) : ℝ) ^ 3)) := by
    ring
  rw [hlo_eq, hhi_eq] at hb
  constructor <;> linarith

/-! ### Section V: Corollary 1 — Asymptotic equivalence of `C_n(ν)` -/

private lemma abs_genWatsonSum_sub_lead_le {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n) :
    |genWatsonSum n (k : ℤ) -
        (-(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))))| ≤
      (n : ℝ) / (k : ℝ) ^ 2 := by
  have hkn : k < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hsin_pos : 0 < Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := sin_pi_mul_div_pos hk1 (by omega)
  obtain ⟨hlo, hhi⟩ := genWatsonSum_bounds hn hk1 hkn
  have hA_neg : lowerBoundTermA n (k : ℤ) < 0 := lowerBoundTermA_lt_zero hk1 (by omega)
  have hgap_pos : 0 < upperBoundTermB n (k : ℤ) - lowerBoundTermA n (k : ℤ) :=
    sub_pos.mpr (lowerBoundTermA_lt_upperBoundTermB hk1 (by omega))
  have habs :
      |genWatsonSum n (k : ℤ) -
          (-(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))))| ≤
        -lowerBoundTermA n (k : ℤ) + (upperBoundTermB n (k : ℤ) - lowerBoundTermA n (k : ℤ)) := by
    rw [abs_le]
    constructor <;> linarith
  have hx_nonneg : 0 ≤ Real.pi * (k : ℝ) / (n : ℝ) := by positivity
  have hx_le : Real.pi * (k : ℝ) / (n : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hn_pos two_pos]
    have h2kR : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    nlinarith [Real.pi_pos]
  have hjordan : 2 * (k : ℝ) / (n : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by
    have hj := Real.mul_le_sin hx_nonneg hx_le
    rwa [show 2 / Real.pi * (Real.pi * (k : ℝ) / (n : ℝ)) = 2 * (k : ℝ) / (n : ℝ) by
      field_simp [Real.pi_ne_zero]] at hj
  have hsin2 : (2 * (k : ℝ) / (n : ℝ)) ^ 2 ≤ Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hjordan 2
  have hsin4 : (2 * (k : ℝ) / (n : ℝ)) ^ 4 ≤ Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hjordan 4
  have hterm1 :
      -lowerBoundTermA n (k : ℤ) ≤ (n : ℝ) / (4 * (k : ℝ) ^ 2) := by
    rw [lowerBoundTermA_def, Int.cast_natCast]
    have hinv : (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2)⁻¹ ≤
        ((2 * (k : ℝ) / (n : ℝ)) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hsin2
    have hpi12 : Real.pi / (12 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have h1 : Real.pi / (12 * (n : ℝ)) ≤ 4 / (12 * (n : ℝ)) :=
        div_le_div_of_nonneg_right hpi4.le (by positivity)
      have h2 : 4 / (12 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; linarith
      exact h1.trans h2
    calc
      -(-Real.pi / (12 * (n : ℝ)) * (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2)⁻¹)
        = Real.pi / (12 * (n : ℝ)) * (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2)⁻¹ := by ring
      _ ≤ (1 / (n : ℝ)) * ((2 * (k : ℝ) / (n : ℝ)) ^ 2)⁻¹ :=
          mul_le_mul hpi12 hinv (by positivity) (by positivity)
      _ = (n : ℝ) / (4 * (k : ℝ) ^ 2) := by field_simp [hn_pos.ne', hk_pos.ne']; ring
  have hterm2 :
      upperBoundTermB n (k : ℤ) - lowerBoundTermA n (k : ℤ) ≤ (n : ℝ) / (16 * (k : ℝ) ^ 4) := by
    rw [upperBoundTermB_sub_lowerBoundTermA, Int.cast_natCast]
    have hinv : (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ 4)⁻¹ ≤
        ((2 * (k : ℝ) / (n : ℝ)) ^ 4)⁻¹ :=
      inv_anti₀ (by positivity) hsin4
    have hcos : 1 + 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 ≤ 3 := by
      have hc := Real.cos_sq_le_one (Real.pi * (k : ℝ) / (n : ℝ))
      linarith
    have hpi3 : 7 * Real.pi ^ 3 / (1440 * (n : ℝ) ^ 3) * 3 ≤ 1 / (n : ℝ) ^ 3 := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
      have hpi_pow : Real.pi ^ 3 < 64 := by nlinarith [Real.pi_pos]
      have hc21 : 21 * Real.pi ^ 3 ≤ 1440 := by linarith
      rw [mul_comm, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
      calc
        3 * (7 * Real.pi ^ 3) * (n : ℝ) ^ 3 = (21 * Real.pi ^ 3) * (n : ℝ) ^ 3 := by ring
        _ ≤ 1440 * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hc21 hn3
        _ = 1 * (1440 * (n : ℝ) ^ 3) := by ring
    have hcoef :
        7 * Real.pi ^ 3 / (1440 * (n : ℝ) ^ 3) *
            (1 + 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2) ≤
          1 / (n : ℝ) ^ 3 :=
      (mul_le_mul_of_nonneg_left hcos (by positivity)).trans hpi3
    calc
      7 * Real.pi ^ 3 / (1440 * (n : ℝ) ^ 3) *
          (1 + 2 * Real.cos (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2) *
          (Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ 4)⁻¹
        ≤ (1 / (n : ℝ) ^ 3) * ((2 * (k : ℝ) / (n : ℝ)) ^ 4)⁻¹ :=
          mul_le_mul hcoef hinv (by positivity) (by positivity)
      _ = (n : ℝ) / (16 * (k : ℝ) ^ 4) := by field_simp [hn_pos.ne', hk_pos.ne']; ring
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
  have hterm2' : (n : ℝ) / (16 * (k : ℝ) ^ 4) ≤ (n : ℝ) / (16 * (k : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith)
  have hsum :
      (n : ℝ) / (4 * (k : ℝ) ^ 2) + (n : ℝ) / (16 * (k : ℝ) ^ 2) ≤ (n : ℝ) / (k : ℝ) ^ 2 := by
    have : (n : ℝ) / (4 * (k : ℝ) ^ 2) + (n : ℝ) / (16 * (k : ℝ) ^ 2) =
        5 / 16 * ((n : ℝ) / (k : ℝ) ^ 2) := by ring
    rw [this]
    have : 0 ≤ (n : ℝ) / (k : ℝ) ^ 2 := by positivity
    linarith
  linarith

private lemma half_abs_sub_one_le_abs_log {y : ℝ} (hy0 : 0 < y) (hy2 : y ≤ 2) :
    (1 / 2 : ℝ) * |y - 1| ≤ |Real.log y| := by
  rcases le_or_gt y 1 with hy1 | hy1
  · have hlog : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
    rw [abs_of_nonpos (by linarith : y - 1 ≤ 0), abs_of_nonpos (by linarith : Real.log y ≤ 0)]
    linarith
  · have hinv : Real.log y⁻¹ ≤ y⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy0)
    rw [Real.log_inv] at hinv
    have hlog_ge : (y - 1) / y ≤ Real.log y := by
      have : 1 - y⁻¹ = (y - 1) / y := by field_simp [hy0.ne']
      linarith
    have hhalf : (1 / 2 : ℝ) * (y - 1) ≤ (y - 1) / y := by
      rw [le_div_iff₀ hy0]
      nlinarith
    rw [abs_of_nonneg (by linarith : 0 ≤ y - 1), abs_of_nonneg (by linarith : 0 ≤ Real.log y)]
    linarith

private lemma lead_lower_bound_case1 {n k : ℕ} (hn : 4096 ≤ n) (hk1 : 1 ≤ k) (hk4 : k ^ 4 ≤ n) :
    (n : ℝ) / 4 * Real.log (n : ℝ) ≤
      |-(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)))| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_lt_n : k < n := by
    by_contra h
    have hge : n ≤ k := Nat.le_of_not_lt h
    have h1 : n ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left hge 4
    have h2 : n < n ^ 4 := by
      rw [show n ^ 4 = n * (n * n * n) by ring]
      exact lt_mul_of_one_lt_right (by omega) (by nlinarith)
    omega
  have hsin_pos : 0 < Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := sin_pi_mul_div_pos hk1 (by omega)
  have hsin_le : 2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ≤ 2 * Real.pi * (k : ℝ) / (n : ℝ) := by
    have hs := Real.sin_le (by positivity : 0 ≤ Real.pi * (k : ℝ) / (n : ℝ))
    linarith [show 2 * (Real.pi * (k : ℝ) / (n : ℝ)) = 2 * Real.pi * (k : ℝ) / (n : ℝ) by ring]
  have hpow4 : (2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 4 ≤ ((n : ℝ) ^ 2)⁻¹ := by
    have h1 : (2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 4 ≤
        (2 * Real.pi * (k : ℝ) / (n : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hsin_le 4
    have hk4R : (k : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hk4
    have hn4096 : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have h16pi4 : (2 * Real.pi) ^ 4 ≤ 4096 := by
      have : 2 * Real.pi ≤ 8 := by linarith
      calc
        (2 * Real.pi) ^ 4 ≤ (8 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = 4096 := by norm_num
    have h2 : (2 * Real.pi * (k : ℝ) / (n : ℝ)) ^ 4 ≤ ((n : ℝ) ^ 2)⁻¹ := by
      rw [show (2 * Real.pi * (k : ℝ) / (n : ℝ)) ^ 4 =
          (2 * Real.pi) ^ 4 * (k : ℝ) ^ 4 / (n : ℝ) ^ 4 by ring,
        inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : (2 * Real.pi) ^ 4 * (k : ℝ) ^ 4 ≤ 4096 * (n : ℝ) :=
        mul_le_mul h16pi4 hk4R (by positivity) (by norm_num)
      have hstep : 4096 * (n : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
        have : 4096 * (n : ℝ) ^ 3 ≤ (n : ℝ) * (n : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hn4096 (by positivity)
        linarith [show (n : ℝ) * (n : ℝ) ^ 3 = (n : ℝ) ^ 4 by ring,
          show 4096 * (n : ℝ) * (n : ℝ) ^ 2 = 4096 * (n : ℝ) ^ 3 by ring]
      nlinarith
    exact h1.trans h2
  have hlog_ineq : Real.log ((2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ 4) ≤
      Real.log (((n : ℝ) ^ 2)⁻¹) :=
    Real.log_le_log (by positivity) hpow4
  rw [Real.log_pow, Real.log_inv, Real.log_pow] at hlog_ineq
  push_cast at hlog_ineq
  have hneg_log : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
      -Real.log (2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) := by linarith
  have hlogn_pos : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hcoef : (n : ℝ) / 2 ≤ 2 * (n : ℝ) / Real.pi := by
    rw [div_le_div_iff₀ two_pos Real.pi_pos]; nlinarith
  have hL_ge :
      (n : ℝ) / 4 * Real.log (n : ℝ) ≤
        -(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) := by
    have hmul := mul_le_mul hcoef hneg_log (by positivity) (by positivity)
    linarith
  exact hL_ge.trans (le_abs_self _)

private lemma lead_lower_bound_case2 {n k : ℕ} (hk1 : 1 ≤ k) (h12k : 12 * k ≤ n) :
    (n : ℝ) / 2 * Real.log (3 / 2) ≤
      |-(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)))| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsin_pos : 0 < Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := sin_pi_mul_div_pos hk1 (by omega)
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hsin_lt : 2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ≤ 2 / 3 := by
    have hs := Real.sin_le (by positivity : 0 ≤ Real.pi * (k : ℝ) / (n : ℝ))
    have h12kR : 12 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h12k
    have harg : Real.pi * (k : ℝ) / (n : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 3)]; nlinarith
    linarith
  have hlog_le : Real.log (2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ≤ Real.log (2 / 3) :=
    Real.log_le_log (by positivity) hsin_lt
  have hlog_inv : -Real.log (2 / 3 : ℝ) = Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have hneg_log : Real.log (3 / 2 : ℝ) ≤
      -Real.log (2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) := by
    linarith
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hcoef : (n : ℝ) / 2 ≤ 2 * (n : ℝ) / Real.pi := by
    rw [div_le_div_iff₀ two_pos Real.pi_pos]; nlinarith
  have hL_ge :
      (n : ℝ) / 2 * Real.log (3 / 2 : ℝ) ≤
        -(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) := by
    have hmul := mul_le_mul hcoef hneg_log hlog32_pos.le (by positivity)
    linarith
  exact hL_ge.trans (le_abs_self _)

private lemma lead_lower_bound_case3 {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (h6k : 6 * k ≠ n) :
    (1 / 12 : ℝ) ≤
      |-(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)))| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsin_pos : 0 < Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := sin_pi_mul_div_pos hk1 (by omega)
  let x : ℝ := Real.pi * (k : ℝ) / (n : ℝ)
  have hx0 : 0 < x := by positivity
  have hx_le : x ≤ Real.pi / 2 := by
    dsimp only [x]
    rw [div_le_div_iff₀ hn_pos two_pos]
    have h2kR : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
    nlinarith [Real.pi_pos]
  have hdist : Real.pi / (6 * (n : ℝ)) ≤ |x - Real.pi / 6| := by
    have hnat : (1 : ℝ) ≤ |(6 * (k : ℝ) - (n : ℝ))| := by
      rcases lt_or_gt_of_ne h6k with hlt | hgt
      · have h1 : (6 * k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 6 * k + 1 ≤ n)
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (n : ℝ) + 1 ≤ (6 * k : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 6 * k)
        rw [abs_of_pos (by linarith)]; linarith
    have hx_sub : x - Real.pi / 6 = Real.pi * (6 * (k : ℝ) - (n : ℝ)) / (6 * (n : ℝ)) := by
      dsimp only [x]; field_simp [hn_pos.ne']
    rw [hx_sub, abs_div, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by positivity : 0 < 6 * (n : ℝ))]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
  have h2sin : 1 / (3 * (n : ℝ)) ≤ |2 * Real.sin x - 1| := by
    have htrig : 2 * Real.sin x - 1 =
        4 * Real.sin ((x - Real.pi / 6) / 2) * Real.cos ((x + Real.pi / 6) / 2) := by
      have hss := Real.sin_sub_sin x (Real.pi / 6)
      rw [Real.sin_pi_div_six] at hss
      linarith
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos ((x + Real.pi / 6) / 2) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith)
    have hhalf_abs : |(x - Real.pi / 6) / 2| ≤ Real.pi / 2 := by
      rw [abs_le]; constructor <;> linarith [Real.pi_pos]
    have hsin_ge : |x - Real.pi / 6| / Real.pi ≤ |Real.sin ((x - Real.pi / 6) / 2)| := by
      have hj := Real.mul_abs_le_abs_sin hhalf_abs
      rw [abs_div, abs_two] at hj
      have hrew : 2 / Real.pi * (|x - Real.pi / 6| / 2) = |x - Real.pi / 6| / Real.pi := by
        field_simp [Real.pi_ne_zero]
      linarith
    rw [htrig, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by linarith : 0 < Real.cos ((x + Real.pi / 6) / 2))]
    have hprod : 4 * (|x - Real.pi / 6| / Real.pi) * (1 / 2) ≤
        4 * |Real.sin ((x - Real.pi / 6) / 2)| * Real.cos ((x + Real.pi / 6) / 2) := by
      have h1 : 4 * (|x - Real.pi / 6| / Real.pi) ≤ 4 * |Real.sin ((x - Real.pi / 6) / 2)| :=
        by linarith
      exact mul_le_mul h1 hcos_ge (by norm_num) (by positivity)
    have hstep : 1 / (3 * (n : ℝ)) ≤ 4 * (|x - Real.pi / 6| / Real.pi) * (1 / 2) := by
      have hdiv : 1 / (6 * (n : ℝ)) ≤ |x - Real.pi / 6| / Real.pi := by
        rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
        have := (div_le_iff₀ (by positivity : 0 < 6 * (n : ℝ))).mp hdist
        linarith
      have heq : 1 / (3 * (n : ℝ)) = 4 * (1 / (6 * (n : ℝ))) * (1 / 2) := by
        field_simp [hn_pos.ne']; ring
      linarith
    exact hstep.trans hprod
  have hlog_ge : 1 / (6 * (n : ℝ)) ≤ |Real.log (2 * Real.sin x)| := by
    have hle2 : 2 * Real.sin x ≤ 2 := by linarith [Real.sin_le_one x]
    have hhl := half_abs_sub_one_le_abs_log (by positivity : 0 < 2 * Real.sin x) hle2
    have heq : 1 / (6 * (n : ℝ)) = 1 / 2 * (1 / (3 * (n : ℝ))) := by ring
    linarith
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * (n : ℝ) / Real.pi)]
  calc
    (1 / 12 : ℝ) ≤ (2 * (n : ℝ) / Real.pi) * (1 / (6 * (n : ℝ))) := by
      have h1 : (2 * (n : ℝ) / Real.pi) * (1 / (6 * (n : ℝ))) = 1 / (3 * Real.pi) := by
        field_simp [hn_pos.ne', Real.pi_ne_zero]; ring
      rw [h1, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 12) (by positivity)]
      linarith
    _ ≤ (2 * (n : ℝ) / Real.pi) * |Real.log (2 * Real.sin x)| :=
      mul_le_mul_of_nonneg_left hlog_ge (by positivity)

/-- **Corollary 1**: asymptotic equivalence
`C_n(ν_n) ~ -(2 n / π) log (2 sin (π ν_n / n))` along any sequence `ν_n` eventually satisfying
`1 ≤ ν_n < n`, `6 ν_n ≠ n`, and `6 ν_n ≠ 5 n`. -/
theorem genWatsonSum_isEquivalent_seq {ν : ℕ → ℕ}
    (hν : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ ν n ∧ ν n < n ∧ 6 * ν n ≠ n ∧ 6 * ν n ≠ 5 * n) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ genWatsonSum n (ν n : ℤ))
      (fun n : ℕ ↦
        -(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν n : ℝ) / (n : ℝ)))) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro ε hε
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  let M2 : ℝ := 2 / (ε * Real.log (3 / 2 : ℝ))
  have hM2_pos : 0 < M2 := by positivity
  obtain ⟨N1, hN1⟩ := exists_nat_ge (Real.exp (4 / ε))
  obtain ⟨N2, hN2⟩ := exists_nat_ge (M2 ^ 2)
  obtain ⟨N3, hN3⟩ := exists_nat_ge (1728 / ε)
  let N₀ : ℕ := max 4096 (max N1 (max N2 N3))
  filter_upwards [hν, eventually_ge_atTop N₀] with n ⟨hν1, hνn, h6l, h6r⟩ hn
  have hn4096 : 4096 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := by omega
  have hnN1 : Real.exp (4 / ε) ≤ (n : ℝ) :=
    hN1.trans (by exact_mod_cast (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
  have hnN2 : M2 ^ 2 ≤ (n : ℝ) :=
    hN2.trans (by
      exact_mod_cast (le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) hn))
  have hnN3 : 1728 / ε ≤ (n : ℝ) :=
    hN3.trans (by
      exact_mod_cast (le_trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) hn))
  let k : ℕ := min (ν n) (n - ν n)
  have hk1 : 1 ≤ k := by dsimp only [k]; omega
  have h2k : 2 * k ≤ n := by dsimp only [k]; omega
  have h6k : 6 * k ≠ n := by
    dsimp only [k]
    rcases le_total (ν n) (n - ν n) with hle | hle
    · rw [min_eq_left hle]; exact h6l
    · rw [min_eq_right hle]; omega
  have hC_eq : genWatsonSum n (ν n : ℤ) = genWatsonSum n (k : ℤ) := by
    dsimp only [k]
    rcases le_total (ν n) (n - ν n) with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, genWatsonSum_nat_sub hνn.le]
  have hsin_eq :
      Real.sin (Real.pi * (ν n : ℝ) / (n : ℝ)) = Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [k]
    rcases le_total (ν n) (n - ν n) with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, Nat.cast_sub hνn.le,
        show Real.pi * ((n : ℝ) - (ν n : ℝ)) / (n : ℝ) =
          Real.pi - Real.pi * (ν n : ℝ) / (n : ℝ) by field_simp [hn0],
        Real.sin_pi_sub]
  simp only [Pi.sub_apply, Real.norm_eq_abs, hC_eq, hsin_eq]
  have herr := abs_genWatsonSum_sub_lead_le hn2 hk1 h2k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  by_cases hc1 : k ^ 4 ≤ n
  · have hL := lead_lower_bound_case1 hn4096 hk1 hc1
    have hlog_ge : 4 / ε ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hnN1
      rwa [Real.log_exp] at this
    have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith
    have herr_le_n : (n : ℝ) / (k : ℝ) ^ 2 ≤ (n : ℝ) := div_le_self hn_pos.le hk2_ge1
    have hstep : (n : ℝ) ≤ ε * ((n : ℝ) / 4 * Real.log (n : ℝ)) := by
      have h1 : 4 ≤ ε * Real.log (n : ℝ) := by linarith [(div_le_iff₀ hε).mp hlog_ge]
      nlinarith
    exact herr.trans (herr_le_n.trans (hstep.trans (mul_le_mul_of_nonneg_left hL hε.le)))
  · push Not at hc1
    by_cases hc2 : 12 * k ≤ n
    · have hL := lead_lower_bound_case2 hk1 hc2
      have hk4_gt : (n : ℝ) < (k : ℝ) ^ 4 := by exact_mod_cast hc1
      have hM2_lt : M2 < (k : ℝ) ^ 2 := by
        have hsq : M2 ^ 2 < ((k : ℝ) ^ 2) ^ 2 := by
          calc
            M2 ^ 2 ≤ (n : ℝ) := hnN2
            _ < (k : ℝ) ^ 4 := hk4_gt
            _ = ((k : ℝ) ^ 2) ^ 2 := by ring
        nlinarith [hM2_pos, sq_nonneg ((k : ℝ) ^ 2 - M2)]
      have hdiv : (n : ℝ) / (k : ℝ) ^ 2 ≤ (n : ℝ) / M2 :=
        div_le_div_of_nonneg_left hn_pos.le hM2_pos hM2_lt.le
      have hM2_eq : (n : ℝ) / M2 = ε * ((n : ℝ) / 2 * Real.log (3 / 2 : ℝ)) := by
        dsimp only [M2]; field_simp [hε.ne', hlog32_pos.ne']
      exact herr.trans (hdiv.trans (hM2_eq.le.trans (mul_le_mul_of_nonneg_left hL hε.le)))
    · push Not at hc2
      have hL := lead_lower_bound_case3 hn2 hk1 h2k h6k
      have h12k : (n : ℝ) < 12 * (k : ℝ) := by exact_mod_cast hc2
      have hsq : (n : ℝ) ^ 2 < 144 * (k : ℝ) ^ 2 := by nlinarith
      have herr_lt : (n : ℝ) / (k : ℝ) ^ 2 ≤ 144 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; linarith
      have h144 : 144 / (n : ℝ) ≤ ε * (1 / 12 : ℝ) := by
        rw [div_le_iff₀ hn_pos]
        have := (div_le_iff₀ hε).mp hnN3
        linarith
      exact herr.trans (herr_lt.trans (h144.trans (mul_le_mul_of_nonneg_left hL hε.le)))

/-- **Corollary 1, fixed-`ν` specialization**: for every fixed `ν ≥ 1`,
`C_n(ν) ~ -(2 n / π) log (2 sin (π ν / n))` as `n → ∞`. -/
theorem genWatsonSum_isEquivalent_fixed {ν : ℕ} (hν : 1 ≤ ν) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ genWatsonSum n (ν : ℤ))
      (fun n : ℕ ↦
        -(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)))) := by
  refine genWatsonSum_isEquivalent_seq (ν := fun _ ↦ ν) ?_
  filter_upwards [eventually_ge_atTop (6 * ν + 1)] with n hn
  exact ⟨hν, by omega, by omega, by omega⟩

/-! ### Section V: Corollary 2 — Complete asymptotics of the alternating Watson sum `C_{2m}` -/

private lemma alt_expansion_term_eq {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    -((1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * Real.pi ^ (2 * r - 1) * (bernoulli (2 * r) : ℝ) /
        (((2 * r).factorial : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * r - 1)) *
        cotOddDeriv r (1 / 2)) =
      (-1 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ (2 * r - 1) - 1) * ((2 : ℝ) ^ (2 * r) - 1) *
        Real.pi ^ (2 * r - 1) * (bernoulli (2 * r) : ℝ) ^ 2 /
        ((r : ℝ) * ((2 * r).factorial : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * r - 1)) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : ((2 * r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2m0 : (((2 * m : ℕ) : ℝ) ^ (2 * r - 1)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hzpow : (2 : ℝ) ^ (1 - 2 * (r : ℤ)) = ((2 : ℝ) ^ (2 * r - 1))⁻¹ := by
    rw [show 1 - 2 * (r : ℤ) = -((2 * r - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have h2_ne : (2 : ℝ) ^ (2 * r - 1) ≠ 0 := by positivity
  rw [cotOddDeriv_half hr, pow_succ (-1 : ℝ) r, hzpow]
  field_simp [hr0, hf0, h2m0, h2_ne]

/-- **Corollary 2, enveloping form**: for every `m ≥ 1` and `N ≥ 1`, there
exists `λ ∈ (0, 1)` giving the exact enveloping expansion of `C_{2m}`. -/
theorem exists_altWatsonSum_two_mul_expansion {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
      altWatsonSum (2 * m) =
        2 * ((2 * m : ℕ) : ℝ) * Real.log 2 / Real.pi +
          2 * ∑ r ∈ Finset.Ico 1 N,
            (-1 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ (2 * r - 1) - 1) * ((2 : ℝ) ^ (2 * r) - 1) *
              Real.pi ^ (2 * r - 1) * (bernoulli (2 * r) : ℝ) ^ 2 /
              ((r : ℝ) * ((2 * r).factorial : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * r - 1)) +
          2 * lam *
            ((-1 : ℝ) ^ (N + 1) * ((2 : ℝ) ^ (2 * N - 1) - 1) * ((2 : ℝ) ^ (2 * N) - 1) *
              Real.pi ^ (2 * N - 1) * (bernoulli (2 * N) : ℝ) ^ 2 /
              ((N : ℝ) * ((2 * N).factorial : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * N - 1))) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (m : ℝ) / ((2 * m : ℕ) : ℝ) = 1 / 2 := by push_cast; field_simp [hm0]
  have harg : Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast; field_simp [hm0]
  obtain ⟨lam, hlam, hexp⟩ :=
    exists_genWatsonSum_expansion (n := 2 * m) (ν := m) (by omega) hm (by omega) hN
  rw [genWatsonSum_two_mul_half m, harg, Real.sin_pi_div_two, mul_one, hdiv] at hexp
  refine ⟨lam, hlam, ?_⟩
  have hneg : altWatsonSum (2 * m) =
      2 * ((2 * m : ℕ) : ℝ) * Real.log 2 / Real.pi +
        2 * ∑ r ∈ Finset.Ico 1 N,
          -((1 - (2 : ℝ) ^ (1 - 2 * (r : ℤ))) * Real.pi ^ (2 * r - 1) * (bernoulli (2 * r) : ℝ) /
            (((2 * r).factorial : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * r - 1)) *
            cotOddDeriv r (1 / 2)) +
        2 * lam *
          (-((1 - (2 : ℝ) ^ (1 - 2 * (N : ℤ))) * Real.pi ^ (2 * N - 1) * (bernoulli (2 * N) : ℝ) /
            (((2 * N).factorial : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * N - 1)) *
            cotOddDeriv N (1 / 2))) := by
    rw [Finset.sum_neg_distrib]
    linarith [show -(2 * ((2 * m : ℕ) : ℝ) / Real.pi) * Real.log 2 =
        -(2 * ((2 * m : ℕ) : ℝ) * Real.log 2 / Real.pi) by ring]
  rw [hneg, alt_expansion_term_eq hN hm]
  congr 2
  congr 1
  exact Finset.sum_congr rfl fun r hr ↦ alt_expansion_term_eq (Finset.mem_Ico.mp hr).1 hm

/-- **Corollary 2**: complete asymptotic expansion of `C_{2m}` to order
`O((2 m)^(1 - 2 N))` for every `N ≥ 2`. -/
theorem altWatsonSum_two_mul_asymptotics {N : ℕ} (hN : 2 ≤ N) :
    (fun m : ℕ ↦
      altWatsonSum (2 * m) -
        (2 * ((2 * m : ℕ) : ℝ) * Real.log 2 / Real.pi +
          2 * ∑ r ∈ Finset.Ico 1 N,
            (-1 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ (2 * r - 1) - 1) * ((2 : ℝ) ^ (2 * r) - 1) *
              Real.pi ^ (2 * r - 1) * (bernoulli (2 * r) : ℝ) ^ 2 /
              ((r : ℝ) * ((2 * r).factorial : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * r - 1))))
      =O[Filter.atTop]
      (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ) ^ (1 - 2 * (N : ℤ))) := by
  let C : ℝ :=
    2 * |(-1 : ℝ) ^ (N + 1) * ((2 : ℝ) ^ (2 * N - 1) - 1) * ((2 : ℝ) ^ (2 * N) - 1) *
      Real.pi ^ (2 * N - 1) * (bernoulli (2 * N) : ℝ) ^ 2 /
      ((N : ℝ) * ((2 * N).factorial : ℝ))|
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨lam, ⟨hlam0, hlam1⟩, hexp⟩ :=
    exists_altWatsonSum_two_mul_expansion hm (by omega : 1 ≤ N)
  have hdiff :
      altWatsonSum (2 * m) -
          (2 * ((2 * m : ℕ) : ℝ) * Real.log 2 / Real.pi +
            2 * ∑ r ∈ Finset.Ico 1 N,
              (-1 : ℝ) ^ (r + 1) * ((2 : ℝ) ^ (2 * r - 1) - 1) * ((2 : ℝ) ^ (2 * r) - 1) *
                Real.pi ^ (2 * r - 1) * (bernoulli (2 * r) : ℝ) ^ 2 /
                ((r : ℝ) * ((2 * r).factorial : ℝ) * ((2 * m : ℕ) : ℝ) ^ (2 * r - 1))) =
        2 * lam *
          (((-1 : ℝ) ^ (N + 1) * ((2 : ℝ) ^ (2 * N - 1) - 1) * ((2 : ℝ) ^ (2 * N) - 1) *
            Real.pi ^ (2 * N - 1) * (bernoulli (2 * N) : ℝ) ^ 2 /
            ((N : ℝ) * ((2 * N).factorial : ℝ))) *
            ((2 * m : ℕ) : ℝ) ^ (1 - 2 * (N : ℤ))) := by
    have hzpow : (((2 * m : ℕ) : ℝ) ^ (2 * N - 1))⁻¹ = ((2 * m : ℕ) : ℝ) ^ (1 - 2 * (N : ℤ)) := by
      rw [show 1 - 2 * (N : ℤ) = -((2 * N - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [hexp, sub_eq_iff_eq_add', ← hzpow]
    ring
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos two_pos, abs_of_pos hlam0, ← mul_assoc]
  have hbound : 2 * lam *
      |(-1 : ℝ) ^ (N + 1) * ((2 : ℝ) ^ (2 * N - 1) - 1) * ((2 : ℝ) ^ (2 * N) - 1) *
        Real.pi ^ (2 * N - 1) * (bernoulli (2 * N) : ℝ) ^ 2 /
        ((N : ℝ) * ((2 * N).factorial : ℝ))| ≤ C := by
    dsimp only [C]
    nlinarith [abs_nonneg ((-1 : ℝ) ^ (N + 1) * ((2 : ℝ) ^ (2 * N - 1) - 1) *
      ((2 : ℝ) ^ (2 * N) - 1) * Real.pi ^ (2 * N - 1) * (bernoulli (2 * N) : ℝ) ^ 2 /
      ((N : ℝ) * ((2 * N).factorial : ℝ)))]
  exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)

/-- **Corollary 2, explicit four-term expansion (`article.tex:1188-1190`)**:
`C_{2m} = 2(2m) log 2 / π + π / (12 (2m)) - 7 π³ / (1440 (2m)³) + 31 π⁵ / (30240 (2m)⁵) -
2159 π⁷ / (4838400 (2m)⁷) + O((2m)⁻⁹)`. -/
theorem altWatsonSum_two_mul_asymptotics_four_terms :
    (fun m : ℕ ↦
      altWatsonSum (2 * m) -
        (2 * ((2 * m : ℕ) : ℝ) * Real.log 2 / Real.pi +
          Real.pi / (12 * ((2 * m : ℕ) : ℝ)) -
          7 * Real.pi ^ 3 / (1440 * ((2 * m : ℕ) : ℝ) ^ 3) +
          31 * Real.pi ^ 5 / (30240 * ((2 * m : ℕ) : ℝ) ^ 5) -
          2159 * Real.pi ^ 7 / (4838400 * ((2 * m : ℕ) : ℝ) ^ 7)))
      =O[Filter.atTop]
      (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ) ^ (-9 : ℤ)) := by
  have h5 := altWatsonSum_two_mul_asymptotics (N := 5) (by decide)
  refine h5.congr' ?_ (Eventually.of_forall fun _ ↦ by norm_num)
  filter_upwards [eventually_ge_atTop 1] with m _
  have hico : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
  rw [hico]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
  have hf2 : ((2 * 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  have hf4 : ((2 * 2).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  have hf6 : ((2 * 3).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  have hf8 : ((2 * 4).factorial : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [hf2, hf4, hf6, hf8, show 2 * 1 = 2 by rfl, show 2 * 2 = 4 by rfl,
    show 2 * 3 = 6 by rfl, show 2 * 4 = 8 by rfl,
    bernoulli_two, bernoulli_four_eq, bernoulli_six_eq, bernoulli_eight_eq]
  norm_num
  ring

/-! ### Section VI: Corollary 4 — Vanishing at `ν = n / 6` and `ν = 5 n / 6` -/

/-- For every `k ≥ 1`, `C_{6k}(k) < 0` (`article.tex`, Corollary 4). -/
theorem genWatsonSum_six_mul_neg {k : ℕ} (hk : 1 ≤ k) :
    genWatsonSum (6 * k) (k : ℤ) < 0 := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : Real.pi * (k : ℝ) / ((6 * k : ℕ) : ℝ) = Real.pi / 6 := by
    push_cast; field_simp [hk0]
  obtain ⟨lam, ⟨hlam0, _⟩, hexp⟩ :=
    exists_genWatsonSum_expansion (n := 6 * k) (ν := k) (N := 1) (by omega) hk (by omega) le_rfl
  rw [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, harg, Real.sin_pi_div_six] at hexp
  have h1 := first_expansion_term_eq (n := 6 * k) (ν := k) (by omega) hk (by omega)
  have hA_neg : lowerBoundTermA (6 * k) (k : ℤ) < 0 := lowerBoundTermA_lt_zero hk (by omega)
  have hexp' : genWatsonSum (6 * k) (k : ℤ) = lam * lowerBoundTermA (6 * k) (k : ℤ) := by
    rw [hexp, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.log_one, mul_zero, zero_add, ← h1]
    norm_num
    ring
  rw [hexp']
  exact mul_neg_of_pos_of_neg hlam0 hA_neg

/-- **Corollary 4, left zero locus**: `C_{6k}(k) → 0` as `k → ∞`. -/
theorem tendsto_genWatsonSum_six_mul_left :
    Filter.Tendsto (fun k : ℕ ↦ genWatsonSum (6 * k) (k : ℤ)) Filter.atTop (nhds 0) := by
  have hlow_lim : Filter.Tendsto (fun k : ℕ ↦ -Real.pi / (18 * (k : ℝ))) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hinv.const_mul (-Real.pi / 18)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : Real.pi * (k : ℝ) / ((6 * k : ℕ) : ℝ) = Real.pi / 6 := by
      push_cast; field_simp [hk0]
    have hb := (genWatsonSum_bounds (n := 6 * k) (ν := k) (by omega) hk (by omega)).1
    rw [lowerBoundTermA_def, Int.cast_natCast, harg, Real.sin_pi_div_six] at hb
    have hlog1 : Real.log (2 * (1 / 2 : ℝ)) = 0 := by norm_num
    rw [hlog1, mul_zero, zero_add] at hb
    have hval : -Real.pi / (12 * ((6 * k : ℕ) : ℝ)) * ((1 / 2 : ℝ) ^ 2)⁻¹ =
        -Real.pi / (18 * (k : ℝ)) := by
      push_cast; field_simp [hk0]; ring
    linarith
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (genWatsonSum_six_mul_neg hk).le

/-- **Corollary 4, right zero locus**: `C_{6k}(5k) → 0` as `k → ∞`. -/
theorem tendsto_genWatsonSum_six_mul_right :
    Filter.Tendsto (fun k : ℕ ↦ genWatsonSum (6 * k) ((5 * k : ℕ) : ℤ)) Filter.atTop (nhds 0) := by
  refine tendsto_genWatsonSum_six_mul_left.congr fun k ↦ ?_
  have hsub : 6 * k - k = 5 * k := by omega
  rw [← hsub, genWatsonSum_nat_sub (by omega : k ≤ 6 * k)]

/-- **Corollary 4, explicit sum form**:
`∑_{l=1}^{6k - 1} cos (π l / 3) csc (π l / (6k)) → 0` as `k → ∞`. -/
theorem tendsto_sum_cos_pi_div_three_csc :
    Filter.Tendsto
      (fun k : ℕ ↦
        ∑ l ∈ Finset.Icc 1 (6 * k - 1),
          Real.cos (Real.pi * (l : ℝ) / 3) * (Real.sin (Real.pi * (l : ℝ) / ((6 * k : ℕ) : ℝ)))⁻¹)
      Filter.atTop (nhds 0) := by
  refine tendsto_genWatsonSum_six_mul_left.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [genWatsonSum_natCast_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 2
  push_cast
  field_simp [hk0]
  ring

end Papers.arxiv_2407_19223
