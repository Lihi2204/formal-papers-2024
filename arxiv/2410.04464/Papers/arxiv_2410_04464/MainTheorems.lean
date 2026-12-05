module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyu Wang, Yuankui Ma, Taekyun Kim, Dae
   San Kim, "Probabilistic degenerate Bernstein polynomials", arXiv:2410.04464,
   https://arxiv.org/abs/2410.04464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04464.ProbabilisticPolynomials

/-!
# Main Theorems on Probabilistic Degenerate Bernstein Polynomials

This module formalizes the general identities (Theorems 2.1–2.7) of Section 2 of
Wang, Ma, Kim, and Kim, *Probabilistic degenerate Bernstein polynomials* (`arXiv:2410.04464`):

- **Theorem 2.1** (`theorem_2_1`): expansion of $B_{k,n}^Y(x \mid \lambda)$ in terms of
  probabilistic degenerate Stirling numbers $\genfrac{\{}{\}}{0pt}{}{n-k}{j}_{Y,\lambda}$.
- **Theorem 2.2** (`theorem_2_2`): convolution identity expressing $B_{k,n}^Y(x \mid \lambda)$
  via $\genfrac{\{}{\}}{0pt}{}{m}{k}_{Y,\lambda}$ and higher-order probabilistic degenerate
  Bernoulli polynomials $\beta_{n-m,\lambda}^{(k,Y)}(1-x)$.
- **Theorem 2.3** (`theorem_2_3`): shifted index identity for $B_{k,n+k}^Y(x \mid \lambda)$.
- **Theorem 2.4** (`theorem_2_4`): inversion formula expressing $E[(Y)_{n-k,\lambda}]$ as a
  double sum involving $B_{k,n-l}^Y(x \mid \lambda)$.
- **Theorem 2.5** (`theorem_2_5`): representation of probabilistic degenerate Euler polynomials
  $\mathcal{E}_{n-k,\lambda}^Y(1-x)$ in terms of $\mathcal{E}_{n-l,\lambda}^Y$ and
  $B_{k,l}^Y(x \mid \lambda)$.
- **Theorem 2.6** (`theorem_2_6_repaired` and `theorem_2_6_printed_counterexample`): expansion of
  $B_{k,n}^Y(x \mid \lambda)$ via $\beta_{n-m,\lambda}^{(k,Y)}(kx)$ and
  $\genfrac{\{}{\}}{0pt}{}{m}{k+j}_{Y,\lambda}$ (repairing the printed index $k+1$ in the source
  statement).
- **Theorem 2.7** (`theorem_2_7`): logarithmic expansion of $\frac{1}{k!} B_{k,n}^Y(x \mid \lambda)$
  via signed Stirling numbers of the first kind $S_1(j,l)$ and
  $\genfrac{\{}{\}}{0pt}{}{n-k}{j}_{Y,\lambda}$.

## Main declarations

- `Papers.arxiv_2410_04464.theorem_2_1`
- `Papers.arxiv_2410_04464.theorem_2_2`
- `Papers.arxiv_2410_04464.theorem_2_3`
- `Papers.arxiv_2410_04464.theorem_2_4`
- `Papers.arxiv_2410_04464.theorem_2_5`
- `Papers.arxiv_2410_04464.theorem_2_6_repaired`
- `Papers.arxiv_2410_04464.theorem_2_6_printed_counterexample`
- `Papers.arxiv_2410_04464.theorem_2_7`

## Source correspondence

Source file: `main.tex` (`arXiv:2410.04464`, Section 2):

- Theorem 2.1 (lines 228–232): `theorem_2_1`.
- Theorem 2.2 (lines 250–254): `theorem_2_2`.
- Theorem 2.3 (lines 270–274): `theorem_2_3`.
- Theorem 2.4 (lines 285–289): `theorem_2_4`.
- Theorem 2.5 (lines 302–306): `theorem_2_5`.
- Theorem 2.6 (lines 318–322): `theorem_2_6_repaired`, `theorem_2_6_printed_counterexample`.
- Theorem 2.7 (lines 333–337): `theorem_2_7`.

## Formalization Notes

- In Theorem 2.6 (`main.tex` line 321, and the preceding line 315), the Stirling factor is printed
  as $\genfrac{\{}{\}}{0pt}{}{m}{k+1}_{Y,\lambda}$ rather than
  $\genfrac{\{}{\}}{0pt}{}{m}{k+j}_{Y,\lambda}$ derived in lines 313–314. For $Y = 1$,
  $n = k = 1$, $\lambda = 0$, and $x = 1/2$, the left-hand side is $1/2$ whereas the printed
  right-hand side evaluates to $0$. `theorem_2_6_printed_counterexample` exhibits this
  counterexample and `theorem_2_6_repaired` proves the corrected identity.
-/

@[expose] public section

open Finset MeasureTheory
open scoped MeasureTheory ProbabilityTheory NNReal

namespace Papers.arxiv_2410_04464

/-! ### Helper lemma for binomial-factorial coefficient cancellation -/

private lemma choose_mul_inv_factorial_eq {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℝ) * (1 / (n.factorial : ℝ)) =
      (1 / (k.factorial : ℝ)) * (1 / ((n - k).factorial : ℝ)) := by
  have hfac := Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfacr : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast hfac
  field_simp [hk0, hnk0, hn0]
  linarith

private lemma coeff_degMgfPowSeries {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (lam a : ℝ) (m : ℕ) :
    PowerSeries.coeff m (degMgfPowSeries Y P lam a) =
      (1 / (m.factorial : ℝ)) *
        ∑ j ∈ Finset.range (m + 1),
          Ring.choose a j * (j.factorial : ℝ) * probDegStirlingSecond Y P lam m j := by
  have h0 : PowerSeries.constantCoeff (degMgfSeries Y P lam - 1) = 0 := by simp
  rw [degMgfPowSeries_def, coeff_powSeriesOneAdd h0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hser := congrArg (PowerSeries.coeff m) (probDegStirlingSecondSeries_eq Y P lam j)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_smul, smul_eq_mul] at hser
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hm0, hj0] at hser ⊢
  rw [← hser]

/-! ### General identities for probabilistic degenerate Bernstein polynomials (Theorems 2.1–2.7) -/

section GeneralTheorems

variable {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (P : Measure Ω)

/-- **Theorem 2.1** (`arXiv:2410.04464`): explicit expansion of $B_{k,n}^Y(x \mid \lambda)$ in
terms of probabilistic degenerate Stirling numbers of the second kind
$\genfrac{\{}{\}}{0pt}{}{n-k}{j}_{Y,\lambda}$. -/
theorem theorem_2_1 [IsProbabilityMeasure P] (lam : ℝ) {k n : ℕ} (hkn : k ≤ n) (x : ℝ) :
    probDegBernsteinPoly Y P lam k n x =
      ∑ j ∈ Finset.range (n - k + 1),
        (n.choose k : ℝ) * degFallingFactorial x lam k * Ring.choose (1 - x) j *
          (j.factorial : ℝ) * probDegStirlingSecond Y P lam (n - k) j := by
  have hser := congrArg (PowerSeries.coeff n) (probDegBernsteinSeries_eq Y P lam k x)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul,
    smul_eq_mul, PowerSeries.coeff_X_pow_mul', coeff_degMgfPowSeries] at hser
  simp only [hkn, ↓reduceIte] at hser
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hch := choose_mul_inv_factorial_eq hkn
  have hmul :
      probDegBernsteinPoly Y P lam k n x =
        (n.factorial : ℝ) *
          ((1 / (k.factorial : ℝ)) *
            (degFallingFactorial x lam k *
              ((1 / ((n - k).factorial : ℝ)) *
                ∑ j ∈ Finset.range (n - k + 1),
                  Ring.choose (1 - x) j * (j.factorial : ℝ) *
                    probDegStirlingSecond Y P lam (n - k) j))) := by
    field_simp [hn0] at hser ⊢
    linarith
  rw [hmul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
  have hfac_id :
      (n.factorial : ℝ) * ((1 / (k.factorial : ℝ)) * (1 / ((n - k).factorial : ℝ))) =
        (n.choose k : ℝ) := by
    rw [← hch]
    field_simp [hn0]
  calc
    (n.factorial : ℝ) *
        ((1 / (k.factorial : ℝ)) *
          (degFallingFactorial x lam k *
            ((1 / ((n - k).factorial : ℝ)) *
              (Ring.choose (1 - x) j * (j.factorial : ℝ) *
                probDegStirlingSecond Y P lam (n - k) j))))
      = ((n.factorial : ℝ) * ((1 / (k.factorial : ℝ)) * (1 / ((n - k).factorial : ℝ)))) *
          degFallingFactorial x lam k * Ring.choose (1 - x) j * (j.factorial : ℝ) *
          probDegStirlingSecond Y P lam (n - k) j := by ring
    _ = (n.choose k : ℝ) * degFallingFactorial x lam k * Ring.choose (1 - x) j *
          (j.factorial : ℝ) * probDegStirlingSecond Y P lam (n - k) j := by rw [hfac_id]

/-- **Theorem 2.2** (`arXiv:2410.04464`): convolution expression for $B_{k,n}^Y(x \mid \lambda)$
in terms of $\genfrac{\{}{\}}{0pt}{}{m}{k}_{Y,\lambda}$ and higher-order probabilistic degenerate
Bernoulli polynomials $\beta_{n-m,\lambda}^{(k,Y)}(1-x)$. -/
theorem theorem_2_2 [IsProbabilityMeasure P] (lam : ℝ) {k n : ℕ} (_hkn : k ≤ n) (x : ℝ)
    (hk : k = 0 ∨ ∫ ω, Y ω ∂P ≠ 0) :
    probDegBernsteinPoly Y P lam k n x =
      degFallingFactorial x lam k *
        ∑ m ∈ Finset.Icc k n,
          (n.choose m : ℝ) * probDegStirlingSecond Y P lam m k *
            probDegBernoulliPolyOrder Y P lam k (n - m) (1 - x) := by
  have hbern := degMgfSubOne_pow_mul_probDegBernoulliOrderSeries Y P lam k (1 - x) hk
  have hprod :
      (1 / (k.factorial : ℝ)) •
          (degFallingFactorial x lam k • (PowerSeries.X ^ k * degMgfPowSeries Y P lam (1 - x))) =
        degFallingFactorial x lam k •
          ((PowerSeries.mk fun m ↦ (1 / (m.factorial : ℝ)) * probDegStirlingSecond Y P lam m k) *
            probDegBernoulliOrderSeries Y P lam k (1 - x)) := by
    rw [probDegStirlingSecondSeries_eq, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    calc
      PowerSeries.C (1 / (k.factorial : ℝ)) *
          (PowerSeries.C (degFallingFactorial x lam k) *
            (PowerSeries.X ^ k * degMgfPowSeries Y P lam (1 - x)))
        = PowerSeries.C (degFallingFactorial x lam k) *
            (PowerSeries.C (1 / (k.factorial : ℝ)) *
              (PowerSeries.X ^ k * degMgfPowSeries Y P lam (1 - x))) := by
          ring
      _ = PowerSeries.C (degFallingFactorial x lam k) *
            (PowerSeries.C (1 / (k.factorial : ℝ)) *
              ((degMgfSeries Y P lam - 1) ^ k *
                probDegBernoulliOrderSeries Y P lam k (1 - x))) := by rw [← hbern]
      _ = PowerSeries.C (degFallingFactorial x lam k) *
            ((PowerSeries.C (1 / (k.factorial : ℝ)) * (degMgfSeries Y P lam - 1) ^ k) *
              probDegBernoulliOrderSeries Y P lam k (1 - x)) := by ring
  have hser := congrArg (PowerSeries.coeff n)
    ((probDegBernsteinSeries_eq Y P lam k x).trans hprod)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hser
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrange :
      ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff m
            (PowerSeries.mk fun r ↦ (1 / (r.factorial : ℝ)) * probDegStirlingSecond Y P lam r k) *
          PowerSeries.coeff (n - m) (probDegBernoulliOrderSeries Y P lam k (1 - x)) =
      ∑ m ∈ Finset.Icc k n,
        PowerSeries.coeff m
            (PowerSeries.mk fun r ↦ (1 / (r.factorial : ℝ)) * probDegStirlingSecond Y P lam r k) *
          PowerSeries.coeff (n - m) (probDegBernoulliOrderSeries Y P lam k (1 - x)) := by
    rw [Nat.range_succ_eq_Iic]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Iic_self) fun m hm hnot ↦ ?_
    rw [Finset.mem_Iic] at hm
    rw [Finset.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlt | hgt
    · simp [probDegStirlingSecond_eq_zero_of_lt Y P lam hlt]
    · exact absurd hm hgt
  rw [hrange] at hser
  have hser0 :
      probDegBernsteinPoly Y P lam k n x =
        (n.factorial : ℝ) *
          (degFallingFactorial x lam k *
            ∑ m ∈ Finset.Icc k n,
              PowerSeries.coeff m
                  (PowerSeries.mk fun r ↦
                    (1 / (r.factorial : ℝ)) * probDegStirlingSecond Y P lam r k) *
                PowerSeries.coeff (n - m) (probDegBernoulliOrderSeries Y P lam k (1 - x))) := by
    field_simp [hn0] at hser ⊢
    linarith
  rw [hser0, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun m hm ↦ ?_
  have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
  have hch := choose_mul_inv_factorial_eq hmn
  simp only [coeff_probDegBernoulliOrderSeries, PowerSeries.coeff_mk]
  have hfac_id :
      (n.factorial : ℝ) * ((1 / (m.factorial : ℝ)) * (1 / ((n - m).factorial : ℝ))) =
        (n.choose m : ℝ) := by
    rw [← hch]
    field_simp [hn0]
  calc
    (n.factorial : ℝ) *
        (degFallingFactorial x lam k *
          (1 / (m.factorial : ℝ) * probDegStirlingSecond Y P lam m k *
            (1 / ((n - m).factorial : ℝ) *
              probDegBernoulliPolyOrder Y P lam k (n - m) (1 - x))))
      = degFallingFactorial x lam k *
          (((n.factorial : ℝ) * ((1 / (m.factorial : ℝ)) * (1 / ((n - m).factorial : ℝ)))) *
            probDegStirlingSecond Y P lam m k *
            probDegBernoulliPolyOrder Y P lam k (n - m) (1 - x)) := by ring
    _ = degFallingFactorial x lam k *
          ((n.choose m : ℝ) * probDegStirlingSecond Y P lam m k *
            probDegBernoulliPolyOrder Y P lam k (n - m) (1 - x)) := by rw [hfac_id]

/-- **Theorem 2.3** (`arXiv:2410.04464`): shifted index relation for
$B_{k,n+k}^Y(x \mid \lambda) / \binom{n+k}{k}$. -/
theorem theorem_2_3 [IsProbabilityMeasure P] (lam : ℝ) (k n : ℕ) (x : ℝ) :
    degFallingFactorial x lam k *
        ∑ j ∈ Finset.range (n + 1),
          Ring.choose (1 - x) j * (j.factorial : ℝ) * probDegStirlingSecond Y P lam n j =
      probDegBernsteinPoly Y P lam k (n + k) x / ((n + k).choose k : ℝ) := by
  have h21 := theorem_2_1 Y P lam (Nat.le_add_left k n) x
  rw [Nat.add_sub_cancel] at h21
  have hch_pos : ((n + k).choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left k n)).ne'
  rw [h21, eq_div_iff hch_pos, mul_comm _ (((n + k).choose k : ℝ)), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
  ring

/-- **Theorem 2.4** (`arXiv:2410.04464`): inversion formula expressing $E[(Y)_{n-k,\lambda}]$ in
terms of $B_{k,n-l}^Y(x \mid \lambda)$ when $\binom{x}{k}_\lambda \ne 0$. -/
theorem theorem_2_4 [IsProbabilityMeasure P] (lam : ℝ) {k n : ℕ} (hkn : k ≤ n) (x : ℝ)
    (hx : degFallingFactorial x lam k ≠ 0) :
    (∫ ω, degFallingFactorial (Y ω) lam (n - k) ∂P) =
      ∑ l ∈ Finset.range (n - k + 1), ∑ j ∈ Finset.range (l + 1),
        (Ring.choose x j / degBinomial x lam k) * ((j.factorial : ℝ) / (k.factorial : ℝ)) *
          probDegStirlingSecond Y P lam l j * ((n.choose l : ℝ) / (n.choose k : ℝ)) *
            probDegBernsteinPoly Y P lam k (n - l) x := by
  have hpow_add :
      degMgfPowSeries Y P lam x * degMgfPowSeries Y P lam (1 - x) = degMgfSeries Y P lam := by
    have h0 : PowerSeries.constantCoeff (degMgfSeries Y P lam - 1) = 0 := by simp
    rw [degMgfPowSeries_def, degMgfPowSeries_def, ← powSeriesOneAdd_add h0, add_sub_cancel,
      powSeriesOneAdd_one h0, add_sub_cancel]
  have hid :
      (1 / (k.factorial : ℝ)) • (PowerSeries.X ^ k * degMgfSeries Y P lam) =
        (1 / degFallingFactorial x lam k) •
          (degMgfPowSeries Y P lam x *
            (PowerSeries.mk fun m ↦
              (1 / (m.factorial : ℝ)) * probDegBernsteinPoly Y P lam k m x)) := by
    rw [probDegBernsteinSeries_eq, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    calc
      (PowerSeries.C (1 / (k.factorial : ℝ)) : PowerSeries ℝ) *
          (PowerSeries.X ^ k * degMgfSeries Y P lam)
        = PowerSeries.C (1 / (k.factorial : ℝ)) *
            (PowerSeries.X ^ k *
              (degMgfPowSeries Y P lam x * degMgfPowSeries Y P lam (1 - x))) := by
          rw [hpow_add]
      _ = (PowerSeries.C (1 / degFallingFactorial x lam k) *
            PowerSeries.C (degFallingFactorial x lam k)) *
            (PowerSeries.C (1 / (k.factorial : ℝ)) *
              (PowerSeries.X ^ k *
                (degMgfPowSeries Y P lam x * degMgfPowSeries Y P lam (1 - x)))) := by
          rw [← map_mul, one_div_mul_cancel hx, map_one, one_mul]
      _ = PowerSeries.C (1 / degFallingFactorial x lam k) *
            (degMgfPowSeries Y P lam x *
              (PowerSeries.C (1 / (k.factorial : ℝ)) *
                (PowerSeries.C (degFallingFactorial x lam k) *
                  (PowerSeries.X ^ k * degMgfPowSeries Y P lam (1 - x))))) := by ring
  have hcoeff := congrArg (PowerSeries.coeff n) hid
  rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul',
    coeff_degMgfSeries, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  simp only [hkn, ↓reduceIte] at hcoeff
  have hrange :
      ∑ l ∈ Finset.range (n + 1),
        PowerSeries.coeff l (degMgfPowSeries Y P lam x) *
          PowerSeries.coeff (n - l)
            (PowerSeries.mk fun m ↦
              (1 / (m.factorial : ℝ)) * probDegBernsteinPoly Y P lam k m x) =
      ∑ l ∈ Finset.range (n - k + 1),
        PowerSeries.coeff l (degMgfPowSeries Y P lam x) *
          PowerSeries.coeff (n - l)
            (PowerSeries.mk fun m ↦
              (1 / (m.factorial : ℝ)) * probDegBernsteinPoly Y P lam k m x) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun l hl hnot ↦ ?_
    rw [Finset.mem_range] at hl hnot
    have hlt : n - l < k := by omega
    simp [probDegBernsteinPoly_eq_zero_of_not_le _ _ _ (Nat.not_le.mpr hlt)]
  rw [hrange] at hcoeff
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hch_nk : ((n.choose k : ℝ) * (1 / (n.factorial : ℝ))) =
      (1 / (k.factorial : ℝ)) * (1 / ((n - k).factorial : ℝ)) :=
    choose_mul_inv_factorial_eq hkn
  have hch_nk_pos : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hmul :
      (∫ ω, degFallingFactorial (Y ω) lam (n - k) ∂P) =
        ((n.factorial : ℝ) / (n.choose k : ℝ)) *
          ((1 / degFallingFactorial x lam k) *
            ∑ l ∈ Finset.range (n - k + 1),
              PowerSeries.coeff l (degMgfPowSeries Y P lam x) *
                ((1 / ((n - l).factorial : ℝ)) * probDegBernsteinPoly Y P lam k (n - l) x)) := by
    simp only [PowerSeries.coeff_mk] at hcoeff
    have h1 :
        (1 / (k.factorial : ℝ)) *
          ((∫ ω, degFallingFactorial (Y ω) lam (n - k) ∂P) / ((n - k).factorial : ℝ)) =
        ((n.choose k : ℝ) / (n.factorial : ℝ)) *
          (∫ ω, degFallingFactorial (Y ω) lam (n - k) ∂P) := by
      calc
        (1 / (k.factorial : ℝ)) *
            ((∫ ω, degFallingFactorial (Y ω) lam (n - k) ∂P) / ((n - k).factorial : ℝ))
          = ((1 / (k.factorial : ℝ)) * (1 / ((n - k).factorial : ℝ))) *
              (∫ ω, degFallingFactorial (Y ω) lam (n - k) ∂P) := by ring
        _ = ((n.choose k : ℝ) * (1 / (n.factorial : ℝ))) *
              (∫ ω, degFallingFactorial (Y ω) lam (n - k) ∂P) := by rw [← hch_nk]
        _ = ((n.choose k : ℝ) / (n.factorial : ℝ)) *
              (∫ ω, degFallingFactorial (Y ω) lam (n - k) ∂P) := by ring
    rw [h1] at hcoeff
    field_simp [hn0, hch_nk_pos] at hcoeff ⊢
    linarith
  rw [hmul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := by have := Finset.mem_range.mp hl; omega
  have hch_nl := choose_mul_inv_factorial_eq hln
  rw [coeff_degMgfPowSeries]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
  have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hbin_def : degBinomial x lam k = (1 / (k.factorial : ℝ)) * degFallingFactorial x lam k := by
    simp [degBinomial_def]
  have hfac_l :
      (n.factorial : ℝ) * ((1 / (l.factorial : ℝ)) * (1 / ((n - l).factorial : ℝ))) =
        (n.choose l : ℝ) := by
    rw [← hch_nl]
    field_simp [hn0]
  calc
    ((n.factorial : ℝ) / (n.choose k : ℝ)) *
        ((1 / degFallingFactorial x lam k) *
          ((1 / (l.factorial : ℝ)) *
            (Ring.choose x j * (j.factorial : ℝ) * probDegStirlingSecond Y P lam l j) *
            ((1 / ((n - l).factorial : ℝ)) * probDegBernsteinPoly Y P lam k (n - l) x)))
      = (((n.factorial : ℝ) * ((1 / (l.factorial : ℝ)) * (1 / ((n - l).factorial : ℝ)))) /
            (n.choose k : ℝ)) *
          (Ring.choose x j / ((1 / (k.factorial : ℝ)) * degFallingFactorial x lam k)) *
          ((j.factorial : ℝ) / (k.factorial : ℝ)) *
          probDegStirlingSecond Y P lam l j * probDegBernsteinPoly Y P lam k (n - l) x := by
          field_simp [hx, hk0, hch_nk_pos]
    _ = (Ring.choose x j / degBinomial x lam k) * ((j.factorial : ℝ) / (k.factorial : ℝ)) *
          probDegStirlingSecond Y P lam l j * ((n.choose l : ℝ) / (n.choose k : ℝ)) *
          probDegBernsteinPoly Y P lam k (n - l) x := by
          rw [hfac_l, ← hbin_def]
          ring

/-- **Theorem 2.5** (`arXiv:2410.04464`): representation of probabilistic degenerate Euler
polynomials $\mathcal{E}_{n-k,\lambda}^Y(1-x)$ in terms of $\mathcal{E}_{n-l,\lambda}^Y$ and
$B_{k,l}^Y(x \mid \lambda)$ when $\binom{x}{k}_\lambda \ne 0$. -/
theorem theorem_2_5 [IsProbabilityMeasure P] (lam : ℝ) {k n : ℕ} (hkn : k ≤ n) (x : ℝ)
    (hx : degFallingFactorial x lam k ≠ 0) :
    probDegEulerPoly Y P lam (n - k) (1 - x) =
      ∑ l ∈ Finset.Icc k n,
        ((n.choose l : ℝ) / ((n.choose k : ℝ) * degBinomial x lam k)) *
          probDegEulerNum Y P lam (n - l) *
            (probDegBernsteinPoly Y P lam k l x / (k.factorial : ℝ)) := by
  have heul0 := degMgfAddOne_mul_probDegEulerSeries Y P lam 0
  have heulx := degMgfAddOne_mul_probDegEulerSeries Y P lam (1 - x)
  have h0 : PowerSeries.constantCoeff (degMgfSeries Y P lam - 1) = 0 := by simp
  rw [degMgfPowSeries_def, powSeriesOneAdd_zero h0, PowerSeries.smul_eq_C_mul, map_ofNat,
    mul_one] at heul0
  have hu : IsUnit (degMgfSeries Y P lam + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, constantCoeff_degMgfSeries, map_one]
    norm_num
  have hid :
      probDegEulerSeries Y P lam (1 - x) *
          ((1 / (k.factorial : ℝ)) • (degFallingFactorial x lam k • PowerSeries.X ^ k)) =
        probDegEulerSeries Y P lam 0 *
      (PowerSeries.mk fun l ↦
        (1 / (l.factorial : ℝ)) * probDegBernsteinPoly Y P lam k l x) := by
    apply hu.mul_left_cancel
    rw [probDegBernsteinSeries_eq, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    calc
      (degMgfSeries Y P lam + 1) *
          (probDegEulerSeries Y P lam (1 - x) *
            (PowerSeries.C (1 / (k.factorial : ℝ)) *
              (PowerSeries.C (degFallingFactorial x lam k) * PowerSeries.X ^ k)))
        = ((degMgfSeries Y P lam + 1) * probDegEulerSeries Y P lam (1 - x)) *
            (PowerSeries.C (1 / (k.factorial : ℝ)) *
              (PowerSeries.C (degFallingFactorial x lam k) * PowerSeries.X ^ k)) := by ring
      _ = ((2 : ℝ) • degMgfPowSeries Y P lam (1 - x)) *
            (PowerSeries.C (1 / (k.factorial : ℝ)) *
              (PowerSeries.C (degFallingFactorial x lam k) * PowerSeries.X ^ k)) := by rw [heulx]
      _ = 2 *
            (PowerSeries.C (1 / (k.factorial : ℝ)) *
              (PowerSeries.C (degFallingFactorial x lam k) *
                (PowerSeries.X ^ k * degMgfPowSeries Y P lam (1 - x)))) := by
          rw [PowerSeries.smul_eq_C_mul, map_ofNat]
          ring
      _ = ((degMgfSeries Y P lam + 1) * probDegEulerSeries Y P lam 0) *
            (PowerSeries.C (1 / (k.factorial : ℝ)) *
              (PowerSeries.C (degFallingFactorial x lam k) *
                (PowerSeries.X ^ k * degMgfPowSeries Y P lam (1 - x)))) := by rw [← heul0]
      _ = (degMgfSeries Y P lam + 1) *
            (probDegEulerSeries Y P lam 0 *
              (PowerSeries.C (1 / (k.factorial : ℝ)) *
                (PowerSeries.C (degFallingFactorial x lam k) *
                  (PowerSeries.X ^ k * degMgfPowSeries Y P lam (1 - x))))) := by ring
  have hid' :
      PowerSeries.C ((1 / (k.factorial : ℝ)) * degFallingFactorial x lam k) *
          (PowerSeries.X ^ k * probDegEulerSeries Y P lam (1 - x)) =
        (PowerSeries.mk fun l ↦ (1 / (l.factorial : ℝ)) * probDegBernsteinPoly Y P lam k l x) *
          probDegEulerSeries Y P lam 0 := by
    rw [map_mul, mul_comm _ (probDegEulerSeries Y P lam 0), ← hid,
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    ring
  have hcoeff := congrArg (PowerSeries.coeff n) hid'
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', coeff_probDegEulerSeries,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  simp only [hkn, ↓reduceIte] at hcoeff
  have hrange :
      ∑ l ∈ Finset.range (n + 1),
        PowerSeries.coeff l
            (PowerSeries.mk fun m ↦ (1 / (m.factorial : ℝ)) * probDegBernsteinPoly Y P lam k m x) *
          PowerSeries.coeff (n - l) (probDegEulerSeries Y P lam 0) =
      ∑ l ∈ Finset.Icc k n,
        PowerSeries.coeff l
            (PowerSeries.mk fun m ↦ (1 / (m.factorial : ℝ)) * probDegBernsteinPoly Y P lam k m x) *
          PowerSeries.coeff (n - l) (probDegEulerSeries Y P lam 0) := by
    rw [Nat.range_succ_eq_Iic]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Iic_self) fun l hl hnot ↦ ?_
    rw [Finset.mem_Iic] at hl
    rw [Finset.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlt | hgt
    · simp [probDegBernsteinPoly_eq_zero_of_not_le _ _ _ (Nat.not_le.mpr hlt)]
    · exact absurd hl hgt
  rw [hrange] at hcoeff
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hch_nk := choose_mul_inv_factorial_eq hkn
  have hch_nk_pos : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hmul :
      probDegEulerPoly Y P lam (n - k) (1 - x) =
        ((n.factorial : ℝ) / ((n.choose k : ℝ) * degBinomial x lam k * (k.factorial : ℝ))) *
          ∑ l ∈ Finset.Icc k n,
            ((1 / ((n - l).factorial : ℝ)) * probDegEulerNum Y P lam (n - l)) *
              ((1 / (l.factorial : ℝ)) * probDegBernsteinPoly Y P lam k l x) := by
    simp only [coeff_probDegEulerSeries, PowerSeries.coeff_mk] at hcoeff
    have hbin_def :
        degBinomial x lam k = (1 / (k.factorial : ℝ)) * degFallingFactorial x lam k := by
      simp [degBinomial_def]
    have hbin_ne : degBinomial x lam k ≠ 0 := by
      rw [hbin_def]
      exact mul_ne_zero (one_div_ne_zero hk0) hx
    rw [← hbin_def] at hcoeff
    have h2 :
        (n.choose k : ℝ) * (1 / (n.factorial : ℝ)) =
          (1 / (k.factorial : ℝ)) * (1 / ((n - k).factorial : ℝ)) := hch_nk
    field_simp [hn0, hnk0, hk0, hch_nk_pos, hbin_ne] at hcoeff h2 ⊢
    rw [hcoeff]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr (M := ℝ) rfl fun l _ ↦ ?_
    rw [probDegEulerNum_def, ← h2]
    ring
  rw [hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := (Finset.mem_Icc.mp hl).2
  have hch_nl := choose_mul_inv_factorial_eq hln
  have hfac_l :
      (n.factorial : ℝ) * ((1 / ((n - l).factorial : ℝ)) * (1 / (l.factorial : ℝ))) =
        (n.choose l : ℝ) := by
    rw [mul_comm (1 / ((n - l).factorial : ℝ)), ← hch_nl]
    field_simp [hn0]
  calc
    ((n.factorial : ℝ) / ((n.choose k : ℝ) * degBinomial x lam k * (k.factorial : ℝ))) *
        (((1 / ((n - l).factorial : ℝ)) * probDegEulerNum Y P lam (n - l)) *
          ((1 / (l.factorial : ℝ)) * probDegBernsteinPoly Y P lam k l x))
      = (((n.factorial : ℝ) * ((1 / ((n - l).factorial : ℝ)) * (1 / (l.factorial : ℝ)))) /
            ((n.choose k : ℝ) * degBinomial x lam k)) *
          probDegEulerNum Y P lam (n - l) *
          (probDegBernsteinPoly Y P lam k l x / (k.factorial : ℝ)) := by ring
    _ = ((n.choose l : ℝ) / ((n.choose k : ℝ) * degBinomial x lam k)) *
          probDegEulerNum Y P lam (n - l) *
          (probDegBernsteinPoly Y P lam k l x / (k.factorial : ℝ)) := by
        rw [hfac_l]

/-- **Theorem 2.6 (repaired)** (`arXiv:2410.04464`): expansion of $B_{k,n}^Y(x \mid \lambda)$ via
$\beta_{n-m,\lambda}^{(k,Y)}(kx)$ and $\genfrac{\{}{\}}{0pt}{}{m}{k+j}_{Y,\lambda}$. -/
theorem theorem_2_6_repaired [IsProbabilityMeasure P] (lam : ℝ) {k n : ℕ} (_hkn : k ≤ n) (x : ℝ)
    (hk : k = 0 ∨ ∫ ω, Y ω ∂P ≠ 0) :
    probDegBernsteinPoly Y P lam k n x =
      degFallingFactorial x lam k *
        ∑ m ∈ Finset.Icc k n, ∑ j ∈ Finset.range (m - k + 1),
          (n.choose m : ℝ) * probDegBernoulliPolyOrder Y P lam k (n - m) ((k : ℝ) * x) *
            ((k + j).choose j : ℝ) * Ring.choose (1 - x - (k : ℝ) * x) j *
            probDegStirlingSecond Y P lam m (k + j) * (j.factorial : ℝ) := by
  have h0 : PowerSeries.constantCoeff (degMgfSeries Y P lam - 1) = 0 := by simp
  have hsub := hasSubst_of_constantCoeff_zero h0
  have hbern := degMgfSubOne_pow_mul_probDegBernoulliOrderSeries Y P lam k ((k : ℝ) * x) hk
  have hsplit :
      degMgfPowSeries Y P lam (1 - x) =
        degMgfPowSeries Y P lam ((k : ℝ) * x) *
          degMgfPowSeries Y P lam (1 - x - (k : ℝ) * x) := by
    rw [degMgfPowSeries_def, degMgfPowSeries_def, degMgfPowSeries_def, ← powSeriesOneAdd_add h0]
    congr 1
    ring
  have hprod :
      (1 / (k.factorial : ℝ)) •
          (degFallingFactorial x lam k • (PowerSeries.X ^ k * degMgfPowSeries Y P lam (1 - x))) =
        degFallingFactorial x lam k •
          (((1 / (k.factorial : ℝ)) •
              ((degMgfSeries Y P lam - 1) ^ k *
                degMgfPowSeries Y P lam (1 - x - (k : ℝ) * x))) *
            probDegBernoulliOrderSeries Y P lam k ((k : ℝ) * x)) := by
    rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
      PowerSeries.smul_eq_C_mul]
    calc
      PowerSeries.C (1 / (k.factorial : ℝ)) *
          (PowerSeries.C (degFallingFactorial x lam k) *
            (PowerSeries.X ^ k * degMgfPowSeries Y P lam (1 - x)))
        = PowerSeries.C (degFallingFactorial x lam k) *
            (PowerSeries.C (1 / (k.factorial : ℝ)) *
              ((PowerSeries.X ^ k * degMgfPowSeries Y P lam ((k : ℝ) * x)) *
                degMgfPowSeries Y P lam (1 - x - (k : ℝ) * x))) := by
          rw [hsplit]
          ring
      _ = PowerSeries.C (degFallingFactorial x lam k) *
            (PowerSeries.C (1 / (k.factorial : ℝ)) *
              (((degMgfSeries Y P lam - 1) ^ k *
                probDegBernoulliOrderSeries Y P lam k ((k : ℝ) * x)) *
                degMgfPowSeries Y P lam (1 - x - (k : ℝ) * x))) := by rw [← hbern]
      _ = PowerSeries.C (degFallingFactorial x lam k) *
            ((PowerSeries.C (1 / (k.factorial : ℝ)) *
                ((degMgfSeries Y P lam - 1) ^ k *
                  degMgfPowSeries Y P lam (1 - x - (k : ℝ) * x))) *
              probDegBernoulliOrderSeries Y P lam k ((k : ℝ) * x)) := by ring
  have hser := congrArg (PowerSeries.coeff n)
    ((probDegBernsteinSeries_eq Y P lam k x).trans hprod)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hser
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have htail_subst :
      (degMgfSeries Y P lam - 1) ^ k * degMgfPowSeries Y P lam (1 - x - (k : ℝ) * x) =
        ((PowerSeries.X : PowerSeries ℝ) ^ k *
          PowerSeries.binomialSeries ℝ (1 - x - (k : ℝ) * x)).subst (degMgfSeries Y P lam - 1) := by
    rw [PowerSeries.subst_mul hsub, degMgfPowSeries_def, powSeriesOneAdd_def]
    congr 1
    rw [← PowerSeries.coe_substAlgHom hsub, map_pow, PowerSeries.coe_substAlgHom hsub,
      PowerSeries.subst_X hsub]
  have htail_coeff :
      ∀ m : ℕ,
        PowerSeries.coeff m
          ((1 / (k.factorial : ℝ)) •
            ((degMgfSeries Y P lam - 1) ^ k *
              degMgfPowSeries Y P lam (1 - x - (k : ℝ) * x))) =
        if k ≤ m then
          (1 / (m.factorial : ℝ)) *
            ∑ j ∈ Finset.range (m - k + 1),
              ((k + j).choose j : ℝ) * Ring.choose (1 - x - (k : ℝ) * x) j *
                probDegStirlingSecond Y P lam m (k + j) * (j.factorial : ℝ)
        else 0 := by
    intro m
    rw [htail_subst, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_subst' hsub]
    split_ifs with hkm
    · rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc k m)]
      · have hreidx :
            ∑ d ∈ Finset.Icc k m,
              PowerSeries.coeff d
                ((PowerSeries.X : PowerSeries ℝ) ^ k *
                  PowerSeries.binomialSeries ℝ (1 - x - (k : ℝ) * x)) •
                PowerSeries.coeff m ((degMgfSeries Y P lam - 1) ^ d) =
            ∑ j ∈ Finset.range (m - k + 1),
              Ring.choose (1 - x - (k : ℝ) * x) j *
                PowerSeries.coeff m ((degMgfSeries Y P lam - 1) ^ (k + j)) := by
          refine Finset.sum_bij (fun d _ ↦ d - k) ?_ ?_ ?_ ?_
          · intro d hd
            rw [Finset.mem_Icc] at hd
            rw [Finset.mem_range]
            omega
          · intro d₁ hd₁ d₂ hd₂ heq
            rw [Finset.mem_Icc] at hd₁ hd₂
            omega
          · intro j hj
            rw [Finset.mem_range] at hj
            refine ⟨k + j, Finset.mem_Icc.mpr ⟨Nat.le_add_right k j, by omega⟩, by omega⟩
          · intro d hd
            rw [Finset.mem_Icc] at hd
            have hdk : k + (d - k) = d := Nat.add_sub_of_le hd.1
            rw [PowerSeries.coeff_X_pow_mul', PowerSeries.binomialSeries_coeff, smul_eq_mul, hdk]
            simp [hd.1]
        rw [hreidx, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hst := congrArg (PowerSeries.coeff m) (probDegStirlingSecondSeries_eq Y P lam (k + j))
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_smul, smul_eq_mul] at hst
        have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hkj0 : ((k + j).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + j))
        have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j k)
        have hsub_kj : k + j - j = k := Nat.add_sub_cancel k j
        rw [hsub_kj] at hch
        have hchr :
            ((k + j).choose j : ℝ) * (j.factorial : ℝ) * (k.factorial : ℝ) =
              ((k + j).factorial : ℝ) := by
          exact_mod_cast hch
        field_simp [hk0, hm0, hkj0] at hst ⊢
        rw [← hst, ← hchr]
        ring
      · intro d hd
        simp only [Function.mem_support, ne_eq] at hd
        rw [Finset.mem_coe, Finset.mem_Icc]
        by_contra hnot
        apply hd
        rw [not_and_or, not_le, not_le] at hnot
        rcases hnot with hlt | hgt
        · rw [PowerSeries.coeff_X_pow_mul']
          simp [hlt]
        · rw [coeff_pow_eq_zero_of_constantCoeff_zero h0 hgt, smul_zero]
    · push Not at hkm
      have h0_all :
          (∑ᶠ d, PowerSeries.coeff d
            ((PowerSeries.X : PowerSeries ℝ) ^ k *
              PowerSeries.binomialSeries ℝ (1 - x - (k : ℝ) * x)) •
            PowerSeries.coeff m ((degMgfSeries Y P lam - 1) ^ d)) = 0 := by
        refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
        by_cases hkd : k ≤ d
        · have hmd : m < d := lt_of_lt_of_le hkm hkd
          rw [coeff_pow_eq_zero_of_constantCoeff_zero h0 hmd, smul_zero]
        · rw [PowerSeries.coeff_X_pow_mul']
          simp [hkd]
      rw [h0_all, mul_zero]
  simp only [htail_coeff, ite_mul, zero_mul] at hser
  have hsum_Icc :
      ∑ m ∈ Finset.range (n + 1),
        (if k ≤ m then
          ((1 / (m.factorial : ℝ)) *
            ∑ j ∈ Finset.range (m - k + 1),
              ((k + j).choose j : ℝ) * Ring.choose (1 - x - (k : ℝ) * x) j *
                probDegStirlingSecond Y P lam m (k + j) * (j.factorial : ℝ)) *
          PowerSeries.coeff (n - m) (probDegBernoulliOrderSeries Y P lam k ((k : ℝ) * x))
        else 0) =
      ∑ m ∈ Finset.Icc k n,
        ((1 / (m.factorial : ℝ)) *
          ∑ j ∈ Finset.range (m - k + 1),
            ((k + j).choose j : ℝ) * Ring.choose (1 - x - (k : ℝ) * x) j *
              probDegStirlingSecond Y P lam m (k + j) * (j.factorial : ℝ)) *
        ((1 / ((n - m).factorial : ℝ)) *
          probDegBernoulliPolyOrder Y P lam k (n - m) ((k : ℝ) * x)) := by
    rw [Nat.range_succ_eq_Iic, ← Finset.sum_filter]
    have hfilt : (Finset.Iic n).filter (fun m ↦ k ≤ m) = Finset.Icc k n := by
      ext m
      simp [and_comm]
    rw [hfilt]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [coeff_probDegBernoulliOrderSeries]
  rw [hsum_Icc] at hser
  have hser0 :
      probDegBernsteinPoly Y P lam k n x =
        (n.factorial : ℝ) *
          (degFallingFactorial x lam k *
            ∑ m ∈ Finset.Icc k n,
              ((1 / (m.factorial : ℝ)) *
                ∑ j ∈ Finset.range (m - k + 1),
                  ((k + j).choose j : ℝ) * Ring.choose (1 - x - (k : ℝ) * x) j *
                    probDegStirlingSecond Y P lam m (k + j) * (j.factorial : ℝ)) *
              ((1 / ((n - m).factorial : ℝ)) *
                probDegBernoulliPolyOrder Y P lam k (n - m) ((k : ℝ) * x))) := by
    field_simp [hn0] at hser ⊢
    linarith
  have hmul :
      probDegBernsteinPoly Y P lam k n x =
        degFallingFactorial x lam k *
          ∑ m ∈ Finset.Icc k n,
            (n.factorial : ℝ) * ((1 / ((n - m).factorial : ℝ)) * (1 / (m.factorial : ℝ))) *
              probDegBernoulliPolyOrder Y P lam k (n - m) ((k : ℝ) * x) *
              ∑ j ∈ Finset.range (m - k + 1),
                ((k + j).choose j : ℝ) * Ring.choose (1 - x - (k : ℝ) * x) j *
                  probDegStirlingSecond Y P lam m (k + j) * (j.factorial : ℝ) := by
    rw [hser0, ← mul_assoc, mul_comm (n.factorial : ℝ), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hmul]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
  have hch_nm := choose_mul_inv_factorial_eq hmn
  have hfac_m :
      (n.factorial : ℝ) * ((1 / ((n - m).factorial : ℝ)) * (1 / (m.factorial : ℝ))) =
        (n.choose m : ℝ) := by
    rw [mul_comm (1 / ((n - m).factorial : ℝ)), ← hch_nm]
    field_simp [hn0]
  rw [hfac_m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Counterexample showing that the printed version of Theorem 2.6 in `arXiv:2410.04464` (line 321,
with $\genfrac{\{}{\}}{0pt}{}{m}{k+1}_{Y,\lambda}$ in place of
$\genfrac{\{}{\}}{0pt}{}{m}{k+j}_{Y,\lambda}$) fails for $Y = 1$, $n = k = 1$, $\lambda = 0$,
and $x = 1/2$ (left-hand side $1/2 \ne 0$). -/
theorem theorem_2_6_printed_counterexample :
    let Y : ℝ → ℝ := id
    let P : Measure ℝ := Measure.dirac 1
    let lam : ℝ := 0
    let k : ℕ := 1
    let n : ℕ := 1
    let x : ℝ := 1 / 2
    probDegBernsteinPoly Y P lam k n x ≠
      degFallingFactorial x lam k *
        ∑ m ∈ Finset.Icc k n, ∑ j ∈ Finset.range (m - k + 1),
          (n.choose m : ℝ) * probDegBernoulliPolyOrder Y P lam k (n - m) ((k : ℝ) * x) *
            ((k + j).choose j : ℝ) * Ring.choose (1 - x - (k : ℝ) * x) j *
            probDegStirlingSecond Y P lam m (k + 1) * (j.factorial : ℝ) := by
  have hst12 : Nat.stirlingSecond 1 2 = 0 := by decide
  simp only [probDegBernsteinPoly_dirac_one 0 (le_refl 1), degBernsteinPoly_def,
    probDegStirlingSecond_dirac_one]
  norm_num [hst12]

/-- **Theorem 2.7** (`arXiv:2410.04464`): logarithmic representation of
$\frac{1}{k!} B_{k,n}^Y(x \mid \lambda)$ via signed Stirling numbers of the first kind
$S_1(j,l)$ and $\genfrac{\{}{\}}{0pt}{}{n-k}{j}_{Y,\lambda}$. -/
theorem theorem_2_7 [IsProbabilityMeasure P] (lam : ℝ) {k n : ℕ} (hkn : k ≤ n) (x : ℝ) :
    probDegBernsteinPoly Y P lam k n x / (k.factorial : ℝ) =
      degBinomial x lam k * (n.choose k : ℝ) *
        ∑ j ∈ Finset.range (n - k + 1), ∑ l ∈ Finset.range (j + 1),
          (1 - x) ^ l * (Nat.signedStirlingFirst j l : ℝ) *
            probDegStirlingSecond Y P lam (n - k) j := by
  rw [theorem_2_1 Y P lam hkn x, degBinomial_def, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
  have hstirl :
      Ring.choose (1 - x) j * (j.factorial : ℝ) =
        ∑ l ∈ Finset.range (j + 1), (1 - x) ^ l * (Nat.signedStirlingFirst j l : ℝ) := by
    rw [mul_comm, ← degBinomial_one_lam, factorial_mul_degBinomial, degFallingFactorial_one_lam,
      descPochhammer_eq_sum_signedStirlingFirst ℝ j, Polynomial.eval_finsetSum]
    refine Finset.sum_congr (M := ℝ) rfl fun l _ ↦ ?_
    simp [mul_comm]
  rw [← Finset.sum_mul, ← hstirl]
  simp only [one_div, map_inv₀, map_natCast]
  ring

end GeneralTheorems

end Papers.arxiv_2410_04464
