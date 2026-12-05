module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tewodros Amdeberhan and Roberto Tauraso, "Congruences for sums of MacMahon's $q$-Catalan
polynomials", arXiv:2406.12332 (2024), https://arxiv.org/abs/2406.12332. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_12332/README.md. -/

public import Papers.arxiv_2406_12332.CyclotomicReduction

/-!
# Source Discrepancy Witnesses and Repaired Identities (`arXiv:2406.12332v1`)

This module records concrete counterexamples and corresponding repaired identities for the three
display-level statement discrepancies in `arXiv:2406.12332v1`
(`main.tex`):

1. **Section 2 sub-central reduction display (`main.tex`, lines 182--191)**:
   Tauraso's sub-central $q$-binomial identity (`main.tex`, line 161) sums over $1 \le k \le n$,
   whereas line 183 shifts the range to $0 \le k \le n - 1$ and lines 185--190 restrict to
   $1 \le k \le n - 1$, omitting the $k = n$ boundary summand
   $(\frac{n - 1}{3}) q^{\mathrm{tauExpTwo}(n)}$. Both the first congruence step and the
   end-to-end congruence fail modulo $\Phi_n(q)^2$ (and already modulo $\Phi_n(q)$) at $n = 3$.
   Restoring the $k = n$ boundary summand makes the denominator-cleared congruence hold modulo
   $\Phi_n(X)^2$ for every positive integer $n$.
2. **Section 5 cubic partial-fraction display (`main.tex`, line 429)**:
   The display prints $\frac{x(1 - x)}{1 + x^3}$ in place of $\frac{3x(1 - x)}{1 + x^3}$ on the
   left-hand side (and omits the same factor $3$ in lines 432--434, which cancels homogeneously
   when forming `\label{odd3}` on lines 438--440).
3. **Section 5 sixth-degree partial-fraction prefactor (`main.tex`, line 453)**:
   When specializing `\label{odd4}` via line 450, the prefactor $\frac{1 - \omega^2}{3}$ from
   line 450 is written as $\frac{1 - \omega^3}{3}$ on line 453 (which cancels out when setting the
   sum equal to $0$ on lines 457--460).

## Main declarations

- `Papers.arxiv_2406_12332.not_cyclotomic_three_dvd_section2_line183`,
  `Papers.arxiv_2406_12332.section2_line183_counterexample_three`: counterexamples at $n = 3$
  modulo $\Phi_3(X)$
  and $\Phi_3(X)^2$ to the first congruence step of `main.tex:182--184`.
- `Papers.arxiv_2406_12332.section2_line188_counterexample_three`: counterexample at $n = 3$
  modulo $\Phi_3(X)^2$
  to the denominator-cleared end-to-end congruence of `main.tex:182--190` without the $k = n$
  boundary summand.
- `Papers.arxiv_2406_12332.section2_subcentral_congruence_repaired_ring`,
  `Papers.arxiv_2406_12332.section2_subcentral_congruence_repaired`: repaired denominator-cleared
  sub-central
  $\Phi_n(X)^2$-congruence over arbitrary commutative rings and over $\mathbb{Q}[X]$ for all
  $n > 0$.
- `Papers.arxiv_2406_12332.section5_line429_counterexample`,
  `Papers.arxiv_2406_12332.section5_line429_root_of_unity_counterexample`,
  `Papers.arxiv_2406_12332.section5_line429_repaired`: counterexamples (at $x = 2$ and at the
  Section 5
  primitive $9$-th root-of-unity specialization $N = 2$, $k = 1$, $x = q$) and general field
  repair for `main.tex:429`.
- `Papers.arxiv_2406_12332.section5_line453_counterexample`,
  `Papers.arxiv_2406_12332.section5_line453_summand_counterexample`,
  `Papers.arxiv_2406_12332.section5_line450_repaired`,
  `Papers.arxiv_2406_12332.section5_line453_repaired`: prefactor and full-summand counterexamples
  (for
  $\omega = e^{\pi i / 3}$ and at $N = 3$, $k = 1$, $q = e^{2\pi i / 15}$) together with the
  general field repairs for `main.tex:449--455`.

## Source correspondence

- `main.tex`, Section 2 (`\label{reduce}`, lines 182--191):
  `Papers.arxiv_2406_12332.not_cyclotomic_three_dvd_section2_line183`,
  `Papers.arxiv_2406_12332.section2_line183_counterexample_three`,
  `Papers.arxiv_2406_12332.section2_line188_counterexample_three`,
  `Papers.arxiv_2406_12332.section2_subcentral_congruence_repaired_ring`,
  `Papers.arxiv_2406_12332.section2_subcentral_congruence_repaired`.
- `main.tex`, Section 5 (`\label{oddcase}`, line 429 and
  lines 449--455):
  `Papers.arxiv_2406_12332.section5_line429_counterexample`,
  `Papers.arxiv_2406_12332.section5_line429_root_of_unity_counterexample`,
  `Papers.arxiv_2406_12332.section5_line429_repaired`,
  `Papers.arxiv_2406_12332.section5_line453_counterexample`,
  `Papers.arxiv_2406_12332.section5_line453_summand_counterexample`,
  `Papers.arxiv_2406_12332.section5_line450_repaired`,
  `Papers.arxiv_2406_12332.section5_line453_repaired`.

## Formalization Notes

Documents and repairs the three display-level statement discrepancies in `arXiv:2406.12332v1`
(`main.tex` lines 182--191, line 429, and line 453) summarized above.
-/

@[expose] public section

namespace Papers.arxiv_2406_12332

open QAnalogue

section Section2SubcentralCongruence
open scoped Polynomial

private lemma two_mul_choose_two_nat (x : ℕ) : 2 * x.choose 2 = x * (x - 1) := by
  induction x with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      rw [Nat.choose_succ_succ (r + 1) 1, Nat.choose_one_right,
        show (r + 1).choose (Nat.succ 1) = (r + 1).choose 2 from rfl, mul_add, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma choose_two_le_tauExpTwo_of_ne_zero {k : ℕ}
    (h : legendreSym 3 ((k : ℤ) - 1) ≠ 0) :
    k.choose 2 ≤ tauExpTwo k := by
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h0 | h1 | h2
  · obtain ⟨m, rfl⟩ : 3 ∣ k := Nat.dvd_of_mod_eq_zero h0
    rw [tauExpTwo_three_mul]
    have hch := two_mul_choose_two_nat (3 * m)
    rcases m with _ | m
    · simp
    · rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega] at hch
      have hle2 : 2 * (3 * (m + 1)).choose 2 ≤ 2 * (6 * (m + 1) ^ 2 + (m + 1)) := by nlinarith
      omega
  · exfalso
    apply h
    have hk_eq : (k : ℤ) - 1 = 3 * ((k / 3 : ℕ) : ℤ) := by omega
    rw [hk_eq, legendreSym_three_three_mul]
  · have hk : k = 3 * (k / 3) + 2 := by omega
    set m := k / 3
    rw [hk, tauExpTwo_three_mul_add_two]
    have hch := two_mul_choose_two_nat (3 * m + 2)
    rw [show 3 * m + 2 - 1 = 3 * m + 1 by omega] at hch
    have hle2 : 2 * (3 * m + 2).choose 2 ≤ 2 * (6 * m ^ 2 + 7 * m + 2) := by nlinarith
    omega

private lemma tauExpTwo_sub_choose_two_three_mul_sub_one {k : ℕ} (hk1 : 1 ≤ k) :
    tauExpTwo (3 * k - 1) - (3 * k - 1).choose 2 = k * (3 * k - 1) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hk1
  rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega, tauExpTwo_three_mul_add_two]
  have hch := two_mul_choose_two_nat (3 * m + 2)
  rw [show 3 * m + 2 - 1 = 3 * m + 1 by omega] at hch
  have hev : Even ((m + 1) * (3 * m + 2)) := by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨(r + r + 1) * (3 * r + 1), by ring⟩
    · exact ⟨(r + 1) * (3 * (2 * r + 1) + 2), by ring⟩
  rcases hev with ⟨v, hv⟩
  have hv_div : (m + 1) * (3 * m + 2) / 2 = v := by omega
  rw [hv_div]
  have h2eq : 2 * (6 * m ^ 2 + 7 * m + 2) = 2 * (3 * m + 2).choose 2 + 2 * v := by nlinarith
  omega

private lemma tauExpTwo_sub_choose_two_three_mul (k : ℕ) :
    tauExpTwo (3 * k) - (3 * k).choose 2 = k * (3 * k + 5) / 2 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [tauExpTwo_three_mul]
    have hch := two_mul_choose_two_nat (3 * (m + 1))
    rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega] at hch
    have hev : Even ((m + 1) * (3 * (m + 1) + 5)) := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + r + 1) * (3 * r + 4), by ring⟩
      · exact ⟨(r + 1) * (3 * (2 * r + 2) + 5), by ring⟩
    rcases hev with ⟨v, hv⟩
    have hv_div : (m + 1) * (3 * (m + 1) + 5) / 2 = v := by omega
    rw [hv_div]
    have h2eq : 2 * (6 * (m + 1) ^ 2 + (m + 1)) = 2 * (3 * (m + 1)).choose 2 + 2 * v := by
      nlinarith
    omega

private lemma sum_Icc_mod_three_decomp {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (hf1 : ∀ m, f (3 * m + 1) = 0) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, f j =
      (∑ k ∈ Finset.Icc 1 ((N + 1) / 3), f (3 * k - 1)) +
        ∑ k ∈ Finset.Icc 1 (N / 3), f (3 * k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), ih]
    set r := N / 3
    rcases (show (N + 1) % 3 = 0 ∨ (N + 1) % 3 = 1 ∨ (N + 1) % 3 = 2 by omega) with h0 | h1 | h2
    · have hdiv_a : (N + 1 + 1) / 3 = r + 1 := by omega
      have hdiv_b : (N + 1) / 3 = r + 1 := by omega
      have hmul : 3 * (r + 1) = N + 1 := by omega
      rw [hdiv_a, hdiv_b,
        Finset.sum_Icc_succ_top (Nat.succ_pos r) (fun k ↦ f (3 * k)), hmul, add_assoc]
    · have hdiv_a : (N + 1 + 1) / 3 = r := by omega
      have hdiv_b : (N + 1) / 3 = r := by omega
      have hmul : N + 1 = 3 * r + 1 := by omega
      rw [hdiv_a, hdiv_b, hmul, hf1, add_zero]
    · have hdiv_a : (N + 1 + 1) / 3 = r + 1 := by omega
      have hdiv_b : (N + 1) / 3 = r := by omega
      have hmul : 3 * (r + 1) - 1 = N + 1 := by omega
      rw [hdiv_a, hdiv_b,
        Finset.sum_Icc_succ_top (Nat.succ_pos r) (fun k ↦ f (3 * k - 1)), hmul]
      abel

/-- At $n = 3$, the cyclotomic polynomial $\Phi_3(X)$ does not divide the difference between the
sub-central sum $\sum_{k = 0}^2 X^{k + 1} \binom{2k}{k + 1}_X$ and the shifted-index sum
$\sum_{k = 0}^2 (\frac{k - 1}{3}) X^{\mathrm{tauExpTwo}(k)} \binom{6}{3 + k}_X$ in
$\mathbb{Q}[X]$. -/
theorem not_cyclotomic_three_dvd_section2_line183 :
    ¬ Polynomial.cyclotomic 3 ℚ ∣
      (∑ k ∈ Finset.range 3, Polynomial.X ^ (k + 1) * polyQBinom ℚ (2 * k) (k + 1)) -
        (∑ k ∈ Finset.range 3,
          (legendreSym 3 ((k : ℤ) - 1) : ℚ[X]) * Polynomial.X ^ tauExpTwo k *
            polyQBinom ℚ 6 (3 + k)) := by
  intro hdvd
  let f : ℕ → ℚ[X] := fun k ↦
    (legendreSym 3 ((k : ℤ) - 1) : ℚ[X]) * Polynomial.X ^ tauExpTwo k * polyQBinom ℚ 6 (3 + k)
  have htau :
      (∑ k ∈ Finset.range 3, Polynomial.X ^ (k + 1) * polyQBinom ℚ (2 * k) (k + 1)) =
        ∑ k ∈ Finset.Icc 1 3, f k := by
    have h := sum_pow_succ_mul_qBinom_succ (Polynomial.X : ℚ[X]) 3
    simpa only [← polyQBinom_def, show 2 * 3 = 6 from rfl, f] using h
  have hdiff :
      (∑ k ∈ Finset.Icc 1 3, f k) - (∑ k ∈ Finset.range 3, f k) =
        polyQBinom ℚ 6 3 - Polynomial.X ^ 7 := by
    have hIcc : ∑ k ∈ Finset.Icc 1 3, f k = f 1 + f 2 + f 3 := by
      rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
        Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    have hrange : ∑ k ∈ Finset.range 3, f k = f 0 + f 1 + f 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hf3 : f 3 = -Polynomial.X ^ 7 := by
      dsimp [f]
      rw [legendreSym_three_two, show tauExpTwo 3 = 7 by simpa using tauExpTwo_three_mul 1,
        polyQBinom_def, qBinom_self]
      push_cast
      ring
    have hf0 : f 0 = -polyQBinom ℚ 6 3 := by
      dsimp [f]
      have hleg0 : legendreSym 3 (-1 : ℤ) = -1 := by
        rw [legendreSym_three_mod, show (-1 : ℤ) % 3 = 2 by omega, legendreSym_three_two]
      rw [hleg0, tauExpTwo_zero, pow_zero, mul_one]
      push_cast
      ring
    rw [hIcc, hrange, hf3, hf0]
    ring
  rw [htau] at hdvd
  change Polynomial.cyclotomic 3 ℚ ∣ (∑ k ∈ Finset.Icc 1 3, f k) - ∑ k ∈ Finset.range 3, f k at hdvd
  rw [hdiff] at hdvd
  have hsag : Polynomial.cyclotomic 3 ℚ ∣ polyQBinom ℚ 6 3 - 2 := by
    have h := cyclotomic_dvd_polyQBinom_sub_choose_mul_polyQBinom (R := ℚ) (n := 3) (by omega)
      2 (b := 0) (by omega) 1 (d := 0) (by omega)
    simpa [polyQBinom_def, qBinom_self] using h
  have hx7 : Polynomial.cyclotomic 3 ℚ ∣ (Polynomial.X ^ 7 - Polynomial.X : ℚ[X]) := by
    refine ⟨Polynomial.X ^ 5 - Polynomial.X ^ 4 + Polynomial.X ^ 2 - Polynomial.X, ?_⟩
    rw [Polynomial.cyclotomic_three]
    ring
  have hrem : Polynomial.cyclotomic 3 ℚ ∣ (2 - Polynomial.X : ℚ[X]) := by
    have hcomb := dvd_add (dvd_sub hdvd hsag) hx7
    refine dvd_trans hcomb ⟨1, ?_⟩
    ring
  have hne : (2 - Polynomial.X : ℚ[X]) ≠ 0 := by
    intro h0
    have hev := congr_arg (Polynomial.eval 0) h0
    simp at hev
  have hdeg := Polynomial.degree_le_of_dvd hrem hne
  rw [Polynomial.cyclotomic_three] at hdeg
  have hdeg1 : (Polynomial.X ^ 2 + Polynomial.X + 1 : ℚ[X]).degree = 2 := by compute_degree!
  have hdeg2 : (2 - Polynomial.X : ℚ[X]).degree = 1 := by compute_degree!
  rw [hdeg1, hdeg2] at hdeg
  norm_num at hdeg

/-- Counterexample at $n = 3$ (a positive integer divisible by $3$) modulo $\Phi_3(X)^2$ when the
summation index in Tauraso's sub-central identity is shifted from $1 \le k \le n$ to
$0 \le k \le n - 1$: in $\mathbb{Q}[X]$, $\Phi_3(X)^2$ does not divide
$\sum_{k = 0}^2 X^{k + 1} \binom{2k}{k + 1}_X -
\sum_{k = 0}^2 (\frac{k - 1}{3}) X^{\mathrm{tauExpTwo}(k)} \binom{6}{3 + k}_X$. -/
theorem section2_line183_counterexample_three :
    ¬ (Polynomial.cyclotomic 3 ℚ) ^ 2 ∣
      (∑ k ∈ Finset.range 3, Polynomial.X ^ (k + 1) * polyQBinom ℚ (2 * k) (k + 1)) -
        (∑ k ∈ Finset.range 3,
          (legendreSym 3 ((k : ℤ) - 1) : ℚ[X]) * Polynomial.X ^ tauExpTwo k *
            polyQBinom ℚ 6 (3 + k)) := by
  intro hdvd
  exact not_cyclotomic_three_dvd_section2_line183
    (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hdvd)

/-- Counterexample at $n = 3$ (after clearing the coprime factor $1 - X^2$) modulo $\Phi_3(X)^2$
when the $k = n$ boundary summand $(\frac{n - 1}{3}) X^{\mathrm{tauExpTwo}(n)}$ is omitted from the
sub-central congruence: in $\mathbb{Q}[X]$, $\Phi_3(X)^2$ does not divide
$(1 - X^2) \sum_{k = 0}^2 X^{k + 1} \binom{2k}{k + 1}_X - 2 X (X^3 - 1)$. -/
theorem section2_line188_counterexample_three :
    ¬ (Polynomial.cyclotomic 3 ℚ) ^ 2 ∣
      (1 - Polynomial.X ^ 2) *
          (∑ k ∈ Finset.range 3, Polynomial.X ^ (k + 1) * polyQBinom ℚ (2 * k) (k + 1)) -
        2 * Polynomial.X * (Polynomial.X ^ 3 - 1) := by
  intro hdvd
  exact not_cyclotomic_dvd_subcentral_sum_without_top_term
    (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hdvd)

/-- Repaired denominator-cleared sub-central $\Phi_n(X)^2$-congruence over any commutative ring
`R`: for every positive integer $n$, retaining the $k = n$ boundary summand
$(\frac{n - 1}{3}) X^{\mathrm{tauExpTwo}(n)}$ yields divisibility by $\Phi_n(X)^2$ after clearing
the denominator product $\prod_{j = 1}^{n - 1} (1 - X^j)$. -/
theorem section2_subcentral_congruence_repaired_ring {R : Type*} [CommRing R] {n : ℕ}
    (hn : 0 < n) :
    (Polynomial.cyclotomic n R) ^ 2 ∣
      (∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ j)) *
          ((∑ k ∈ Finset.range n, Polynomial.X ^ (k + 1) * polyQBinom R (2 * k) (k + 1)) -
            (legendreSym 3 ((n : ℤ) - 1) : R[X]) * Polynomial.X ^ tauExpTwo n) +
        2 * (Polynomial.X ^ n - 1) *
          ((∑ k ∈ Finset.Icc 1 (n / 3),
              (-1 : R[X]) ^ k * Polynomial.X ^ (k * (3 * k - 1) / 2) *
                ∏ j ∈ (Finset.Icc 1 (n - 1)).erase (3 * k - 1), (1 - Polynomial.X ^ j)) +
            ∑ k ∈ Finset.Icc 1 ((n - 1) / 3),
              (-1 : R[X]) ^ k * Polynomial.X ^ (k * (3 * k + 5) / 2) *
                ∏ j ∈ (Finset.Icc 1 (n - 1)).erase (3 * k), (1 - Polynomial.X ^ j)) := by
  let D : R[X] := ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ j)
  let Dhat : ℕ → R[X] := fun k ↦
    ∏ j ∈ (Finset.Icc 1 (n - 1)).erase k, (1 - Polynomial.X ^ j)
  let g : ℕ → R[X] := fun j ↦
    (legendreSym 3 ((j : ℤ) - 1) : R[X]) * (-1 : R[X]) ^ j *
      Polynomial.X ^ (tauExpTwo j - j.choose 2) * Dhat j
  have htau :
      (∑ k ∈ Finset.range n, Polynomial.X ^ (k + 1) * polyQBinom R (2 * k) (k + 1)) -
          (legendreSym 3 ((n : ℤ) - 1) : R[X]) * Polynomial.X ^ tauExpTwo n =
        ∑ j ∈ Finset.Icc 1 (n - 1),
          (legendreSym 3 ((j : ℤ) - 1) : R[X]) * Polynomial.X ^ tauExpTwo j *
            polyQBinom R (2 * n) (n + j) := by
    have h2 := sum_pow_succ_mul_qBinom_succ (Polynomial.X : R[X]) n
    simp only [← polyQBinom_def] at h2
    rw [h2, show n = (n - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ (n - 1) + 1),
      show n - 1 + 1 = n by omega, show n + n = 2 * n by omega, polyQBinom_def, qBinom_self,
      mul_one, add_sub_cancel_right]
  have hdvd_step :
      (Polynomial.cyclotomic n R) ^ 2 ∣
        D * (∑ j ∈ Finset.Icc 1 (n - 1),
            (legendreSym 3 ((j : ℤ) - 1) : R[X]) * Polynomial.X ^ tauExpTwo j *
              polyQBinom R (2 * n) (n + j)) -
          2 * (Polynomial.X ^ n - 1) * ∑ j ∈ Finset.Icc 1 (n - 1), g j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j hj ↦ ?_
    rcases eq_or_ne (legendreSym 3 ((j : ℤ) - 1)) 0 with hleg0 | hlegnz
    · simp [g, hleg0]
    · rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
      have hle : j.choose 2 ≤ tauExpTwo j := choose_two_le_tauExpTwo_of_ne_zero hlegnz
      have hD : D = (1 - Polynomial.X ^ j) * Dhat j :=
        (Finset.mul_prod_erase (Finset.Icc 1 (n - 1)) (fun i ↦ (1 - Polynomial.X ^ i : R[X]))
          hj).symm
      have hshift := cyclotomic_sq_dvd_one_sub_X_pow_mul_polyQBinom_central_shift (R := R)
        hj1 (by omega : j < n)
      have hmul := dvd_mul_of_dvd_left hshift
        ((legendreSym 3 ((j : ℤ) - 1) : R[X]) * Polynomial.X ^ (tauExpTwo j - j.choose 2) *
          Dhat j)
      refine dvd_trans hmul ⟨1, ?_⟩
      have hexp : Polynomial.X ^ (tauExpTwo j - j.choose 2) *
          (Polynomial.X : R[X]) ^ (j.choose 2) = Polynomial.X ^ tauExpTwo j := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      dsimp [g]
      rw [hD, mul_one]
      linear_combination
        (legendreSym 3 ((j : ℤ) - 1) : R[X]) * Dhat j * (1 - Polynomial.X ^ j) *
          polyQBinom R (2 * n) (n + j) * hexp.symm
  have hg1 : ∀ m, g (3 * m + 1) = 0 := by
    intro m
    dsimp [g]
    have hleg : legendreSym 3 (3 * (m : ℤ) + 1 - 1) = 0 := by
      rw [show 3 * (m : ℤ) + 1 - 1 = 3 * (m : ℤ) by ring, legendreSym_three_three_mul]
    rw [hleg]
    simp
  have hsplit := sum_Icc_mod_three_decomp g hg1 (n - 1)
  rw [show n - 1 + 1 = n by omega] at hsplit
  have hsum1 :
      ∑ k ∈ Finset.Icc 1 (n / 3), g (3 * k - 1) =
        -(∑ k ∈ Finset.Icc 1 (n / 3),
            (-1 : R[X]) ^ k * Polynomial.X ^ (k * (3 * k - 1) / 2) * Dhat (3 * k - 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp [g]
    have hleg : legendreSym 3 (((3 * k - 1 : ℕ) : ℤ) - 1) = 1 := by
      rw [show ((3 * k - 1 : ℕ) : ℤ) - 1 = 3 * ((k - 1 : ℕ) : ℤ) + 1 by omega]
      exact legendreSym_three_three_mul_add_one _
    have hsign : (-1 : R[X]) ^ (3 * k - 1) = -((-1 : R[X]) ^ k) := by
      rw [show 3 * k - 1 = 2 * (k - 1) + k + 1 by omega, pow_add, pow_add,
        Even.neg_one_pow ⟨k - 1, by ring⟩, one_mul, pow_one]
      ring
    rw [hleg, hsign, tauExpTwo_sub_choose_two_three_mul_sub_one hk1]
    push_cast
    ring
  have hsum2 :
      ∑ k ∈ Finset.Icc 1 ((n - 1) / 3), g (3 * k) =
        -(∑ k ∈ Finset.Icc 1 ((n - 1) / 3),
            (-1 : R[X]) ^ k * Polynomial.X ^ (k * (3 * k + 5) / 2) * Dhat (3 * k)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [g]
    have hleg : legendreSym 3 (3 * (k : ℤ) - 1) = -1 := by
      rw [legendreSym_three_mod, show (3 * (k : ℤ) - 1) % 3 = 2 by omega,
        legendreSym_three_two]
    have hsign : (-1 : R[X]) ^ (3 * k) = (-1 : R[X]) ^ k := by
      rw [show 3 * k = 2 * k + k by ring, pow_add, Even.neg_one_pow ⟨k, by ring⟩, one_mul]
    rw [hleg, hsign, tauExpTwo_sub_choose_two_three_mul]
    push_cast
    ring
  rw [htau]
  refine dvd_trans hdvd_step ⟨1, ?_⟩
  rw [hsplit, hsum1, hsum2]
  dsimp [D, Dhat]
  ring

/-- Repaired denominator-cleared sub-central $\Phi_n(X)^2$-congruence in $\mathbb{Q}[X]$: for every
positive integer $n$, retaining the $k = n$ boundary summand
$(\frac{n - 1}{3}) X^{\mathrm{tauExpTwo}(n)}$ yields divisibility by $\Phi_n(X)^2$ after clearing
the denominator product $\prod_{j = 1}^{n - 1} (1 - X^j)$. -/
theorem section2_subcentral_congruence_repaired {n : ℕ} (hn : 0 < n) :
    (Polynomial.cyclotomic n ℚ) ^ 2 ∣
      (∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ j)) *
          ((∑ k ∈ Finset.range n, Polynomial.X ^ (k + 1) * polyQBinom ℚ (2 * k) (k + 1)) -
            (legendreSym 3 ((n : ℤ) - 1) : ℚ[X]) * Polynomial.X ^ tauExpTwo n) +
        2 * (Polynomial.X ^ n - 1) *
          ((∑ k ∈ Finset.Icc 1 (n / 3),
              (-1 : ℚ[X]) ^ k * Polynomial.X ^ (k * (3 * k - 1) / 2) *
                ∏ j ∈ (Finset.Icc 1 (n - 1)).erase (3 * k - 1), (1 - Polynomial.X ^ j)) +
            ∑ k ∈ Finset.Icc 1 ((n - 1) / 3),
              (-1 : ℚ[X]) ^ k * Polynomial.X ^ (k * (3 * k + 5) / 2) *
                ∏ j ∈ (Finset.Icc 1 (n - 1)).erase (3 * k), (1 - Polynomial.X ^ j)) :=
  section2_subcentral_congruence_repaired_ring hn

end Section2SubcentralCongruence

section Section5PartialFractions

private lemma exp_pi_div_three_props :
    let ω : ℂ := Complex.exp (Real.pi * Complex.I / 3)
    IsPrimitiveRoot ω 6 ∧ ω ^ 3 = -1 ∧ 1 + ω ≠ 0 ∧ 1 - ω + ω ^ 2 = 0 := by
  dsimp only
  set ω : ℂ := Complex.exp (Real.pi * Complex.I / 3)
  have hprim : IsPrimitiveRoot ω 6 := by
    have h6 : (2 : ℂ) * Real.pi * Complex.I / 6 = Real.pi * Complex.I / 3 := by ring
    simpa [ω, h6] using Complex.isPrimitiveRoot_exp 6 (by omega)
  have hcube : ω ^ 3 = -1 := by
    have hsq : (ω ^ 3) ^ 2 = 1 := by
      rw [← pow_mul, hprim.pow_eq_one]
    have hne1 : ω ^ 3 ≠ 1 := hprim.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    exact (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hadd1 : 1 + ω ≠ 0 := by
    intro h0
    have hω1 : ω = -1 := by linear_combination h0
    have h2 : ω ^ 2 = 1 := by
      rw [hω1]
      norm_num
    exact hprim.pow_ne_one_of_pos_of_lt (by omega) (by omega) h2
  have hcyclo : 1 - ω + ω ^ 2 = 0 := by
    have hfac : (1 + ω) * (1 - ω + ω ^ 2) = 0 := by linear_combination hcube
    exact (mul_eq_zero.mp hfac).resolve_left hadd1
  exact ⟨hprim, hcube, hadd1, hcyclo⟩

/-- Repaired cubic partial-fraction identity over any field `K`: for $\omega, x \in K$ with
$1 - \omega + \omega^2 = 0$ and nonzero denominators $1 + x \neq 0$, $1 - \omega x \neq 0$, and
$1 + \omega^2 x \neq 0$, restoring the scalar factor $3$ on the left-hand side gives
$\frac{3x(1 - x)}{1 + x^3} =
-\frac{2}{1 + x} + \frac{1}{1 - \omega x} + \frac{1}{1 + \omega^2 x}$. -/
theorem section5_line429_repaired {K : Type*} [Field K] {ω x : K}
    (hω : 1 - ω + ω ^ 2 = 0) (hx1 : 1 + x ≠ 0) (hx2 : 1 - ω * x ≠ 0)
    (hx3 : 1 + ω ^ 2 * x ≠ 0) :
    3 * x * (1 - x) / (1 + x ^ 3) =
      -2 / (1 + x) + 1 / (1 - ω * x) + 1 / (1 + ω ^ 2 * x) := by
  have hprod : (1 + x) * (1 - ω * x) * (1 + ω ^ 2 * x) = 1 + x ^ 3 := by
    linear_combination (1 + x) * (x - x ^ 2 * (1 + ω)) * hω
  have hcube : 1 + x ^ 3 ≠ 0 := by
    rw [← hprod]
    exact mul_ne_zero (mul_ne_zero hx1 hx2) hx3
  apply mul_right_cancel₀ hcube
  rw [div_mul_cancel₀ _ hcube, ← hprod, add_mul, add_mul,
    show -2 / (1 + x) * ((1 + x) * (1 - ω * x) * (1 + ω ^ 2 * x)) =
      (-2 / (1 + x) * (1 + x)) * ((1 - ω * x) * (1 + ω ^ 2 * x)) by ring,
    div_mul_cancel₀ _ hx1,
    show 1 / (1 - ω * x) * ((1 + x) * (1 - ω * x) * (1 + ω ^ 2 * x)) =
      (1 / (1 - ω * x) * (1 - ω * x)) * ((1 + x) * (1 + ω ^ 2 * x)) by ring,
    div_mul_cancel₀ _ hx2,
    show 1 / (1 + ω ^ 2 * x) * ((1 + x) * (1 - ω * x) * (1 + ω ^ 2 * x)) =
      (1 / (1 + ω ^ 2 * x) * (1 + ω ^ 2 * x)) * ((1 + x) * (1 - ω * x)) by ring,
    div_mul_cancel₀ _ hx3]
  linear_combination (x - 3 * x ^ 2 - 2 * ω * x ^ 2) * hω

/-- Counterexample at $x = 2$ and $\omega = e^{\pi i / 3}$ to the cubic partial-fraction display
when the scalar factor $3$ is omitted on the left-hand side:
$\frac{2(1 - 2)}{1 + 2^3} \neq
-\frac{2}{1 + 2} + \frac{1}{1 - 2\omega} + \frac{1}{1 + 2\omega^2}$. -/
theorem section5_line429_counterexample :
    let ω : ℂ := Complex.exp (Real.pi * Complex.I / 3)
    (2 : ℂ) * (1 - 2) / (1 + 2 ^ 3) ≠
      -2 / (1 + 2) + 1 / (1 - ω * 2) + 1 / (1 + ω ^ 2 * 2) := by
  dsimp only
  set ω : ℂ := Complex.exp (Real.pi * Complex.I / 3)
  obtain ⟨_, _, _, hω⟩ := exp_pi_div_three_props
  have hprod : (1 + (2 : ℂ)) * (1 - ω * 2) * (1 + ω ^ 2 * 2) ≠ 0 := by
    have hp : (1 + (2 : ℂ)) * (1 - ω * 2) * (1 + ω ^ 2 * 2) = 9 := by
      linear_combination (1 + (2 : ℂ)) * ((2 : ℂ) - (2 : ℂ) ^ 2 * (1 + ω)) * hω
    rw [hp]
    norm_num
  have hx12 : (1 + (2 : ℂ)) * (1 - ω * 2) ≠ 0 := left_ne_zero_of_mul hprod
  have hrep := section5_line429_repaired hω (left_ne_zero_of_mul hx12)
    (right_ne_zero_of_mul hx12) (right_ne_zero_of_mul hprod)
  rw [← hrep]
  norm_num

/-- Counterexample on genuine Section 5 root-of-unity parameters ($N = 2$, $k = 1 \in [1, N - 1]$,
primitive $9$-th root of unity $q = e^{2\pi i / 9}$ with $\omega = -q^{2(2N - 1)} = e^{\pi i / 3}$,
and $x = q^k = q$) showing that omitting the factor $3$ makes the cubic partial-fraction identity
false at $x = q$. -/
theorem section5_line429_root_of_unity_counterexample :
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I / 9)
    let ω : ℂ := -q ^ (2 * (2 * 2 - 1))
    IsPrimitiveRoot q (3 * (2 * 2 - 1)) ∧
      ω = Complex.exp (Real.pi * Complex.I / 3) ∧
      q * (1 - q) / (1 + q ^ 3) ≠
        -2 / (1 + q) + 1 / (1 - ω * q) + 1 / (1 + ω ^ 2 * q) := by
  dsimp only
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I / 9)
  set ω : ℂ := -q ^ (2 * (2 * 2 - 1))
  have hq : IsPrimitiveRoot q 9 := Complex.isPrimitiveRoot_exp 9 (by omega)
  have hω_eq : ω = Complex.exp (Real.pi * Complex.I / 3) := by
    have hq6 : q ^ 6 = -Complex.exp (Real.pi * Complex.I / 3) := by
      calc
        q ^ 6 = Complex.exp ((6 : ℕ) * (2 * Real.pi * Complex.I / 9)) :=
          (Complex.exp_nat_mul _ 6).symm
        _ = Complex.exp (Real.pi * Complex.I + Real.pi * Complex.I / 3) := by
          congr 1; push_cast; ring
        _ = Complex.exp (Real.pi * Complex.I) * Complex.exp (Real.pi * Complex.I / 3) :=
          Complex.exp_add _ _
        _ = -Complex.exp (Real.pi * Complex.I / 3) := by
          rw [Complex.exp_pi_mul_I, neg_one_mul]
    change -q ^ 6 = _
    rw [hq6, neg_neg]
  refine ⟨hq, hω_eq, ?_⟩
  obtain ⟨_, _, _, hω⟩ := exp_pi_div_three_props
  rw [← hω_eq] at hω
  have hq3 : 1 + q ^ 3 ≠ 0 := by
    intro h0
    have h1 : q ^ 3 = -1 := by linear_combination h0
    have h6 : q ^ 6 = 1 := by
      calc
        q ^ 6 = (q ^ 3) ^ 2 := by ring
        _ = 1 := by rw [h1]; norm_num
    exact hq.pow_ne_one_of_pos_of_lt (by omega) (by omega) h6
  have hprod : (1 + q) * (1 - ω * q) * (1 + ω ^ 2 * q) ≠ 0 := by
    have hp : (1 + q) * (1 - ω * q) * (1 + ω ^ 2 * q) = 1 + q ^ 3 := by
      linear_combination (1 + q) * (q - q ^ 2 * (1 + ω)) * hω
    rwa [hp]
  have hx12 : (1 + q) * (1 - ω * q) ≠ 0 := left_ne_zero_of_mul hprod
  rw [← section5_line429_repaired hω (left_ne_zero_of_mul hx12) (right_ne_zero_of_mul hx12)
    (right_ne_zero_of_mul hprod)]
  intro heq
  have hnum0 : (2 : ℂ) * q * (1 - q) / (1 + q ^ 3) = 0 := by
    have hdiff : 3 * q * (1 - q) / (1 + q ^ 3) - q * (1 - q) / (1 + q ^ 3) = 0 :=
      sub_eq_zero.mpr heq.symm
    rw [← sub_div] at hdiff
    convert hdiff using 2
    ring
  have hq_ne : q ≠ 0 := hq.ne_zero (by omega)
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (hq.ne_one (by omega)).symm
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hq_ne) h1q) hq3 hnum0

/-- Counterexample for $\omega = e^{\pi i / 3}$ showing that the prefactor
$\frac{1 - \omega^3}{3}$ is unequal to $\frac{1 - \omega^2}{3}$. -/
theorem section5_line453_counterexample :
    let ω : ℂ := Complex.exp (Real.pi * Complex.I / 3)
    (1 - ω ^ 3) / 3 ≠ (1 - ω ^ 2) / 3 := by
  dsimp only
  set ω : ℂ := Complex.exp (Real.pi * Complex.I / 3)
  obtain ⟨_, hcube, _, hcyclo⟩ := exp_pi_div_three_props
  intro heq
  have hω0 : ω = 0 := by
    linear_combination 3 * heq + hcube - hcyclo
  exact Complex.exp_ne_zero _ hω0

private lemma inv_one_sub_inv_eq {K : Type*} [Field K] {y : K} (hy0 : y ≠ 0) (hy1 : 1 - y ≠ 0) :
    (1 - y⁻¹)⁻¹ = -y / (1 - y) := by
  have hden : 1 - y⁻¹ ≠ 0 := by
    intro h0
    apply hy1
    have hm : y * (1 - y⁻¹) = 0 := by rw [h0, mul_zero]
    rw [mul_sub, mul_one, mul_inv_cancel₀ hy0] at hm
    linear_combination -hm
  rw [← one_div, div_eq_div_iff hden hy1, one_mul, mul_sub, mul_one, neg_mul,
    mul_inv_cancel₀ hy0]
  ring

/-- Repaired sixth-degree partial-fraction identity over any field `K` with $3 \neq 0$: for
$\omega, z \in K$ satisfying $1 - \omega + \omega^2 = 0$, $z \neq 0$, and $1 - z^6 \neq 0$,
$\frac{z(1 + \omega z^3)(1 - \omega z)}{1 - z^6} =
\frac{1 - \omega^2}{3}\left((1 - (z^{-1})^2)^{-1} + (1 + \omega z^2)^{-1} -
(1 - z^{-1})^{-1} - (1 + \omega z)^{-1}\right)$. -/
theorem section5_line450_repaired {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ω z : K}
    (hω : 1 - ω + ω ^ 2 = 0) (hz0 : z ≠ 0) (hz6 : 1 - z ^ 6 ≠ 0) :
    z * (1 + ω * z ^ 3) * (1 - ω * z) / (1 - z ^ 6) =
      (1 - ω ^ 2) / 3 *
        ((1 - z⁻¹ ^ 2)⁻¹ + (1 + ω * z ^ 2)⁻¹ - (1 - z⁻¹)⁻¹ - (1 + ω * z)⁻¹) := by
  have hf6 : (1 - z ^ 2) * (1 + ω * z ^ 2) * (1 - ω * z) * (1 + ω * z) = 1 - z ^ 6 := by
    linear_combination (-z ^ 2 + z ^ 6 - ω * z ^ 4 + ω * z ^ 6) * hω
  have hprod : (1 - z ^ 2) * (1 + ω * z ^ 2) * (1 - ω * z) * (1 + ω * z) ≠ 0 := by
    rwa [hf6]
  have h123 : (1 - z ^ 2) * (1 + ω * z ^ 2) * (1 - ω * z) ≠ 0 := left_ne_zero_of_mul hprod
  have h12 : (1 - z ^ 2) * (1 + ω * z ^ 2) ≠ 0 := left_ne_zero_of_mul h123
  have hz2 : 1 - z ^ 2 ≠ 0 := left_ne_zero_of_mul h12
  have hwz2 : 1 + ω * z ^ 2 ≠ 0 := right_ne_zero_of_mul h12
  have hwm : 1 - ω * z ≠ 0 := right_ne_zero_of_mul h123
  have hwp : 1 + ω * z ≠ 0 := right_ne_zero_of_mul hprod
  have hz1 : 1 - z ≠ 0 :=
    left_ne_zero_of_mul (by rwa [show (1 - z) * (1 + z) = 1 - z ^ 2 by ring])
  have hinv1 : (1 - z⁻¹)⁻¹ = -z / (1 - z) := inv_one_sub_inv_eq hz0 hz1
  have hinv2 : (1 - z⁻¹ ^ 2)⁻¹ = -z ^ 2 / (1 - z ^ 2) := by
    rw [inv_pow]
    exact inv_one_sub_inv_eq (pow_ne_zero 2 hz0) hz2
  rw [hinv1, hinv2, ← one_div (1 + ω * z ^ 2), ← one_div (1 + ω * z)]
  have hd4 : (1 - z ^ 2) * (1 + ω * z ^ 2) * (1 - z) * (1 + ω * z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hz2 hwz2) hz1) hwp
  apply mul_right_cancel₀ hd4
  have hlhs : z * (1 + ω * z ^ 3) * (1 - ω * z) / (1 - z ^ 6) *
      ((1 - z ^ 2) * (1 + ω * z ^ 2) * (1 - z) * (1 + ω * z)) =
      z * (1 + ω * z ^ 3) * (1 - z) := by
    have h6 : 1 - z ^ 6 = ((1 - z ^ 2) * (1 + ω * z ^ 2) * (1 + ω * z)) * (1 - ω * z) := by
      rw [← hf6]; ring
    rw [h6, mul_div_mul_right _ _ hwm,
      show (1 - z ^ 2) * (1 + ω * z ^ 2) * (1 - z) * (1 + ω * z) =
        ((1 - z ^ 2) * (1 + ω * z ^ 2) * (1 + ω * z)) * (1 - z) by ring,
      ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hz2 hwz2) hwp)]
  rw [hlhs,
    show -z ^ 2 / (1 - z ^ 2) + 1 / (1 + ω * z ^ 2) - (-z / (1 - z)) - 1 / (1 + ω * z) =
      (-z ^ 2) / (1 - z ^ 2) + 1 / (1 + ω * z ^ 2) + z / (1 - z) + (-1) / (1 + ω * z) by ring,
    mul_assoc ((1 - ω ^ 2) / 3), add_mul, add_mul, add_mul,
    show (-z ^ 2) / (1 - z ^ 2) * ((1 - z ^ 2) * (1 + ω * z ^ 2) * (1 - z) * (1 + ω * z)) =
      ((-z ^ 2) / (1 - z ^ 2) * (1 - z ^ 2)) * ((1 + ω * z ^ 2) * (1 - z) * (1 + ω * z)) by ring,
    div_mul_cancel₀ _ hz2,
    show 1 / (1 + ω * z ^ 2) * ((1 - z ^ 2) * (1 + ω * z ^ 2) * (1 - z) * (1 + ω * z)) =
      (1 / (1 + ω * z ^ 2) * (1 + ω * z ^ 2)) * ((1 - z ^ 2) * (1 - z) * (1 + ω * z)) by ring,
    div_mul_cancel₀ _ hwz2,
    show z / (1 - z) * ((1 - z ^ 2) * (1 + ω * z ^ 2) * (1 - z) * (1 + ω * z)) =
      (z / (1 - z) * (1 - z)) * ((1 - z ^ 2) * (1 + ω * z ^ 2) * (1 + ω * z)) by ring,
    div_mul_cancel₀ _ hz1,
    show (-1) / (1 + ω * z) * ((1 - z ^ 2) * (1 + ω * z ^ 2) * (1 - z) * (1 + ω * z)) =
      ((-1) / (1 + ω * z) * (1 + ω * z)) * ((1 - z ^ 2) * (1 + ω * z ^ 2) * (1 - z)) by ring,
    div_mul_cancel₀ _ hwp]
  apply mul_left_cancel₀ h3
  rw [← mul_assoc 3 ((1 - ω ^ 2) / 3), mul_div_cancel₀ _ h3]
  linear_combination (1 - z) * (2 * z + ω * z + 2 * ω * z ^ 4 + ω ^ 2 * z ^ 4) * hω

/-- Repaired Section 5 summand rewrite over any field `K`: for $0 < N$, a primitive
$(3(2N - 1))$-th root of unity $q \in K$, $\omega = -q^{2(2N - 1)}$, and $k \in [1, N - 1]$,
retaining the prefactor $\frac{1 - \omega^2}{3}$ gives
$\frac{q^k (1 + \omega q^{3k})(1 - \omega q^k)}{1 - q^{6k}} =
\frac{1 - \omega^2}{3}\left(\frac{1}{1 - q^{-2k}} + \frac{1}{1 - q^{-(2N - 1 - 2k)}} -
\frac{1}{1 - q^{-k}} - \frac{1}{1 - q^{-(2N - 1 - k)}}\right)$. -/
theorem section5_line453_repaired {K : Type*} [Field K] {N : ℕ} (hN : 0 < N) {q : K}
    (hq : IsPrimitiveRoot q (3 * (2 * N - 1))) {k : ℕ} (hk : k ∈ Finset.Icc 1 (N - 1)) :
    let ω : K := -q ^ (2 * (2 * N - 1))
    q ^ k * (1 + ω * q ^ (3 * k)) * (1 - ω * q ^ k) / (1 - q ^ (6 * k)) =
      (1 - ω ^ 2) / 3 *
        (1 / (1 - q ^ (-(2 * (k : ℤ)))) +
          1 / (1 - q ^ (-(2 * (N : ℤ) - 1 - 2 * (k : ℤ)))) -
          1 / (1 - q ^ (-(k : ℤ))) -
          1 / (1 - q ^ (-(2 * (N : ℤ) - 1 - (k : ℤ))))) := by
  dsimp only
  set m : ℕ := 2 * N - 1
  set ω : K := -q ^ (2 * m)
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
  have hm : 0 < m := by omega
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hq3m : q ^ (3 * m) = 1 := hq.pow_eq_one
  have h3 : (3 : K) ≠ 0 := by
    have hu : q ^ m ≠ 1 := hq.pow_ne_one_of_pos_of_lt hm.ne' (by omega)
    have hu3 : (q ^ m) ^ 3 = 1 := by rw [← pow_mul, mul_comm, hq3m]
    intro h30
    have hcube : (q ^ m - 1) ^ 3 = 0 := by
      linear_combination hu3 - (q ^ m) ^ 2 * h30 + q ^ m * h30
    exact hu (sub_eq_zero.mp ((pow_eq_zero_iff (by omega : 3 ≠ 0)).mp hcube))
  have hω_cube : ω ^ 3 = -1 := by
    have hexp : (-q ^ (2 * m)) ^ 3 = -((q ^ (3 * m)) ^ 2) := by
      rw [Odd.neg_pow ⟨1, by ring⟩, ← pow_mul, ← pow_mul]
      congr 2; ring
    rw [show ω ^ 3 = (-q ^ (2 * m)) ^ 3 from rfl, hexp, hq3m, one_pow]
  have hω_add1 : 1 + ω ≠ 0 := by
    intro h0
    have hq2m : q ^ (2 * m) = 1 := by linear_combination -h0
    exact hq.pow_ne_one_of_pos_of_lt (by omega : 2 * m ≠ 0) (by omega) hq2m
  have hω_cyclo : 1 - ω + ω ^ 2 = 0 := by
    have hfac : (1 + ω) * (1 - ω + ω ^ 2) = 0 := by linear_combination hω_cube
    exact (mul_eq_zero.mp hfac).resolve_left hω_add1
  have hz0 : q ^ k ≠ 0 := pow_ne_zero k hq0
  have hz6 : 1 - (q ^ k) ^ 6 ≠ 0 := by
    rw [← pow_mul, mul_comm k 6]
    exact sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
  have hpfd := section5_line450_repaired h3 hω_cyclo hz0 hz6
  have hpow3 : (q ^ k) ^ 3 = q ^ (3 * k) := by rw [← pow_mul, mul_comm]
  have hpow6 : (q ^ k) ^ 6 = q ^ (6 * k) := by rw [← pow_mul, mul_comm]
  have hz_inv1 : (q ^ k)⁻¹ = q ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
  have hz_inv2 : (q ^ k)⁻¹ ^ 2 = q ^ (-(2 * (k : ℤ))) := by
    rw [inv_pow, ← pow_mul, mul_comm k 2, zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by
      push_cast; rfl, zpow_natCast]
  have hcompl : ∀ r : ℕ, r ≤ m → ω * q ^ r = -q ^ (-((m : ℤ) - (r : ℤ))) := by
    intro r hr
    have hexp_compl : m - r ≤ m := Nat.sub_le m r
    have hprod1 : q ^ (2 * m + r) * q ^ (m - r) = 1 := by
      rw [← pow_add, show 2 * m + r + (m - r) = 3 * m by omega, hq3m]
    have hinv_eq : q ^ (2 * m + r) = (q ^ (m - r))⁻¹ :=
      eq_inv_of_mul_eq_one_left hprod1
    have hsub_cast : (m : ℤ) - (r : ℤ) = ((m - r : ℕ) : ℤ) := (Nat.cast_sub hr).symm
    calc
      ω * q ^ r = -(q ^ (2 * m) * q ^ r) := neg_mul _ _
      _ = -q ^ (2 * m + r) := by rw [← pow_add]
      _ = -(q ^ (m - r))⁻¹ := by rw [hinv_eq]
      _ = -q ^ (-((m : ℤ) - (r : ℤ))) := by rw [hsub_cast, zpow_neg, zpow_natCast]
  have hm_int : (m : ℤ) = 2 * (N : ℤ) - 1 := by omega
  have hwk2 : 1 + ω * (q ^ k) ^ 2 = 1 - q ^ (-(2 * (N : ℤ) - 1 - 2 * (k : ℤ))) := by
    rw [← pow_mul, mul_comm k 2, hcompl (2 * k) (by omega), hm_int]
    push_cast
    ring
  have hwk1 : 1 + ω * q ^ k = 1 - q ^ (-(2 * (N : ℤ) - 1 - (k : ℤ))) := by
    rw [hcompl k (by omega), hm_int]
    ring
  rw [hpow3, hpow6, hz_inv2, hz_inv1, hwk2, hwk1] at hpfd
  simpa only [one_div] using hpfd

/-- Counterexample on genuine Section 5 root-of-unity parameters ($N = 3$, $k = 1 \in [1, N - 1]$,
primitive $15$-th root of unity $q = e^{2\pi i / 15}$ with
$\omega = -q^{2(2N - 1)} = e^{\pi i / 3}$) showing that replacing $\frac{1 - \omega^2}{3}$ by
$\frac{1 - \omega^3}{3}$ makes the rewritten summand unequal to
$\frac{q^k (1 + \omega q^{3k})(1 - \omega q^k)}{1 - q^{6k}}$. -/
theorem section5_line453_summand_counterexample :
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I / 15)
    let ω : ℂ := -q ^ (2 * (2 * 3 - 1))
    IsPrimitiveRoot q (3 * (2 * 3 - 1)) ∧
      ω = Complex.exp (Real.pi * Complex.I / 3) ∧
      q * (1 + ω * q ^ 3) * (1 - ω * q) / (1 - q ^ 6) ≠
        (1 - ω ^ 3) / 3 *
          (1 / (1 - q ^ (-2 : ℤ)) + 1 / (1 - q ^ (-3 : ℤ)) -
            1 / (1 - q ^ (-1 : ℤ)) - 1 / (1 - q ^ (-4 : ℤ))) := by
  dsimp only
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I / 15)
  set ω : ℂ := -q ^ (2 * (2 * 3 - 1))
  have hq : IsPrimitiveRoot q 15 := Complex.isPrimitiveRoot_exp 15 (by omega)
  have hω_eq : ω = Complex.exp (Real.pi * Complex.I / 3) := by
    have hq10 : q ^ 10 = -Complex.exp (Real.pi * Complex.I / 3) := by
      calc
        q ^ 10 = Complex.exp ((10 : ℕ) * (2 * Real.pi * Complex.I / 15)) :=
          (Complex.exp_nat_mul _ 10).symm
        _ = Complex.exp (Real.pi * Complex.I + Real.pi * Complex.I / 3) := by
          congr 1; push_cast; ring
        _ = Complex.exp (Real.pi * Complex.I) * Complex.exp (Real.pi * Complex.I / 3) :=
          Complex.exp_add _ _
        _ = -Complex.exp (Real.pi * Complex.I / 3) := by
          rw [Complex.exp_pi_mul_I, neg_one_mul]
    change -q ^ 10 = _
    rw [hq10, neg_neg]
  refine ⟨hq, hω_eq, ?_⟩
  have hrep := section5_line453_repaired (N := 3) (by omega) hq
    (by decide : 1 ∈ Finset.Icc 1 (3 - 1))
  dsimp only at hrep
  rw [pow_one, show 3 * 1 = 3 from rfl, show 6 * 1 = 6 from rfl,
    show -(2 * ((1 : ℕ) : ℤ)) = (-2 : ℤ) by decide,
    show -(2 * ((3 : ℕ) : ℤ) - 1 - 2 * ((1 : ℕ) : ℤ)) = (-3 : ℤ) by decide,
    show -((1 : ℕ) : ℤ) = (-1 : ℤ) by decide,
    show -(2 * ((3 : ℕ) : ℤ) - 1 - ((1 : ℕ) : ℤ)) = (-4 : ℤ) by decide] at hrep
  set B : ℂ :=
    1 / (1 - q ^ (-2 : ℤ)) + 1 / (1 - q ^ (-3 : ℤ)) -
      1 / (1 - q ^ (-1 : ℤ)) - 1 / (1 - q ^ (-4 : ℤ))
  intro heq
  have hpref_ne : (1 - ω ^ 3) / 3 ≠ (1 - ω ^ 2) / 3 := by
    rw [hω_eq]
    exact section5_line453_counterexample
  have hB0 : B = 0 := by
    have hmul_eq : (1 - ω ^ 3) / 3 * B = (1 - ω ^ 2) / 3 * B := by
      rw [← heq, hrep]
    have hsub0 : ((1 - ω ^ 3) / 3 - (1 - ω ^ 2) / 3) * B = 0 := by
      linear_combination hmul_eq
    exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr hpref_ne)
  have hlhs_zero : q * (1 + ω * q ^ 3) * (1 - ω * q) / (1 - q ^ 6) = 0 := by
    rw [heq, hB0, mul_zero]
  have hq0 : q ≠ 0 := hq.ne_zero (by omega)
  have hf1 : 1 + ω * q ^ 3 ≠ 0 := by
    have heq13 : 1 + ω * q ^ 3 = 1 - q ^ 13 := by
      change 1 + (-q ^ 10) * q ^ 3 = _
      ring
    rw [heq13]
    exact sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
  have hf2 : 1 - ω * q ≠ 0 := by
    have heq11 : 1 - ω * q = 1 + q ^ 11 := by
      change 1 - (-q ^ 10) * q = _
      ring
    rw [heq11]
    intro h0
    have hq11 : q ^ 11 = -1 := by linear_combination h0
    have hq7 : q ^ 7 = 1 := by
      have hsq : (q ^ 11) ^ 2 = 1 := by rw [hq11]; norm_num
      have h22 : (q ^ 11) ^ 2 = q ^ 15 * q ^ 7 := by
        rw [← pow_mul, ← pow_add]
      rw [h22, hq.pow_eq_one, one_mul] at hsq
      exact hsq
    exact hq.pow_ne_one_of_pos_of_lt (by omega) (by omega) hq7
  have hden : 1 - q ^ 6 ≠ 0 :=
    sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hq0 hf1) hf2) hden hlhs_zero

end Section5PartialFractions

end Papers.arxiv_2406_12332
