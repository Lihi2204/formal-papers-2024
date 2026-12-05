module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji, "A divisor generating
q-series identity and its applications to probability theory and random graphs", arXiv:2405.01877v1,
https://arxiv.org/abs/2405.01877v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2405_01877.DivisorSeries

import PaperLib.Analysis.QCalculus.ClassicalLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Uchimura's Heap Probability Distribution, Moments, and Cumulants

This module formalizes Section 3.1 of `arXiv:2405.01877`: Uchimura's probability distribution on
$\mathbb{N}$ arising in the analysis of heap data structures, its probability mass function as a
`PMF ℕ`, its probability generating function $G(x, q) = (q; q)_\infty / (x q; q)_\infty$, the
all-order Bell-polynomial moment identity $E(X^m) = M_m = Y_m(K_1, \dots, K_m)$, the $m$-th
cumulant identity $h_m = K_m$, and the explicit divisor-sum formulas for the expectation
$E(X) = \sum_{n = 1}^\infty d(n) q^n$ and variance
$\mathrm{Var}(X) = \sum_{n = 1}^\infty \sigma(n) q^n$.

## Main declarations

- `uchimuraProb`, `uchimuraProb_def`, `uchimuraProb_pos`, `hasSum_uchimuraProb`, `uchimuraPMF`,
  `uchimuraPMF_apply`: Uchimura's heap probability masses
  $\mathrm{Pr}(X = n) = q^n (q^{n + 1}; q)_\infty$ and bundled `PMF ℕ`.
- `uchimuraPGF`, `uchimuraPGF_def`, `hasSum_uchimuraPGF`, `uchimuraPGF_eq`: probability generating
  function $G(x, q)$ and its infinite $q$-Pochhammer closed form.
- `tsum_uchimuraProb_moment_eq_uchimuraM`, `tsum_uchimuraProb_moment_eq_completeBellPoly`:
  all-order moment identities $E(X^m) = M_{m, 1}(q) = Y_m(K_{1, 1}(q), \dots, K_{m, 1}(q))$ for
  $m \ge 1$.
- `iteratedDeriv_log_uchimuraPGF_exp_zero`: $m$-th cumulant identity
  $\left.\frac{d^m}{dt^m} \log G(e^t, q)\right|_{t = 0} = K_{m, 1}(q)$ for $m \ge 1$.
- `tsum_uchimuraProb_expectation`, `tsum_uchimuraProb_variance`: expectation and variance in terms
  of divisor functions $d(n)$ and $\sigma(n)$.

## Source correspondence

Source paper: Agarwal--Bhoria--Eyyunni--Maji, `arXiv:2405.01877` (`main.tex`):
- `\label{random variable_Uchimura}` (`main.tex:577`): `uchimuraProb`, `uchimuraProb_def`,
  `uchimuraProb_pos`, `hasSum_uchimuraProb`, `uchimuraPMF`, `uchimuraPMF_apply`.
- `\label{Probability gen func}` (`main.tex:581`): `uchimuraPGF`, `uchimuraPGF_def`,
  `hasSum_uchimuraPGF`, `uchimuraPGF_eq`.
- Moments (`main.tex:585-590`): `tsum_uchimuraProb_moment_eq_uchimuraM`,
  `tsum_uchimuraProb_moment_eq_completeBellPoly`.
- `\label{expection_Uchimura}` (`main.tex:593`): `tsum_uchimuraProb_expectation`.
- `\label{mth cumulant_Uchimura}` (`main.tex:601`): `iteratedDeriv_log_uchimuraPGF_exp_zero`.
- `\label{Variance_Uchimura}` (`main.tex:606`): `tsum_uchimuraProb_variance`.
-/

@[expose] public section

namespace Papers.arxiv_2405_01877

open Finset Filter Topology

/-! ### Auxiliary bounds and real-to-complex coercion lemmas -/

section Helpers

private lemma norm_qPochhammerInf_pow_succ_le {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖TauCeti.qPochhammerInf (q ^ (n + 1)) q‖ ≤
      (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) := by
  have h1 : ‖1 - q ^ (n + 1)‖ ≤ 1 + ‖q‖ := by
    have hpow : ‖q ^ (n + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (Nat.succ_ne_zero n)
    exact (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one]; linarith)
  have h2 : ‖q‖ * ‖q ^ (n + 1)‖ / (1 - ‖q‖) ≤ ‖q‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg q)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le)) (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (q ^ (n + 1))).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))

private lemma ofReal_qPochhammerInf {a q : ℝ} (hq : ‖q‖ < 1) :
    ((TauCeti.qPochhammerInf a q : ℝ) : ℂ) = TauCeti.qPochhammerInf (a : ℂ) (q : ℂ) := by
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hq
  have h1 : Tendsto (fun m : ℕ ↦ ((TauCeti.qPochhammer a q m : ℝ) : ℂ))
      atTop (𝓝 ((TauCeti.qPochhammerInf a q : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (TauCeti.tendsto_qPochhammer hq a)
  have h2 : Tendsto (fun m : ℕ ↦ ((TauCeti.qPochhammer a q m : ℝ) : ℂ))
      atTop (𝓝 (TauCeti.qPochhammerInf (a : ℂ) (q : ℂ))) :=
    (TauCeti.tendsto_qPochhammer hqC (a : ℂ)).congr fun m ↦
      (TauCeti.map_qPochhammer Complex.ofRealHom a q m).symm
  exact tendsto_nhds_unique h1 h2

private lemma real_tsum_cast_eq_complex {f : ℕ → ℝ} (hf : Summable fun n : ℕ ↦ ‖f n‖) :
    ((∑' n : ℕ, f n : ℝ) : ℂ) = ∑' n : ℕ, (f n : ℂ) :=
  (Complex.ofRealCLM.hasSum hf.of_norm.hasSum).unique
    (Summable.of_norm (by simpa [Complex.norm_real] using hf)).hasSum

private lemma ofReal_tsum_sigma_eq_divisorK (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ((∑' n : ℕ, (ArithmeticFunction.sigma k (n + 1) : ℝ) * q ^ (n + 1) : ℝ) : ℂ) =
      divisorK (k + 1) 1 (q : ℂ) := by
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hmaj : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (k + 1) * q ^ (n + 1) :=
    (summable_pow_mul_geometric_of_norm_lt_one (k + 1) hqnorm).comp_injective Nat.succ_injective
  have hs_norm : Summable fun n : ℕ ↦
      ‖(ArithmeticFunction.sigma k (n + 1) : ℝ) * q ^ (n + 1)‖ := by
    refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hsig_nat : ArithmeticFunction.sigma k (n + 1) ≤ (n + 1) ^ (k + 1) := by
      rw [ArithmeticFunction.sigma_apply]
      calc (∑ d ∈ (n + 1).divisors, d ^ k)
          ≤ ∑ _d ∈ (n + 1).divisors, (n + 1) ^ k := Finset.sum_le_sum fun d hd ↦
            Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.succ_pos n) (Nat.dvd_of_mem_divisors hd)) k
        _ = (n + 1).divisors.card * (n + 1) ^ k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (n + 1) * (n + 1) ^ k := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self (n + 1))
        _ = (n + 1) ^ (k + 1) := by rw [pow_succ']
    have hsig_real : (ArithmeticFunction.sigma k (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (k + 1) := by
      exact_mod_cast hsig_nat
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _))]
    exact mul_le_mul_of_nonneg_right hsig_real (pow_nonneg hq0.le _)
  rw [real_tsum_cast_eq_complex hs_norm, divisorK_def]
  refine tsum_congr fun n ↦ ?_
  simp only [Nat.add_sub_cancel, weightedDivisorSum_one_right, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow]

end Helpers

/-! ### Uchimura's heap probability distribution and PGF -/

section UchimuraDistribution

/-- Uchimura's heap probability mass at $n \in \mathbb{N}$:
$\mathrm{Pr}(X = n) = q^n (q^{n + 1}; q)_\infty$. -/
noncomputable def uchimuraProb (q : ℝ) (n : ℕ) : ℝ :=
  q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q

/-- Definitional formula for `uchimuraProb`. -/
theorem uchimuraProb_def (q : ℝ) (n : ℕ) :
    uchimuraProb q n = q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q :=
  rfl

/-- Strict positivity of `uchimuraProb q n` for $0 < q < 1$. -/
theorem uchimuraProb_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    0 < uchimuraProb q n := by
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hanorm : ‖q ^ (n + 1)‖ < 1 := by
    rw [Real.norm_of_nonneg (pow_nonneg hq0.le _)]
    exact pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)
  have hsum := QCalculus.hasSum_inv_qPochhammer_mul_pow hqnorm hanorm
  have hle : (1 : ℝ) ≤ 1 / TauCeti.qPochhammerInf (q ^ (n + 1)) q := by
    have h0 := hsum.summable.le_tsum (0 : ℕ) fun k _ ↦
      div_nonneg (pow_nonneg (pow_nonneg hq0.le _) k)
        (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le k).le
    rw [hsum.tsum_eq] at h0; simpa using h0
  rw [uchimuraProb_def]
  exact mul_pos (pow_pos hq0 n) (one_div_pos.mp (lt_of_lt_of_le one_pos hle))

/-- Uchimura's probabilities sum to $1$ for $0 < q < 1$. -/
theorem hasSum_uchimuraProb {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum (uchimuraProb q) 1 := by
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have h := (QCalculus.hasSum_inv_qPochhammer_mul_pow hqnorm hqnorm).mul_left
    (TauCeti.qPochhammerInf q q)
  rw [mul_one_div_cancel (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqnorm hqnorm)] at h
  refine h.congr_fun fun n ↦ ?_
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm q n
  have hqqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hqnorm n
  rw [uchimuraProb_def, hfac, ← pow_succ' q n]; field_simp [hqqn]

/-- Uchimura's distribution on $\mathbb{N}$ packaged as a `PMF ℕ` for $0 < q < 1$. -/
noncomputable def uchimuraPMF (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (uchimuraProb q n), ENNReal.hasSum_coe.mpr <| NNReal.hasSum_coe.mp <| by
    simpa [Real.coe_toNNReal _ (uchimuraProb_pos hq0 hq1 _).le] using hasSum_uchimuraProb hq0 hq1⟩

/-- Evaluation of `uchimuraPMF` at $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem uchimuraPMF_apply (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    uchimuraPMF q hq0 hq1 n = ENNReal.ofReal (uchimuraProb q n) := rfl

/-- Probability generating function of Uchimura's heap distribution:
$G(x, q) = \sum_{n = 0}^\infty x^n q^n (q^{n + 1}; q)_\infty$. -/
noncomputable def uchimuraPGF (x q : ℂ) : ℂ :=
  ∑' n : ℕ, x ^ n * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q

/-- Definitional formula for `uchimuraPGF`. -/
theorem uchimuraPGF_def (x q : ℂ) :
    uchimuraPGF x q = ∑' n : ℕ, x ^ n * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q := rfl

/-- `HasSum` closed form for Uchimura's probability generating function: for $\lVert q \rVert < 1$
and $\lVert x q \rVert < 1$,
$\sum_{n = 0}^\infty x^n q^n (q^{n + 1}; q)_\infty = \frac{(q; q)_\infty}{(x q; q)_\infty}$. -/
theorem hasSum_uchimuraPGF {x q : ℂ} (hq : ‖q‖ < 1) (hxq : ‖x * q‖ < 1) :
    HasSum (fun n : ℕ ↦ x ^ n * q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q)
      (TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (x * q) q) := by
  have h := (QCalculus.hasSum_inv_qPochhammer_mul_pow hq hxq).mul_left (TauCeti.qPochhammerInf q q)
  rw [mul_one_div] at h
  refine h.congr_fun fun n ↦ ?_
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q n
  have hqqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  rw [hfac, ← pow_succ' q n, mul_pow]; field_simp [hqqn]

/-- Closed form of Uchimura's probability generating function: for $\lVert q \rVert < 1$ and
$\lVert x q \rVert < 1$, $G(x, q) = (q; q)_\infty / (x q; q)_\infty$. -/
theorem uchimuraPGF_eq {x q : ℂ} (hq : ‖q‖ < 1) (hxq : ‖x * q‖ < 1) :
    uchimuraPGF x q = TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf (x * q) q :=
  (hasSum_uchimuraPGF hq hxq).tsum_eq

/-! ### Moments, cumulants, expectation, and variance -/

private lemma summable_pow_mul_uchimuraProb (k : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ k * uchimuraProb q n := by
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hqC : ‖(q : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hqnorm
  let C : ℝ := (1 + ‖(q : ℂ)‖) * Real.exp (‖(q : ℂ)‖ / (1 - ‖(q : ℂ)‖))
  refine ((summable_pow_mul_geometric_of_norm_lt_one k hqnorm).mul_left C).of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k) (uchimuraProb_pos hq0 hq1 n).le)
    fun n ↦ ?_
  have hbd := norm_qPochhammerInf_pow_succ_le hqC n
  rw [← Complex.ofReal_pow, ← ofReal_qPochhammerInf hqnorm, Complex.norm_real] at hbd
  rw [uchimuraProb_def, mul_comm C]
  calc (n : ℝ) ^ k * (q ^ n * TauCeti.qPochhammerInf (q ^ (n + 1)) q)
      ≤ (n : ℝ) ^ k * (q ^ n * ‖TauCeti.qPochhammerInf (q ^ (n + 1)) q‖) := by
        gcongr; exact le_abs_self _
    _ ≤ (n : ℝ) ^ k * q ^ n * C := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hbd (by positivity)

/-- All-order moment identification $E(X^m) = M_{m, 1}(q)$: for every $m \ge 1$ and $0 < q < 1$,
the $m$-th moment of Uchimura's heap distribution equals $M_{m, 1}(q)$. -/
theorem tsum_uchimuraProb_moment_eq_uchimuraM {m : ℕ} (hm : 1 ≤ m)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ((∑' n : ℕ, (n : ℝ) ^ m * uchimuraProb q n : ℝ) : ℂ) = uchimuraM m 1 (q : ℂ) := by
  have hqnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hs_norm : Summable fun n : ℕ ↦ ‖(n : ℝ) ^ m * uchimuraProb q n‖ :=
    (summable_pow_mul_uchimuraProb m hq0 hq1).norm
  rw [real_tsum_cast_eq_complex hs_norm, uchimuraM_def]
  have hsC : Summable fun n : ℕ ↦ (((n : ℝ) ^ m * uchimuraProb q n : ℝ) : ℂ) :=
    Summable.of_norm (by simpa [Complex.norm_real] using hs_norm)
  rw [hsC.tsum_eq_zero_add]
  have hm0 : m ≠ 0 := by omega
  simp only [Nat.cast_zero, zero_pow hm0, zero_mul, Complex.ofReal_zero, zero_add]
  refine tsum_congr fun n ↦ ?_
  simp only [uchimuraProb_def, Complex.ofReal_mul, Complex.ofReal_pow,
    ofReal_qPochhammerInf hqnorm, one_pow, mul_one]
  push_cast
  ring

/-- Bell-polynomial formula for all moments of Uchimura's heap distribution:
for every $m \ge 1$ and $0 < q < 1$,
$$E(X^m) = Y_m\bigl(K_{1, 1}(q), \dots, K_{m, 1}(q)\bigr).$$ -/
theorem tsum_uchimuraProb_moment_eq_completeBellPoly {m : ℕ} (hm : 1 ≤ m)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ((∑' n : ℕ, (n : ℝ) ^ m * uchimuraProb q n : ℝ) : ℂ) =
      completeBellPoly m (fun j ↦ divisorK j 1 (q : ℂ)) := by
  have hqC : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  rw [tsum_uchimuraProb_moment_eq_uchimuraM hm hq0 hq1, uchimuraM_one_eq_completeBellPoly hm hqC]

private lemma exists_radius_norm_mul_exp_lt_one {q : ℂ} (hq : ‖q‖ < 1) :
    ∃ r > (0 : ℝ), ‖q‖ * Real.exp r < 1 := by
  let ρ₀ : ℝ := (1 + ‖q‖) / 2
  have hρ₀_pos : 0 < ρ₀ := by dsimp [ρ₀]; linarith [norm_nonneg q]
  have hρ₀_lt : ρ₀ < 1 := by dsimp [ρ₀]; linarith
  by_cases h0 : ‖q‖ = 0
  · exact ⟨1, one_pos, by rw [h0, zero_mul]; exact zero_lt_one⟩
  · have hpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hlog : 0 < Real.log (ρ₀ / ‖q‖) := Real.log_pos (by
      rw [one_lt_div hpos]; dsimp [ρ₀]; linarith)
    refine ⟨Real.log (ρ₀ / ‖q‖), hlog, ?_⟩
    rw [Real.exp_log (div_pos hρ₀_pos hpos), mul_div_cancel₀ ρ₀ hpos.ne']
    exact hρ₀_lt

/-- The $m$-th cumulant of Uchimura's heap distribution:
for every $m \ge 1$ and $q \in \mathbb{C}$ with $\lVert q \rVert < 1$,
$$\left.\frac{d^m}{dt^m} \log G(e^t, q)\right|_{t = 0} = K_{m, 1}(q).$$ -/
theorem iteratedDeriv_log_uchimuraPGF_exp_zero {m : ℕ} (hm : 1 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    iteratedDeriv m (fun t : ℂ ↦ Complex.log (uchimuraPGF (Complex.exp t) q)) 0 =
      divisorK m 1 q := by
  obtain ⟨r, hr_pos, hr_lt⟩ := exists_radius_norm_mul_exp_lt_one hq
  let F : ℕ → ℂ → ℂ := fun k t ↦
    (q ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * (1 - q ^ (k + 1)))) * Complex.exp ((k + 1 : ℂ) * t)
  let g : ℂ → ℂ := fun t ↦ ∑' k : ℕ, F k t
  have hpgf_ball : ∀ t ∈ Metric.ball (0 : ℂ) r,
      uchimuraPGF (Complex.exp t) q = TauCeti.qPochhammerInf q q * Complex.exp (g t) := by
    intro t ht
    have hqt : ‖Complex.exp t * q‖ < 1 := by
      rw [Metric.mem_ball, dist_zero_right] at ht
      rw [norm_mul, Complex.norm_exp, mul_comm]
      have hre : t.re ≤ r := (Complex.re_le_norm t).trans ht.le
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)).trans_lt hr_lt
    rw [uchimuraPGF_eq hq hqt, QCalculus.qPochhammerInf_eq_exp_neg_tsum hq hqt, div_eq_mul_inv,
      ← Complex.exp_neg, neg_neg]
    congr 2
    refine tsum_congr fun k ↦ ?_
    dsimp only [F]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast; ring
  have h0_eq : TauCeti.qPochhammerInf q q * Complex.exp (g 0) = 1 := by
    have h0 := hpgf_ball 0 (Metric.mem_ball_self hr_pos)
    rw [Complex.exp_zero, uchimuraPGF_eq hq (by simpa using hq), one_mul,
      div_self (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)] at h0
    exact h0.symm
  have hexp_ball : ∀ t ∈ Metric.ball (0 : ℂ) r,
      uchimuraPGF (Complex.exp t) q = Complex.exp (g t - g 0) := by
    intro t ht
    rw [hpgf_ball t ht, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
      eq_inv_of_mul_eq_one_left h0_eq, mul_comm]
  have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) (Metric.ball (0 : ℂ) r) := fun k ↦
    ((Complex.differentiable_exp.comp
      (differentiable_const _ |>.mul differentiable_id)).const_mul _).differentiableOn
  let ρ : ℝ := ‖q‖ * Real.exp r
  have hρ_norm : ‖ρ‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact hr_lt
  have hbound : ∀ p : ℕ, p ≤ m → ∃ u : ℕ → ℝ, Summable u ∧
      ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r, ‖iteratedDeriv p (F k) w‖ ≤ u k := by
    intro p _
    let C : ℝ := (1 - ‖q‖)⁻¹ * ‖q‖ * Real.exp r
    let u : ℕ → ℝ := fun k ↦ (C * (k + 1 : ℝ) ^ p) * ρ ^ k
    have hu : Summable u := by
      have hshift : Summable fun k : ℕ ↦ ((k + 1 : ℝ) ^ p) * ρ ^ (k + 1) :=
        ((summable_pow_mul_geometric_of_norm_lt_one p hρ_norm).comp_injective
          Nat.succ_injective).congr fun k ↦ by simp [Nat.cast_add, Nat.cast_one]
      by_cases hρ0 : ρ = 0
      · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
        rw [Finset.mem_singleton] at hk; simp [u, hρ0, zero_pow hk]
      · refine ((hshift.mul_right ρ⁻¹).mul_left C).congr fun k ↦ ?_
        dsimp [u]
        calc C * ((k + 1 : ℝ) ^ p * ρ ^ (k + 1) * ρ⁻¹)
            = C * (k + 1 : ℝ) ^ p * (ρ ^ k * (ρ * ρ⁻¹)) := by rw [pow_succ]; ring
          _ = C * (k + 1 : ℝ) ^ p * ρ ^ k := by rw [mul_inv_cancel₀ hρ0, mul_one]
    refine ⟨u, hu, fun k w hw ↦ ?_⟩
    have hderiv : iteratedDeriv p (F k) w =
        (q ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * (1 - q ^ (k + 1)))) *
          (k + 1 : ℂ) ^ p * Complex.exp ((k + 1 : ℂ) * w) := by
      have hfun : F k = fun z : ℂ ↦
          (q ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * (1 - q ^ (k + 1)))) *
            Complex.exp ((k + 1 : ℂ) * z) := rfl
      rw [hfun, iteratedDeriv_const_mul_exp_linear, mul_assoc]
    have h1q : 1 - ‖q‖ ≤ ((k + 1 : ℕ) : ℝ) * ‖1 - q ^ (k + 1)‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (k + 1))
      rw [norm_one, norm_pow] at hrev
      have hpow : ‖q‖ ^ (k + 1) ≤ ‖q‖ := by
        simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg q) hq.le (Nat.succ_pos k)
      simpa only [one_mul] using
        mul_le_mul (by exact_mod_cast Nat.succ_pos k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
          (by linarith : 1 - ‖q‖ ≤ ‖1 - q ^ (k + 1)‖) (sub_pos.mpr hq).le (by positivity)
    have hinv : (((k + 1 : ℝ)) * ‖1 - q ^ (k + 1)‖)⁻¹ ≤ (1 - ‖q‖)⁻¹ := by
      rw [← show ((k + 1 : ℕ) : ℝ) = (k + 1 : ℝ) by push_cast; rfl]
      exact inv_anti₀ (sub_pos.mpr hq) h1q
    have hexp_le : Real.exp (((k + 1 : ℂ) * w).re) ≤ Real.exp r * (Real.exp r) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [Metric.mem_ball, dist_zero_right] at hw
      calc ((k + 1 : ℂ) * w).re ≤ ‖(k + 1 : ℂ) * w‖ := Complex.re_le_norm _
        _ = (k + 1 : ℝ) * ‖w‖ := by
            rw [norm_mul, show ((k + 1 : ℂ)) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ (k + 1 : ℝ) * r := mul_le_mul_of_nonneg_left hw.le (by positivity)
        _ = r + (k : ℝ) * r := by ring
    have hk_norm : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
      rw [show (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hk_nat_norm : ‖((k + 1 : ℕ) : ℂ)‖ = (k + 1 : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hk_norm
    rw [hderiv, norm_mul, norm_mul, norm_div, norm_pow, norm_mul, norm_pow,
      hk_nat_norm, hk_norm, Complex.norm_exp, div_eq_mul_inv, pow_succ' ‖q‖ k]
    calc ‖q‖ * ‖q‖ ^ k * ((k + 1 : ℝ) * ‖1 - q ^ (k + 1)‖)⁻¹ * (k + 1 : ℝ) ^ p *
          Real.exp (((k + 1 : ℂ) * w).re)
        ≤ (‖q‖ * ‖q‖ ^ k * (1 - ‖q‖)⁻¹) * (k + 1 : ℝ) ^ p * (Real.exp r * (Real.exp r) ^ k) := by
          gcongr
      _ = u k := by dsimp [u, C, ρ]; rw [mul_pow]; ring
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) r) := by
    obtain ⟨u, hu, hle⟩ := hbound 0 (Nat.zero_le m)
    exact Complex.differentiableOn_tsum_of_summable_norm hu hF_diff Metric.isOpen_ball
      fun k w hw ↦ by simpa using hle k w hw
  have hg_cont : ContinuousAt (fun t : ℂ ↦ (g t - g 0).im) 0 :=
    Complex.continuous_im.continuousAt.comp
      ((hg_diff.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).sub continuousAt_const)
  have him_nhds : ∀ᶠ t in 𝓝 (0 : ℂ), (g t - g 0).im ∈ Set.Ioo (-Real.pi) Real.pi :=
    hg_cont.eventually (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
  have hlog_eq : (fun t : ℂ ↦ Complex.log (uchimuraPGF (Complex.exp t) q)) =ᶠ[𝓝 (0 : ℂ)]
      fun t : ℂ ↦ (-g 0) + g t := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos), him_nhds]
      with t ht him
    rw [hexp_ball t ht, Complex.log_exp him.1 him.2.le]
    ring
  rw [hlog_eq.iteratedDeriv_eq m, iteratedDeriv_const_add (by omega : 0 < m)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hs := iteratedDeriv_tsum_of_summable_norm Metric.isOpen_ball hF_diff (d + 1) hbound 0
    (Metric.mem_ball_self hr_pos)
  rw [← hs.tsum_eq, ← divisorS_eq_divisorK d hq (by simpa using hq), divisorS_def]
  refine tsum_congr fun k ↦ ?_
  have hfun : F k = fun z : ℂ ↦
      (q ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * (1 - q ^ (k + 1)))) *
        Complex.exp ((k + 1 : ℂ) * z) := rfl
  rw [hfun, iteratedDeriv_const_mul_exp_linear, mul_zero, Complex.exp_zero, mul_one]
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [pow_succ ((k + 1 : ℂ)) d, one_pow, mul_one]
  push_cast
  field_simp [hk1]

/-- Expectation of Uchimura's heap distribution: for $0 < q < 1$,
$\sum_{n = 0}^\infty n q^n (q^{n + 1}; q)_\infty = \sum_{n = 1}^\infty d(n) q^n$. -/
theorem tsum_uchimuraProb_expectation {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' n : ℕ, (n : ℝ) * uchimuraProb q n) =
      ∑' n : ℕ, ((n + 1).divisors.card : ℝ) * q ^ (n + 1) := by
  have hm1 := tsum_uchimuraProb_moment_eq_completeBellPoly (m := 1) le_rfl hq0 hq1
  simp only [pow_one, completeBellPoly_one] at hm1
  have hdiv := ofReal_tsum_sigma_eq_divisorK 0 hq0 hq1
  simp only [ArithmeticFunction.sigma_zero_apply] at hdiv
  exact Complex.ofReal_injective (hm1.trans hdiv.symm)

/-- Variance of Uchimura's heap distribution: for $0 < q < 1$,
$\mathrm{Var}(X) = \sum_{n = 1}^\infty \sigma(n) q^n$. -/
theorem tsum_uchimuraProb_variance {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' n : ℕ, ((n : ℝ) - ∑' k : ℕ, (k : ℝ) * uchimuraProb q k) ^ 2 * uchimuraProb q n) =
      ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℝ) * q ^ (n + 1) := by
  have hs0 : Summable (uchimuraProb q) := (hasSum_uchimuraProb hq0 hq1).summable
  have hs1 : Summable fun n : ℕ ↦ (n : ℝ) * uchimuraProb q n := by
    simpa only [pow_one] using summable_pow_mul_uchimuraProb 1 hq0 hq1
  have hs2 := summable_pow_mul_uchimuraProb 2 hq0 hq1
  set E : ℝ := ∑' n : ℕ, (n : ℝ) * uchimuraProb q n
  have hvar : (∑' n : ℕ, ((n : ℝ) - E) ^ 2 * uchimuraProb q n) =
      (∑' n : ℕ, (n : ℝ) ^ 2 * uchimuraProb q n) - E ^ 2 := by
    have hsplit : (fun n : ℕ ↦ ((n : ℝ) - E) ^ 2 * uchimuraProb q n) =
        fun n : ℕ ↦ (n : ℝ) ^ 2 * uchimuraProb q n - 2 * E * ((n : ℝ) * uchimuraProb q n) +
          E ^ 2 * uchimuraProb q n := by ext n; ring
    rw [hsplit, (hs2.sub (hs1.mul_left (2 * E))).tsum_add (hs0.mul_left (E ^ 2)),
      hs2.tsum_sub (hs1.mul_left (2 * E)), tsum_mul_left, tsum_mul_left,
      (hasSum_uchimuraProb hq0 hq1).tsum_eq]
    change (∑' n : ℕ, (n : ℝ) ^ 2 * uchimuraProb q n) - 2 * E * E + E ^ 2 * 1 = _
    ring
  rw [hvar]
  have hm1 := tsum_uchimuraProb_moment_eq_completeBellPoly (m := 1) le_rfl hq0 hq1
  simp only [pow_one, completeBellPoly_one] at hm1
  have hm2 := tsum_uchimuraProb_moment_eq_completeBellPoly (m := 2) (by decide) hq0 hq1
  rw [completeBellPoly_two] at hm2
  have hdiv2 := ofReal_tsum_sigma_eq_divisorK 1 hq0 hq1
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, Complex.ofReal_pow, hm2, hm1, hdiv2]
  ring

end UchimuraDistribution

end Papers.arxiv_2405_01877
