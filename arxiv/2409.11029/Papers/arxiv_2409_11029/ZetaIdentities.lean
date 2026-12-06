module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asghar Qadir, Aamina Jamshaid, "New
   identities for the family of Zeta function by using distributional representations",
   arXiv:2409.11029v1, https://arxiv.org/abs/2409.11029v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.ComplexHurwitz
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Papers.arxiv_2409_11029.FourierDistributions

import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel

/-!
# Negative-Integer Zeta Series Identities (Theorems I–VI)

This module formalizes Section 4 (Theorems I–VI, Eqs. (35)–(48)) of Asghar Qadir and Aamina
Jamshaid, *New identities for the family of Zeta function by using distributional representations*
(`arXiv:2409.11029v1`), together with rigorous Bernoulli generating-function proofs and compiling
counterexamples documenting the constant-term and regularization discrepancies in Theorems I–IV
and VI.

## Main declarations

- `Papers.arxiv_2409_11029.hasSum_bernoulli_one_pow_div_factorial`,
  `Papers.arxiv_2409_11029.hasSum_bernoulli_two_pow_div_factorial`,
  `Papers.arxiv_2409_11029.hasSum_aeval_bernoulli_neg_one_pow_div_factorial`: Bernoulli
  exponential generating series evaluations at $z = 1$, $z = 2$, and $z = -1$ via
  `Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial`.
- `Papers.arxiv_2409_11029.complexHurwitzZeta_zero_eq`,
  `Papers.arxiv_2409_11029.complexHurwitzZeta_neg_nat_eq_bernoulli`,
  `Papers.arxiv_2409_11029.hurwitzZeta_zero_eq`,
  `Papers.arxiv_2409_11029.hurwitzZeta_neg_nat_eq_bernoulli`: values of the Hurwitz zeta
  function at all non-positive integers $-m$ ($m \in \mathbb{N}$, including $m = 0$).
- `Papers.arxiv_2409_11029.theorem_I_repaired`,
  `Papers.arxiv_2409_11029.theorem_I_tsum_repaired`,
  `Papers.arxiv_2409_11029.theorem_I_source_discrepancy`: Theorem I (Eq. (35)) and its $-1$
  constant-term repair $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m) = \frac{1}{e-1} - 1$.
- `Papers.arxiv_2409_11029.theorem_II_repaired`,
  `Papers.arxiv_2409_11029.theorem_II_source_discrepancy`: Theorem II (Eq. (38)) for the
  extended Riemann zeta function $\zeta_b(-m) = 0$ ($b > 0$).
- `Papers.arxiv_2409_11029.theorem_III_repaired`,
  `Papers.arxiv_2409_11029.theorem_III_tsum_repaired`,
  `Papers.arxiv_2409_11029.theorem_III_source_discrepancy` (together with `_Ioc` specializations):
  Theorem III (Eq. (42)) and its $-1$ constant-term repair
  $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m, q) = \frac{e^{1-q}}{e-1} - 1$ for
  $\mathrm{Re}(q) > 0$.
- `Papers.arxiv_2409_11029.theorem_IV_repaired`,
  `Papers.arxiv_2409_11029.theorem_IV_source_discrepancy`: Theorem IV (Eq. (46)) for the
  extended Hurwitz zeta function $\zeta_b(-m, a) = 0$ ($b > 0$, $\mathrm{Re}(a) > 0$).
- `Papers.arxiv_2409_11029.theorem_V`, `Papers.arxiv_2409_11029.theorem_V_tsum`: Theorem V
  (Eq. (47)) $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\eta(-m) = \frac{1}{e+1}$, which holds verbatim.
- `Papers.arxiv_2409_11029.theorem_VI_paper_def_repaired`,
  `Papers.arxiv_2409_11029.theorem_VI_standard_lambda_repaired`,
  `Papers.arxiv_2409_11029.theorem_VI_paper_def_discrepancy`,
  `Papers.arxiv_2409_11029.theorem_VI_standard_lambda_discrepancy`: Theorem VI (Eq. (48)) for
  both the paper's $\Lambda(s) = 2\eta(s)$ and the standard Dirichlet
  $\lambda(s) = (1 - 2^{-s})\zeta(s)$.

## Source correspondence

- `main.tex` (`arXiv:2409.11029v1`, lines 316–335, Eq. (35)):
  `theorem_I_repaired`, `theorem_I_tsum_repaired`, `theorem_I_source_discrepancy`.
- `main.tex` (`arXiv:2409.11029v1`, lines 338–364, Eq. (38)):
  `theorem_II_repaired`, `theorem_II_source_discrepancy`.
- `main.tex` (`arXiv:2409.11029v1`, lines 366–390, Eq. (42)):
  `theorem_III_repaired`, `theorem_III_tsum_repaired`, `theorem_III_source_discrepancy`,
  `theorem_III_repaired_Ioc`, `theorem_III_tsum_repaired_Ioc`,
  `theorem_III_source_discrepancy_Ioc`.
- `main.tex` (`arXiv:2409.11029v1`, lines 393–397, Eq. (46)):
  `theorem_IV_repaired`, `theorem_IV_source_discrepancy`.
- `main.tex` (`arXiv:2409.11029v1`, lines 399–413, Eq. (47)):
  `theorem_V`, `theorem_V_tsum`.
- `main.tex` (`arXiv:2409.11029v1`, lines 414–419, Eq. (48)):
  `theorem_VI_paper_def_repaired`, `theorem_VI_standard_lambda_repaired`,
  `theorem_VI_paper_def_discrepancy`, `theorem_VI_standard_lambda_discrepancy`.

## Formalization Notes

- **Theorem I (Eq. (35))**: States $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m) = \frac{1}{e-1}$.
  Because $\zeta(0) = -1/2$ whereas $-B_1/1 = +1/2$ (and $(1 - e^{-t})^{-1} = \sum_{n=0}^\infty
  e^{-nt}$ includes an $n = 0$ term), the true sum is $\frac{1}{e-1} - 1 = \frac{2-e}{e-1}$.
- **Theorem II (Eq. (38))**: States $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta_b(-m) =
  2\pi \frac{e^{-b}}{e-1}$. For $b > 0$, $\zeta_b(-m) = 0$ for every $m \in \mathbb{N}$ since
  $1/\Gamma(-m) = 0$ while the integral converges for all $s \in \mathbb{C}$, so the sum is $0$.
- **Theorem III (Eq. (42))**: States $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m, q) =
  \frac{e^{1-q}}{e-1}$. Since $\zeta(-m, q) = -B_{m+1}(q)/(m+1)$ for all $m \ge 0$ and
  $\mathrm{Re}(q) > 0$, and $\sum_{k=0}^\infty B_k(q)(-1)^k/k! = \frac{e^{1-q}}{e-1}$ starts at
  $k = 0$ with $B_0(q) = 1$, the true sum is $\frac{e^{1-q}}{e-1} - 1$.
- **Theorem IV (Eq. (46))**: States $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta_b(-m, q) =
  \frac{e^{1-(q+b)}}{e-1}$. For $b > 0$ and $\mathrm{Re}(q) > 0$, $\zeta_b(-m, q) = 0$ for every
  $m \in \mathbb{N}$, so the sum is $0$.
- **Theorem VI (Eq. (48))**: States $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\Lambda(-m) =
  \frac{e}{e^2-1}$. Under Eq. (14)'s definition $\Lambda(s) = 2(1 - 2^{1-s})\zeta(s) = 2\eta(s)$,
  the true sum is $\frac{2}{e+1} = \frac{2(e-1)}{e^2-1}$; under the standard Dirichlet lambda
  function $\lambda(s) = (1 - 2^{-s})\zeta(s)$, the true sum is $\frac{e}{e^2-1} - \frac{1}{2}$.
-/

public section

namespace Papers.arxiv_2409_11029

open Complex Filter MeasureTheory Set Topology
open PaperLib.DirichletEta (dirichletEta)
open DirichletLambda (dirichletLambda)
open scoped Nat Real

/-! ### Bernoulli Exponential Generating Series Evaluations -/

private lemma one_lt_two_mul_pi : (1 : ℝ) < 2 * Real.pi := by
  linarith [Real.two_le_pi]

private lemma two_lt_two_mul_pi : (2 : ℝ) < 2 * Real.pi := by
  linarith [Real.two_le_pi]

/-- Exponential generating series of the Bernoulli polynomials at $z = -1$:
$\sum_{k=0}^\infty B_k(q) \frac{(-1)^k}{k!} = \frac{e^{1-q}}{e - 1}$. -/
theorem hasSum_aeval_bernoulli_neg_one_pow_div_factorial (q : ℂ) :
    HasSum
      (fun k : ℕ ↦
        Polynomial.aeval q (Polynomial.bernoulli k) * (-1 : ℂ) ^ k / (k.factorial : ℂ))
      (Complex.exp (1 - q) / (Complex.exp 1 - 1)) := by
  have hz : ‖(-1 : ℂ)‖ < 2 * Real.pi := by
    simpa using one_lt_two_mul_pi
  have h := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial q hz
  have hker : Bernoulli.bernoulliGenKernel q (-1) =
      Complex.exp (1 - q) / (Complex.exp 1 - 1) := by
    rw [Bernoulli.bernoulliGenKernel_of_ne_zero q (by norm_num)]
    have hexp_ne : Complex.exp (1 : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hne' : 1 - Complex.exp (1 : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      rw [sub_re, one_re, zero_re, ← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hne'' : -1 + Complex.exp (1 : ℂ) ≠ 0 := by
      intro h0
      apply hne'
      linear_combination -h0
    have hexp_q : Complex.exp (-q) * Complex.exp q = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [Complex.exp_neg (1 : ℂ), Complex.exp_sub, inv_eq_one_div]
    field_simp [hexp_ne, hne', hne'']
    rw [hexp_q]
    have hmul : (-1 + Complex.exp (1 : ℂ)) * (-1 + Complex.exp (1 : ℂ))⁻¹ = 1 :=
      mul_inv_cancel₀ hne''
    linear_combination hmul
  rwa [hker] at h

/-- Exponential generating series of the Bernoulli numbers at $z = 1$:
$\sum_{k=0}^\infty B_k \frac{1}{k!} = \frac{1}{e - 1}$. -/
theorem hasSum_bernoulli_one_pow_div_factorial :
    HasSum (fun k : ℕ ↦ (bernoulli k : ℂ) / (k.factorial : ℂ))
      (1 / (Complex.exp 1 - 1)) := by
  have hz : ‖(1 : ℂ)‖ < 2 * Real.pi := by
    simpa using one_lt_two_mul_pi
  have h := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial 0 hz
  have hker : Bernoulli.bernoulliGenKernel 0 1 = 1 / (Complex.exp 1 - 1) := by
    rw [Bernoulli.bernoulliGenKernel_of_ne_zero 0 one_ne_zero]
    simp
  rw [hker] at h
  refine h.congr_fun fun k ↦ ?_
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.eval_zero_map,
    Polynomial.bernoulli_eval_zero]
  simp

/-- Exponential generating series of the Bernoulli numbers at $z = 2$:
$\sum_{k=0}^\infty B_k \frac{2^k}{k!} = \frac{2}{e^2 - 1}$. -/
theorem hasSum_bernoulli_two_pow_div_factorial :
    HasSum (fun k : ℕ ↦ (bernoulli k : ℂ) * (2 : ℂ) ^ k / (k.factorial : ℂ))
      (2 / (Complex.exp 2 - 1)) := by
  have hz : ‖(2 : ℂ)‖ < 2 * Real.pi := by
    simpa using two_lt_two_mul_pi
  have h := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial 0 hz
  have hker : Bernoulli.bernoulliGenKernel 0 2 = 2 / (Complex.exp 2 - 1) := by
    rw [Bernoulli.bernoulliGenKernel_of_ne_zero 0 two_ne_zero]
    simp
  rw [hker] at h
  refine h.congr_fun fun k ↦ ?_
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.eval_zero_map,
    Polynomial.bernoulli_eval_zero]
  simp

/-! ### Hurwitz Zeta Values at Non-Positive Integers -/

/-- Value of the complex-shift Hurwitz zeta function at $s = 0$ for all $q \in \mathbb{C}$:
$\zeta(0, q) = \frac{1}{2} - q$. -/
theorem complexHurwitzZeta_zero_eq (q : ℂ) :
    HurwitzZeta.complexHurwitzZeta 0 q = 1 / 2 - q :=
  HurwitzZeta.complexHurwitzZeta_zero_left q

/-- Unified value of the complex-shift Hurwitz zeta function at all non-positive integers $-m$
($m \in \mathbb{N}$, including $m = 0$) for all $q \in \mathbb{C}$:
$\zeta(-m, q) = -\frac{B_{m+1}(q)}{m + 1}$. -/
theorem complexHurwitzZeta_neg_nat_eq_bernoulli (q : ℂ) (m : ℕ) :
    HurwitzZeta.complexHurwitzZeta (-(m : ℂ)) q =
      -(Polynomial.aeval q (Polynomial.bernoulli (m + 1))) / ((m + 1 : ℕ) : ℂ) := by
  rw [HurwitzZeta.complexHurwitzZeta_neg_nat m q, Polynomial.aeval_def, Polynomial.eval_map]
  push_cast
  ring

/-- Value of Mathlib's `UnitAddCircle` Hurwitz zeta function at $s = 0$ for $q \in (0, 1]$:
$\zeta(0, q) = \frac{1}{2} - q$. -/
theorem hurwitzZeta_zero_eq {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZeta (q : UnitAddCircle) 0 = 1 / 2 - (q : ℂ) :=
  HurwitzZeta.hurwitzZeta_zero_of_mem_Ioc hq

/-- Unified value of Mathlib's `UnitAddCircle` Hurwitz zeta function at all non-positive integers
$-m$ ($m \in \mathbb{N}$, including $m = 0$) for $q \in (0, 1]$:
$\zeta(-m, q) = -\frac{B_{m+1}(q)}{m + 1}$. -/
theorem hurwitzZeta_neg_nat_eq_bernoulli {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) (m : ℕ) :
    HurwitzZeta.hurwitzZeta (q : UnitAddCircle) (-(m : ℂ)) =
      -(Polynomial.aeval (q : ℂ) (Polynomial.bernoulli (m + 1))) / ((m + 1 : ℕ) : ℂ) := by
  rw [HurwitzZeta.hurwitzZeta_neg_nat_of_mem_Ioc m hq, Polynomial.aeval_def, Polynomial.eval_map]
  push_cast
  ring

/-! ### Theorems I–VI of Section 4 (`arXiv:2409.11029v1`, Eqs. (35)–(48)) -/

/-- **Repaired Theorem I** (`arXiv:2409.11029v1`, Eq. (35)):
$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m) = \frac{1}{e - 1} - 1 = \frac{2 - e}{e - 1}$. -/
theorem theorem_I_repaired :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * riemannZeta (-(m : ℂ)))
      (1 / (Complex.exp 1 - 1) - 1) := by
  have hshift :
      HasSum (fun m : ℕ ↦ (bernoulli (m + 1) : ℂ) / ((m + 1).factorial : ℂ))
        (1 / (Complex.exp 1 - 1) - 1) := by
    rw [hasSum_nat_add_iff 1 (f := fun k : ℕ ↦ (bernoulli k : ℂ) / (k.factorial : ℂ))]
    convert hasSum_bernoulli_one_pow_div_factorial using 1
    simp
  refine hshift.congr_fun fun m ↦ ?_
  have hfac : ((m + 1).factorial : ℂ) = ((m : ℂ) + 1) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [riemannZeta_neg_nat_eq_bernoulli m, hfac]
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℂ) ^ m / (m.factorial : ℂ) *
        ((-1 : ℂ) ^ m * (bernoulli (m + 1) : ℂ) / ((m : ℂ) + 1))
      = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (bernoulli (m + 1) : ℂ) /
          (((m : ℂ) + 1) * (m.factorial : ℂ)) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
    _ = (bernoulli (m + 1) : ℂ) / (((m : ℂ) + 1) * (m.factorial : ℂ)) := by rw [hsign, one_mul]

/-- `tsum` form of Repaired Theorem I (`arXiv:2409.11029v1`, Eq. (35)). -/
theorem theorem_I_tsum_repaired :
    (∑' m : ℕ, (-1 : ℂ) ^ m / (m.factorial : ℂ) * riemannZeta (-(m : ℂ))) =
      1 / (Complex.exp 1 - 1) - 1 :=
  theorem_I_repaired.tsum_eq

/-- Counterexample showing that the literal RHS $1 / (e - 1)$ stated in Theorem I (Eq. (35))
omits the $-1$ constant-term offset coming from $\zeta(0) = -1/2 \ne -B_1/1$. -/
theorem theorem_I_source_discrepancy :
    (∑' m : ℕ, (-1 : ℂ) ^ m / (m.factorial : ℂ) * riemannZeta (-(m : ℂ))) ≠
      1 / (Complex.exp 1 - 1) := by
  rw [theorem_I_tsum_repaired]
  norm_num

/-- **Repaired Theorem II** (`arXiv:2409.11029v1`, Eq. (38)): for every $b > 0$,
$\zeta_b(-m) = 0$ for all $m \in \mathbb{N}$ (since the defining integral converges while
$1/\Gamma(-m) = 0$), so $\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta_b(-m) = 0$. -/
theorem theorem_II_repaired {b : ℝ} (hb : 0 < b) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * extendedRiemannZeta b (-(m : ℂ)))
      0 := by
  have hzero :
      (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * extendedRiemannZeta b (-(m : ℂ))) =
        fun _ ↦ 0 := by
    ext m
    simp [extendedRiemannZeta_neg_nat hb]
  rw [hzero]
  exact hasSum_zero

/-- Counterexample showing that for every $b > 0$, the sum in Theorem II (Eq. (38)) is
$0$ rather than $2\pi \frac{e^{-b}}{e - 1}$. -/
theorem theorem_II_source_discrepancy {b : ℝ} (hb : 0 < b) :
    (∑' m : ℕ, (-1 : ℂ) ^ m / (m.factorial : ℂ) * extendedRiemannZeta b (-(m : ℂ))) ≠
      2 * (Real.pi : ℂ) * Complex.exp (-(b : ℂ)) / (Complex.exp 1 - 1) := by
  rw [(theorem_II_repaired hb).tsum_eq]
  symm
  refine div_ne_zero ?_ ?_
  · refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.exp_ne_zero _)
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  · intro h
    have h1 : Complex.exp 1 = 1 := sub_eq_zero.mp h
    have hre := congrArg Complex.re h1
    rw [← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
    simp at hre

/-- **Repaired Theorem III** (`arXiv:2409.11029v1`, Eq. (42)): for every $q \in \mathbb{C}$
with $\mathrm{Re}(q) > 0$,
$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta(-m, q) = \frac{e^{1-q}}{e - 1} - 1$. -/
theorem theorem_III_repaired {q : ℂ} (_hq : 0 < q.re) :
    HasSum
      (fun m : ℕ ↦
        (-1 : ℂ) ^ m / (m.factorial : ℂ) * HurwitzZeta.complexHurwitzZeta (-(m : ℂ)) q)
      (Complex.exp (1 - q) / (Complex.exp 1 - 1) - 1) := by
  have hshift :
      HasSum
        (fun m : ℕ ↦
          Polynomial.aeval q (Polynomial.bernoulli (m + 1)) *
            (-1 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ))
        (Complex.exp (1 - q) / (Complex.exp 1 - 1) - 1) := by
    rw [hasSum_nat_add_iff 1
      (f := fun k : ℕ ↦
        Polynomial.aeval q (Polynomial.bernoulli k) * (-1 : ℂ) ^ k / (k.factorial : ℂ))]
    convert hasSum_aeval_bernoulli_neg_one_pow_div_factorial q using 1
    simp
  refine hshift.congr_fun fun m ↦ ?_
  rw [complexHurwitzZeta_neg_nat_eq_bernoulli q m, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  ring

/-- `tsum` form of Repaired Theorem III (`arXiv:2409.11029v1`, Eq. (42)) on
$\mathrm{Re}(q) > 0$. -/
theorem theorem_III_tsum_repaired {q : ℂ} (hq : 0 < q.re) :
    (∑' m : ℕ,
      (-1 : ℂ) ^ m / (m.factorial : ℂ) * HurwitzZeta.complexHurwitzZeta (-(m : ℂ)) q) =
      Complex.exp (1 - q) / (Complex.exp 1 - 1) - 1 :=
  (theorem_III_repaired hq).tsum_eq

/-- Counterexample showing that for every $q \in \mathbb{C}$ with $\mathrm{Re}(q) > 0$, the
literal RHS $e^{1-q} / (e - 1)$ stated in Theorem III (Eq. (42)) omits the $-1$ constant-term
offset from $B_0(q) = 1$. -/
theorem theorem_III_source_discrepancy {q : ℂ} (hq : 0 < q.re) :
    (∑' m : ℕ,
      (-1 : ℂ) ^ m / (m.factorial : ℂ) * HurwitzZeta.complexHurwitzZeta (-(m : ℂ)) q) ≠
      Complex.exp (1 - q) / (Complex.exp 1 - 1) := by
  rw [theorem_III_tsum_repaired hq]
  norm_num

/-- Specialization of `theorem_III_repaired` to Mathlib's `UnitAddCircle` Hurwitz zeta on
$q \in (0, 1]$ (`arXiv:2409.11029v1`, Eq. (42)). -/
theorem theorem_III_repaired_Ioc {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    HasSum
      (fun m : ℕ ↦
        (-1 : ℂ) ^ m / (m.factorial : ℂ) * HurwitzZeta.hurwitzZeta (q : UnitAddCircle) (-(m : ℂ)))
      (Complex.exp (1 - (q : ℂ)) / (Complex.exp 1 - 1) - 1) := by
  refine (theorem_III_repaired (q := (q : ℂ)) (by simpa using hq.1)).congr_fun fun m ↦ ?_
  have hm1 : (-(m : ℂ)) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  rw [HurwitzZeta.complexHurwitzZeta_ofReal_eq_hurwitzZeta hq hm1]

/-- `tsum` form of `theorem_III_repaired_Ioc` for Mathlib's `HurwitzZeta.hurwitzZeta` on
$q \in (0, 1]$. -/
theorem theorem_III_tsum_repaired_Ioc {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    (∑' m : ℕ,
      (-1 : ℂ) ^ m / (m.factorial : ℂ) * HurwitzZeta.hurwitzZeta (q : UnitAddCircle) (-(m : ℂ))) =
      Complex.exp (1 - (q : ℂ)) / (Complex.exp 1 - 1) - 1 :=
  (theorem_III_repaired_Ioc hq).tsum_eq

/-- Counterexample specialization of `theorem_III_source_discrepancy` to Mathlib's
`HurwitzZeta.hurwitzZeta` on $q \in (0, 1]$. -/
theorem theorem_III_source_discrepancy_Ioc {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    (∑' m : ℕ,
      (-1 : ℂ) ^ m / (m.factorial : ℂ) * HurwitzZeta.hurwitzZeta (q : UnitAddCircle) (-(m : ℂ))) ≠
      Complex.exp (1 - (q : ℂ)) / (Complex.exp 1 - 1) := by
  rw [theorem_III_tsum_repaired_Ioc hq]
  norm_num

/-- **Repaired Theorem IV** (`arXiv:2409.11029v1`, Eq. (46)): for every $b > 0$ and
$a \in \mathbb{C}$ with $\mathrm{Re}(a) > 0$, $\zeta_b(-m, a) = 0$ for all $m \in \mathbb{N}$
(since the defining integral converges while $1/\Gamma(-m) = 0$), so
$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\zeta_b(-m, a) = 0$. -/
theorem theorem_IV_repaired {b : ℝ} (hb : 0 < b) {a : ℂ} (ha : 0 < a.re) :
    HasSum
      (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * extendedHurwitzZeta b (-(m : ℂ)) a)
      0 := by
  have hzero :
      (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * extendedHurwitzZeta b (-(m : ℂ)) a) =
        fun _ ↦ 0 := by
    ext m
    simp [extendedHurwitzZeta_neg_nat hb m ha]
  rw [hzero]
  exact hasSum_zero

/-- Counterexample showing that for every $b > 0$ and $q \in \mathbb{C}$ with $\mathrm{Re}(q) > 0$,
the sum in Theorem IV (Eq. (46)) is $0$ rather than $e^{1 - (q + b)} / (e - 1)$. -/
theorem theorem_IV_source_discrepancy {b : ℝ} (hb : 0 < b) {q : ℂ} (hq : 0 < q.re) :
    (∑' m : ℕ,
      (-1 : ℂ) ^ m / (m.factorial : ℂ) * extendedHurwitzZeta b (-(m : ℂ)) q) ≠
      Complex.exp (1 - (q + (b : ℂ))) / (Complex.exp 1 - 1) := by
  rw [(theorem_IV_repaired hb hq).tsum_eq]
  symm
  refine div_ne_zero (Complex.exp_ne_zero _) ?_
  intro h
  have h1 : Complex.exp 1 = 1 := sub_eq_zero.mp h
  have hre := congrArg Complex.re h1
  rw [← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
  simp at hre

private lemma exp_two_eq_exp_one_sq : Complex.exp 2 = Complex.exp 1 ^ 2 := by
  rw [← Complex.exp_nat_mul]
  norm_num

private lemma exp_one_sub_one_ne_zero : Complex.exp 1 - 1 ≠ 0 := by
  intro h
  have h1' : Complex.exp 1 = 1 := sub_eq_zero.mp h
  have hre := congrArg Complex.re h1'
  rw [← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
  simp at hre

private lemma exp_one_add_one_ne_zero : Complex.exp 1 + 1 ≠ 0 := by
  intro h
  have h1' : Complex.exp 1 = -1 := eq_neg_of_add_eq_zero_left h
  have hre := congrArg Complex.re h1'
  rw [← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
  simp at hre
  linarith [Real.exp_pos (1 : ℝ)]

private lemma exp_one_sq_sub_one_ne_zero : Complex.exp 1 ^ 2 - 1 ≠ 0 := by
  intro h
  apply mul_ne_zero exp_one_sub_one_ne_zero exp_one_add_one_ne_zero
  linear_combination h

/-- **Theorem V** (`arXiv:2409.11029v1`, Eq. (47)): for the Dirichlet eta function
$\eta(s) = (1 - 2^{1-s})\zeta(s)$,
$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\eta(-m) = \frac{1}{e + 1}$.
This identity holds verbatim because the $-1$ constant-term offsets from $\zeta$ and
$-2^{1-s}\zeta$ cancel. -/
theorem theorem_V :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * dirichletEta (-(m : ℂ)))
      (1 / (Complex.exp 1 + 1)) := by
  have h1 := theorem_I_repaired
  have h2_shift :
      HasSum (fun m : ℕ ↦ (bernoulli (m + 1) : ℂ) * (2 : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ))
        (2 / (Complex.exp 2 - 1) - 1) := by
    rw [hasSum_nat_add_iff 1
      (f := fun k : ℕ ↦ (bernoulli k : ℂ) * (2 : ℂ) ^ k / (k.factorial : ℂ))]
    convert hasSum_bernoulli_two_pow_div_factorial using 1
    simp
  have hsub := h1.sub h2_shift
  have hval :
      (1 / (Complex.exp 1 - 1) - 1) - (2 / (Complex.exp 2 - 1) - 1) =
        1 / (Complex.exp 1 + 1) := by
    rw [exp_two_eq_exp_one_sq]
    field_simp [exp_one_sub_one_ne_zero, exp_one_add_one_ne_zero, exp_one_sq_sub_one_ne_zero]
    ring
  rw [hval] at hsub
  refine hsub.congr_fun fun m ↦ ?_
  have hfac : ((m + 1).factorial : ℂ) = ((m : ℂ) + 1) * (m.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hne_one : (-(m : ℂ)) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  rw [dirichletEta_eq_of_ne_one hne_one, riemannZeta_neg_nat_eq_bernoulli m, hfac,
    sub_neg_eq_add, add_comm (1 : ℂ), Complex.cpow_add _ _ two_ne_zero,
    Complex.cpow_one, Complex.cpow_natCast, pow_succ]
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : ℂ) ^ m / (m.factorial : ℂ) *
        ((1 - (2 : ℂ) ^ m * 2) *
          ((-1 : ℂ) ^ m * (bernoulli (m + 1) : ℂ) / ((m : ℂ) + 1)))
      = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (1 - (2 : ℂ) ^ m * 2) * (bernoulli (m + 1) : ℂ) /
          (((m : ℂ) + 1) * (m.factorial : ℂ)) := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
    _ = (bernoulli (m + 1) : ℂ) / (((m : ℂ) + 1) * (m.factorial : ℂ)) -
          (bernoulli (m + 1) : ℂ) * ((2 : ℂ) ^ m * 2) / (((m : ℂ) + 1) * (m.factorial : ℂ)) := by
        rw [hsign, one_mul]
        ring
    _ = (-1 : ℂ) ^ m / (m.factorial : ℂ) *
          ((-1 : ℂ) ^ m * (bernoulli (m + 1) : ℂ) / ((m : ℂ) + 1)) -
        (bernoulli (m + 1) : ℂ) * ((2 : ℂ) ^ m * 2) / (((m : ℂ) + 1) * (m.factorial : ℂ)) := by
        have h1' :
            (-1 : ℂ) ^ m / (m.factorial : ℂ) *
              ((-1 : ℂ) ^ m * (bernoulli (m + 1) : ℂ) / ((m : ℂ) + 1)) =
              ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (bernoulli (m + 1) : ℂ) /
                (((m : ℂ) + 1) * (m.factorial : ℂ)) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
        rw [h1', hsign, one_mul]

/-- `tsum` form of Theorem V (`arXiv:2409.11029v1`, Eq. (47)). -/
theorem theorem_V_tsum :
    (∑' m : ℕ, (-1 : ℂ) ^ m / (m.factorial : ℂ) * dirichletEta (-(m : ℂ))) =
      1 / (Complex.exp 1 + 1) :=
  theorem_V.tsum_eq

/-- **Repaired Theorem VI (paper's Eq. (14) definition $\Lambda(s) = 2\eta(s)$)**
(`arXiv:2409.11029v1`, Eq. (48)):
$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\Lambda(-m) = \frac{2}{e + 1} = \frac{2(e - 1)}{e^2 - 1}$. -/
theorem theorem_VI_paper_def_repaired :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * paperDirichletLambda (-(m : ℂ)))
      (2 / (Complex.exp 1 + 1)) := by
  have h := theorem_V.mul_left 2
  rw [mul_one_div] at h
  refine h.congr_fun fun m ↦ ?_
  have hne_one : (-(m : ℂ)) ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    simp at hre
    linarith
  rw [paperDirichletLambda_eq_two_mul_dirichletEta hne_one]
  ring

/-- **Repaired Theorem VI (standard Dirichlet lambda $\lambda(s) = (1 - 2^{-s})\zeta(s)$)**:
$\sum_{m=0}^\infty \frac{(-1)^m}{m!}\lambda(-m) = \frac{e}{e^2 - 1} - \frac{1}{2}$. -/
theorem theorem_VI_standard_lambda_repaired :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m.factorial : ℂ) * dirichletLambda (-(m : ℂ)))
      (Complex.exp 1 / (Complex.exp 2 - 1) - 1 / 2) := by
  have hsum := (theorem_I_repaired.add theorem_V).div_const 2
  have hval :
      ((1 / (Complex.exp 1 - 1) - 1) + 1 / (Complex.exp 1 + 1)) / 2 =
        Complex.exp 1 / (Complex.exp 2 - 1) - 1 / 2 := by
    rw [exp_two_eq_exp_one_sq]
    field_simp [exp_one_sub_one_ne_zero, exp_one_add_one_ne_zero, exp_one_sq_sub_one_ne_zero]
    ring
  rw [hval] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hne_one : (-(m : ℂ)) ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    simp at hre
    linarith
  have hrel := riemannZeta_add_dirichletEta_eq_two_mul_dirichletLambda hne_one
  calc (-1 : ℂ) ^ m / (m.factorial : ℂ) * dirichletLambda (-(m : ℂ))
      = (-1 : ℂ) ^ m / (m.factorial : ℂ) *
          ((riemannZeta (-(m : ℂ)) + dirichletEta (-(m : ℂ))) / 2) := by
        rw [hrel]
        ring
    _ = ((-1 : ℂ) ^ m / (m.factorial : ℂ) * riemannZeta (-(m : ℂ)) +
          (-1 : ℂ) ^ m / (m.factorial : ℂ) * dirichletEta (-(m : ℂ))) / 2 := by ring

/-- Counterexample showing that under the paper's Eq. (14) definition $\Lambda(s) = 2\eta(s)$, the
sum in Theorem VI (Eq. (48)) is $2 / (e + 1)$ rather than $e / (e^2 - 1)$. -/
theorem theorem_VI_paper_def_discrepancy :
    (∑' m : ℕ, (-1 : ℂ) ^ m / (m.factorial : ℂ) * paperDirichletLambda (-(m : ℂ))) ≠
      Complex.exp 1 / (Complex.exp 2 - 1) := by
  rw [theorem_VI_paper_def_repaired.tsum_eq, exp_two_eq_exp_one_sq]
  intro heq
  have hcross : (2 : ℂ) * (Complex.exp 1 ^ 2 - 1) = Complex.exp 1 * (Complex.exp 1 + 1) := by
    have hmul := congrArg (fun z : ℂ ↦ z * ((Complex.exp 1 + 1) * (Complex.exp 1 ^ 2 - 1))) heq
    field_simp [exp_one_add_one_ne_zero, exp_one_sq_sub_one_ne_zero] at hmul
    linear_combination hmul
  have hfac : (Complex.exp 1 + 1) * (Complex.exp 1 - 2) = 0 := by
    linear_combination hcross
  rcases mul_eq_zero.mp hfac with h_plus | h_minus
  · exact exp_one_add_one_ne_zero h_plus
  · have h1' : Complex.exp 1 = 2 := sub_eq_zero.mp h_minus
    have hre := congrArg Complex.re h1'
    rw [← Complex.ofReal_one, Complex.exp_ofReal_re] at hre
    simp only [Complex.re_ofNat] at hre
    have hbound : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    linarith

/-- Counterexample showing that even under the standard Dirichlet lambda function
$\lambda(s) = (1 - 2^{-s})\zeta(s)$, the sum in Theorem VI (Eq. (48)) is
$\frac{e}{e^2 - 1} - \frac{1}{2}$ rather than $\frac{e}{e^2 - 1}$. -/
theorem theorem_VI_standard_lambda_discrepancy :
    (∑' m : ℕ, (-1 : ℂ) ^ m / (m.factorial : ℂ) * dirichletLambda (-(m : ℂ))) ≠
      Complex.exp 1 / (Complex.exp 2 - 1) := by
  rw [theorem_VI_standard_lambda_repaired.tsum_eq]
  simp only [ne_eq, sub_eq_self, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, not_false_eq_true]

end Papers.arxiv_2409_11029
