module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Lommel functions, Pad\'e
   approximants and hypergeometric functions", arXiv:2406.19359v1,
   https://arxiv.org/abs/2406.19359v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedOneTwo
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Lommel Functions, Padé Polynomials, and Hypergeometric Kernels: Core Definitions and Section 1

This module formalizes the core definitions and Section 1 of Federico Zullo,
*Lommel functions, Padé approximants and hypergeometric functions* (`arXiv:2406.19359v1`).

## Main declarations

- `Papers.arxiv_2406_19359.lommelDenomFactor`: single factor $(\mu + 2j + 1)^2 - \nu^2$.
- `Papers.arxiv_2406_19359.lommelDenomProd`: cumulative denominator product
  $\prod_{j=0}^k ((\mu + 2j + 1)^2 - \nu^2)$.
- `Papers.arxiv_2406_19359.lommelSeriesTerm`: the $k$-th power series term
  $(-1)^k z^{2k} / \prod_{j=0}^k ((\mu + 2j + 1)^2 - \nu^2)$.
- `Papers.arxiv_2406_19359.lommelCore`: the entire analytic series
  $\sum_{k=0}^\infty (-1)^k z^{2k} / \prod_{j=0}^k ((\mu + 2j + 1)^2 - \nu^2)$.
- `Papers.arxiv_2406_19359.lommelS`: the Lommel function
  $s_{\mu,\nu}(z) = z^{\mu+1} \sum_{k=0}^\infty \dots$ (Section 1, Eq. (1)).
- `Papers.arxiv_2406_19359.lommelA`: the Gamma ratio $a_{\mu,\nu}$
  (Section 2, Eq. (8)).
- `Papers.arxiv_2406_19359.lommelKernel`: the hypergeometric integral kernel $f_{\mu,\nu}(t)$
  (Section 2, Eq. (6)).
- `Papers.arxiv_2406_19359.hypergeomKernelPoly`, `normKernelPoly`: the polynomial hypergeometric
  kernels for half-integer $(\mu, \nu) = (m + 1/2, n + 1/2)$.
- `Papers.arxiv_2406_19359.normEvenLegendre`: the normalized even Legendre polynomial
  $p_{2n}(t) = P_{2n}(t) / P_{2n}(0)$ (Section 3, Eq. (25)).
- `Papers.arxiv_2406_19359.normOddKernelPoly`: the normalized odd associated Legendre polynomial
  kernel $q_{2n+1}(t)$ (Section 3, Eq. (38)).
- `Papers.arxiv_2406_19359.sinIntPolyA`, `sinIntPolyB`, `sinIntPolyC`: polynomial
  integration-by-parts operators for $\int \sin(zt) R(t)\,dt$ (Section 3, Eq. (18)).
- `Papers.arxiv_2406_19359.polyA`, `polyB`, `polyC`: the general half-integer Lommel polynomials
  $A_{m,n}(z), B_{m,n}(z), C_{m,n}(z)$ (Section 3, Eqs. (17) and (19)).
- `Papers.arxiv_2406_19359.polyA0Even`, `polyB0Even`, `polyC0Even`: the Padé polynomials
  $A_{0,2n}(z), B_{0,2n}(z), C_{0,2n}(z)$ (Section 3, Eq. (27)).
- `Papers.arxiv_2406_19359.polyA1Odd`, `polyB1Odd`, `polyC1Odd`: the Padé polynomials
  $A_{1,2n+1}(z), B_{1,2n+1}(z), C_{1,2n+1}(z)$ (Section 3, Eq. (40)).
- `Papers.arxiv_2406_19359.trigCoeffA`, `trigKernelF`: the trigonometric expansion coefficients
  $a_k^n(\nu)$ and kernel $f_n(\nu, \theta)$ for integer $\mu = n$
  (Section 5, Eqs. (55) and (59)).
- `Papers.arxiv_2406_19359.lommelS_eq_hypergeometric1F2`: Section 1, Eq. (3).
- `Papers.arxiv_2406_19359.lommelS_add_two_left`: Section 1, Eq. (4a).
- `Papers.arxiv_2406_19359.deriv_lommelS_add_div`, `deriv_lommelS_sub_div`: Section 1, Eq. (4b–c).
- `Papers.arxiv_2406_19359.lommelS_inhomogeneous_bessel_ode`: Section 1, Eq. (2).
-/

public section

noncomputable section

open scoped Nat Real Topology Polynomial Filter
open Polynomial Finset

namespace Papers.arxiv_2406_19359

/-! ## Section 1: Lommel series and generalized hypergeometric ${}_1F_2$ definitions -/

/-- The $j$-th denominator factor $(\mu + 2j + 1)^2 - \nu^2$ in the Lommel series (Eq. (1)). -/
def lommelDenomFactor (μ ν : ℝ) (j : ℕ) : ℝ := (μ + 2 * (j : ℝ) + 1) ^ 2 - ν ^ 2

theorem lommelDenomFactor_def (μ ν : ℝ) (j : ℕ) :
    lommelDenomFactor μ ν j = (μ + 2 * (j : ℝ) + 1) ^ 2 - ν ^ 2 := by rfl

@[simp]
theorem lommelDenomFactor_zero (μ ν : ℝ) : lommelDenomFactor μ ν 0 = (μ + 1) ^ 2 - ν ^ 2 := by
  simp [lommelDenomFactor]

theorem lommelDenomFactor_succ (μ ν : ℝ) (j : ℕ) :
    lommelDenomFactor μ ν (j + 1) = lommelDenomFactor (μ + 2) ν j := by
  simp only [lommelDenomFactor, Nat.cast_add, Nat.cast_one]; ring

theorem lommelDenomFactor_factored (μ ν : ℝ) (j : ℕ) :
    lommelDenomFactor μ ν j = (μ + 2 * (j : ℝ) + 1 - ν) * (μ + 2 * (j : ℝ) + 1 + ν) := by
  simp only [lommelDenomFactor]; ring

@[simp]
theorem lommelDenomFactor_neg_right (μ ν : ℝ) (j : ℕ) :
    lommelDenomFactor μ (-ν) j = lommelDenomFactor μ ν j := by simp [lommelDenomFactor]

/-- The cumulative denominator product $\prod_{j=0}^k ((\mu + 2j + 1)^2 - \nu^2)$ (Eq. (1)). -/
def lommelDenomProd (μ ν : ℝ) (k : ℕ) : ℝ := ∏ j ∈ range (k + 1), lommelDenomFactor μ ν j

theorem lommelDenomProd_def (μ ν : ℝ) (k : ℕ) :
    lommelDenomProd μ ν k = ∏ j ∈ range (k + 1), lommelDenomFactor μ ν j := by rfl

@[simp]
theorem lommelDenomProd_zero (μ ν : ℝ) : lommelDenomProd μ ν 0 = (μ + 1) ^ 2 - ν ^ 2 := by
  simp [lommelDenomProd]

theorem lommelDenomProd_succ (μ ν : ℝ) (k : ℕ) :
    lommelDenomProd μ ν (k + 1) = lommelDenomProd μ ν k * lommelDenomFactor μ ν (k + 1) := by
  rw [lommelDenomProd, prod_range_succ, ← lommelDenomProd]

theorem lommelDenomProd_succ_eq_first_mul_shift (μ ν : ℝ) (k : ℕ) :
    lommelDenomProd μ ν (k + 1) = ((μ + 1) ^ 2 - ν ^ 2) * lommelDenomProd (μ + 2) ν k := by
  rw [lommelDenomProd, prod_range_succ', lommelDenomFactor_zero, mul_comm]
  congr 1
  exact prod_congr rfl fun j _ => lommelDenomFactor_succ μ ν j

@[simp]
theorem lommelDenomProd_neg_right (μ ν : ℝ) (k : ℕ) :
    lommelDenomProd μ (-ν) k = lommelDenomProd μ ν k := by simp [lommelDenomProd]

theorem lommelDenomProd_ne_zero {μ ν : ℝ}
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) (k : ℕ) :
    lommelDenomProd μ ν k ≠ 0 := by
  rw [lommelDenomProd]
  exact prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hμν j)

/-- Telescoping shift of `lommelDenomProd` under $(\mu, \nu) \mapsto (\mu - 1, \nu - 1)$. -/
theorem lommelDenomProd_shift_sub_one (μ ν : ℝ) (k : ℕ) :
    (μ + ν - 1) * lommelDenomProd μ ν k =
      (μ + 2 * (k : ℝ) + 1 + ν) * lommelDenomProd (μ - 1) (ν - 1) k := by
  induction k with
  | zero => simp only [lommelDenomProd_zero, Nat.cast_zero, mul_zero, add_zero]; ring
  | succ k ih =>
    rw [lommelDenomProd_succ, lommelDenomProd_succ, ← mul_assoc, ih,
      lommelDenomFactor_factored μ ν (k + 1), lommelDenomFactor_factored (μ - 1) (ν - 1) (k + 1)]
    push_cast; ring

/-- Telescoping shift of `lommelDenomProd` under $(\mu, \nu) \mapsto (\mu - 1, \nu + 1)$. -/
theorem lommelDenomProd_shift_add_one (μ ν : ℝ) (k : ℕ) :
    (μ - ν - 1) * lommelDenomProd μ ν k =
      (μ + 2 * (k : ℝ) + 1 - ν) * lommelDenomProd (μ - 1) (ν + 1) k := by
  have h := lommelDenomProd_shift_sub_one μ (-ν) k
  rw [lommelDenomProd_neg_right, show -ν - 1 = -(ν + 1) by ring, lommelDenomProd_neg_right] at h
  linarith

/-- The $k$-th summand $(-1)^k z^{2k} / \prod_{j=0}^k ((\mu + 2j + 1)^2 - \nu^2)$ of Eq. (1). -/
def lommelSeriesTerm (μ ν z : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * z ^ (2 * k) / lommelDenomProd μ ν k

theorem lommelSeriesTerm_def (μ ν z : ℝ) (k : ℕ) :
    lommelSeriesTerm μ ν z k = (-1 : ℝ) ^ k * z ^ (2 * k) / lommelDenomProd μ ν k := by rfl

@[simp]
theorem lommelSeriesTerm_zero (μ ν z : ℝ) :
    lommelSeriesTerm μ ν z 0 = 1 / ((μ + 1) ^ 2 - ν ^ 2) := by simp [lommelSeriesTerm]

theorem lommelSeriesTerm_succ_shift (μ ν z : ℝ) (k : ℕ) :
    lommelSeriesTerm μ ν z (k + 1) =
      -z ^ 2 / ((μ + 1) ^ 2 - ν ^ 2) * lommelSeriesTerm (μ + 2) ν z k := by
  rw [lommelSeriesTerm, lommelSeriesTerm, lommelDenomProd_succ_eq_first_mul_shift,
    pow_succ, mul_add, pow_add, div_mul_div_comm]
  congr 1; ring

/-- The analytic series $\sum_{k=0}^\infty (-1)^k z^{2k} / \prod_{j=0}^k ((\mu+2j+1)^2-\nu^2)$. -/
def lommelCore (μ ν z : ℝ) : ℝ := ∑' k : ℕ, lommelSeriesTerm μ ν z k

theorem lommelCore_def (μ ν z : ℝ) :
    lommelCore μ ν z = ∑' k : ℕ, lommelSeriesTerm μ ν z k := by rfl

/-- The Lommel function $s_{\mu,\nu}(z)$ of Section 1, Eq. (1). -/
def lommelS (μ ν z : ℝ) : ℝ := z ^ (μ + 1) * lommelCore μ ν z

theorem lommelS_def (μ ν z : ℝ) : lommelS μ ν z = z ^ (μ + 1) * lommelCore μ ν z := by rfl

theorem lommelS_eq_mul_tsum (μ ν z : ℝ) :
    lommelS μ ν z = z ^ (μ + 1) * ∑' k : ℕ, lommelSeriesTerm μ ν z k := by rfl

private def hypergeom1F2Term (a b₁ b₂ x : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval a /
    ((ascPochhammer ℝ k).eval b₁ * (ascPochhammer ℝ k).eval b₂ * (k.factorial : ℝ)) * x ^ k

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma hypergeometric1F2_eq_tsum (a b₁ b₂ x : ℝ) :
    Real.hypergeometric1F2 a b₁ b₂ x = ∑' k : ℕ, hypergeom1F2Term a b₁ b₂ x k := by
  have hterm :
      (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (a : ℂ) /
        ((ascPochhammer ℂ n).eval (b₁ : ℂ) * (ascPochhammer ℂ n).eval (b₂ : ℂ) *
          (n.factorial : ℂ)) * (x : ℂ) ^ n) =
      fun n : ℕ ↦ ((hypergeom1F2Term a b₁ b₂ x n : ℝ) : ℂ) := by
    ext n; simp [hypergeom1F2Term, ofReal_ascPochhammer_eval]
  rw [Real.hypergeometric1F2_def, Complex.hypergeometric1F2_def, hterm,
    ← Complex.ofReal_tsum, Complex.ofReal_re]

/-! ## Section 2: Hypergeometric integral kernel definitions -/

/-- The Gamma-ratio coefficient $a_{\mu,\nu}$ of Section 2, Eq. (8). -/
def lommelA (μ ν : ℝ) : ℝ :=
  2 * (Real.Gamma ((μ + 1 + ν) / 2) * Real.Gamma ((μ + 1 - ν) / 2)) /
    (Real.Gamma ((μ + ν) / 2) * Real.Gamma ((μ - ν) / 2))

theorem lommelA_def (μ ν : ℝ) :
    lommelA μ ν =
      2 * (Real.Gamma ((μ + 1 + ν) / 2) * Real.Gamma ((μ + 1 - ν) / 2)) /
        (Real.Gamma ((μ + ν) / 2) * Real.Gamma ((μ - ν) / 2)) := by rfl

/-- The hypergeometric kernel $f_{\mu,\nu}(t)$ of Section 2, Eq. (6). -/
def lommelKernel (μ ν t : ℝ) : ℝ :=
  (1 - t) ^ (μ - 1 / 2 : ℝ) *
    (₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - t) / 2) /
      ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ))

theorem lommelKernel_def (μ ν t : ℝ) :
    lommelKernel μ ν t =
      (1 - t) ^ (μ - 1 / 2 : ℝ) *
        (₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - t) / 2) /
          ₂F₁ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2 : ℝ)) := by rfl

/-! ## Section 3 & 4: Algebraic kernel polynomials and Padé approximant polynomials -/

/-- The unnormalized polynomial kernel $(1 - X)^m \, {}_2F_1(-n, n+1; m+1; (1 - X)/2)$. -/
def hypergeomKernelPoly (m n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1),
    C ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval ((n : ℝ) + 1) /
      ((ascPochhammer ℝ k).eval ((m : ℝ) + 1) * (k.factorial : ℝ) * (2 : ℝ) ^ k)) *
      (1 - X) ^ (m + k)

theorem hypergeomKernelPoly_def (m n : ℕ) :
    hypergeomKernelPoly m n =
      ∑ k ∈ range (n + 1),
        C ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval ((n : ℝ) + 1) /
          ((ascPochhammer ℝ k).eval ((m : ℝ) + 1) * (k.factorial : ℝ) * (2 : ℝ) ^ k)) *
          (1 - X) ^ (m + k) := by rfl

/-- The normalized polynomial kernel $f_{m+1/2, n+1/2}(t) \in \mathbb{R}[X]$. -/
def normKernelPoly (m n : ℕ) : ℝ[X] :=
  C ((hypergeomKernelPoly m n).eval 0)⁻¹ * hypergeomKernelPoly m n

theorem normKernelPoly_def (m n : ℕ) :
    normKernelPoly m n = C ((hypergeomKernelPoly m n).eval 0)⁻¹ * hypergeomKernelPoly m n := by rfl

@[simp]
theorem normKernelPoly_eval (m n : ℕ) (t : ℝ) :
    (normKernelPoly m n).eval t =
      (hypergeomKernelPoly m n).eval t / (hypergeomKernelPoly m n).eval 0 := by
  rw [normKernelPoly, eval_mul, eval_C, div_eq_inv_mul]

/-- The normalized even Legendre polynomial $p_{2n}(t) = P_{2n}(t) / P_{2n}(0)$ (Eq. (25)). -/
def normEvenLegendre (n : ℕ) : ℝ[X] :=
  C ((Polynomial.legendre (2 * n)).eval 0)⁻¹ * Polynomial.legendre (2 * n)

theorem normEvenLegendre_def (n : ℕ) :
    normEvenLegendre n =
      C ((Polynomial.legendre (2 * n)).eval 0)⁻¹ * Polynomial.legendre (2 * n) := by rfl

@[simp]
theorem normEvenLegendre_eval (n : ℕ) (t : ℝ) :
    (normEvenLegendre n).eval t =
      (Polynomial.legendre (2 * n)).eval t / (Polynomial.legendre (2 * n)).eval 0 := by
  rw [normEvenLegendre, eval_mul, eval_C, div_eq_inv_mul]

/-- The normalized odd polynomial kernel $q_{2n+1}(t) \in \mathbb{R}[X]$ (Eq. (38)). -/
def normOddKernelPoly (n : ℕ) : ℝ[X] := normKernelPoly 1 (2 * n + 1)

theorem normOddKernelPoly_def (n : ℕ) :
    normOddKernelPoly n = normKernelPoly 1 (2 * n + 1) := by rfl

@[simp]
theorem normOddKernelPoly_eval (n : ℕ) (t : ℝ) :
    (normOddKernelPoly n).eval t =
      (hypergeomKernelPoly 1 (2 * n + 1)).eval t /
        (hypergeomKernelPoly 1 (2 * n + 1)).eval 0 := by
  rw [normOddKernelPoly, normKernelPoly_eval]

/-- The polynomial $A$-part $\sum_{j=0}^{\lfloor d/2 \rfloor} (-1)^j z^{d-2j} R^{(2j)}(0)$
from Section 3, Eq. (18). -/
def sinIntPolyA (R : ℝ[X]) (d : ℕ) : ℝ[X] :=
  ∑ j ∈ range (d / 2 + 1),
    C ((-1 : ℝ) ^ j * (Polynomial.derivative^[2 * j] R).eval 0) * X ^ (d - 2 * j)

theorem sinIntPolyA_def (R : ℝ[X]) (d : ℕ) :
    sinIntPolyA R d =
      ∑ j ∈ range (d / 2 + 1),
        C ((-1 : ℝ) ^ j * (Polynomial.derivative^[2 * j] R).eval 0) * X ^ (d - 2 * j) := by rfl

/-- The polynomial $B$-part $\sum_{j=0}^{\lfloor d/2 \rfloor} (-1)^j z^{d-2j} R^{(2j)}(1)$
from Section 3, Eq. (18). -/
def sinIntPolyB (R : ℝ[X]) (d : ℕ) : ℝ[X] :=
  ∑ j ∈ range (d / 2 + 1),
    C ((-1 : ℝ) ^ j * (Polynomial.derivative^[2 * j] R).eval 1) * X ^ (d - 2 * j)

theorem sinIntPolyB_def (R : ℝ[X]) (d : ℕ) :
    sinIntPolyB R d =
      ∑ j ∈ range (d / 2 + 1),
        C ((-1 : ℝ) ^ j * (Polynomial.derivative^[2 * j] R).eval 1) * X ^ (d - 2 * j) := by rfl

/-- The polynomial $C$-part
$\sum_{j=0}^{\lfloor (d-1)/2 \rfloor} (-1)^{j+1} z^{d-2j-1} R^{(2j+1)}(1)$ (Eq. (18)). -/
def sinIntPolyC (R : ℝ[X]) (d : ℕ) : ℝ[X] :=
  ∑ j ∈ range ((d + 1) / 2),
    C ((-1 : ℝ) ^ (j + 1) * (Polynomial.derivative^[2 * j + 1] R).eval 1) * X ^ (d - 2 * j - 1)

theorem sinIntPolyC_def (R : ℝ[X]) (d : ℕ) :
    sinIntPolyC R d =
      ∑ j ∈ range ((d + 1) / 2),
        C ((-1 : ℝ) ^ (j + 1) * (Polynomial.derivative^[2 * j + 1] R).eval 1) *
          X ^ (d - 2 * j - 1) := by rfl

/-- The polynomial $A_{0,2n}(z)$ of Section 3, Eq. (27a). -/
def polyA0Even (n : ℕ) : ℝ[X] := sinIntPolyA (normEvenLegendre n) (2 * n)

theorem polyA0Even_def (n : ℕ) :
    polyA0Even n = sinIntPolyA (normEvenLegendre n) (2 * n) := by rfl

/-- The polynomial $B_{0,2n}(z)$ of Section 3, Eq. (27b). -/
def polyB0Even (n : ℕ) : ℝ[X] := sinIntPolyB (normEvenLegendre n) (2 * n)

theorem polyB0Even_def (n : ℕ) :
    polyB0Even n = sinIntPolyB (normEvenLegendre n) (2 * n) := by rfl

/-- The polynomial $C_{0,2n}(z)$ of Section 3, Eq. (27c). -/
def polyC0Even (n : ℕ) : ℝ[X] := sinIntPolyC (normEvenLegendre n) (2 * n)

theorem polyC0Even_def (n : ℕ) :
    polyC0Even n = sinIntPolyC (normEvenLegendre n) (2 * n) := by rfl

/-- The polynomial $A_{1,2n+1}(z)$ of Section 3, Eq. (40a). -/
def polyA1Odd (n : ℕ) : ℝ[X] := sinIntPolyA (normOddKernelPoly n) (2 * n + 2)

theorem polyA1Odd_def (n : ℕ) :
    polyA1Odd n = sinIntPolyA (normOddKernelPoly n) (2 * n + 2) := by rfl

/-- The polynomial $B_{1,2n+1}(z)$ of Section 3, Eq. (40b). -/
def polyB1Odd (n : ℕ) : ℝ[X] := sinIntPolyB (normOddKernelPoly n) (2 * n + 2)

theorem polyB1Odd_def (n : ℕ) :
    polyB1Odd n = sinIntPolyB (normOddKernelPoly n) (2 * n + 2) := by rfl

/-- The polynomial $C_{1,2n+1}(z)$ of Section 3, Eq. (40c). -/
def polyC1Odd (n : ℕ) : ℝ[X] := sinIntPolyC (normOddKernelPoly n) (2 * n + 2)

theorem polyC1Odd_def (n : ℕ) :
    polyC1Odd n = sinIntPolyC (normOddKernelPoly n) (2 * n + 2) := by rfl

/-- The general polynomial $A_{m,n}(z)$ of Section 3, Eq. (17). -/
def polyA (m n : ℕ) : ℝ[X] := sinIntPolyA (normKernelPoly m n) (m + n)

theorem polyA_def (m n : ℕ) : polyA m n = sinIntPolyA (normKernelPoly m n) (m + n) := by rfl

/-- The general polynomial $B_{m,n}(z)$ of Section 3, Eq. (17). -/
def polyB (m n : ℕ) : ℝ[X] := sinIntPolyB (normKernelPoly m n) (m + n)

theorem polyB_def (m n : ℕ) : polyB m n = sinIntPolyB (normKernelPoly m n) (m + n) := by rfl

/-- The general polynomial $C_{m,n}(z)$ of Section 3, Eq. (17). -/
def polyC (m n : ℕ) : ℝ[X] := sinIntPolyC (normKernelPoly m n) (m + n)

theorem polyC_def (m n : ℕ) : polyC m n = sinIntPolyC (normKernelPoly m n) (m + n) := by rfl

/-! ## Section 5: Trigonometric kernel definitions for integer $\mu = n$ -/

/-- The coefficient $a_k^n(\nu)$ of Section 5, Eq. (59). -/
def trigCoeffA (n k : ℕ) (ν : ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ (n - 1)) *
    (∏ p ∈ Icc 1 (n - 1), (ν - (n : ℝ) + 2 * (p : ℝ) + 1) / (ν - (p : ℝ) + 1)) *
    (∏ q ∈ Icc 1 k, (((n : ℝ) - (q : ℝ)) * ((q : ℝ) + ν - (n : ℝ))) /
      ((q : ℝ) * ((q : ℝ) + ν)))

theorem trigCoeffA_def (n k : ℕ) (ν : ℝ) :
    trigCoeffA n k ν =
      (1 / (2 : ℝ) ^ (n - 1)) *
        (∏ p ∈ Icc 1 (n - 1), (ν - (n : ℝ) + 2 * (p : ℝ) + 1) / (ν - (p : ℝ) + 1)) *
        (∏ q ∈ Icc 1 k, (((n : ℝ) - (q : ℝ)) * ((q : ℝ) + ν - (n : ℝ))) /
          ((q : ℝ) * ((q : ℝ) + ν))) := by rfl

/-- The trigonometric kernel $f_n(\nu, \theta)$ of Section 5, Eq. (55). -/
def trigKernelF (n : ℕ) (ν θ : ℝ) : ℝ :=
  ∑ k ∈ range n,
    trigCoeffA n k ν *
      (Real.sin ((ν - (n : ℝ) + 2 * (k : ℝ) + 1) * θ) /
        Real.sin ((ν - (n : ℝ) + 2 * (k : ℝ) + 1) * (π / 2)))

theorem trigKernelF_def (n : ℕ) (ν θ : ℝ) :
    trigKernelF n ν θ =
      ∑ k ∈ range n,
        trigCoeffA n k ν *
          (Real.sin ((ν - (n : ℝ) + 2 * (k : ℝ) + 1) * θ) /
            Real.sin ((ν - (n : ℝ) + 2 * (k : ℝ) + 1) * (π / 2))) := by rfl

/-! ## Section 1 Proofs: Equivalence with ${}_1F_2$, Recurrences, and Bessel ODE -/

private lemma ascPochhammer_eval_one (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 : ℝ) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, eval_mul, ih, eval_add, eval_X, eval_natCast, Nat.factorial_succ]
    push_cast
    ring

/-- The product of the two shifted ascending Pochhammer symbols in ${}_1F_2$ reproduces the
shifted Lommel denominator product. -/
theorem ascPochhammer_mul_eq_prod_lommelDenomFactor (μ ν : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval ((μ - ν + 3) / 2) *
      (ascPochhammer ℝ k).eval ((μ + ν + 3) / 2) * (4 : ℝ) ^ k =
      ∏ j ∈ range k, lommelDenomFactor (μ + 2) ν j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_mul, pow_succ, prod_range_succ, ← ih]
    simp only [eval_add, eval_X, eval_natCast, lommelDenomFactor]
    ring

/-- Termwise equivalence between the Lommel series (Eq. (1)) and the ${}_1F_2$ series
(Eq. (3)). -/
private theorem lommelSeriesTerm_eq_hypergeom1F2Term (μ ν z : ℝ) (k : ℕ) :
    lommelSeriesTerm μ ν z k =
      (1 / ((μ + 1) ^ 2 - ν ^ 2)) *
        hypergeom1F2Term 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) (-z ^ 2 / 4) k := by
  rw [lommelSeriesTerm, hypergeom1F2Term, ascPochhammer_eval_one]
  have hfact : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdenom : lommelDenomProd μ ν k =
      ((μ + 1) ^ 2 - ν ^ 2) * ∏ j ∈ range k, lommelDenomFactor (μ + 2) ν j := by
    rw [lommelDenomProd, prod_range_succ', lommelDenomFactor_zero, mul_comm]
    congr 1
    refine prod_congr rfl fun j _ => lommelDenomFactor_succ μ ν j
  rw [hdenom, ← ascPochhammer_mul_eq_prod_lommelDenomFactor]
  have hpow : (-z ^ 2 / 4) ^ k = (-1 : ℝ) ^ k * z ^ (2 * k) / (4 : ℝ) ^ k := by
    rw [div_pow, show -z ^ 2 = (-1 : ℝ) * z ^ 2 by ring, mul_pow, ← pow_mul]
  rw [hpow]
  set A := (ascPochhammer ℝ k).eval ((μ - ν + 3) / 2)
  set B := (ascPochhammer ℝ k).eval ((μ + ν + 3) / 2)
  set F := (k.factorial : ℝ)
  set P := (4 : ℝ) ^ k
  set D := (μ + 1) ^ 2 - ν ^ 2
  set N := (-1 : ℝ) ^ k * z ^ (2 * k)
  have hF : F / (A * B * F) = 1 / (A * B) := by
    rw [show F / (A * B * F) = (1 * F) / ((A * B) * F) by ring,
      mul_div_mul_right 1 (A * B) hfact]
  rw [hF, div_mul_div_comm, one_mul, one_div_mul_eq_div, div_div, mul_comm D (A * B * P)]

/-- **Section 1, Eq. (3)**: Representation of the Lommel function
$s_{\mu,\nu}(z)$ in terms of the generalized hypergeometric function ${}_1F_2$:
$$s_{\mu,\nu}(z) = \frac{z^{\mu+1}}{(\mu+1)^2-\nu^2}
  {}_1F_2\left(1; \frac{\mu-\nu+3}{2}, \frac{\mu+\nu+3}{2}; -\frac{z^2}{4}\right).$$ -/
theorem lommelS_eq_hypergeometric1F2 (μ ν z : ℝ) :
    lommelS μ ν z =
      z ^ (μ + 1) / ((μ + 1) ^ 2 - ν ^ 2) *
        Real.hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) (-z ^ 2 / 4) := by
  rw [lommelS, lommelCore, hypergeometric1F2_eq_tsum]
  simp_rw [lommelSeriesTerm_eq_hypergeom1F2Term, tsum_mul_left]
  ring

/-- **Summability of the Lommel power series (Section 1, Eq. (1))**: the series defining
$s_{\mu,\nu}(z)$ is absolutely summable for every $\mu, \nu, z \in \mathbb{R}$. -/
theorem summable_lommelSeriesTerm (μ ν z : ℝ) :
    Summable (lommelSeriesTerm μ ν z) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j ≥ N, 2 * z ^ 2 + 1 ≤ lommelDenomFactor μ ν j := by
    obtain ⟨M, hM⟩ := exists_nat_gt (|μ| + |ν| + |z| + 2)
    refine ⟨M, fun j hj => ?_⟩
    have hjM : (M : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    have h1 : |μ| + |ν| + |z| + 2 ≤ (j : ℝ) := le_trans (le_of_lt hM) hjM
    have hμ : -|μ| ≤ μ := neg_abs_le μ
    have hν : ν ^ 2 ≤ |ν| ^ 2 := by rw [sq_abs]
    have hz : z ^ 2 ≤ |z| ^ 2 := by rw [sq_abs]
    have hpos1 : 0 ≤ |μ| := abs_nonneg μ
    have hpos2 : 0 ≤ |ν| := abs_nonneg ν
    have hpos3 : 0 ≤ |z| := abs_nonneg z
    rw [lommelDenomFactor]
    nlinarith
  have hstep_le : ∀ m ≥ N,
      ‖lommelSeriesTerm μ ν z (m + 1)‖ ≤ (1 / 2 : ℝ) * ‖lommelSeriesTerm μ ν z m‖ := by
    intro m hm
    have hfac : 2 * z ^ 2 + 1 ≤ lommelDenomFactor μ ν (m + 1) := hN (m + 1) (by omega)
    have h2z : 0 ≤ 2 * z ^ 2 := by positivity
    have hfac_pos : 0 < lommelDenomFactor μ ν (m + 1) := by linarith
    have hrel : lommelSeriesTerm μ ν z (m + 1) =
        lommelSeriesTerm μ ν z m * (-z ^ 2 / lommelDenomFactor μ ν (m + 1)) := by
      rw [lommelSeriesTerm_def, lommelSeriesTerm_def, lommelDenomProd_succ, pow_succ, mul_add,
        pow_add, div_mul_div_comm]
      congr 1
      ring
    rw [hrel, norm_mul, norm_div, norm_neg, Real.norm_eq_abs (z ^ 2), abs_sq,
      Real.norm_eq_abs (lommelDenomFactor _ _ _), abs_of_pos hfac_pos, mul_comm (1 / 2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [div_le_iff₀ hfac_pos]
    linarith
  rw [← summable_nat_add_iff (N + 1)]
  have hbound : ∀ k : ℕ,
      ‖lommelSeriesTerm μ ν z (k + (N + 1))‖ ≤
        ‖lommelSeriesTerm μ ν z N‖ * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      rw [zero_add, pow_one, mul_comm]
      exact hstep_le N (le_refl N)
    | succ k ih =>
      have hk : k + 1 + (N + 1) = (k + (N + 1)) + 1 := by omega
      rw [hk, pow_succ]
      calc
        ‖lommelSeriesTerm μ ν z ((k + (N + 1)) + 1)‖
          ≤ (1 / 2 : ℝ) * ‖lommelSeriesTerm μ ν z (k + (N + 1))‖ :=
            hstep_le (k + (N + 1)) (by omega)
        _ ≤ (1 / 2 : ℝ) * (‖lommelSeriesTerm μ ν z N‖ * (1 / 2 : ℝ) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = ‖lommelSeriesTerm μ ν z N‖ * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ)) := by ring
  refine Summable.of_norm_bounded ?_ hbound
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact (hgeom.comp_injective Nat.succ_injective).mul_left _

/-- Two-step shift relation for `lommelCore`:
$1 - ((\mu+1)^2 - \nu^2) \mathrm{lommelCore}(\mu, \nu, z)
  = z^2 \mathrm{lommelCore}(\mu+2, \nu, z)$. -/
theorem lommelCore_add_two_left {μ ν : ℝ} (h₀ : (μ + 1) ^ 2 - ν ^ 2 ≠ 0) (z : ℝ) :
    1 - ((μ + 1) ^ 2 - ν ^ 2) * lommelCore μ ν z = z ^ 2 * lommelCore (μ + 2) ν z := by
  rw [lommelCore_def, (summable_lommelSeriesTerm μ ν z).tsum_eq_zero_add]
  simp_rw [lommelSeriesTerm_zero, lommelSeriesTerm_succ_shift, tsum_mul_left, ← lommelCore_def]
  field_simp [h₀]
  ring

/-- **Section 1, Eq. (4a)**: Two-step recurrence relation in $\mu$ for the Lommel
function $s_{\mu,\nu}(z)$:
$$s_{\mu+2,\nu}(z) = z^{\mu+1} - \left((\mu+1)^2 - \nu^2\right) s_{\mu,\nu}(z).$$ -/
theorem lommelS_add_two_left {μ ν z : ℝ} (hz : 0 < z) (h₀ : (μ + 1) ^ 2 - ν ^ 2 ≠ 0) :
    lommelS (μ + 2) ν z = z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * lommelS μ ν z := by
  rw [lommelS_def, lommelS_def, show μ + 2 + 1 = (μ + 1) + 2 by ring,
    Real.rpow_add hz, Real.rpow_two, mul_assoc, ← lommelCore_add_two_left h₀ z]
  ring

/-! ## Derivative of `lommelCore` and `lommelS`, Eq. (4b–c) and Eq. (2) -/

/-- The derivative of `lommelSeriesTerm μ ν · k` at $z$. -/
def lommelSeriesTermDeriv (μ ν z : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (2 * (k : ℝ) * z ^ (2 * k - 1)) / lommelDenomProd μ ν k

/-- Definitional unfolding of `lommelSeriesTermDeriv`. -/
theorem lommelSeriesTermDeriv_def (μ ν z : ℝ) (k : ℕ) :
    lommelSeriesTermDeriv μ ν z k =
      (-1 : ℝ) ^ k * (2 * (k : ℝ) * z ^ (2 * k - 1)) / lommelDenomProd μ ν k := by rfl

theorem hasDerivAt_lommelSeriesTerm (μ ν z : ℝ) (k : ℕ) :
    HasDerivAt (fun y => lommelSeriesTerm μ ν y k) (lommelSeriesTermDeriv μ ν z k) z := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ (2 * k)) (((2 * k : ℕ) : ℝ) * z ^ (2 * k - 1)) z :=
    hasDerivAt_pow (2 * k) z
  have h2 : HasDerivAt (fun y : ℝ => ((-1 : ℝ) ^ k / lommelDenomProd μ ν k) * y ^ (2 * k))
      (((-1 : ℝ) ^ k / lommelDenomProd μ ν k) * (((2 * k : ℕ) : ℝ) * z ^ (2 * k - 1))) z :=
    h1.const_mul _
  convert h2 using 1
  · ext y
    rw [lommelSeriesTerm_def, div_mul_eq_mul_div]
  · rw [lommelSeriesTermDeriv_def, Nat.cast_mul, Nat.cast_ofNat, div_mul_eq_mul_div]

private lemma two_mul_le_four_pow (k : ℕ) : (2 * (k : ℝ)) ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · rw [pow_succ]
      push_cast at ih ⊢
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      linarith

theorem norm_lommelSeriesTermDeriv_le (μ ν R y : ℝ) (hR : 1 ≤ R) (hy : |y| ≤ R) (k : ℕ) :
    ‖lommelSeriesTermDeriv μ ν y k‖ ≤ ‖lommelSeriesTerm μ ν (2 * R) k‖ := by
  rcases k with _ | k
  · simp [lommelSeriesTermDeriv_def]
  · rw [lommelSeriesTermDeriv_def, lommelSeriesTerm_def, norm_div, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)),
      abs_of_pos (by positivity : (0 : ℝ) < R)]
    rw [mul_pow, show (2 : ℝ) ^ (2 * (k + 1)) = (4 : ℝ) ^ (k + 1) by
      rw [pow_mul]
      norm_num]
    have hpow : |y| ^ (2 * (k + 1) - 1) ≤ R ^ (2 * (k + 1)) := by
      calc
        |y| ^ (2 * (k + 1) - 1) ≤ R ^ (2 * (k + 1) - 1) :=
          pow_le_pow_left₀ (abs_nonneg y) hy _
        _ ≤ R ^ (2 * (k + 1)) :=
          pow_le_pow_right₀ hR (Nat.sub_le _ _)
    exact mul_le_mul (two_mul_le_four_pow (k + 1)) hpow (by positivity) (by positivity)

theorem summable_lommelSeriesTermDeriv (μ ν z : ℝ) :
    Summable (lommelSeriesTermDeriv μ ν z) := by
  refine Summable.of_norm_bounded (summable_lommelSeriesTerm μ ν (2 * (|z| + 1))).norm
    fun k => norm_lommelSeriesTermDeriv_le μ ν (|z| + 1) z ?_ ?_ k
  · linarith [abs_nonneg z]
  · linarith

/-- Term-by-term differentiation of `lommelCore`. -/
theorem hasDerivAt_lommelCore (μ ν z : ℝ) :
    HasDerivAt (lommelCore μ ν) (∑' k : ℕ, lommelSeriesTermDeriv μ ν z k) z := by
  set R := |z| + 1
  have hR : 1 ≤ R := by linarith [abs_nonneg z]
  have hmem : z ∈ Set.Ioo (-R) R := by
    simp only [Set.mem_Ioo, R]
    constructor <;> linarith [neg_abs_le z, le_abs_self z]
  exact hasDerivAt_tsum_of_isPreconnected
    (u := fun k => ‖lommelSeriesTerm μ ν (2 * R) k‖)
    (summable_lommelSeriesTerm μ ν (2 * R)).norm
    isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hasDerivAt_lommelSeriesTerm μ ν y k)
    (fun k y hy => norm_lommelSeriesTermDeriv_le μ ν R y hR
      (abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩) k)
    hmem (summable_lommelSeriesTerm μ ν z) hmem

theorem deriv_lommelCore (μ ν z : ℝ) :
    deriv (lommelCore μ ν) z = ∑' k : ℕ, lommelSeriesTermDeriv μ ν z k :=
  (hasDerivAt_lommelCore μ ν z).deriv

/-- Termwise recurrence for `z * lommelSeriesTermDeriv + (μ + 1 + ν) * lommelSeriesTerm`. -/
theorem mul_lommelSeriesTermDeriv_add (μ ν z : ℝ)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) (h₀ : μ + ν - 1 ≠ 0) (k : ℕ) :
    z * lommelSeriesTermDeriv μ ν z k + (μ + 1 + ν) * lommelSeriesTerm μ ν z k =
      (μ + ν - 1) * lommelSeriesTerm (μ - 1) (ν - 1) z k := by
  have hpow : z * (2 * (k : ℝ) * z ^ (2 * k - 1)) = 2 * (k : ℝ) * z ^ (2 * k) := by
    rcases k with _ | k
    · simp
    · have hk : 2 * (k + 1) - 1 + 1 = 2 * (k + 1) := by omega
      calc
        z * (2 * ((k + 1 : ℕ) : ℝ) * z ^ (2 * (k + 1) - 1))
          = 2 * ((k + 1 : ℕ) : ℝ) * (z ^ (2 * (k + 1) - 1) * z) := by ring
        _ = 2 * ((k + 1 : ℕ) : ℝ) * z ^ (2 * (k + 1)) := by rw [← pow_succ, hk]
  rw [lommelSeriesTermDeriv_def, lommelSeriesTerm_def, lommelSeriesTerm_def,
    mul_div_assoc', ← mul_assoc z, mul_comm z ((-1 : ℝ) ^ k), mul_assoc ((-1 : ℝ) ^ k), hpow]
  have hd1 : lommelDenomProd μ ν k ≠ 0 := lommelDenomProd_ne_zero hμν k
  have hshift := lommelDenomProd_shift_sub_one μ ν k
  have hd2 : lommelDenomProd (μ - 1) (ν - 1) k ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hshift
    exact mul_ne_zero h₀ hd1 hshift
  rw [mul_div_assoc', ← add_div, mul_div_assoc', div_eq_div_iff hd1 hd2]
  calc
    ((-1 : ℝ) ^ k * (2 * (k : ℝ) * z ^ (2 * k)) +
        (μ + 1 + ν) * ((-1 : ℝ) ^ k * z ^ (2 * k))) *
      lommelDenomProd (μ - 1) (ν - 1) k
      = (-1 : ℝ) ^ k * z ^ (2 * k) *
          ((μ + 2 * (k : ℝ) + 1 + ν) * lommelDenomProd (μ - 1) (ν - 1) k) := by ring
    _ = (-1 : ℝ) ^ k * z ^ (2 * k) * ((μ + ν - 1) * lommelDenomProd μ ν k) := by rw [← hshift]
    _ = (μ + ν - 1) * ((-1 : ℝ) ^ k * z ^ (2 * k)) * lommelDenomProd μ ν k := by ring

/-- Termwise recurrence for `z * lommelSeriesTermDeriv + (μ + 1 - ν) * lommelSeriesTerm`. -/
theorem mul_lommelSeriesTermDeriv_sub (μ ν z : ℝ)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) (h₀ : μ - ν - 1 ≠ 0) (k : ℕ) :
    z * lommelSeriesTermDeriv μ ν z k + (μ + 1 - ν) * lommelSeriesTerm μ ν z k =
      (μ - ν - 1) * lommelSeriesTerm (μ - 1) (ν + 1) z k := by
  have hμν' : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ (-ν) ^ 2 := by
    intro j
    simpa using hμν j
  have h := mul_lommelSeriesTermDeriv_add μ (-ν) z hμν'
    (by
      intro h0
      apply h₀
      linarith)
    k
  have hterm : ∀ m a y j, lommelSeriesTerm m (-a) y j = lommelSeriesTerm m a y j := by
    intro m a y j
    simp [lommelSeriesTerm_def]
  have hderiv : lommelSeriesTermDeriv μ (-ν) z k = lommelSeriesTermDeriv μ ν z k := by
    simp [lommelSeriesTermDeriv_def]
  rw [hderiv, hterm μ ν z k, show -ν - 1 = -(ν + 1) by ring, hterm (μ - 1) (ν + 1) z k] at h
  linarith

/-- Recurrence relation for `lommelCore` under $(\mu, \nu) \mapsto (\mu - 1, \nu - 1)$. -/
theorem mul_deriv_lommelCore_add (μ ν z : ℝ)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) (h₀ : μ + ν - 1 ≠ 0) :
    z * deriv (lommelCore μ ν) z + (μ + 1 + ν) * lommelCore μ ν z =
      (μ + ν - 1) * lommelCore (μ - 1) (ν - 1) z := by
  rw [deriv_lommelCore, lommelCore_def, lommelCore_def, ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_mul_left,
    ← ((summable_lommelSeriesTermDeriv μ ν z).mul_left z).tsum_add
      ((summable_lommelSeriesTerm μ ν z).mul_left (μ + 1 + ν))]
  refine tsum_congr fun k => mul_lommelSeriesTermDeriv_add μ ν z hμν h₀ k

/-- Recurrence relation for `lommelCore` under $(\mu, \nu) \mapsto (\mu - 1, \nu + 1)$. -/
theorem mul_deriv_lommelCore_sub (μ ν z : ℝ)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) (h₀ : μ - ν - 1 ≠ 0) :
    z * deriv (lommelCore μ ν) z + (μ + 1 - ν) * lommelCore μ ν z =
      (μ - ν - 1) * lommelCore (μ - 1) (ν + 1) z := by
  rw [deriv_lommelCore, lommelCore_def, lommelCore_def, ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_mul_left,
    ← ((summable_lommelSeriesTermDeriv μ ν z).mul_left z).tsum_add
      ((summable_lommelSeriesTerm μ ν z).mul_left (μ + 1 - ν))]
  refine tsum_congr fun k => mul_lommelSeriesTermDeriv_sub μ ν z hμν h₀ k

/-- Explicit derivative of `lommelS μ ν` on $(0, \infty)$. -/
theorem hasDerivAt_lommelS (μ ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (lommelS μ ν)
      ((μ + 1) * z ^ μ * lommelCore μ ν z + z ^ (μ + 1) * deriv (lommelCore μ ν) z) z := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ (μ + 1)) ((μ + 1) * z ^ μ) z := by
    simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := μ + 1) (Or.inl hz.ne')
  have h2 : HasDerivAt (lommelCore μ ν) (deriv (lommelCore μ ν) z) z := by
    rw [deriv_lommelCore]
    exact hasDerivAt_lommelCore μ ν z
  exact h1.mul h2

theorem deriv_lommelS (μ ν : ℝ) {z : ℝ} (hz : 0 < z) :
    deriv (lommelS μ ν) z =
      (μ + 1) * z ^ μ * lommelCore μ ν z + z ^ (μ + 1) * deriv (lommelCore μ ν) z :=
  (hasDerivAt_lommelS μ ν hz).deriv

/-- **Section 1, Eq. (4b)**: First-order differential recurrence for
$s_{\mu,\nu}(z)$ with the $+$ sign:
$$\frac{d s_{\mu,\nu}}{dz} + \frac{\nu}{z} s_{\mu,\nu}(z)
  = (\mu + \nu - 1) s_{\mu-1, \nu-1}(z).$$ -/
theorem deriv_lommelS_add_div {μ ν z : ℝ} (hz : 0 < z)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) (h₀ : μ + ν - 1 ≠ 0) :
    deriv (lommelS μ ν) z + (ν / z) * lommelS μ ν z =
      (μ + ν - 1) * lommelS (μ - 1) (ν - 1) z := by
  have hpow1 : z ^ (μ + 1) = z ^ μ * z := by
    rw [Real.rpow_add_one hz.ne']
  have hpow2 : z ^ (μ - 1 + 1) = z ^ μ := by ring_nf
  rw [deriv_lommelS μ ν hz, lommelS_def, lommelS_def, hpow1, hpow2]
  have hdiv : ν / z * (z ^ μ * z * lommelCore μ ν z) = ν * z ^ μ * lommelCore μ ν z := by
    calc
      ν / z * (z ^ μ * z * lommelCore μ ν z)
        = (ν / z * z) * z ^ μ * lommelCore μ ν z := by ring
      _ = ν * z ^ μ * lommelCore μ ν z := by rw [div_mul_cancel₀ ν hz.ne']
  rw [hdiv]
  calc
    (μ + 1) * z ^ μ * lommelCore μ ν z + z ^ μ * z * deriv (lommelCore μ ν) z +
        ν * z ^ μ * lommelCore μ ν z
      = z ^ μ * (z * deriv (lommelCore μ ν) z + (μ + 1 + ν) * lommelCore μ ν z) := by ring
    _ = z ^ μ * ((μ + ν - 1) * lommelCore (μ - 1) (ν - 1) z) := by
        rw [mul_deriv_lommelCore_add μ ν z hμν h₀]
    _ = (μ + ν - 1) * (z ^ μ * lommelCore (μ - 1) (ν - 1) z) := by ring

/-- **Section 1, Eq. (4c)**: First-order differential recurrence for
$s_{\mu,\nu}(z)$ with the $-$ sign:
$$\frac{d s_{\mu,\nu}}{dz} - \frac{\nu}{z} s_{\mu,\nu}(z)
  = (\mu - \nu - 1) s_{\mu-1, \nu+1}(z).$$ -/
theorem deriv_lommelS_sub_div {μ ν z : ℝ} (hz : 0 < z)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) (h₀ : μ - ν - 1 ≠ 0) :
    deriv (lommelS μ ν) z - (ν / z) * lommelS μ ν z =
      (μ - ν - 1) * lommelS (μ - 1) (ν + 1) z := by
  have hpow1 : z ^ (μ + 1) = z ^ μ * z := by
    rw [Real.rpow_add_one hz.ne']
  have hpow2 : z ^ (μ - 1 + 1) = z ^ μ := by ring_nf
  rw [deriv_lommelS μ ν hz, lommelS_def, lommelS_def, hpow1, hpow2]
  have hdiv : ν / z * (z ^ μ * z * lommelCore μ ν z) = ν * z ^ μ * lommelCore μ ν z := by
    calc
      ν / z * (z ^ μ * z * lommelCore μ ν z)
        = (ν / z * z) * z ^ μ * lommelCore μ ν z := by ring
      _ = ν * z ^ μ * lommelCore μ ν z := by rw [div_mul_cancel₀ ν hz.ne']
  rw [hdiv]
  calc
    (μ + 1) * z ^ μ * lommelCore μ ν z + z ^ μ * z * deriv (lommelCore μ ν) z -
        ν * z ^ μ * lommelCore μ ν z
      = z ^ μ * (z * deriv (lommelCore μ ν) z + (μ + 1 - ν) * lommelCore μ ν z) := by ring
    _ = z ^ μ * ((μ - ν - 1) * lommelCore (μ - 1) (ν + 1) z) := by
        rw [mul_deriv_lommelCore_sub μ ν z hμν h₀]
    _ = (μ - ν - 1) * (z ^ μ * lommelCore (μ - 1) (ν + 1) z) := by ring

private def lommelSeriesTermDeriv2 (μ ν z : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (2 * (k : ℝ) * ((2 * k - 1 : ℕ) : ℝ) * z ^ (2 * k - 2)) / lommelDenomProd μ ν k

private lemma hasDerivAt_lommelSeriesTermDeriv (μ ν z : ℝ) (k : ℕ) :
    HasDerivAt (fun y => lommelSeriesTermDeriv μ ν y k) (lommelSeriesTermDeriv2 μ ν z k) z := by
  rcases k with _ | k
  · have hzero : (fun y => lommelSeriesTermDeriv μ ν y 0) = fun _ => 0 := by
      ext y; simp [lommelSeriesTermDeriv_def]
    rw [hzero]
    simpa [lommelSeriesTermDeriv2] using hasDerivAt_const z (0 : ℝ)
  · have h1 : HasDerivAt (fun y : ℝ => y ^ (2 * k + 1))
        (((2 * k + 1 : ℕ) : ℝ) * z ^ (2 * k)) z := by
      simpa using hasDerivAt_pow (2 * k + 1) z
    have h2 := h1.const_mul ((-1 : ℝ) ^ (k + 1) * (2 * ((k + 1 : ℕ) : ℝ)) /
      lommelDenomProd μ ν (k + 1))
    convert h2 using 1
    · ext y
      rw [lommelSeriesTermDeriv_def, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      ring
    · rw [lommelSeriesTermDeriv2, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        show 2 * (k + 1) - 2 = 2 * k by omega]
      ring

private lemma norm_lommelSeriesTermDeriv2_le (μ ν R y : ℝ) (hR : 1 ≤ R) (hy : |y| ≤ R) (k : ℕ) :
    ‖lommelSeriesTermDeriv2 μ ν y k‖ ≤ ‖lommelSeriesTerm μ ν (4 * R) k‖ := by
  rcases k with _ | k
  · simp [lommelSeriesTermDeriv2]
  · rw [lommelSeriesTermDeriv2, lommelSeriesTerm_def, norm_div, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2 * (k + 1) - 1)),
      abs_of_pos (by positivity : (0 : ℝ) < 4),
      abs_of_pos (by positivity : (0 : ℝ) < R)]
    rw [mul_pow, show (4 : ℝ) ^ (2 * (k + 1)) = (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1) by
      rw [two_mul, pow_add]]
    have hle1 : 2 * ((k + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (k + 1) := two_mul_le_four_pow (k + 1)
    have hle2 : ((2 * (k + 1) - 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (k + 1) := by
      have hsub : ((2 * (k + 1) - 1 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le (2 * (k + 1)) 1
      exact hsub.trans hle1
    have hpow : |y| ^ (2 * (k + 1) - 2) ≤ R ^ (2 * (k + 1)) :=
      (pow_le_pow_left₀ (abs_nonneg y) hy _).trans (pow_le_pow_right₀ hR (Nat.sub_le _ _))
    have hcoeff : 2 * ((k + 1 : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ) ≤
        (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1) :=
      mul_le_mul hle1 hle2 (by positivity) (by positivity)
    exact mul_le_mul hcoeff hpow (by positivity) (by positivity)

private lemma summable_lommelSeriesTermDeriv2 (μ ν z : ℝ) :
    Summable (lommelSeriesTermDeriv2 μ ν z) := by
  refine Summable.of_norm_bounded (summable_lommelSeriesTerm μ ν (4 * (|z| + 1))).norm
    fun k => norm_lommelSeriesTermDeriv2_le μ ν (|z| + 1) z ?_ ?_ k
  · linarith [abs_nonneg z]
  · linarith

private lemma hasDerivAt_deriv_lommelCore (μ ν z : ℝ) :
    HasDerivAt (deriv (lommelCore μ ν)) (∑' k : ℕ, lommelSeriesTermDeriv2 μ ν z k) z := by
  set R := |z| + 1
  have hR : 1 ≤ R := by linarith [abs_nonneg z]
  have hmem : z ∈ Set.Ioo (-R) R := by
    simp only [Set.mem_Ioo, R]
    constructor <;> linarith [neg_abs_le z, le_abs_self z]
  rw [funext (deriv_lommelCore μ ν)]
  exact hasDerivAt_tsum_of_isPreconnected
    (u := fun k => ‖lommelSeriesTerm μ ν (4 * R) k‖)
    (summable_lommelSeriesTerm μ ν (4 * R)).norm
    isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hasDerivAt_lommelSeriesTermDeriv μ ν y k)
    (fun k y hy => norm_lommelSeriesTermDeriv2_le μ ν R y hR
      (abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩) k)
    hmem (summable_lommelSeriesTermDeriv μ ν z) hmem

private lemma bessel_core_term (μ ν z : ℝ) (k : ℕ) :
    z ^ 2 * lommelSeriesTermDeriv2 μ ν z k + (2 * μ + 3) * z * lommelSeriesTermDeriv μ ν z k +
      ((μ + 1) ^ 2 - ν ^ 2) * lommelSeriesTerm μ ν z k =
      lommelDenomFactor μ ν k * lommelSeriesTerm μ ν z k := by
  rcases k with _ | k
  · simp [lommelSeriesTermDeriv2, lommelSeriesTermDeriv_def, lommelSeriesTerm_def,
      lommelDenomFactor_def]
  · rw [lommelSeriesTermDeriv2, lommelSeriesTermDeriv_def, lommelSeriesTerm_def,
      lommelDenomFactor_def, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show 2 * (k + 1) - 2 = 2 * k by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
    have h1 : z ^ 2 * z ^ (2 * k) = z ^ (2 * k + 2) := by rw [← pow_add]; ring_nf
    have h2 : z * z ^ (2 * k + 1) = z ^ (2 * k + 2) := by rw [mul_comm, ← pow_succ]
    push_cast
    calc
      z ^ 2 * ((-1 : ℝ) ^ (k + 1) * (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * z ^ (2 * k)) /
          lommelDenomProd μ ν (k + 1)) +
        (2 * μ + 3) * z * ((-1 : ℝ) ^ (k + 1) * (2 * ((k : ℝ) + 1) * z ^ (2 * k + 1)) /
          lommelDenomProd μ ν (k + 1)) +
        ((μ + 1) ^ 2 - ν ^ 2) * ((-1 : ℝ) ^ (k + 1) * z ^ (2 * k + 2) /
          lommelDenomProd μ ν (k + 1))
        = (-1 : ℝ) ^ (k + 1) / lommelDenomProd μ ν (k + 1) *
            (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (z ^ 2 * z ^ (2 * k)) +
              (2 * μ + 3) * (2 * ((k : ℝ) + 1)) * (z * z ^ (2 * k + 1)) +
              ((μ + 1) ^ 2 - ν ^ 2) * z ^ (2 * k + 2)) := by ring
      _ = ((μ + 2 * ((k : ℝ) + 1) + 1) ^ 2 - ν ^ 2) *
            ((-1 : ℝ) ^ (k + 1) * z ^ (2 * k + 2) / lommelDenomProd μ ν (k + 1)) := by
            rw [h1, h2]; ring

private lemma bessel_core_ode (μ ν z : ℝ)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) :
    z ^ 2 * deriv (deriv (lommelCore μ ν)) z + (2 * μ + 3) * z * deriv (lommelCore μ ν) z +
      ((μ + 1) ^ 2 - ν ^ 2 + z ^ 2) * lommelCore μ ν z = 1 := by
  have hsum_lhs :
      HasSum (fun k => lommelDenomFactor μ ν k * lommelSeriesTerm μ ν z k)
        (z ^ 2 * deriv (deriv (lommelCore μ ν)) z + (2 * μ + 3) * z * deriv (lommelCore μ ν) z +
          ((μ + 1) ^ 2 - ν ^ 2) * lommelCore μ ν z) := by
    have h2 : HasSum (fun k => z ^ 2 * lommelSeriesTermDeriv2 μ ν z k)
        (z ^ 2 * deriv (deriv (lommelCore μ ν)) z) := by
      rw [(hasDerivAt_deriv_lommelCore μ ν z).deriv]
      exact (summable_lommelSeriesTermDeriv2 μ ν z).hasSum.mul_left (z ^ 2)
    have h1 : HasSum (fun k => (2 * μ + 3) * z * lommelSeriesTermDeriv μ ν z k)
        ((2 * μ + 3) * z * deriv (lommelCore μ ν) z) := by
      rw [deriv_lommelCore]
      exact (summable_lommelSeriesTermDeriv μ ν z).hasSum.mul_left ((2 * μ + 3) * z)
    have h0 : HasSum (fun k => ((μ + 1) ^ 2 - ν ^ 2) * lommelSeriesTerm μ ν z k)
        (((μ + 1) ^ 2 - ν ^ 2) * lommelCore μ ν z) := by
      rw [lommelCore_def]
      exact (summable_lommelSeriesTerm μ ν z).hasSum.mul_left ((μ + 1) ^ 2 - ν ^ 2)
    exact ((h2.add h1).add h0).congr_fun fun k => (bessel_core_term μ ν z k).symm
  have hterm0 : lommelDenomFactor μ ν 0 * lommelSeriesTerm μ ν z 0 = 1 := by
    have hne : (μ + 1) ^ 2 - ν ^ 2 ≠ 0 := by
      have h0 := hμν 0; simp only [Nat.cast_zero, mul_zero, add_zero] at h0
      exact sub_ne_zero.mpr h0
    rw [lommelSeriesTerm_zero, lommelDenomFactor_def]
    simp only [Nat.cast_zero, mul_zero, add_zero, mul_one_div, div_self hne]
  have hterm_succ : ∀ k : ℕ,
      lommelDenomFactor μ ν (k + 1) * lommelSeriesTerm μ ν z (k + 1) =
        (-z ^ 2) * lommelSeriesTerm μ ν z k := by
    intro k
    have hne : lommelDenomFactor μ ν (k + 1) ≠ 0 := by
      rw [lommelDenomFactor_def]
      exact sub_ne_zero.mpr (hμν (k + 1))
    rw [lommelSeriesTerm_def, lommelSeriesTerm_def, lommelDenomProd_succ, pow_succ,
      show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    field_simp [hne]
  have htsum : ∑' k : ℕ, lommelDenomFactor μ ν k * lommelSeriesTerm μ ν z k =
      1 - z ^ 2 * lommelCore μ ν z := by
    rw [hsum_lhs.summable.tsum_eq_zero_add, hterm0]
    simp_rw [hterm_succ]
    rw [tsum_mul_left, ← lommelCore_def]
    ring
  linarith [hsum_lhs.tsum_eq, htsum]

/-- **Section 1, Eq. (2)**: The Lommel function $s_{\mu,\nu}(z)$ satisfies the
inhomogeneous Bessel differential equation
$$z^2 \frac{d^2 s_{\mu,\nu}}{dz^2} + z \frac{d s_{\mu,\nu}}{dz} + (z^2 - \nu^2) s_{\mu,\nu}(z)
  = z^{\mu+1}.$$ -/
theorem lommelS_inhomogeneous_bessel_ode {μ ν z : ℝ} (hz : 0 < z)
    (hμν : ∀ j : ℕ, (μ + 2 * (j : ℝ) + 1) ^ 2 ≠ ν ^ 2) :
    z ^ 2 * deriv (deriv (lommelS μ ν)) z + z * deriv (lommelS μ ν) z +
      (z ^ 2 - ν ^ 2) * lommelS μ ν z = z ^ (μ + 1) := by
  have hev : Filter.EventuallyEq (𝓝 z) (deriv (lommelS μ ν))
      (fun y => (μ + 1) * y ^ μ * lommelCore μ ν y + y ^ (μ + 1) * deriv (lommelCore μ ν) y) :=
    Filter.eventually_of_mem (lt_mem_nhds hz) fun y hy => deriv_lommelS μ ν hy
  have hd_pow1 : HasDerivAt (fun y : ℝ => (μ + 1) * y ^ μ) ((μ + 1) * (μ * z ^ (μ - 1))) z :=
    (Real.hasDerivAt_rpow_const (p := μ) (Or.inl hz.ne')).const_mul (μ + 1)
  have hd_pow2 : HasDerivAt (fun y : ℝ => y ^ (μ + 1)) ((μ + 1) * z ^ μ) z := by
    simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := μ + 1) (Or.inl hz.ne')
  have hd_c : HasDerivAt (lommelCore μ ν) (deriv (lommelCore μ ν) z) z := by
    rw [deriv_lommelCore]; exact hasDerivAt_lommelCore μ ν z
  have hd_c' : HasDerivAt (deriv (lommelCore μ ν)) (deriv (deriv (lommelCore μ ν)) z) z := by
    rw [(hasDerivAt_deriv_lommelCore μ ν z).deriv]; exact hasDerivAt_deriv_lommelCore μ ν z
  have hd2 : deriv (deriv (lommelS μ ν)) z =
      ((μ + 1) * (μ * z ^ (μ - 1)) * lommelCore μ ν z +
          (μ + 1) * z ^ μ * deriv (lommelCore μ ν) z) +
        ((μ + 1) * z ^ μ * deriv (lommelCore μ ν) z +
          z ^ (μ + 1) * deriv (deriv (lommelCore μ ν)) z) :=
    (((hd_pow1.mul hd_c).add (hd_pow2.mul hd_c')).congr_of_eventuallyEq hev).deriv
  have hz1 : z ^ 2 * z ^ (μ - 1) = z ^ (μ + 1) := by
    rw [← Real.rpow_two, ← Real.rpow_add hz, show (2 : ℝ) + (μ - 1) = μ + 1 by ring]
  have hz2 : z * z ^ μ = z ^ (μ + 1) := by
    rw [mul_comm, ← Real.rpow_add_one hz.ne']
  rw [hd2, deriv_lommelS μ ν hz, lommelS_def]
  have halg :
      z ^ 2 * (((μ + 1) * (μ * z ^ (μ - 1)) * lommelCore μ ν z +
          (μ + 1) * z ^ μ * deriv (lommelCore μ ν) z) +
        ((μ + 1) * z ^ μ * deriv (lommelCore μ ν) z +
          z ^ (μ + 1) * deriv (deriv (lommelCore μ ν)) z)) +
        z * ((μ + 1) * z ^ μ * lommelCore μ ν z + z ^ (μ + 1) * deriv (lommelCore μ ν) z) +
        (z ^ 2 - ν ^ 2) * (z ^ (μ + 1) * lommelCore μ ν z)
      = z ^ (μ + 1) * (z ^ 2 * deriv (deriv (lommelCore μ ν)) z +
          (2 * μ + 3) * z * deriv (lommelCore μ ν) z +
          ((μ + 1) ^ 2 - ν ^ 2 + z ^ 2) * lommelCore μ ν z) := by
    linear_combination (μ + 1) * μ * lommelCore μ ν z * hz1 +
      (2 * (μ + 1) * z * deriv (lommelCore μ ν) z + (μ + 1) * lommelCore μ ν z) * hz2
  rw [halg, bessel_core_ode μ ν z hμν, mul_one]

end Papers.arxiv_2406_19359
end
end
