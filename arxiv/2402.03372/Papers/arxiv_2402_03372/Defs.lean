module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamal Saleh, "On a Simple Continuation for
   Partial Sums", arXiv:2402.03372 (v1), https://arxiv.org/abs/2402.03372. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Operators for Partial-Sum and Partial-Product Continuations

This module defines the real-variable analytic continuations of partial sums and partial products
studied in Kamal Saleh's *On a Simple Continuation for Partial Sums* (`arXiv:2402.03372v1`),
together with the continued harmonic, generalized harmonic, and alternating harmonic functions,
the Euler–Maclaurin derivative approximation operator, and the antiderivative summation
operators.

## Main declarations

- `Papers.arxiv_2402_03372.contSum`, `Papers.arxiv_2402_03372.contSumOne`: generalized partial
  sum $\sum_{k=y}^x f(k) := L(x - y + 1) + \sum_{k=0}^\infty (f(k + y) - f(k + x + 1))$ and its
  $y = 1$ specialization.
- `Papers.arxiv_2402_03372.contProd`, `Papers.arxiv_2402_03372.contProdOne`: generalized
  partial product
  $\prod_{k=y}^x f(k) := L^{x - y + 1} \prod_{k=0}^\infty \frac{f(k + y)}{f(k + x + 1)}$
  and its $y = 1$ specialization.
- `Papers.arxiv_2402_03372.harmonicCont`, `Papers.arxiv_2402_03372.genHarmonicCont`,
  `Papers.arxiv_2402_03372.altHarmonicCont`: continuations $H_x$, $H_x^{(m)}$, and $\bar{H}_x$.
- `Papers.arxiv_2402_03372.derivApprox`: derivative-based function approximation
  $(\lfloor x \rfloor - x) f'(x) + L - \sum_{k=0}^\infty f'(k + x + 1)$.
- `Papers.arxiv_2402_03372.antidiffContSum`, `Papers.arxiv_2402_03372.antidiffContSumLower`:
  upper-bound and lower-bound antiderivative summation formulas.
- Empty-sum/empty-product rules (`contSum_self_sub_one`, `contProd_self_sub_one`), one-based
  index shifts (`contSum_eq_tsum_one_based`, `contProd_eq_tprod_one_based`), and reflection
  identities (`contSum_reflection`, `contProd_reflection`).

## Source correspondence

- `ref.tex`:
  - Section 2.1 (`ref.tex:55-56`): `contSumOne`.
  - Section 2.2 (`ref.tex:67`): `contSum`.
  - Section 2.3 (`ref.tex:71-79`): `contProdOne`, `contProd`.
  - Section 3.1 (`ref.tex:82`): `contSum_self_sub_one`, `contProd_self_sub_one`,
    `contSum_reflection`, `contProd_reflection`.
  - Section 4.1 (`ref.tex:112-114`): `harmonicCont`, `genHarmonicCont`, `altHarmonicCont`.
  - Section 4.2 (`ref.tex:122`): `derivApprox`.
  - Section 4.3 (`ref.tex:149, 152`): `antidiffContSum`, `antidiffContSumLower`.

## Formalization Notes

None in the definitions of this module; see `README.md#formalization-notes` for source
formula sign and offset discrepancies addressed in later modules.
-/

public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2402_03372

/-- Generalized continuation of the partial sum $\sum_{k=y}^x f(k)$ with asymptotic limit $L$,
defined by $L(x - y + 1) + \sum_{k=0}^\infty (f(k + y) - f(k + x + 1))$. -/
def contSum (f : ℝ → ℝ) (L y x : ℝ) : ℝ :=
  L * (x - y + 1) + ∑' k : ℕ, (f ((k : ℝ) + y) - f ((k : ℝ) + x + 1))

/-- Definitional unfolding of `contSum`. -/
theorem contSum_def (f : ℝ → ℝ) (L y x : ℝ) :
    contSum f L y x = L * (x - y + 1) + ∑' k : ℕ, (f ((k : ℝ) + y) - f ((k : ℝ) + x + 1)) := by
  delta contSum; rfl

/-- Base continuation of the partial sum $\sum_{k=1}^x f(k)$ with lower bound $y = 1$. -/
def contSumOne (f : ℝ → ℝ) (L x : ℝ) : ℝ :=
  contSum f L 1 x

/-- Definitional unfolding of `contSumOne`. -/
theorem contSumOne_def (f : ℝ → ℝ) (L x : ℝ) :
    contSumOne f L x = L * x + ∑' k : ℕ, (f ((k : ℝ) + 1) - f ((k : ℝ) + x + 1)) := by
  delta contSumOne
  rw [contSum_def]
  simp only [sub_add_cancel]

/-- Generalized continuation of the partial product $\prod_{k=y}^x f(k)$ with asymptotic limit $L$,
defined by $L^{x - y + 1} \prod_{k=0}^\infty \frac{f(k + y)}{f(k + x + 1)}$. -/
def contProd (f : ℝ → ℝ) (L y x : ℝ) : ℝ :=
  L ^ (x - y + 1) * ∏' k : ℕ, (f ((k : ℝ) + y) / f ((k : ℝ) + x + 1))

/-- Definitional unfolding of `contProd`. -/
theorem contProd_def (f : ℝ → ℝ) (L y x : ℝ) :
    contProd f L y x = L ^ (x - y + 1) * ∏' k : ℕ, (f ((k : ℝ) + y) / f ((k : ℝ) + x + 1)) := by
  delta contProd; rfl

/-- Base continuation of the partial product $\prod_{k=1}^x f(k)$ with lower bound $y = 1$. -/
def contProdOne (f : ℝ → ℝ) (L x : ℝ) : ℝ :=
  contProd f L 1 x

/-- Definitional unfolding of `contProdOne`. -/
theorem contProdOne_def (f : ℝ → ℝ) (L x : ℝ) :
    contProdOne f L x = L ^ x * ∏' k : ℕ, (f ((k : ℝ) + 1) / f ((k : ℝ) + x + 1)) := by
  delta contProdOne
  rw [contProd_def]
  simp only [sub_add_cancel]

/-- Analytic continuation of the harmonic numbers
$H_x = \sum_{k=1}^\infty (\frac{1}{k} - \frac{1}{k + x})$. -/
def harmonicCont (x : ℝ) : ℝ :=
  contSumOne (fun t : ℝ ↦ t⁻¹) 0 x

/-- Definitional unfolding of `harmonicCont`. -/
theorem harmonicCont_def (x : ℝ) :
    harmonicCont x = contSumOne (fun t : ℝ ↦ t⁻¹) 0 x := by
  delta harmonicCont; rfl

/-- Analytic continuation of the generalized harmonic numbers of order $m$,
$H_x^{(m)} = \sum_{k=1}^\infty (\frac{1}{k^m} - \frac{1}{(k + x)^m})$. -/
def genHarmonicCont (m : ℕ) (x : ℝ) : ℝ :=
  contSumOne (fun t : ℝ ↦ (t ^ m)⁻¹) 0 x

/-- Definitional unfolding of `genHarmonicCont`. -/
theorem genHarmonicCont_def (m : ℕ) (x : ℝ) :
    genHarmonicCont m x = contSumOne (fun t : ℝ ↦ (t ^ m)⁻¹) 0 x := by
  delta genHarmonicCont; rfl

/-- Analytic continuation of the alternating harmonic numbers $\bar{H}_x$, defined as $0$ at
$x = 0$ and
$\ln 2 + \cos(\pi x)(\frac{1}{2}(\psi(\frac{x+1}{2}) - \psi(\frac{x}{2})) - \frac{1}{x})$
for $x \ne 0$. -/
def altHarmonicCont (x : ℝ) : ℝ :=
  if x = 0 then 0
  else Real.log 2 + Real.cos (Real.pi * x) *
    ((1 / 2) * (Real.digamma ((x + 1) / 2) - Real.digamma (x / 2)) - 1 / x)

/-- Definitional unfolding of `altHarmonicCont`. -/
theorem altHarmonicCont_def (x : ℝ) :
    altHarmonicCont x = if x = 0 then 0
      else Real.log 2 + Real.cos (Real.pi * x) *
        ((1 / 2) * (Real.digamma ((x + 1) / 2) - Real.digamma (x / 2)) - 1 / x) := by
  delta altHarmonicCont; rfl

/-- Derivative-based approximation
$(\lfloor x \rfloor - x) f'(x) + L - \sum_{k=0}^\infty f'(k + x + 1)$
derived by differentiating the Euler–Maclaurin identity equated with `contSum`. -/
def derivApprox (f : ℝ → ℝ) (L x : ℝ) : ℝ :=
  ((⌊x⌋ : ℝ) - x) * deriv f x + (L - ∑' k : ℕ, deriv f ((k : ℝ) + x + 1))

/-- Definitional unfolding of `derivApprox`. -/
theorem derivApprox_def (f : ℝ → ℝ) (L x : ℝ) :
    derivApprox f L x =
      ((⌊x⌋ : ℝ) - x) * deriv f x + (L - ∑' k : ℕ, deriv f ((k : ℝ) + x + 1)) := by
  delta derivApprox; rfl

/-- Upper-bound antiderivative summation operator $(\star)$ expressing $\sum_{k=y}^x F(k)$ in
terms of integrals of $\sum_{k=y}^t f(k)$. -/
def antidiffContSum (f F : ℝ → ℝ) (L y x : ℝ) : ℝ :=
  (∫ t in (y - 1)..x, contSum f L y t) +
    (F y - ∫ t in (y - 1)..y, contSum f L y t) * (x - y + 1)

/-- Definitional unfolding of `antidiffContSum`. -/
theorem antidiffContSum_def (f F : ℝ → ℝ) (L y x : ℝ) :
    antidiffContSum f F L y x =
      (∫ t in (y - 1)..x, contSum f L y t) +
        (F y - ∫ t in (y - 1)..y, contSum f L y t) * (x - y + 1) := by
  delta antidiffContSum; rfl

/-- Lower-bound antiderivative summation operator expressing $\sum_{k=y}^x F(k)$ in terms of
integrals of $\sum_{k=t}^x f(k)$. -/
def antidiffContSumLower (f F : ℝ → ℝ) (L y x : ℝ) : ℝ :=
  (∫ t in (x + 1)..y, contSum f L t x) +
    (F x + ∫ t in x..(x + 1), contSum f L t x) * (x - y + 1)

/-- Definitional unfolding of `antidiffContSumLower`. -/
theorem antidiffContSumLower_def (f F : ℝ → ℝ) (L y x : ℝ) :
    antidiffContSumLower f F L y x =
      (∫ t in (x + 1)..y, contSum f L t x) +
        (F x + ∫ t in x..(x + 1), contSum f L t x) * (x - y + 1) := by
  delta antidiffContSumLower; rfl

/-! ### Immediate algebraic, empty-range, and reflection identities -/

/-- One-based index form of `contSum`:
$\mathrm{contSum}(f, L, y, x) =
L(x - y + 1) + \sum_{k=1}^\infty (f(k + y - 1) - f(k + x))$. -/
theorem contSum_eq_tsum_one_based (f : ℝ → ℝ) (L y x : ℝ) :
    contSum f L y x =
      L * (x - y + 1) + ∑' k : ℕ, (f ((k + 1 : ℕ) + y - 1) - f ((k + 1 : ℕ) + x)) := by
  rw [contSum_def]
  congr 1
  refine tsum_congr fun k ↦ ?_
  push_cast
  ring_nf

/-- One-based index form of `contSumOne`:
$\mathrm{contSumOne}(f, L, x) = L x + \sum_{k=1}^\infty (f(k) - f(k + x))$. -/
theorem contSumOne_eq_tsum_one_based (f : ℝ → ℝ) (L x : ℝ) :
    contSumOne f L x = L * x + ∑' k : ℕ, (f (k + 1 : ℕ) - f ((k + 1 : ℕ) + x)) := by
  delta contSumOne
  rw [contSum_eq_tsum_one_based]
  simp only [sub_add_cancel, add_sub_cancel_right]

/-- One-based index form of `contProd`:
$\mathrm{contProd}(f, L, y, x) =
L^{x - y + 1} \prod_{k=1}^\infty \frac{f(k + y - 1)}{f(k + x)}$. -/
theorem contProd_eq_tprod_one_based (f : ℝ → ℝ) (L y x : ℝ) :
    contProd f L y x =
      L ^ (x - y + 1) * ∏' k : ℕ, (f ((k + 1 : ℕ) + y - 1) / f ((k + 1 : ℕ) + x)) := by
  rw [contProd_def]
  congr 1
  refine tprod_congr fun k ↦ ?_
  push_cast
  ring_nf

/-- Empty-sum rule: $\sum_{k=y}^{y-1} f(k) = 0$. -/
@[simp, grind =]
theorem contSum_self_sub_one (f : ℝ → ℝ) (L y : ℝ) :
    contSum f L y (y - 1) = 0 := by
  rw [contSum_def]
  have hlin : L * (y - 1 - y + 1) = 0 := by ring
  have hsum : (∑' k : ℕ, (f ((k : ℝ) + y) - f ((k : ℝ) + (y - 1) + 1))) = 0 := by
    have h0 : (fun k : ℕ ↦ f ((k : ℝ) + y) - f ((k : ℝ) + (y - 1) + 1)) = fun _ ↦ 0 := by
      ext k; ring_nf
    rw [h0, tsum_zero]
  linarith

/-- Empty-sum rule at $y = 1$: $\mathrm{contSumOne}(f, L, 0) = 0$. -/
@[simp, grind =]
theorem contSumOne_zero (f : ℝ → ℝ) (L : ℝ) :
    contSumOne f L 0 = 0 := by
  delta contSumOne
  simpa using contSum_self_sub_one f L 1

/-- Empty-product rule: $\prod_{k=y}^{y-1} f(k) = 1$ when $f(k + y) \ne 0$ for all
$k \in \mathbb{N}$. -/
theorem contProd_self_sub_one (f : ℝ → ℝ) (L y : ℝ) (hf : ∀ k : ℕ, f ((k : ℝ) + y) ≠ 0) :
    contProd f L y (y - 1) = 1 := by
  rw [contProd_def]
  have hexp : y - 1 - y + 1 = 0 := by ring
  have hprod : (∏' k : ℕ, (f ((k : ℝ) + y) / f ((k : ℝ) + (y - 1) + 1))) = 1 := by
    have h1 : (fun k : ℕ ↦ f ((k : ℝ) + y) / f ((k : ℝ) + (y - 1) + 1)) = fun _ ↦ 1 := by
      ext k
      have harg : (k : ℝ) + (y - 1) + 1 = (k : ℝ) + y := by ring
      rw [harg]
      exact div_self (hf k)
    rw [h1, tprod_one]
  rw [hexp, Real.rpow_zero, hprod, mul_one]

/-- Empty-product rule at $y = 1$: $\mathrm{contProdOne}(f, L, 0) = 1$ when
$f(k + 1) \ne 0$ for all $k \in \mathbb{N}$. -/
theorem contProdOne_zero (f : ℝ → ℝ) (L : ℝ) (hf : ∀ k : ℕ, f ((k : ℝ) + 1) ≠ 0) :
    contProdOne f L 0 = 1 := by
  delta contProdOne
  simpa using contProd_self_sub_one f L 1 hf

/-- Reflection identity for continued sums:
$\mathrm{contSum}(f, L, y, x) = -\mathrm{contSum}(f, L, x + 1, y - 1)$. -/
theorem contSum_reflection (f : ℝ → ℝ) (L y x : ℝ) :
    contSum f L y x = -contSum f L (x + 1) (y - 1) := by
  rw [contSum_def, contSum_def]
  have hlin : -(L * (y - 1 - (x + 1) + 1)) = L * (x - y + 1) := by ring
  have hterm : (∑' k : ℕ, (f ((k : ℝ) + (x + 1)) - f ((k : ℝ) + (y - 1) + 1))) =
      ∑' k : ℕ, -(f ((k : ℝ) + y) - f ((k : ℝ) + x + 1)) := by
    refine tsum_congr fun k ↦ ?_
    ring_nf
  rw [hterm, tsum_neg]
  linarith

/-- Reflection identity for continued products (reciprocal-function form):
$\mathrm{contProd}(f, L, y, x) =
\mathrm{contProd}(t \mapsto f(t)^{-1}, L^{-1}, x + 1, y - 1)$
for $L \ge 0$. -/
theorem contProd_reflection_inv_fun (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) (y x : ℝ) :
    contProd f L y x = contProd (fun t ↦ (f t)⁻¹) L⁻¹ (x + 1) (y - 1) := by
  rw [contProd_def, contProd_def, Real.inv_rpow hL, ← Real.rpow_neg hL]
  have hexp : -(y - 1 - (x + 1) + 1) = x - y + 1 := by ring
  rw [hexp]
  congr 1
  refine tprod_congr fun k ↦ ?_
  rw [inv_div_inv]
  congr 1 <;> ring_nf

/-- Reflection identity for continued products (reciprocal-value form):
$\mathrm{contProd}(f, L, y, x) = (\mathrm{contProd}(f, L, x + 1, y - 1))^{-1}$
for $L \ge 0$ when the shifted ratio product converges to a nonzero value. -/
theorem contProd_reflection (f : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L) (y x : ℝ) {p : ℝ} (hp : p ≠ 0)
    (hm : HasProd (fun k : ℕ ↦ f ((k : ℝ) + (x + 1)) / f ((k : ℝ) + (y - 1) + 1)) p) :
    contProd f L y x = (contProd f L (x + 1) (y - 1))⁻¹ := by
  rw [contProd_def, contProd_def, mul_inv, ← Real.rpow_neg hL]
  have hexp : -(y - 1 - (x + 1) + 1) = x - y + 1 := by ring
  rw [hexp, hm.tprod_eq]
  have hcongr : (∏' k : ℕ, (f ((k : ℝ) + y) / f ((k : ℝ) + x + 1))) =
      ∏' k : ℕ, (f ((k : ℝ) + (x + 1)) / f ((k : ℝ) + (y - 1) + 1))⁻¹ := by
    refine tprod_congr fun k ↦ ?_
    rw [inv_div]
    congr 1 <;> ring_nf
  have hinv : HasProd
      (fun k : ℕ ↦ (f ((k : ℝ) + (x + 1)) / f ((k : ℝ) + (y - 1) + 1))⁻¹) p⁻¹ := by
    simpa only [HasProd, Finset.prod_inv_distrib] using hm.inv₀ hp
  exact congrArg (L ^ (x - y + 1) * ·) (hcongr.trans hinv.tprod_eq)

/-- Harmonic continuation vanishes at $x = 0$. -/
@[simp, grind =]
theorem harmonicCont_zero : harmonicCont 0 = 0 := by
  rw [harmonicCont_def, contSumOne_zero]

/-- Generalized harmonic continuation vanishes at $x = 0$. -/
@[simp, grind =]
theorem genHarmonicCont_zero (m : ℕ) : genHarmonicCont m 0 = 0 := by
  rw [genHarmonicCont_def, contSumOne_zero]

/-- Alternating harmonic continuation vanishes at $x = 0$. -/
@[simp, grind =]
theorem altHarmonicCont_zero : altHarmonicCont 0 = 0 := by
  simp [altHarmonicCont_def]

end Papers.arxiv_2402_03372
