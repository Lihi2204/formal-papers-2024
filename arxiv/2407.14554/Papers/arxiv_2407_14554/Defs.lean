module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vilma D'Souza, Shantha Kumari Kurumujji,
   Arjun K. Rathie, "On the Distributions of Product and Quotient of two Independent
   $\hat{I}$-function variates", arXiv:2407.14554v1, https://arxiv.org/abs/2407.14554.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Inversion
public import Mathlib.Analysis.MellinInversion
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log

import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Rathie's $I$-Function, the $\hat{I}$-Function, and Fox's $H$-Function

This module formalizes the parameter structures, Mellin--Barnes Gamma-product kernels,
convergence exponents $\Delta$ and $\Delta_1$, contour-abscissa admissibility conditions,
inverse-Mellin representations on $(0, \infty)$ and `Complex.slitPlane`, parameter-algebra
operations (scaling, shifting, reflection, and block concatenation), and the fundamental scaling
and power-multiplication identities for Rathie's $I$-function, the $\hat{I}$-function, and
Fox's $H$-function.

## Main declarations

* `Papers.«arxiv-2407.14554».RathieParams`: parameter bundle $(a_j, e_j, A_j)_{j=1}^p$ and
  $(b_j, f_j, B_j)_{j=1}^q$ with $0 \le m \le q$, $0 \le n \le p$, and $e_j, f_j, A_j, B_j > 0$.
* `Papers.«arxiv-2407.14554».RathieParams.IsHatI`,
  `Papers.«arxiv-2407.14554».RathieParams.IsFoxH`: specialization predicates for the
  $\hat{I}$-function ($A_j = 1$ for $j < n$, $B_j = 1$ for $j < m$) and Fox's $H$-function
  ($A_j = 1$ and $B_j = 1$ for all $j$).
* `Papers.«arxiv-2407.14554».gammaPow`: fractional Gamma power $\Gamma^B(w)$ matching
  `Complex.Gamma w` at $B = 1$ and $\exp(B \cdot \mathrm{logGamma}(w))$ otherwise.
* `Papers.«arxiv-2407.14554».rathieKernel`, `Papers.«arxiv-2407.14554».hatIKernel`,
  `Papers.«arxiv-2407.14554».foxHKernel`: Mellin--Barnes Gamma ratios $\theta(s)$.
* `Papers.«arxiv-2407.14554».RathieParams.delta`,
  `Papers.«arxiv-2407.14554».RathieParams.IsValidAbscissa`: convergence exponent $\Delta$ and
  contour-separation / branch-cut admissibility conditions.
* `Papers.«arxiv-2407.14554».rathieIFunction`,
  `Papers.«arxiv-2407.14554».holomorphicRathieIFunction`,
  `Papers.«arxiv-2407.14554».hatIFunction`, `Papers.«arxiv-2407.14554».foxHFunction`:
  Mellin--Barnes integral representations via `MeasureTheory.mellinInv` and
  `MeasureTheory.holomorphicMellinInv`.
* `Papers.«arxiv-2407.14554».RathieParams.scaleDiv`,
  `Papers.«arxiv-2407.14554».RathieParams.shift`,
  `Papers.«arxiv-2407.14554».RathieParams.reflect`,
  `Papers.«arxiv-2407.14554».RathieParams.concat`,
  `Papers.«arxiv-2407.14554».RathieParams.prodParams`,
  `Papers.«arxiv-2407.14554».RathieParams.quotParams`,
  `Papers.«arxiv-2407.14554».RathieParams.selfQuotParams`: parameter transformations.
* `Papers.«arxiv-2407.14554».hatIFunction_rpow`,
  `Papers.«arxiv-2407.14554».rpow_mul_hatIFunction`: scaling and power-multiplication identities.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.14554`, Section 1):
* Equations `(1)`--`(4)` (`\label{I}`, `\label{Iphi}`, `\label{Icond}`, `\label{Idelta}`):
  `RathieParams`, `rathieKernel`, `RathieParams.delta`, `rathieIFunction`,
  `holomorphicRathieIFunction`.
* Equations `(5)`--`(8)` (`\label{hatI}`, `\label{hatItheta}`, `\label{hatIdelta}`):
  `RathieParams.IsHatI`, `hatIKernel`, `hatIFunction`, `hatIKernel_eq_rathieKernel`,
  `hatIFunction_eq_rathieIFunction`.
* Fox's $H$-function reduction: `RathieParams.IsFoxH`, `foxHKernel`, `foxHFunction`,
  `foxHFunction_eq_hatIFunction`.
* Equations `(10)`--`(11)` (`\label{prop1}`, `\label{prop2}`):
  `hatIFunction_rpow`, `rpow_mul_hatIFunction`.
-/

@[expose] public section

open Complex Real Filter Set Topology MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2407_14554

/-! ### Parameter Bundles for Rathie's $I$-Function -/

/-- Parameter bundle $(a_j, e_j, A_j)_{j=1}^p$ and $(b_j, f_j, B_j)_{j=1}^q$ for Rathie's
$I$-function $I_{p,q}^{m,n}(z)$, with $0 \le m \le q$, $0 \le n \le p$, and positive multipliers
and exponents $e_j, f_j, A_j, B_j > 0$. -/
@[ext]
structure RathieParams (p q m n : ℕ) where
  /-- Order inequality $m \le q$. -/
  hm : m ≤ q
  /-- Order inequality $n \le p$. -/
  hn : n ≤ p
  /-- Upper complex location parameters $a_j$ ($1 \le j \le p$). -/
  a : Fin p → ℂ
  /-- Upper positive scaling parameters $e_j$ ($1 \le j \le p$). -/
  e : Fin p → ℝ
  /-- Upper positive exponent parameters $A_j$ ($1 \le j \le p$). -/
  A : Fin p → ℝ
  /-- Lower complex location parameters $b_j$ ($1 \le j \le q$). -/
  b : Fin q → ℂ
  /-- Lower positive scaling parameters $f_j$ ($1 \le j \le q$). -/
  f : Fin q → ℝ
  /-- Lower positive exponent parameters $B_j$ ($1 \le j \le q$). -/
  B : Fin q → ℝ
  /-- Positivity of upper scaling parameters $e_j > 0$. -/
  he : ∀ j : Fin p, 0 < e j
  /-- Positivity of upper exponent parameters $A_j > 0$. -/
  hA : ∀ j : Fin p, 0 < A j
  /-- Positivity of lower scaling parameters $f_j > 0$. -/
  hf : ∀ j : Fin q, 0 < f j
  /-- Positivity of lower exponent parameters $B_j > 0$. -/
  hB : ∀ j : Fin q, 0 < B j

namespace RathieParams

/-- Predicate characterizing $\hat{I}$-function parameters: $A_j = 1$ for $j < n$ and
$B_j = 1$ for $j < m$. -/
def IsHatI {p q m n : ℕ} (P : RathieParams p q m n) : Prop :=
  (∀ j : Fin p, j.val < n → P.A j = 1) ∧ (∀ j : Fin q, j.val < m → P.B j = 1)

/-- Predicate characterizing Fox's $H$-function parameters: $A_j = 1$ for all $j$ and
$B_j = 1$ for all $j$. -/
def IsFoxH {p q m n : ℕ} (P : RathieParams p q m n) : Prop :=
  (∀ j : Fin p, P.A j = 1) ∧ (∀ j : Fin q, P.B j = 1)

/-- Every Fox $H$-function parameter bundle satisfies `IsHatI`. -/
theorem IsFoxH.isHatI {p q m n : ℕ} {P : RathieParams p q m n} (hP : P.IsFoxH) : P.IsHatI :=
  ⟨fun j _ ↦ hP.1 j, fun j _ ↦ hP.2 j⟩

/-- Convergence exponent $\Delta$ for Rathie's $I$-function:
$\Delta = \sum_{j=1}^m B_j f_j - \sum_{j=m+1}^q B_j f_j + \sum_{j=1}^n A_j e_j -
\sum_{j=n+1}^p A_j e_j$. -/
noncomputable def delta {p q m n : ℕ} (P : RathieParams p q m n) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m), P.B j * P.f j) -
  (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val), P.B j * P.f j) +
  (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n), P.A j * P.e j) -
  (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val), P.A j * P.e j)

/-- Unfolding lemma for `RathieParams.delta`. -/
theorem delta_def {p q m n : ℕ} (P : RathieParams p q m n) :
    P.delta =
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m), P.B j * P.f j) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val), P.B j * P.f j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n), P.A j * P.e j) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val), P.A j * P.e j) :=
  rfl

/-- For $\hat{I}$-function parameters (`P.IsHatI`), $\Delta$ simplifies to $\Delta_1$ where
$B_j = 1$ for $j < m$ and $A_j = 1$ for $j < n$. -/
theorem delta_eq_hatIDelta {p q m n : ℕ} {P : RathieParams p q m n} (hP : P.IsHatI) :
    P.delta =
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m), P.f j) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val), P.B j * P.f j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n), P.e j) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val), P.A j * P.e j) := by
  rw [delta_def]
  congr 1
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hP.2 j (Finset.mem_filter.mp hj).2, one_mul]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hP.1 j (Finset.mem_filter.mp hj).2, one_mul]

/-- Admissibility of a vertical contour abscissa `c` for the inverse-Mellin line
$s = -(c + i y)$:
1. $-(b_j).\mathrm{re} / f_j < c$ for $j < m$ (numerator $\Gamma(b_j + f_j u)$ has positive real
   part, placing poles of $\Gamma(b_j - f_j s)$ to the right of the contour),
2. $c < (1 - (a_j).\mathrm{re}) / e_j$ for $j < n$ (numerator $\Gamma(1 - a_j - e_j u)$ has
   positive real part, placing poles of $\Gamma(1 - a_j + e_j s)$ to the left of the contour),
3. denominator arguments $1 - b_j - f_j(c + i y)$ ($m \le j$) and $a_j + e_j(c + i y)$ ($n \le j$)
   remain in `Complex.slitPlane` whenever $B_j \ne 1$ or $A_j \ne 1$. -/
def IsValidAbscissa {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ) : Prop :=
  (∀ j : Fin q, j.val < m → -(P.b j).re / P.f j < c) ∧
  (∀ j : Fin p, j.val < n → c < (1 - (P.a j).re) / P.e j) ∧
  (∀ j : Fin q, m ≤ j.val → P.B j = 1 ∨ c < (1 - (P.b j).re) / P.f j) ∧
  (∀ j : Fin p, n ≤ j.val → P.A j = 1 ∨ -(P.a j).re / P.e j < c)

/-- Unfolding lemma for `IsValidAbscissa`. -/
theorem IsValidAbscissa_def {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ) :
    P.IsValidAbscissa c ↔
      (∀ j : Fin q, j.val < m → -(P.b j).re / P.f j < c) ∧
      (∀ j : Fin p, j.val < n → c < (1 - (P.a j).re) / P.e j) ∧
      (∀ j : Fin q, m ≤ j.val → P.B j = 1 ∨ c < (1 - (P.b j).re) / P.f j) ∧
      (∀ j : Fin p, n ≤ j.val → P.A j = 1 ∨ -(P.a j).re / P.e j < c) :=
  Iff.rfl

/-- Along any vertical line `u = c + y * I` at a valid abscissa `c`, every lower numerator
argument `P.b j + P.f j * u` (`j < m`) has strictly positive real part. -/
theorem re_b_add_mul_pos {p q m n : ℕ} {P : RathieParams p q m n} {c : ℝ}
    (hc : P.IsValidAbscissa c) {j : Fin q} (hj : j.val < m) (y : ℝ) :
    0 < (P.b j + (P.f j : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)).re := by
  have h1 := hc.1 j hj
  have hfj := P.hf j
  rw [div_lt_iff₀ hfj] at h1
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
    zero_mul]
  linarith

/-- Along any vertical line `u = c + y * I` at a valid abscissa `c`, every upper numerator
argument `1 - P.a j - P.e j * u` (`j < n`) has strictly positive real part. -/
theorem re_one_sub_a_sub_mul_pos {p q m n : ℕ} {P : RathieParams p q m n} {c : ℝ}
    (hc : P.IsValidAbscissa c) {j : Fin p} (hj : j.val < n) (y : ℝ) :
    0 < (1 - P.a j - (P.e j : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)).re := by
  have h1 := hc.2.1 j hj
  have hej := P.he j
  rw [lt_div_iff₀ hej] at h1
  simp only [sub_re, one_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, zero_mul]
  linarith

/-- Along any vertical line `u = c + y * I` at a valid abscissa `c`, every lower denominator
argument `1 - P.b j - P.f j * u` (`m ≤ j`) lies in `Complex.slitPlane` whenever `P.B j ≠ 1`. -/
theorem one_sub_b_sub_mul_mem_slitPlane {p q m n : ℕ} {P : RathieParams p q m n} {c : ℝ}
    (hc : P.IsValidAbscissa c) {j : Fin q} (hj : m ≤ j.val) (hB : P.B j ≠ 1) (y : ℝ) :
    1 - P.b j - (P.f j : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hc.2.2.1 j hj with h1 | hre
  · exact absurd h1 hB
  · left
    have hfj := P.hf j
    rw [lt_div_iff₀ hfj] at hre
    simp only [sub_re, one_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      mul_one, sub_zero, zero_mul]
    linarith

/-- Along any vertical line `u = c + y * I` at a valid abscissa `c`, every upper denominator
argument `P.a j + P.e j * u` (`n ≤ j`) lies in `Complex.slitPlane` whenever `P.A j ≠ 1`. -/
theorem a_add_mul_mem_slitPlane {p q m n : ℕ} {P : RathieParams p q m n} {c : ℝ}
    (hc : P.IsValidAbscissa c) {j : Fin p} (hj : n ≤ j.val) (hA : P.A j ≠ 1) (y : ℝ) :
    P.a j + (P.e j : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hc.2.2.2 j hj with h1 | hre
  · exact absurd h1 hA
  · left
    have hej := P.he j
    rw [div_lt_iff₀ hej] at hre
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
      zero_mul]
    linarith

end RathieParams

/-! ### Fractional Gamma Powers and Mellin--Barnes Kernels -/

/-- Fractional complex power $\Gamma^B(w)$, equal to `Complex.Gamma w` when `B = 1` and
`Complex.exp ((B : ℂ) * TauCeti.logGamma w)` otherwise. -/
noncomputable def gammaPow (B : ℝ) (w : ℂ) : ℂ :=
  if B = 1 then Complex.Gamma w else Complex.exp ((B : ℂ) * TauCeti.logGamma w)

/-- Unfolding lemma for `gammaPow`. -/
theorem gammaPow_def (B : ℝ) (w : ℂ) :
    gammaPow B w =
      if B = 1 then Complex.Gamma w else Complex.exp ((B : ℂ) * TauCeti.logGamma w) :=
  rfl

/-- At exponent `B = 1`, `gammaPow 1 w` equals `Complex.Gamma w`. -/
@[simp]
theorem gammaPow_one (w : ℂ) : gammaPow 1 w = Complex.Gamma w := by
  simp [gammaPow_def]

/-- On `Complex.slitPlane`, `gammaPow B w` always equals
`Complex.exp ((B : ℂ) * TauCeti.logGamma w)`. -/
theorem gammaPow_eq_exp_logGamma {B : ℝ} {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    gammaPow B w = Complex.exp ((B : ℂ) * TauCeti.logGamma w) := by
  rw [gammaPow_def]
  split_ifs with hB
  · subst hB
    rw [Complex.ofReal_one, one_mul, TauCeti.exp_logGamma hw]
  · rfl

/-- `gammaPow B w` is nonvanishing on `Complex.slitPlane`. -/
theorem gammaPow_ne_zero {B : ℝ} {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    gammaPow B w ≠ 0 := by
  rw [gammaPow_eq_exp_logGamma hw]
  exact Complex.exp_ne_zero _

/-- Modulus identity `‖gammaPow B w‖ = ‖Complex.Gamma w‖ ^ B` on `Complex.slitPlane`. -/
theorem norm_gammaPow {B : ℝ} {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ‖gammaPow B w‖ = ‖Complex.Gamma w‖ ^ B := by
  have hne : ‖Complex.Gamma w‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (by rw [← TauCeti.exp_logGamma hw]; exact Complex.exp_ne_zero _)
  rw [gammaPow_eq_exp_logGamma hw, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero, TauCeti.logGamma_re hw,
    Real.rpow_def_of_pos (lt_of_le_of_ne (norm_nonneg _) hne.symm), mul_comm]

/-- Holomorphy of `gammaPow B` on `Complex.slitPlane`. -/
theorem differentiableOn_gammaPow (B : ℝ) :
    DifferentiableOn ℂ (gammaPow B) Complex.slitPlane := by
  intro w hw
  have heq : EqOn (gammaPow B) (fun z ↦ Complex.exp ((B : ℂ) * TauCeti.logGamma z))
      Complex.slitPlane := fun z hz ↦ gammaPow_eq_exp_logGamma hz
  refine (((TauCeti.differentiableOn_logGamma w hw).const_mul (B : ℂ)).cexp).congr heq ?_
  exact heq hw

/-- Mellin--Barnes Gamma-ratio kernel $\theta(s)$ for Rathie's $I$-function (eq. `(2)`):
$$\theta(s) = \frac{\prod_{j=1}^m \Gamma^{B_j}(b_j - f_j s)
  \prod_{j=1}^n \Gamma^{A_j}(1 - a_j + e_j s)}
  {\prod_{j=m+1}^q \Gamma^{B_j}(1 - b_j + f_j s)
  \prod_{j=n+1}^p \Gamma^{A_j}(a_j - e_j s)}.$$ -/
noncomputable def rathieKernel {p q m n : ℕ} (P : RathieParams p q m n) (s : ℂ) : ℂ :=
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
      gammaPow (P.B j) (P.b j - (P.f j : ℂ) * s)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
      gammaPow (P.A j) (1 - P.a j + (P.e j : ℂ) * s))) /
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
      gammaPow (P.B j) (1 - P.b j + (P.f j : ℂ) * s)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
      gammaPow (P.A j) (P.a j - (P.e j : ℂ) * s)))

/-- Unfolding lemma for `rathieKernel`. -/
theorem rathieKernel_def {p q m n : ℕ} (P : RathieParams p q m n) (s : ℂ) :
    rathieKernel P s =
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
          gammaPow (P.B j) (P.b j - (P.f j : ℂ) * s)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
          gammaPow (P.A j) (1 - P.a j + (P.e j : ℂ) * s))) /
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
          gammaPow (P.B j) (1 - P.b j + (P.f j : ℂ) * s)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
          gammaPow (P.A j) (P.a j - (P.e j : ℂ) * s))) :=
  rfl

/-- Mellin--Barnes Gamma-ratio kernel $\theta(s)$ for the $\hat{I}$-function (eq. `(6)`), where the
numerator Gamma factors have unit exponents. -/
noncomputable def hatIKernel {p q m n : ℕ} (P : RathieParams p q m n) (s : ℂ) : ℂ :=
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
      Complex.Gamma (P.b j - (P.f j : ℂ) * s)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
      Complex.Gamma (1 - P.a j + (P.e j : ℂ) * s))) /
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
      gammaPow (P.B j) (1 - P.b j + (P.f j : ℂ) * s)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
      gammaPow (P.A j) (P.a j - (P.e j : ℂ) * s)))

/-- Unfolding lemma for `hatIKernel`. -/
theorem hatIKernel_def {p q m n : ℕ} (P : RathieParams p q m n) (s : ℂ) :
    hatIKernel P s =
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
          Complex.Gamma (P.b j - (P.f j : ℂ) * s)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
          Complex.Gamma (1 - P.a j + (P.e j : ℂ) * s))) /
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
          gammaPow (P.B j) (1 - P.b j + (P.f j : ℂ) * s)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
          gammaPow (P.A j) (P.a j - (P.e j : ℂ) * s))) :=
  rfl

/-- Mellin--Barnes Gamma-ratio kernel $\theta(s)$ for Fox's $H$-function, where all Gamma exponents
equal $1$. -/
noncomputable def foxHKernel {p q m n : ℕ} (P : RathieParams p q m n) (s : ℂ) : ℂ :=
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
      Complex.Gamma (P.b j - (P.f j : ℂ) * s)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
      Complex.Gamma (1 - P.a j + (P.e j : ℂ) * s))) /
  ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
      Complex.Gamma (1 - P.b j + (P.f j : ℂ) * s)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
      Complex.Gamma (P.a j - (P.e j : ℂ) * s)))

/-- Unfolding lemma for `foxHKernel`. -/
theorem foxHKernel_def {p q m n : ℕ} (P : RathieParams p q m n) (s : ℂ) :
    foxHKernel P s =
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
          Complex.Gamma (P.b j - (P.f j : ℂ) * s)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
          Complex.Gamma (1 - P.a j + (P.e j : ℂ) * s))) /
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
          Complex.Gamma (1 - P.b j + (P.f j : ℂ) * s)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
          Complex.Gamma (P.a j - (P.e j : ℂ) * s))) :=
  rfl

/-- For $\hat{I}$-function parameters (`P.IsHatI`), `hatIKernel P s = rathieKernel P s` for every
`s : ℂ`. -/
theorem hatIKernel_eq_rathieKernel {p q m n : ℕ} {P : RathieParams p q m n} (hP : P.IsHatI)
    (s : ℂ) :
    hatIKernel P s = rathieKernel P s := by
  rw [hatIKernel_def, rathieKernel_def]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [hP.2 j (Finset.mem_filter.mp hj).2, gammaPow_one]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [hP.1 j (Finset.mem_filter.mp hj).2, gammaPow_one]

/-- For Fox $H$-function parameters (`P.IsFoxH`), `foxHKernel P s = hatIKernel P s` for every
`s : ℂ`. -/
theorem foxHKernel_eq_hatIKernel {p q m n : ℕ} {P : RathieParams p q m n} (hP : P.IsFoxH)
    (s : ℂ) :
    foxHKernel P s = hatIKernel P s := by
  rw [foxHKernel_def, hatIKernel_def]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hP.2 j, gammaPow_one]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hP.1 j, gammaPow_one]

/-- Reflected kernel identity: `rathieKernel P (-u)` with explicit positive-sign arguments. -/
theorem rathieKernel_neg {p q m n : ℕ} (P : RathieParams p q m n) (u : ℂ) :
    rathieKernel P (-u) =
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
          gammaPow (P.B j) (P.b j + (P.f j : ℂ) * u)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
          gammaPow (P.A j) (1 - P.a j - (P.e j : ℂ) * u))) /
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
          gammaPow (P.B j) (1 - P.b j - (P.f j : ℂ) * u)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
          gammaPow (P.A j) (P.a j + (P.e j : ℂ) * u))) := by
  rw [rathieKernel_def]
  simp only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]

/-- Reflected kernel identity for `hatIKernel P (-u)`. -/
theorem hatIKernel_neg {p q m n : ℕ} (P : RathieParams p q m n) (u : ℂ) :
    hatIKernel P (-u) =
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
          Complex.Gamma (P.b j + (P.f j : ℂ) * u)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
          Complex.Gamma (1 - P.a j - (P.e j : ℂ) * u))) /
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
          gammaPow (P.B j) (1 - P.b j - (P.f j : ℂ) * u)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
          gammaPow (P.A j) (P.a j + (P.e j : ℂ) * u))) := by
  rw [hatIKernel_def]
  simp only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]

/-! ### Mellin--Barnes Definitions of Rathie's $I$-Function, $\hat{I}$-Function, and $H$-Function -/

/-- Rathie's $I$-function on $(0, \infty)$ along vertical contour abscissa `c`, defined via
`mellinInv c (fun u ↦ rathieKernel P (-u)) x`. -/
noncomputable def rathieIFunction {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ) (x : ℝ) : ℂ :=
  mellinInv c (fun u ↦ rathieKernel P (-u)) x

/-- Unfolding lemma for `rathieIFunction`. -/
theorem rathieIFunction_def {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ) :
    rathieIFunction P c = mellinInv c (fun u ↦ rathieKernel P (-u)) :=
  rfl

/-- Pointwise evaluation of `rathieIFunction`. -/
@[simp]
theorem rathieIFunction_apply {p q m n : ℕ} (P : RathieParams p q m n) (c x : ℝ) :
    rathieIFunction P c x = mellinInv c (fun u ↦ rathieKernel P (-u)) x :=
  rfl

/-- Sectorial holomorphic continuation of Rathie's $I$-function on `Complex.slitPlane` along
vertical contour abscissa `c`, defined via `MeasureTheory.holomorphicMellinInv`. -/
noncomputable def holomorphicRathieIFunction {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ)
    (z : ℂ) : ℂ :=
  MeasureTheory.holomorphicMellinInv c (fun u ↦ rathieKernel P (-u)) z

/-- Unfolding lemma for `holomorphicRathieIFunction`. -/
theorem holomorphicRathieIFunction_def {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ) :
    holomorphicRathieIFunction P c =
      MeasureTheory.holomorphicMellinInv c (fun u ↦ rathieKernel P (-u)) :=
  rfl

/-- On `(0, ∞)`, `holomorphicRathieIFunction` restricts to `rathieIFunction`. -/
theorem holomorphicRathieIFunction_ofReal {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ)
    {x : ℝ} (hx : 0 < x) :
    holomorphicRathieIFunction P c x = rathieIFunction P c x :=
  MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv c (fun u ↦ rathieKernel P (-u)) hx

/-- The $\hat{I}$-function on $(0, \infty)$ along vertical contour abscissa `c`, defined via
`mellinInv c (fun u ↦ hatIKernel P (-u)) x`. -/
noncomputable def hatIFunction {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ) (x : ℝ) : ℂ :=
  mellinInv c (fun u ↦ hatIKernel P (-u)) x

/-- Unfolding lemma for `hatIFunction`. -/
theorem hatIFunction_def {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ) :
    hatIFunction P c = mellinInv c (fun u ↦ hatIKernel P (-u)) :=
  rfl

/-- Pointwise evaluation of `hatIFunction`. -/
@[simp]
theorem hatIFunction_apply {p q m n : ℕ} (P : RathieParams p q m n) (c x : ℝ) :
    hatIFunction P c x = mellinInv c (fun u ↦ hatIKernel P (-u)) x :=
  rfl

/-- Sectorial holomorphic continuation of the $\hat{I}$-function on `Complex.slitPlane` along
vertical contour abscissa `c`, defined via `MeasureTheory.holomorphicMellinInv` (eq. `(6)`). -/
noncomputable def holomorphicHatIFunction {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ)
    (z : ℂ) : ℂ :=
  MeasureTheory.holomorphicMellinInv c (fun u ↦ hatIKernel P (-u)) z

/-- Unfolding lemma for `holomorphicHatIFunction`. -/
theorem holomorphicHatIFunction_def {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ) :
    holomorphicHatIFunction P c =
      MeasureTheory.holomorphicMellinInv c (fun u ↦ hatIKernel P (-u)) :=
  rfl

/-- Pointwise evaluation of `holomorphicHatIFunction`. -/
@[simp]
theorem holomorphicHatIFunction_apply {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ) (z : ℂ) :
    holomorphicHatIFunction P c z =
      MeasureTheory.holomorphicMellinInv c (fun u ↦ hatIKernel P (-u)) z :=
  rfl

/-- On `(0, ∞)`, `holomorphicHatIFunction` restricts to `hatIFunction`. -/
theorem holomorphicHatIFunction_ofReal {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ)
    {x : ℝ} (hx : 0 < x) :
    holomorphicHatIFunction P c x = hatIFunction P c x :=
  MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv c (fun u ↦ hatIKernel P (-u)) hx

/-- Whenever `P.IsHatI`, `holomorphicHatIFunction P c = holomorphicRathieIFunction P c`. -/
theorem holomorphicHatIFunction_eq_holomorphicRathieIFunction {p q m n : ℕ}
    {P : RathieParams p q m n} (hP : P.IsHatI) (c : ℝ) :
    holomorphicHatIFunction P c = holomorphicRathieIFunction P c := by
  ext z
  simp only [holomorphicHatIFunction_apply, holomorphicRathieIFunction_def,
    hatIKernel_eq_rathieKernel hP]

/-- Fox's $H$-function on $(0, \infty)$ along vertical contour abscissa `c`, defined via
`mellinInv c (fun u ↦ foxHKernel P (-u)) x`. -/
noncomputable def foxHFunction {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ) (x : ℝ) : ℂ :=
  mellinInv c (fun u ↦ foxHKernel P (-u)) x

/-- Unfolding lemma for `foxHFunction`. -/
theorem foxHFunction_def {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ) :
    foxHFunction P c = mellinInv c (fun u ↦ foxHKernel P (-u)) :=
  rfl

/-- Pointwise evaluation of `foxHFunction`. -/
@[simp]
theorem foxHFunction_apply {p q m n : ℕ} (P : RathieParams p q m n) (c x : ℝ) :
    foxHFunction P c x = mellinInv c (fun u ↦ foxHKernel P (-u)) x :=
  rfl

/-- Whenever `P.IsHatI`, `hatIFunction P c = rathieIFunction P c`. -/
theorem hatIFunction_eq_rathieIFunction {p q m n : ℕ} {P : RathieParams p q m n} (hP : P.IsHatI)
    (c : ℝ) :
    hatIFunction P c = rathieIFunction P c := by
  ext x
  simp only [hatIFunction_apply, rathieIFunction_apply, hatIKernel_eq_rathieKernel hP]

/-- Whenever `P.IsFoxH`, `foxHFunction P c = hatIFunction P c`. -/
theorem foxHFunction_eq_hatIFunction {p q m n : ℕ} {P : RathieParams p q m n} (hP : P.IsFoxH)
    (c : ℝ) :
    foxHFunction P c = hatIFunction P c := by
  ext x
  simp only [foxHFunction_apply, hatIFunction_apply, foxHKernel_eq_hatIKernel hP]

/-! ### Parameter Transformations & Properties `(9)`--`(10)` -/

namespace RathieParams

/-- Rescale all scaling parameters $(e_j, f_j)$ by dividing by $\sigma > 0$ (eq. `(9)`). -/
noncomputable def scaleDiv {p q m n : ℕ} (P : RathieParams p q m n) {σ : ℝ} (hσ : 0 < σ) :
    RathieParams p q m n where
  hm := P.hm
  hn := P.hn
  a := P.a
  e := fun j ↦ P.e j / σ
  A := P.A
  b := P.b
  f := fun j ↦ P.f j / σ
  B := P.B
  he := fun j ↦ div_pos (P.he j) hσ
  hA := P.hA
  hf := fun j ↦ div_pos (P.hf j) hσ
  hB := P.hB

@[simp] theorem scaleDiv_a {p q m n : ℕ} (P : RathieParams p q m n) {σ : ℝ} (hσ : 0 < σ)
    (j : Fin p) : (P.scaleDiv hσ).a j = P.a j := rfl
@[simp] theorem scaleDiv_e {p q m n : ℕ} (P : RathieParams p q m n) {σ : ℝ} (hσ : 0 < σ)
    (j : Fin p) : (P.scaleDiv hσ).e j = P.e j / σ := rfl
@[simp] theorem scaleDiv_A {p q m n : ℕ} (P : RathieParams p q m n) {σ : ℝ} (hσ : 0 < σ)
    (j : Fin p) : (P.scaleDiv hσ).A j = P.A j := rfl
@[simp] theorem scaleDiv_b {p q m n : ℕ} (P : RathieParams p q m n) {σ : ℝ} (hσ : 0 < σ)
    (j : Fin q) : (P.scaleDiv hσ).b j = P.b j := rfl
@[simp] theorem scaleDiv_f {p q m n : ℕ} (P : RathieParams p q m n) {σ : ℝ} (hσ : 0 < σ)
    (j : Fin q) : (P.scaleDiv hσ).f j = P.f j / σ := rfl
@[simp] theorem scaleDiv_B {p q m n : ℕ} (P : RathieParams p q m n) {σ : ℝ} (hσ : 0 < σ)
    (j : Fin q) : (P.scaleDiv hσ).B j = P.B j := rfl

/-- Shift all location parameters by $(a_j, b_j) \mapsto (a_j + \sigma e_j, b_j + \sigma f_j)$
(eq. `(10)`). -/
def shift {p q m n : ℕ} (P : RathieParams p q m n) (σ : ℂ) : RathieParams p q m n where
  hm := P.hm
  hn := P.hn
  a := fun j ↦ P.a j + σ * (P.e j : ℂ)
  e := P.e
  A := P.A
  b := fun j ↦ P.b j + σ * (P.f j : ℂ)
  f := P.f
  B := P.B
  he := P.he
  hA := P.hA
  hf := P.hf
  hB := P.hB

@[simp] theorem shift_a {p q m n : ℕ} (P : RathieParams p q m n) (σ : ℂ) (j : Fin p) :
    (P.shift σ).a j = P.a j + σ * (P.e j : ℂ) := rfl
@[simp] theorem shift_e {p q m n : ℕ} (P : RathieParams p q m n) (σ : ℂ) (j : Fin p) :
    (P.shift σ).e j = P.e j := rfl
@[simp] theorem shift_A {p q m n : ℕ} (P : RathieParams p q m n) (σ : ℂ) (j : Fin p) :
    (P.shift σ).A j = P.A j := rfl
@[simp] theorem shift_b {p q m n : ℕ} (P : RathieParams p q m n) (σ : ℂ) (j : Fin q) :
    (P.shift σ).b j = P.b j + σ * (P.f j : ℂ) := rfl
@[simp] theorem shift_f {p q m n : ℕ} (P : RathieParams p q m n) (σ : ℂ) (j : Fin q) :
    (P.shift σ).f j = P.f j := rfl
@[simp] theorem shift_B {p q m n : ℕ} (P : RathieParams p q m n) (σ : ℂ) (j : Fin q) :
    (P.shift σ).B j = P.B j := rfl

/-- Reciprocal reflection of parameters $(a_j, e_j, A_j)_{1}^p \leftrightarrow
(1 - b_j, f_j, B_j)_{1}^q$ and $(b_j, f_j, B_j)_{1}^q \leftrightarrow
(1 - a_j, e_j, A_j)_{1}^p$, swapping $(p, q, m, n) \mapsto (q, p, n, m)$ (used in Theorem 2). -/
def reflect {p q m n : ℕ} (P : RathieParams p q m n) : RathieParams q p n m where
  hm := P.hn
  hn := P.hm
  a := fun j ↦ 1 - P.b j
  e := P.f
  A := P.B
  b := fun j ↦ 1 - P.a j
  f := P.e
  B := P.A
  he := P.hf
  hA := P.hB
  hf := P.he
  hB := P.hA

@[simp] theorem reflect_a {p q m n : ℕ} (P : RathieParams p q m n) (j : Fin q) :
    P.reflect.a j = 1 - P.b j := rfl
@[simp] theorem reflect_e {p q m n : ℕ} (P : RathieParams p q m n) (j : Fin q) :
    P.reflect.e j = P.f j := rfl
@[simp] theorem reflect_A {p q m n : ℕ} (P : RathieParams p q m n) (j : Fin q) :
    P.reflect.A j = P.B j := rfl
@[simp] theorem reflect_b {p q m n : ℕ} (P : RathieParams p q m n) (j : Fin p) :
    P.reflect.b j = 1 - P.a j := rfl
@[simp] theorem reflect_f {p q m n : ℕ} (P : RathieParams p q m n) (j : Fin p) :
    P.reflect.f j = P.e j := rfl
@[simp] theorem reflect_B {p q m n : ℕ} (P : RathieParams p q m n) (j : Fin p) :
    P.reflect.B j = P.A j := rfl

/-- Re-indexing equivalence `Fin (p₁ + p₂) ≃ Fin p₁ ⊕ Fin p₂` ordering the first `n₁` indices
from `Fin p₁`, then the first `n₂` indices from `Fin p₂`, then the remaining `p₁ - n₁` indices
from `Fin p₁`, and finally the remaining `p₂ - n₂` indices from `Fin p₂`. -/
def blockSplitEquiv {p₁ p₂ n₁ n₂ : ℕ} (hn₁ : n₁ ≤ p₁) (hn₂ : n₂ ≤ p₂) :
    Fin (p₁ + p₂) ≃ Fin p₁ ⊕ Fin p₂ where
  toFun k :=
    if h1 : k.val < n₁ then
      Sum.inl ⟨k.val, lt_of_lt_of_le h1 hn₁⟩
    else if h2 : k.val < n₁ + n₂ then
      Sum.inr ⟨k.val - n₁, by omega⟩
    else if h3 : k.val < p₁ + n₂ then
      Sum.inl ⟨k.val - n₂, by omega⟩
    else
      Sum.inr ⟨k.val - p₁, by omega⟩
  invFun s := match s with
    | Sum.inl i =>
      if i.val < n₁ then ⟨i.val, by omega⟩ else ⟨i.val + n₂, by omega⟩
    | Sum.inr j =>
      if j.val < n₂ then ⟨n₁ + j.val, by omega⟩ else ⟨p₁ + j.val, by omega⟩
  left_inv k := by
    by_cases h1 : k.val < n₁
    · simp [h1]
    · by_cases h2 : k.val < n₁ + n₂
      · have hsub : k.val - n₁ < n₂ := by omega
        simp only [h1, h2, hsub, ↓reduceDIte, ↓reduceIte]
        ext
        dsimp only
        omega
      · by_cases h3 : k.val < p₁ + n₂
        · have hsub : ¬ (k.val - n₂ < n₁) := by omega
          simp only [h1, h2, h3, hsub, ↓reduceDIte, ↓reduceIte]
          ext
          dsimp only
          omega
        · have hsub : ¬ (k.val - p₁ < n₂) := by omega
          simp only [h1, h2, h3, hsub, ↓reduceDIte, ↓reduceIte]
          ext
          dsimp only
          omega
  right_inv s := by
    cases s with
    | inl i =>
      by_cases h1 : i.val < n₁
      · simp [h1]
      · have g1 : ¬ (i.val + n₂ < n₁) := by omega
        have g2 : ¬ (i.val + n₂ < n₁ + n₂) := by omega
        have g3 : i.val + n₂ < p₁ + n₂ := by omega
        simp only [h1, g1, g2, g3, ↓reduceDIte, ↓reduceIte]
        congr 1
        ext
        dsimp only
        omega
    | inr j =>
      by_cases h1 : j.val < n₂
      · have g1 : ¬ (n₁ + j.val < n₁) := by omega
        have g2 : n₁ + j.val < n₁ + n₂ := by omega
        simp only [h1, g1, g2, ↓reduceDIte, ↓reduceIte]
        congr 1
        ext
        dsimp only
        omega
      · have g1 : ¬ (p₁ + j.val < n₁) := by omega
        have g2 : ¬ (p₁ + j.val < n₁ + n₂) := by omega
        have g3 : ¬ (p₁ + j.val < p₁ + n₂) := by omega
        simp only [h1, g1, g2, g3, ↓reduceDIte, ↓reduceIte]
        congr 1
        ext
        dsimp only
        omega

/-- Index-membership characterization for `blockSplitEquiv`: an index `k : Fin (p₁ + p₂)` has
`k.val < n₁ + n₂` iff `blockSplitEquiv` sends `k` to an index in the left block (`i.val < n₁` or
`j.val < n₂`). -/
theorem blockSplitEquiv_lt_iff {p₁ p₂ n₁ n₂ : ℕ} (hn₁ : n₁ ≤ p₁) (hn₂ : n₂ ≤ p₂)
    (k : Fin (p₁ + p₂)) :
    k.val < n₁ + n₂ ↔
      match blockSplitEquiv hn₁ hn₂ k with
      | Sum.inl i => i.val < n₁
      | Sum.inr j => j.val < n₂ := by
  simp only [blockSplitEquiv, Equiv.coe_fn_mk]
  split_ifs with h1 h2 h3 <;> constructor <;> intro h <;> dsimp only at * <;> omega

/-- Block concatenation of two parameter bundles `P₁` and `P₂`, placing the `n₁` and `n₂` blocks
first so that `IsHatI` and `IsFoxH` are preserved. -/
def concat {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ} (P₁ : RathieParams p₁ q₁ m₁ n₁)
    (P₂ : RathieParams p₂ q₂ m₂ n₂) :
    RathieParams (p₁ + p₂) (q₁ + q₂) (m₁ + m₂) (n₁ + n₂) where
  hm := Nat.add_le_add P₁.hm P₂.hm
  hn := Nat.add_le_add P₁.hn P₂.hn
  a := fun k ↦ Sum.elim P₁.a P₂.a (blockSplitEquiv P₁.hn P₂.hn k)
  e := fun k ↦ Sum.elim P₁.e P₂.e (blockSplitEquiv P₁.hn P₂.hn k)
  A := fun k ↦ Sum.elim P₁.A P₂.A (blockSplitEquiv P₁.hn P₂.hn k)
  b := fun k ↦ Sum.elim P₁.b P₂.b (blockSplitEquiv P₁.hm P₂.hm k)
  f := fun k ↦ Sum.elim P₁.f P₂.f (blockSplitEquiv P₁.hm P₂.hm k)
  B := fun k ↦ Sum.elim P₁.B P₂.B (blockSplitEquiv P₁.hm P₂.hm k)
  he := fun k ↦ by cases blockSplitEquiv P₁.hn P₂.hn k with
    | inl i => exact P₁.he i
    | inr j => exact P₂.he j
  hA := fun k ↦ by cases blockSplitEquiv P₁.hn P₂.hn k with
    | inl i => exact P₁.hA i
    | inr j => exact P₂.hA j
  hf := fun k ↦ by cases blockSplitEquiv P₁.hm P₂.hm k with
    | inl i => exact P₁.hf i
    | inr j => exact P₂.hf j
  hB := fun k ↦ by cases blockSplitEquiv P₁.hm P₂.hm k with
    | inl i => exact P₁.hB i
    | inr j => exact P₂.hB j

@[simp] theorem concat_a {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ} (P₁ : RathieParams p₁ q₁ m₁ n₁)
    (P₂ : RathieParams p₂ q₂ m₂ n₂) (k : Fin (p₁ + p₂)) :
    (P₁.concat P₂).a k = Sum.elim P₁.a P₂.a (blockSplitEquiv P₁.hn P₂.hn k) := rfl
@[simp] theorem concat_e {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ} (P₁ : RathieParams p₁ q₁ m₁ n₁)
    (P₂ : RathieParams p₂ q₂ m₂ n₂) (k : Fin (p₁ + p₂)) :
    (P₁.concat P₂).e k = Sum.elim P₁.e P₂.e (blockSplitEquiv P₁.hn P₂.hn k) := rfl
@[simp] theorem concat_A {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ} (P₁ : RathieParams p₁ q₁ m₁ n₁)
    (P₂ : RathieParams p₂ q₂ m₂ n₂) (k : Fin (p₁ + p₂)) :
    (P₁.concat P₂).A k = Sum.elim P₁.A P₂.A (blockSplitEquiv P₁.hn P₂.hn k) := rfl
@[simp] theorem concat_b {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ} (P₁ : RathieParams p₁ q₁ m₁ n₁)
    (P₂ : RathieParams p₂ q₂ m₂ n₂) (k : Fin (q₁ + q₂)) :
    (P₁.concat P₂).b k = Sum.elim P₁.b P₂.b (blockSplitEquiv P₁.hm P₂.hm k) := rfl
@[simp] theorem concat_f {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ} (P₁ : RathieParams p₁ q₁ m₁ n₁)
    (P₂ : RathieParams p₂ q₂ m₂ n₂) (k : Fin (q₁ + q₂)) :
    (P₁.concat P₂).f k = Sum.elim P₁.f P₂.f (blockSplitEquiv P₁.hm P₂.hm k) := rfl
@[simp] theorem concat_B {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ} (P₁ : RathieParams p₁ q₁ m₁ n₁)
    (P₂ : RathieParams p₂ q₂ m₂ n₂) (k : Fin (q₁ + q₂)) :
    (P₁.concat P₂).B k = Sum.elim P₁.B P₂.B (blockSplitEquiv P₁.hm P₂.hm k) := rfl

/-- `scaleDiv` preserves `IsHatI`. -/
theorem IsHatI.scaleDiv {p q m n : ℕ} {P : RathieParams p q m n} (hP : P.IsHatI)
    {σ : ℝ} (hσ : 0 < σ) : (P.scaleDiv hσ).IsHatI :=
  hP

/-- `shift` preserves `IsHatI`. -/
theorem IsHatI.shift {p q m n : ℕ} {P : RathieParams p q m n} (hP : P.IsHatI)
    (σ : ℂ) : (P.shift σ).IsHatI :=
  hP

/-- `reflect` preserves `IsHatI`. -/
theorem IsHatI.reflect {p q m n : ℕ} {P : RathieParams p q m n} (hP : P.IsHatI) :
    P.reflect.IsHatI :=
  ⟨hP.2, hP.1⟩

/-- `concat` preserves `IsHatI`. -/
theorem IsHatI.concat {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ} {P₁ : RathieParams p₁ q₁ m₁ n₁}
    {P₂ : RathieParams p₂ q₂ m₂ n₂} (hP₁ : P₁.IsHatI) (hP₂ : P₂.IsHatI) :
    (P₁.concat P₂).IsHatI := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [blockSplitEquiv_lt_iff P₁.hn P₂.hn] at hk
    change Sum.elim P₁.A P₂.A (blockSplitEquiv P₁.hn P₂.hn k) = 1
    cases heq : blockSplitEquiv P₁.hn P₂.hn k with
    | inl i => rw [heq] at hk; exact hP₁.1 i hk
    | inr j => rw [heq] at hk; exact hP₂.1 j hk
  · rw [blockSplitEquiv_lt_iff P₁.hm P₂.hm] at hk
    change Sum.elim P₁.B P₂.B (blockSplitEquiv P₁.hm P₂.hm k) = 1
    cases heq : blockSplitEquiv P₁.hm P₂.hm k with
    | inl i => rw [heq] at hk; exact hP₁.2 i hk
    | inr j => rw [heq] at hk; exact hP₂.2 j hk

/-- `scaleDiv` preserves `IsFoxH`. -/
theorem IsFoxH.scaleDiv {p q m n : ℕ} {P : RathieParams p q m n} (hP : P.IsFoxH)
    {σ : ℝ} (hσ : 0 < σ) : (P.scaleDiv hσ).IsFoxH :=
  hP

/-- `shift` preserves `IsFoxH`. -/
theorem IsFoxH.shift {p q m n : ℕ} {P : RathieParams p q m n} (hP : P.IsFoxH)
    (σ : ℂ) : (P.shift σ).IsFoxH :=
  hP

/-- `reflect` preserves `IsFoxH`. -/
theorem IsFoxH.reflect {p q m n : ℕ} {P : RathieParams p q m n} (hP : P.IsFoxH) :
    P.reflect.IsFoxH :=
  ⟨hP.2, hP.1⟩

/-- `concat` preserves `IsFoxH`. -/
theorem IsFoxH.concat {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ} {P₁ : RathieParams p₁ q₁ m₁ n₁}
    {P₂ : RathieParams p₂ q₂ m₂ n₂} (hP₁ : P₁.IsFoxH) (hP₂ : P₂.IsFoxH) :
    (P₁.concat P₂).IsFoxH := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · change Sum.elim P₁.A P₂.A (blockSplitEquiv P₁.hn P₂.hn k) = 1
    cases blockSplitEquiv P₁.hn P₂.hn k with
    | inl i => exact hP₁.1 i
    | inr j => exact hP₂.1 j
  · change Sum.elim P₁.B P₂.B (blockSplitEquiv P₁.hm P₂.hm k) = 1
    cases blockSplitEquiv P₁.hm P₂.hm k with
    | inl i => exact hP₁.2 i
    | inr j => exact hP₂.2 j

/-- Parameter bundle for the product distribution in Theorem 1 (eq. `(27)`):
concatenation of `(P₁.shift (s₁ / σ)).scaleDiv (inv_pos.mpr hμ)` and
`(P₂.shift (s₂ / μ)).scaleDiv (inv_pos.mpr hσ)` (scaling `e_j, f_j` by `μ` and `e'_j, f'_j` by
`σ`). -/
noncomputable def prodParams {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (P₁ : RathieParams p₁ q₁ m₁ n₁) (P₂ : RathieParams p₂ q₂ m₂ n₂)
    {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (s₁ s₂ : ℝ) :
    RathieParams (p₁ + p₂) (q₁ + q₂) (m₁ + m₂) (n₁ + n₂) :=
  ((P₁.shift ((s₁ / σ : ℝ) : ℂ)).scaleDiv (inv_pos.mpr hμ)).concat
    ((P₂.shift ((s₂ / μ : ℝ) : ℂ)).scaleDiv (inv_pos.mpr hσ))

/-- Unfolding lemma for `prodParams`. -/
theorem prodParams_def {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (P₁ : RathieParams p₁ q₁ m₁ n₁) (P₂ : RathieParams p₂ q₂ m₂ n₂)
    {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (s₁ s₂ : ℝ) :
    P₁.prodParams P₂ hσ hμ s₁ s₂ =
      ((P₁.shift ((s₁ / σ : ℝ) : ℂ)).scaleDiv (inv_pos.mpr hμ)).concat
        ((P₂.shift ((s₂ / μ : ℝ) : ℂ)).scaleDiv (inv_pos.mpr hσ)) :=
  rfl

/-- Parameter bundle for the quotient distribution in Theorem 2 (eq. `(33)`):
concatenation of `(P₁.shift (s₁ / σ)).scaleDiv (inv_pos.mpr hμ)` and
`((P₂.shift (s₂ / μ)).reflect).scaleDiv (inv_pos.mpr hσ)`. -/
noncomputable def quotParams {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (P₁ : RathieParams p₁ q₁ m₁ n₁) (P₂ : RathieParams p₂ q₂ m₂ n₂)
    {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (s₁ s₂ : ℝ) :
    RathieParams (p₁ + q₂) (q₁ + p₂) (m₁ + n₂) (n₁ + m₂) :=
  ((P₁.shift ((s₁ / σ : ℝ) : ℂ)).scaleDiv (inv_pos.mpr hμ)).concat
    (((P₂.shift ((s₂ / μ : ℝ) : ℂ)).reflect).scaleDiv (inv_pos.mpr hσ))

/-- Unfolding lemma for `quotParams`. -/
theorem quotParams_def {p₁ q₁ m₁ n₁ p₂ q₂ m₂ n₂ : ℕ}
    (P₁ : RathieParams p₁ q₁ m₁ n₁) (P₂ : RathieParams p₂ q₂ m₂ n₂)
    {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (s₁ s₂ : ℝ) :
    P₁.quotParams P₂ hσ hμ s₁ s₂ =
      ((P₁.shift ((s₁ / σ : ℝ) : ℂ)).scaleDiv (inv_pos.mpr hμ)).concat
        (((P₂.shift ((s₂ / μ : ℝ) : ℂ)).reflect).scaleDiv (inv_pos.mpr hσ)) :=
  rfl

/-- Parameter bundle for the equal-parameter quotient distribution in Corollary 2 (eq. `(44)`):
concatenation of `P.shift ((s₁ + s₂) / r)` and `P.reflect`. -/
noncomputable def selfQuotParams {p q m n : ℕ} (P : RathieParams p q m n) (r s₁ s₂ : ℝ) :
    RathieParams (p + q) (q + p) (m + n) (n + m) :=
  (P.shift (((s₁ + s₂) / r : ℝ) : ℂ)).concat P.reflect

end RathieParams

/-! ### Identities `(9)` and `(10)` for the $\hat{I}$-Function -/

/-- **Identity `(9)` (`\label{prop1}`, complex sector)**: for $\sigma > 0$ and
$z \in \mathbb{C} \setminus (-\infty, 0]$ with $|\arg z| \cdot \sigma < \pi$ (so the principal
branch satisfies $\log(z^\sigma) = \sigma \log z$),
$$\hat{I}_{p,q}^{m,n}\left[z^\sigma \;\middle|\; (a_j, e_j, A_j), (b_j, f_j, B_j)\right] =
  \frac{1}{\sigma} \hat{I}_{p,q}^{m,n}\left[z \;\middle|\;
  (a_j, e_j/\sigma, A_j), (b_j, f_j/\sigma, B_j)\right].$$ -/
theorem holomorphicHatIFunction_cpow {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (harg : |z.arg| * σ < Real.pi) :
    holomorphicHatIFunction P c (z ^ (σ : ℂ)) =
      (((1 / σ : ℝ) : ℂ)) * holomorphicHatIFunction (P.scaleDiv hσ) (c * σ) z := by
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hlog_pow : Complex.log (z ^ (σ : ℂ)) = Complex.log z * (σ : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hz_ne]
    refine Complex.log_exp ?_ ?_
    · have him : (Complex.log z * (σ : ℂ)).im = z.arg * σ := by
        simp [Complex.log_im]
      rw [him]
      exact (abs_lt.mp (by rwa [abs_mul, abs_of_pos hσ])).1
    · have him : (Complex.log z * (σ : ℂ)).im = z.arg * σ := by
        simp [Complex.log_im]
      rw [him]
      exact (abs_lt.mp (by rwa [abs_mul, abs_of_pos hσ])).2.le
  simp only [holomorphicHatIFunction_apply, MeasureTheory.holomorphicMellinInv_apply]
  have hker : ∀ y : ℝ,
      hatIKernel P (-((c : ℂ) + (y : ℂ) * Complex.I)) =
      hatIKernel (P.scaleDiv hσ) (-(((c * σ : ℝ) : ℂ) + ((σ * y : ℝ) : ℂ) * Complex.I)) := by
    intro y
    have hmul_eq : ∀ r : ℝ,
        (r : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I) =
        ((r / σ : ℝ) : ℂ) * (((c * σ : ℝ) : ℂ) + ((σ * y : ℝ) : ℂ) * Complex.I) := by
      intro r
      have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
      push_cast
      field_simp [hσ_ne]
    simp only [hatIKernel_neg, RathieParams.scaleDiv, hmul_eq]
  have hexp : ∀ y : ℝ,
      Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * Complex.log (z ^ (σ : ℂ))) =
      Complex.exp (-(((c * σ : ℝ) : ℂ) + ((σ * y : ℝ) : ℂ) * Complex.I) * Complex.log z) := by
    intro y
    rw [hlog_pow]
    congr 1
    push_cast
    ring
  have hfn : (fun y : ℝ ↦
      Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * Complex.log (z ^ (σ : ℂ))) •
        hatIKernel P (-((c : ℂ) + (y : ℂ) * Complex.I))) =
      fun y : ℝ ↦
        (fun t : ℝ ↦ Complex.exp (-(((c * σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) •
          hatIKernel (P.scaleDiv hσ) (-(((c * σ : ℝ) : ℂ) + (t : ℂ) * Complex.I))) (σ * y) := by
    ext y
    dsimp only
    rw [hexp y, hker y]
  rw [hfn, Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Complex.exp (-(((c * σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) •
      hatIKernel (P.scaleDiv hσ) (-(((c * σ : ℝ) : ℂ) + (t : ℂ) * Complex.I))) σ,
    abs_of_pos (inv_pos.mpr hσ)]
  simp only [real_smul, smul_eq_mul]
  push_cast
  ring

/-- **Identity `(10)` (`\label{prop2}`, complex sector)**: for
$z \in \mathbb{C} \setminus (-\infty, 0]$ and $\sigma \in \mathbb{R}$,
$$z^\sigma \hat{I}_{p,q}^{m,n}\left[z \;\middle|\; (a_j, e_j, A_j), (b_j, f_j, B_j)\right] =
  \hat{I}_{p,q}^{m,n}\left[z \;\middle|\;
  (a_j + \sigma e_j, e_j, A_j), (b_j + \sigma f_j, f_j, B_j)\right].$$ -/
theorem cpow_mul_holomorphicHatIFunction {p q m n : ℕ} (P : RathieParams p q m n) (c σ : ℝ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ^ (σ : ℂ) * holomorphicHatIFunction P c z =
      holomorphicHatIFunction (P.shift (σ : ℂ)) (c - σ) z := by
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz
  simp only [holomorphicHatIFunction_apply, MeasureTheory.holomorphicMellinInv_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm (z ^ (σ : ℂ)), mul_assoc, ← MeasureTheory.integral_const_mul]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hexp : z ^ (σ : ℂ) *
      Complex.exp (-((c : ℂ) + (y : ℂ) * Complex.I) * Complex.log z) =
      Complex.exp (-(((c - σ : ℝ) : ℂ) + (y : ℂ) * Complex.I) * Complex.log z) := by
    rw [Complex.cpow_def_of_ne_zero hz_ne, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hker : hatIKernel P (-((c : ℂ) + (y : ℂ) * Complex.I)) =
      hatIKernel (P.shift (σ : ℂ)) (-(((c - σ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    simp only [hatIKernel_neg, RathieParams.shift]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 1; push_cast; ring
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 1; push_cast; ring
    · congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 1; push_cast; ring
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 1; push_cast; ring
  rw [← mul_assoc, hexp, hker]

/-- **Identity `(9)` (`\label{prop1}`, positive real axis)**: for $\sigma > 0$ and $x > 0$,
$$\hat{I}_{p,q}^{m,n}\left[x^\sigma \;\middle|\; (a_j, e_j, A_j), (b_j, f_j, B_j)\right] =
  \frac{1}{\sigma} \hat{I}_{p,q}^{m,n}\left[x \;\middle|\;
  (a_j, e_j/\sigma, A_j), (b_j, f_j/\sigma, B_j)\right].$$ -/
theorem hatIFunction_rpow {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 0 < x) :
    hatIFunction P c (x ^ σ) =
      (((1 / σ : ℝ) : ℂ)) * hatIFunction (P.scaleDiv hσ) (c * σ) x := by
  have h := holomorphicHatIFunction_cpow P c hσ (Complex.ofReal_mem_slitPlane.mpr hx)
    (by rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero, zero_mul]; exact Real.pi_pos)
  rw [← Complex.ofReal_cpow hx.le,
    holomorphicHatIFunction_ofReal P c (Real.rpow_pos_of_pos hx _),
    holomorphicHatIFunction_ofReal (P.scaleDiv hσ) (c * σ) hx] at h
  exact h

/-- **Identity `(10)` (`\label{prop2}`, positive real axis)**: for $x > 0$ and
$\sigma \in \mathbb{R}$,
$$x^\sigma \hat{I}_{p,q}^{m,n}\left[x \;\middle|\; (a_j, e_j, A_j), (b_j, f_j, B_j)\right] =
  \hat{I}_{p,q}^{m,n}\left[x \;\middle|\;
  (a_j + \sigma e_j, e_j, A_j), (b_j + \sigma f_j, f_j, B_j)\right].$$ -/
theorem rpow_mul_hatIFunction {p q m n : ℕ} (P : RathieParams p q m n) (c σ : ℝ)
    {x : ℝ} (hx : 0 < x) :
    ((x ^ σ : ℝ) : ℂ) * hatIFunction P c x =
      hatIFunction (P.shift (σ : ℂ)) (c - σ) x := by
  have h := cpow_mul_holomorphicHatIFunction P c σ (Complex.ofReal_mem_slitPlane.mpr hx)
  rw [← Complex.ofReal_cpow hx.le,
    holomorphicHatIFunction_ofReal P c hx,
    holomorphicHatIFunction_ofReal (P.shift (σ : ℂ)) (c - σ) hx] at h
  exact h

end Papers.arxiv_2407_14554
