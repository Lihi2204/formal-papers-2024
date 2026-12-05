module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Furusawa, Tomo Narahara, "On a
   certain identity for the cotangent zeta finite Dirichlet series and its application to the
   Berndt--Arakawa formula", arXiv:2412.05627, https://arxiv.org/abs/2412.05627. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.ZetaValues

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions for the Cotangent Finite Dirichlet Series and Berndt--Arakawa Formula

This module defines the core mathematical objects studied by Furusawa and Narahara:
the additive character `e(x) = exp(2πix)`, the cotangent zeta function `ξ(s, α)` and its
odd-integer values, the finite cotangent Dirichlet series `ξ_k(2m - 1, α)`, the Möbius action
of `SL₂(ℤ)` on `ℝ`, the Bernoulli–cotangent arithmetic sum appearing in the Berndt--Arakawa
formula, and the auxiliary exponential and double lattice sums `A_{n,q}(x)`, `f_m(u, v)`,
`S_m(k)`, `T_m^{(1)}(k)`, `T_m^{(2)}(k)`, and `U_m(k)`.

## Main declarations

* `Papers.arxiv_2412_05627.eChar`: the standard additive character `x ↦ exp(2πix)`.
* `Papers.arxiv_2412_05627.cotZeta`: the cotangent zeta Dirichlet series
  `∑' n : ℕ, cot(π(n + 1)α) / (n + 1)^s`.
* `Papers.arxiv_2412_05627.cotZetaOdd`: the real odd-integer cotangent zeta series
  `∑' n : ℕ, cot(π(n + 1)α) / (n + 1)^(2m - 1)`.
* `Papers.arxiv_2412_05627.finiteCotZeta`: the finite partial sum
  `ξ_k(2m - 1, α) = ∑_{n=1}^k cot(π n α) / n^(2m - 1)`.
* `Papers.arxiv_2412_05627.mobiusAction`: the fractional linear action `(aα + b)/(cα + d)` of
  `V ∈ SL₂(ℤ)` on `α ∈ ℝ`.
* `Papers.arxiv_2412_05627.berndtArakawaSum`: the finite Bernoulli polynomial sum on the
  right-hand side of the main asymptotic identity and the Berndt--Arakawa formula.
* `Papers.arxiv_2412_05627.mainIdentityErrorTerm`: the boundary fractional-part correction term
  `(η^(2m - 2) / (π k^(2m - 1))) / (1 - {(K - a k)/c} - c⁻¹ {k / η})`.
* `Papers.arxiv_2412_05627.bernoulliExpSum`, `doubleLatticeKernel`, `doubleLatticeSum`,
  `t1Sum`, `t2Sum`, `uSum`: the auxiliary finite sums used in the two deformations of `S_m(k)`.

## Source correspondence

* Equation `\eqref{cot zeta}` (Section 1): `cotZeta`, `cotZetaOdd`.
* Subsection 1.1: `eChar`, `bernoulliFun` (from `Mathlib.NumberTheory.ZetaValues`).
* Equation `\eqref{def of finite cotangent}` and Theorem `\ref{main theorem}` (Subsection 1.2):
  `finiteCotZeta`, `mobiusAction`, `berndtArakawaSum`, `mainIdentityErrorTerm`.
* Lemma `\ref{lemma1}` (Subsection 2.1): `bernoulliExpSum`.
* Equations `\eqref{the series}`, `\eqref{e:1-0}`, `\eqref{t_m^1}`, `\eqref{t_m^2}`, `\eqref{u}`
  (Subsection 2.2): `doubleLatticeKernel`, `doubleLatticeSum`, `t1Sum`, `t2Sum`, `uSum`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped MatrixGroups Real

namespace Papers.arxiv_2412_05627

/-- The standard additive character `e(x) = exp(2πix)` on `ℝ`. -/
def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

lemma eChar_def (x : ℝ) : eChar x = Complex.exp (2 * Real.pi * Complex.I * x) :=
  by rfl

@[simp]
lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar]

@[simp]
lemma eChar_int (n : ℤ) : eChar n = 1 := by
  rw [eChar, Complex.ofReal_intCast,
    show (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) = n * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  simp only [eChar, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma eChar_sub (x y : ℝ) : eChar (x - y) = eChar x / eChar y := by
  simp only [eChar, Complex.ofReal_sub, mul_sub, Complex.exp_sub]

lemma eChar_neg (x : ℝ) : eChar (-x) = (eChar x)⁻¹ := by
  simp only [eChar, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

@[simp]
lemma eChar_fract (x : ℝ) : eChar (Int.fract x) = eChar x := by
  rw [Int.fract, eChar_sub, eChar_int, div_one]

lemma norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  rw [eChar, show (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma eChar_add_eChar_neg (x : ℝ) : eChar x + eChar (-x) = 2 * Real.cos (2 * Real.pi * x) := by
  simp only [eChar]
  have h1 : (2 : ℂ) * Real.pi * Complex.I * x = (2 * Real.pi * x : ℝ) * Complex.I := by
    push_cast; ring
  have h2 : (2 : ℂ) * Real.pi * Complex.I * (-x : ℝ) = (-(2 * Real.pi * x) : ℝ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg]
  push_cast
  ring

lemma eChar_sub_eChar_neg (x : ℝ) :
    eChar x - eChar (-x) = 2 * Complex.I * Real.sin (2 * Real.pi * x) := by
  simp only [eChar]
  have h1 : (2 : ℂ) * Real.pi * Complex.I * x = (2 * Real.pi * x : ℝ) * Complex.I := by
    push_cast; ring
  have h2 : (2 : ℂ) * Real.pi * Complex.I * (-x : ℝ) = (-(2 * Real.pi * x) : ℝ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg]
  push_cast
  ring

/-- The cotangent zeta function `ξ(s, α) = ∑_{n=1}^∞ cot(π n α) / n^s` for `s ∈ ℂ` and `α ∈ ℝ`. -/
def cotZeta (s : ℂ) (α : ℝ) : ℂ :=
  ∑' n : ℕ, (Real.cot (Real.pi * (n + 1 : ℕ) * α) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s

lemma cotZeta_def (s : ℂ) (α : ℝ) :
    cotZeta s α =
      ∑' n : ℕ, (Real.cot (Real.pi * (n + 1 : ℕ) * α) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s :=
  by rfl

/-- The real-valued odd-integer cotangent zeta series
`ξ(2m - 1, α) = ∑_{n=1}^∞ cot(π n α) / n^(2m - 1)`. -/
def cotZetaOdd (m : ℕ) (α : ℝ) : ℝ :=
  ∑' n : ℕ, Real.cot (Real.pi * (n + 1 : ℕ) * α) / ((n + 1 : ℕ) : ℝ) ^ (2 * m - 1)

lemma cotZetaOdd_def (m : ℕ) (α : ℝ) :
    cotZetaOdd m α =
      ∑' n : ℕ, Real.cot (Real.pi * (n + 1 : ℕ) * α) / ((n + 1 : ℕ) : ℝ) ^ (2 * m - 1) :=
  by rfl

lemma ofReal_cotZetaOdd (m : ℕ) (α : ℝ) :
    (cotZetaOdd m α : ℂ) = cotZeta (2 * m - 1 : ℕ) α := by
  simp only [cotZetaOdd, cotZeta, Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.cpow_natCast]

/-- The finite cotangent Dirichlet series `ξ_k(2m - 1, α) = ∑_{n=1}^k cot(π n α) / n^(2m - 1)`. -/
def finiteCotZeta (k m : ℕ) (α : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 k, Real.cot (Real.pi * n * α) / (n : ℝ) ^ (2 * m - 1)

lemma finiteCotZeta_def (k m : ℕ) (α : ℝ) :
    finiteCotZeta k m α =
      ∑ n ∈ Finset.Icc 1 k, Real.cot (Real.pi * n * α) / (n : ℝ) ^ (2 * m - 1) :=
  by rfl

lemma finiteCotZeta_eq_sum_range (k m : ℕ) (α : ℝ) :
    finiteCotZeta k m α =
      ∑ n ∈ Finset.range k,
        Real.cot (Real.pi * (n + 1 : ℕ) * α) / ((n + 1 : ℕ) : ℝ) ^ (2 * m - 1) := by
  rw [finiteCotZeta]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), ih, Finset.sum_range_succ,
      add_comm]

/-- The Möbius fractional linear action `V α = (a α + b) / (c α + d)` of `V ∈ SL₂(ℤ)` on `ℝ`. -/
def mobiusAction (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (α : ℝ) : ℝ :=
  ((V.1 0 0 : ℝ) * α + (V.1 0 1 : ℝ)) / ((V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ))

lemma mobiusAction_def (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (α : ℝ) :
    mobiusAction V α = ((V.1 0 0 : ℝ) * α + (V.1 0 1 : ℝ)) / ((V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ)) :=
  by rfl

/-- Determinant identity `a * d - b * c = 1` in coordinates for `V ∈ SL₂(ℤ)`. -/
lemma sl2_det_coord (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    V.1 0 0 * V.1 1 1 - V.1 0 1 * V.1 1 0 = 1 := by
  have h := V.2
  rwa [Matrix.det_fin_two] at h

/-- Nonvanishing of the Möbius denominator `c α + d` for irrational `α` and `V ∈ SL₂(ℤ)`. -/
lemma denom_ne_zero_of_irrational (V : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {α : ℝ} (hα : Irrational α) :
    (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ) ≠ 0 := by
  intro h0
  have hdet := sl2_det_coord V
  by_cases hc : V.1 1 0 = 0
  · simp only [hc, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
    simp [hc, h0] at hdet
  · refine hα.ne_rat (-(V.1 1 1 : ℚ) / (V.1 1 0 : ℚ)) ?_
    have hcR : (V.1 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    push_cast
    rw [eq_div_iff hcR]
    linarith

/-- Preservation of irrationality under the Möbius action of `V ∈ SL₂(ℤ)`. -/
lemma irrational_mobiusAction (V : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {α : ℝ} (hα : Irrational α) :
    Irrational (mobiusAction V α) := by
  rw [irrational_iff_ne_rational]
  intro p q hq heq
  have hden : (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ) ≠ 0 := denom_ne_zero_of_irrational V hα
  have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  rw [mobiusAction, div_eq_div_iff hden hqR] at heq
  have hlin : ((V.1 0 0 * q - V.1 1 0 * p : ℤ) : ℝ) * α =
      ((V.1 1 1 * p - V.1 0 1 * q : ℤ) : ℝ) := by
    push_cast
    linarith
  have hcoeff : V.1 0 0 * q - V.1 1 0 * p ≠ 0 := by
    intro hz
    have hdet := sl2_det_coord V
    have h1 : V.1 1 1 * p - V.1 0 1 * q = 0 := by
      have : ((V.1 1 1 * p - V.1 0 1 * q : ℤ) : ℝ) = 0 := by
        rw [← hlin, hz, Int.cast_zero, zero_mul]
      exact Int.cast_eq_zero.mp this
    have hq0 : q = 0 := by
      calc q = (V.1 0 0 * V.1 1 1 - V.1 0 1 * V.1 1 0) * q := by rw [hdet, one_mul]
        _ = V.1 1 1 * (V.1 0 0 * q - V.1 1 0 * p) + V.1 1 0 * (V.1 1 1 * p - V.1 0 1 * q) := by ring
        _ = 0 := by rw [hz, h1]; ring
    exact hq hq0
  refine hα.ne_rat ((V.1 1 1 * p - V.1 0 1 * q : ℚ) / (V.1 0 0 * q - V.1 1 0 * p : ℚ)) ?_
  rw [Rat.cast_div, eq_div_iff]
  · push_cast; linarith
  · intro h0; apply hcoeff; exact_mod_cast h0

/-- The Bernoulli polynomial double sum appearing in the main asymptotic identity and the
Berndt--Arakawa formula:
`(-1)^(m - 1) (2π)^(2m - 1) ∑_{ℓ=0}^{2m} ∑_{j=0}^{|c|-1} B_ℓ(1 - {dj/c}) B_{2m-ℓ}({j/c}) /
  (ℓ! (2m - ℓ)!) · η^(2m - ℓ - 1)`. -/
def berndtArakawaSum (m : ℕ) (c d : ℤ) (η : ℝ) : ℝ :=
  (-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m - 1) *
    ∑ l ∈ Finset.range (2 * m + 1),
      ∑ j ∈ Finset.range c.natAbs,
        (bernoulliFun l (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
          bernoulliFun (2 * m - l) (Int.fract (((j : ℤ) : ℝ) / (c : ℝ)))) /
          ((l.factorial : ℝ) * ((2 * m - l).factorial : ℝ)) *
          η ^ ((2 * m : ℤ) - (l : ℤ) - 1)

lemma berndtArakawaSum_def (m : ℕ) (c d : ℤ) (η : ℝ) :
    berndtArakawaSum m c d η =
      (-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m - 1) *
        ∑ l ∈ Finset.range (2 * m + 1),
          ∑ j ∈ Finset.range c.natAbs,
            (bernoulliFun l (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
              bernoulliFun (2 * m - l) (Int.fract (((j : ℤ) : ℝ) / (c : ℝ)))) /
              ((l.factorial : ℝ) * ((2 * m - l).factorial : ℝ)) *
              η ^ ((2 * m : ℤ) - (l : ℤ) - 1) :=
  by rfl

/-- The boundary fractional-part correction term on the left-hand side of the main asymptotic
identity for `K = ⌊k / η⌋`:
`(η^(2m - 2) / (π k^(2m - 1))) * (1 / (1 - {(K - a k)/c} - c⁻¹ {k / η}))`. -/
def mainIdentityErrorTerm (k m : ℕ) (a c : ℤ) (η : ℝ) : ℝ :=
  let K : ℤ := ⌊(k : ℝ) / η⌋;
  (η ^ (2 * m - 2) / (Real.pi * (k : ℝ) ^ (2 * m - 1))) *
    (1 / (1 - Int.fract (((K - a * (k : ℤ) : ℤ) : ℝ) / (c : ℝ)) -
      (c : ℝ)⁻¹ * Int.fract ((k : ℝ) / η)))

lemma mainIdentityErrorTerm_def (k m : ℕ) (a c : ℤ) (η : ℝ) :
    mainIdentityErrorTerm k m a c η =
      let K : ℤ := ⌊(k : ℝ) / η⌋;
      (η ^ (2 * m - 2) / (Real.pi * (k : ℝ) ^ (2 * m - 1))) *
        (1 / (1 - Int.fract (((K - a * (k : ℤ) : ℤ) : ℝ) / (c : ℝ)) -
          (c : ℝ)⁻¹ * Int.fract ((k : ℝ) / η))) :=
  by rfl

/-- The truncated exponential sum `A_{n,q}(x) = ∑_{0 < |u| ≤ n} e(u x) u^{-q}`. -/
def bernoulliExpSum (n q : ℕ) (x : ℝ) : ℂ :=
  ∑ u ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, eChar ((u : ℝ) * x) * ((u : ℂ) ^ (q : ℤ))⁻¹

lemma bernoulliExpSum_def (n q : ℕ) (x : ℝ) :
    bernoulliExpSum n q x =
      ∑ u ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, eChar ((u : ℝ) * x) * ((u : ℂ) ^ (q : ℤ))⁻¹ :=
  by rfl

/-- The kernel `f_m(u, v) = (u^(2m - 1) - η^(2m - 1) v^(2m - 1)) /
(u^(2m - 1) v^(2m - 1) (u - η v))` in the double sum `S_m(k)`. -/
def doubleLatticeKernel (m : ℕ) (η : ℝ) (u v : ℤ) : ℝ :=
  ((u : ℝ) ^ (2 * m - 1) - η ^ (2 * m - 1) * (v : ℝ) ^ (2 * m - 1)) /
    ((u : ℝ) ^ (2 * m - 1) * (v : ℝ) ^ (2 * m - 1) * ((u : ℝ) - η * (v : ℝ)))

lemma doubleLatticeKernel_def (m : ℕ) (η : ℝ) (u v : ℤ) :
    doubleLatticeKernel m η u v =
      ((u : ℝ) ^ (2 * m - 1) - η ^ (2 * m - 1) * (v : ℝ) ^ (2 * m - 1)) /
        ((u : ℝ) ^ (2 * m - 1) * (v : ℝ) ^ (2 * m - 1) * ((u : ℝ) - η * (v : ℝ))) :=
  by rfl

/-- The double sum `S_m(k) = - ∑_{0 < |u| ≤ k, 0 < |v| ≤ K, c ∣ (u - d v)} c · f_m(u, v)`
where `K = ⌊k / η⌋`. -/
def doubleLatticeSum (k m : ℕ) (c d : ℤ) (η : ℝ) : ℝ :=
  let K : ℤ := ⌊(k : ℝ) / η⌋;
  -(∑ p ∈ (((Finset.Icc (-(k : ℤ)) k).erase 0) ×ˢ ((Finset.Icc (-K) K).erase 0)).filter
      (fun p => c ∣ (p.1 - d * p.2)),
    (c : ℝ) * doubleLatticeKernel m η p.1 p.2)

lemma doubleLatticeSum_def (k m : ℕ) (c d : ℤ) (η : ℝ) :
    doubleLatticeSum k m c d η =
      let K : ℤ := ⌊(k : ℝ) / η⌋;
      -(∑ p ∈ (((Finset.Icc (-(k : ℤ)) k).erase 0) ×ˢ ((Finset.Icc (-K) K).erase 0)).filter
          (fun p => c ∣ (p.1 - d * p.2)),
        (c : ℝ) * doubleLatticeKernel m η p.1 p.2) :=
  by rfl

/-- The first auxiliary sum `T_m^{(1)}(k)` in the second deformation of `S_m(k)`. -/
def t1Sum (k m : ℕ) (c d : ℤ) (α η : ℝ) : ℝ :=
  let K : ℤ := ⌊(k : ℝ) / η⌋;
  ∑ v ∈ Finset.Icc (1 : ℤ) K,
    (1 / (v : ℝ) ^ (2 * m - 1)) *
      ∑ w ∈ Finset.Icc ⌈(-((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ))⌉
          ⌊(((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ))⌋,
        (1 / (α * (v : ℝ) - (w : ℝ)))

lemma t1Sum_def (k m : ℕ) (c d : ℤ) (α η : ℝ) :
    t1Sum k m c d α η =
      let K : ℤ := ⌊(k : ℝ) / η⌋;
      ∑ v ∈ Finset.Icc (1 : ℤ) K,
        (1 / (v : ℝ) ^ (2 * m - 1)) *
          ∑ w ∈ Finset.Icc ⌈(-((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ))⌉
              ⌊(((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ))⌋,
            (1 / (α * (v : ℝ) - (w : ℝ))) :=
  by rfl

/-- The second auxiliary sum `T_m^{(2)}(k)` in the second deformation of `S_m(k)`. -/
def t2Sum (k m : ℕ) (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (α η : ℝ) : ℝ :=
  let K : ℤ := ⌊(k : ℝ) / η⌋;
  let a : ℤ := V.1 0 0;
  let c : ℤ := V.1 1 0;
  ∑ u ∈ Finset.Icc (1 : ℤ) k,
    (1 / (u : ℝ) ^ (2 * m - 1)) *
      ∑ w ∈ Finset.Icc ⌈(-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))⌉
          ⌊(((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ))⌋,
        (1 / (mobiusAction V α * (u : ℝ) - (w : ℝ)))

lemma t2Sum_def (k m : ℕ) (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (α η : ℝ) :
    t2Sum k m V α η =
      let K : ℤ := ⌊(k : ℝ) / η⌋;
      let a : ℤ := V.1 0 0;
      let c : ℤ := V.1 1 0;
      ∑ u ∈ Finset.Icc (1 : ℤ) k,
        (1 / (u : ℝ) ^ (2 * m - 1)) *
          ∑ w ∈ Finset.Icc ⌈(-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))⌉
              ⌊(((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ))⌋,
            (1 / (mobiusAction V α * (u : ℝ) - (w : ℝ))) :=
  by rfl

/-- The diagonal boundary sum `U_m(k)` in the second deformation of `S_m(k)`. -/
def uSum (k m : ℕ) (c d : ℤ) (η : ℝ) : ℂ :=
  let K : ℤ := ⌊(k : ℝ) / η⌋;
  -((η : ℂ)⁻¹) * (∑ j ∈ Finset.range c.natAbs,
      bernoulliExpSum K.toNat (2 * m) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) -
    (η : ℂ) ^ ((2 * m : ℤ) - 1) * (∑ j ∈ Finset.range c.natAbs,
      bernoulliExpSum k (2 * m) ((j : ℝ) / (c : ℝ)))

lemma uSum_def (k m : ℕ) (c d : ℤ) (η : ℝ) :
    uSum k m c d η =
      let K : ℤ := ⌊(k : ℝ) / η⌋;
      -((η : ℂ)⁻¹) * (∑ j ∈ Finset.range c.natAbs,
          bernoulliExpSum K.toNat (2 * m) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) -
        (η : ℂ) ^ ((2 * m : ℤ) - 1) * (∑ j ∈ Finset.range c.natAbs,
          bernoulliExpSum k (2 * m) ((j : ℝ) / (c : ℝ))) :=
  by rfl

end Papers.arxiv_2412_05627
