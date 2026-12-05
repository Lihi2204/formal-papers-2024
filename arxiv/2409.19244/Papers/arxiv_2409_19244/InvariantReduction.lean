module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mensah Folly-Gbetoula, Kwassi Anani,
   "Method of Lie Symmetry for analytical solutions, periodicity and attractivity of a family of
   tenth-order difference equations", arXiv:2409.19244, https://arxiv.org/abs/2409.19244. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_19244/README.md.
-/

public import Papers.arxiv_2409_19244.Basic

import Mathlib.Algebra.BigOperators.Intervals

/-!
# Invariant Reduction and General Closed-Form Solution

This module formalizes the invariant reduction and general analytical solution formulas from the
second half of Section 2 (`\label{V}` through `\label{anbn}`) of `arXiv:2409.19244v1`:

1. The invariant $F_n = (x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8})^{-1}$ (`invFiveProd`, `\eqref{V}`)
   satisfies the first-order (step-$2$) linear non-homogeneous recurrence $F_{n+2} = A_n F_n + B_n$
   (`\eqref{V2}`).
2. Iterating $F_{n+2} = A_n F_n + B_n$ separately along even and odd indices $j \in \{0, 1\}$ yields
   the general formula `\eqref{I}` for $F_{2n+j}$.
3. Expressing $x_{n+10} = \frac{F_n}{F_{n+2}} x_n$ and iterating along residue classes
   $k \in \{0, \dots, 9\}$ modulo $10$ using $k = 2 \lfloor k/2 \rfloor + \tau(k)$ yields
   `\eqref{I1}` and the closed-form solution `\eqref{anbn}`.

## Main declarations

- `Papers.arxiv_2409_19244.invFiveProd`: invariant
  $F_n = 1 / (x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8})$.
- `Papers.arxiv_2409_19244.invFiveProd_add_two`: step-$2$ linear recurrence `\eqref{V2}`.
- `Papers.arxiv_2409_19244.affineStepTwo_iterate`,
  `Papers.arxiv_2409_19244.invFiveProd_even_odd_formula`: iterated invariant formula `\eqref{I}`.
- `Papers.arxiv_2409_19244.shiftedTenthSol_add_ten_eq_ratio`,
  `Papers.arxiv_2409_19244.shiftedTenthSol_eq_prod_invFiveProd`: telescoping product `\eqref{I1}`.
- `Papers.arxiv_2409_19244.shiftedTenthSol_closedForm`,
  `Papers.arxiv_2409_19244.shiftedTenthSol_closedForm_div`: general closed-form formulas
  `\eqref{anbn}`.

## Source correspondence

Corresponds to `Article__Folly_Anani_3.tex` (`arXiv:2409.19244v1`,
Section 2, lines 240–268):
- `\eqref{V}`: `invFiveProd`.
- `\eqref{V2}`: `invFiveProd_add_two`.
- `\eqref{I}`: `affineStepTwo_iterate`, `invFiveProd_even_odd_formula`.
- `\eqref{I1}`: `shiftedTenthSol_add_ten_eq_ratio`, `shiftedTenthSol_eq_prod_invFiveProd`.
- `\eqref{anbn}`: `shiftedTenthSol_closedForm`, `shiftedTenthSol_closedForm_div`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2409_19244

open Finset

/-! ### 1. Invariant `invFiveProd` and step-2 linear recurrence (`\eqref{V}`, `\eqref{V2}`) -/

section InvariantRecurrence

/-- The reciprocal five-factor invariant
$F_n = (x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8})^{-1}$. -/
noncomputable def invFiveProd (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (fiveLagProd x n)⁻¹

/-- Definitional unfolding of `invFiveProd`. -/
theorem invFiveProd_def (x : ℕ → ℝ) (n : ℕ) :
    invFiveProd x n = (fiveLagProd x n)⁻¹ := by rfl

@[simp, grind =] theorem invFiveProd_apply (x : ℕ → ℝ) (n : ℕ) :
    invFiveProd x n = (fiveLagProd x n)⁻¹ := by rfl

/-- Step-`2` update of `fiveLagProd` along a solution of `IsShiftedTenthSol A B x`. -/
theorem fiveLagProd_add_two {A B : ℕ → ℝ} {x : ℕ → ℝ}
    (hx : IsShiftedTenthSol A B x) (n : ℕ) :
    fiveLagProd x (n + 2) = fiveLagProd x n / (A n + B n * fiveLagProd x n) := by
  have hrec := hx.apply n
  rw [fiveLagProd_apply, fiveLagProd_apply]
  have e4 : n + 2 + 2 = n + 4 := by omega
  have e6 : n + 2 + 4 = n + 6 := by omega
  have e8 : n + 2 + 6 = n + 8 := by omega
  have e10 : n + 2 + 8 = n + 10 := by omega
  rw [e4, e6, e8, e10, hrec]
  rw [fiveLagProd_apply]
  ring

/-- **Invariant linear recurrence (`\eqref{V2}`)**: along any solution of
`IsShiftedTenthSol A B x` with non-vanishing lag product `fiveLagProd x n ≠ 0` and
non-vanishing recurrence denominator `A n + B n * fiveLagProd x n ≠ 0`, the invariant
satisfies $F_{n+2} = A_n F_n + B_n$. -/
theorem invFiveProd_add_two {A B : ℕ → ℝ} {x : ℕ → ℝ}
    (hx : IsShiftedTenthSol A B x) {n : ℕ}
    (hprod : fiveLagProd x n ≠ 0) (hdenom : A n + B n * fiveLagProd x n ≠ 0) :
    invFiveProd x (n + 2) = A n * invFiveProd x n + B n := by
  rw [invFiveProd_apply, fiveLagProd_add_two hx n, inv_div, invFiveProd_apply]
  field_simp [hprod, hdenom]

/-- For nonzero initial conditions `x_0, ..., x_9` and non-vanishing denominators,
`invFiveProd x` is everywhere nonzero and satisfies `invFiveProd x (n + 2) = A n * F n + B n`
for all `n : ℕ`. -/
theorem invFiveProd_add_two_of_init_ne_zero {A B : ℕ → ℝ} {x : ℕ → ℝ}
    (hx : IsShiftedTenthSol A B x) (hinit : ∀ i < 10, x i ≠ 0)
    (hdenom : ∀ n : ℕ, A n + B n * fiveLagProd x n ≠ 0) :
    (∀ n : ℕ, invFiveProd x n ≠ 0) ∧
      (∀ n : ℕ, invFiveProd x (n + 2) = A n * invFiveProd x n + B n) := by
  obtain ⟨_, hprod⟩ := hx.ne_zero_of_init_ne_zero hinit hdenom
  exact ⟨fun n ↦ inv_ne_zero (hprod n), fun n ↦ invFiveProd_add_two hx (hprod n) (hdenom n)⟩

end InvariantRecurrence

/-! ### 2. Iterated step-2 affine formula (`\eqref{I}`) -/

section IteratedAffine

/-- **General step-2 affine iteration (`\eqref{I}`)**: any sequence `F : ℕ → R` over a
commutative ring satisfying `∀ n, F (n + 2) = A n * F n + B n` obeys the closed-form
even/odd parity expansion. -/
theorem affineStepTwo_iterate {R : Type*} [CommRing R] (F A B : ℕ → R)
    (hF : ∀ n : ℕ, F (n + 2) = A n * F n + B n) (n j : ℕ) :
    F (2 * n + j) =
      F j * (∏ t ∈ range n, A (2 * t + j)) +
        ∑ i ∈ range n, B (2 * i + j) * ∏ k₂ ∈ Ico (i + 1) n, A (2 * k₂ + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : 2 * (n + 1) + j = (2 * n + j) + 2 := by omega
    rw [hstep, hF (2 * n + j), ih]
    rw [mul_add, Finset.mul_sum]
    have hfirst : A (2 * n + j) * (F j * ∏ t ∈ range n, A (2 * t + j)) =
        F j * ∏ t ∈ range (n + 1), A (2 * t + j) := by
      rw [Finset.prod_range_succ]; ring
    have hsum :
        (∑ i ∈ range n, A (2 * n + j) *
          (B (2 * i + j) * ∏ k₂ ∈ Ico (i + 1) n, A (2 * k₂ + j))) + B (2 * n + j) =
        ∑ i ∈ range (n + 1), B (2 * i + j) *
          ∏ k₂ ∈ Ico (i + 1) (n + 1), A (2 * k₂ + j) := by
      rw [Finset.sum_range_succ]
      have hlast : B (2 * n + j) * ∏ k₂ ∈ Ico (n + 1) (n + 1), A (2 * k₂ + j) = B (2 * n + j) := by
        simp
      rw [hlast]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i + 1 ≤ n := Finset.mem_range.mp hi
      rw [Finset.prod_Ico_succ_top hi_le]
      ring
    rw [hfirst, add_assoc, hsum]

/-- Closed-form invariant formula (`\eqref{I}`) for `invFiveProd x (2 * n + j)` under
non-vanishing initial terms and denominators. -/
theorem invFiveProd_even_odd_formula {A B : ℕ → ℝ} {x : ℕ → ℝ}
    (hx : IsShiftedTenthSol A B x) (hinit : ∀ i < 10, x i ≠ 0)
    (hdenom : ∀ n : ℕ, A n + B n * fiveLagProd x n ≠ 0) (n j : ℕ) :
    invFiveProd x (2 * n + j) =
      invFiveProd x j * (∏ t ∈ range n, A (2 * t + j)) +
        ∑ i ∈ range n, B (2 * i + j) * ∏ k₂ ∈ Ico (i + 1) n, A (2 * k₂ + j) :=
  affineStepTwo_iterate (invFiveProd x) A B
    (invFiveProd_add_two_of_init_ne_zero hx hinit hdenom).2 n j

end IteratedAffine

/-! ### 3. Telescoping ratio and closed-form solution (`\eqref{I1}`, `\eqref{anbn}`) -/

section ClosedFormSolution

/-- One-step ratio form $x_{n+10} = \frac{F_n}{F_{n+2}} x_n$ from Section 2. -/
theorem shiftedTenthSol_add_ten_eq_ratio {A B : ℕ → ℝ} {x : ℕ → ℝ}
    (hx : IsShiftedTenthSol A B x) {n : ℕ}
    (hprod : fiveLagProd x n ≠ 0) (hdenom : A n + B n * fiveLagProd x n ≠ 0) :
    x (n + 10) = (invFiveProd x n / invFiveProd x (n + 2)) * x n := by
  rw [hx.apply n, invFiveProd_apply, invFiveProd_apply, fiveLagProd_add_two hx n]
  field_simp [hprod, hdenom]

/-- Auxiliary product-ratio identity (`\eqref{I1}` line 258):
$x_{10n+k} = x_k \prod_{s=0}^{n-1} \frac{F_{10s+k}}{F_{10s+k+2}}$. -/
theorem shiftedTenthSol_eq_prod_invFiveProd {A B : ℕ → ℝ} {x : ℕ → ℝ}
    (hx : IsShiftedTenthSol A B x) (hinit : ∀ i < 10, x i ≠ 0)
    (hdenom : ∀ n : ℕ, A n + B n * fiveLagProd x n ≠ 0) (n k : ℕ) :
    x (10 * n + k) =
      x k * ∏ s ∈ range n, invFiveProd x (10 * s + k) / invFiveProd x (10 * s + k + 2) := by
  obtain ⟨_, hprod⟩ := hx.ne_zero_of_init_ne_zero hinit hdenom
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : 10 * (n + 1) + k = (10 * n + k) + 10 := by omega
    rw [hstep, shiftedTenthSol_add_ten_eq_ratio hx (hprod (10 * n + k)) (hdenom (10 * n + k)),
      ih, Finset.prod_range_succ]
    have hidx : 10 * n + k + 2 = 10 * n + k + 2 := rfl
    ring

/-- Parity split (`\eqref{I1}` lines 259–262):
$10 s + k = 2 (5 s + \lfloor k / 2 \rfloor) + (k \bmod 2)$ and
$10 s + k + 2 = 2 (5 s + 1 + \lfloor k / 2 \rfloor) + (k \bmod 2)$. -/
theorem shiftedTenthSol_eq_prod_invFiveProd_parity {A B : ℕ → ℝ} {x : ℕ → ℝ}
    (hx : IsShiftedTenthSol A B x) (hinit : ∀ i < 10, x i ≠ 0)
    (hdenom : ∀ n : ℕ, A n + B n * fiveLagProd x n ≠ 0) (n k : ℕ) :
    x (10 * n + k) =
      x k * ∏ s ∈ range n,
        invFiveProd x (2 * (5 * s + k / 2) + k % 2) /
          invFiveProd x (2 * (5 * s + 1 + k / 2) + k % 2) := by
  rw [shiftedTenthSol_eq_prod_invFiveProd hx hinit hdenom n k]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have h1 : 10 * s + k = 2 * (5 * s + k / 2) + k % 2 := by omega
  have h2 : 10 * s + k + 2 = 2 * (5 * s + 1 + k / 2) + k % 2 := by omega
  rw [h2, h1]

/-- **General closed-form solution (`\eqref{anbn}`, line 265)** expressing $x_{10n+k}$ in terms
of the coefficient sequences $A_m, B_m$ and initial invariant $F_{\tau(k)}$. -/
theorem shiftedTenthSol_closedForm {A B : ℕ → ℝ} {x : ℕ → ℝ}
    (hx : IsShiftedTenthSol A B x) (hinit : ∀ i < 10, x i ≠ 0)
    (hdenom : ∀ n : ℕ, A n + B n * fiveLagProd x n ≠ 0) (n k : ℕ) :
    x (10 * n + k) =
      x k * ∏ s ∈ range n,
        (invFiveProd x (k % 2) * (∏ t ∈ range (5 * s + k / 2), A (2 * t + k % 2)) +
          ∑ i ∈ range (5 * s + k / 2),
            B (2 * i + k % 2) * ∏ k₂ ∈ Ico (i + 1) (5 * s + k / 2), A (2 * k₂ + k % 2)) /
        (invFiveProd x (k % 2) * (∏ t ∈ range (5 * s + 1 + k / 2), A (2 * t + k % 2)) +
          ∑ i ∈ range (5 * s + 1 + k / 2),
            B (2 * i + k % 2) * ∏ k₂ ∈ Ico (i + 1) (5 * s + 1 + k / 2), A (2 * k₂ + k % 2)) := by
  rw [shiftedTenthSol_eq_prod_invFiveProd_parity hx hinit hdenom n k]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [invFiveProd_even_odd_formula hx hinit hdenom (5 * s + k / 2) (k % 2),
    invFiveProd_even_odd_formula hx hinit hdenom (5 * s + 1 + k / 2) (k % 2)]

/-- **General closed-form solution (`\eqref{anbn}`, line 266)** obtained by dividing numerator and
denominator of each product factor by $F_{\tau(k)}$, with
$1 / F_{\tau(k)} = x_{\tau(k)} x_{\tau(k)+2} x_{\tau(k)+4} x_{\tau(k)+6} x_{\tau(k)+8}$. -/
theorem shiftedTenthSol_closedForm_div {A B : ℕ → ℝ} {x : ℕ → ℝ}
    (hx : IsShiftedTenthSol A B x) (hinit : ∀ i < 10, x i ≠ 0)
    (hdenom : ∀ n : ℕ, A n + B n * fiveLagProd x n ≠ 0) (n k : ℕ) :
    x (10 * n + k) =
      x k * ∏ s ∈ range n,
        ((∏ t ∈ range (5 * s + k / 2), A (2 * t + k % 2)) +
          ∑ i ∈ range (5 * s + k / 2),
            B (2 * i + k % 2) * fiveLagProd x (k % 2) *
              ∏ k₂ ∈ Ico (i + 1) (5 * s + k / 2), A (2 * k₂ + k % 2)) /
        ((∏ t ∈ range (5 * s + 1 + k / 2), A (2 * t + k % 2)) +
          ∑ i ∈ range (5 * s + 1 + k / 2),
            B (2 * i + k % 2) * fiveLagProd x (k % 2) *
              ∏ k₂ ∈ Ico (i + 1) (5 * s + 1 + k / 2), A (2 * k₂ + k % 2)) := by
  rw [shiftedTenthSol_closedForm hx hinit hdenom n k]
  have hFne : invFiveProd x (k % 2) ≠ 0 :=
    (invFiveProd_add_two_of_init_ne_zero hx hinit hdenom).1 (k % 2)
  have hPeq : (invFiveProd x (k % 2))⁻¹ = fiveLagProd x (k % 2) := by
    rw [invFiveProd_apply, inv_inv]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hmul : ∀ m : ℕ,
      invFiveProd x (k % 2) *
        ((∏ t ∈ range m, A (2 * t + k % 2)) +
          ∑ i ∈ range m,
            B (2 * i + k % 2) * fiveLagProd x (k % 2) *
              ∏ k₂ ∈ Ico (i + 1) m, A (2 * k₂ + k % 2)) =
      invFiveProd x (k % 2) * (∏ t ∈ range m, A (2 * t + k % 2)) +
        ∑ i ∈ range m,
          B (2 * i + k % 2) * ∏ k₂ ∈ Ico (i + 1) m, A (2 * k₂ + k % 2) := fun m ↦ by
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hPeq]
    have : invFiveProd x (k % 2) *
        (B (2 * i + k % 2) * (invFiveProd x (k % 2))⁻¹ *
          ∏ k₂ ∈ Ico (i + 1) m, A (2 * k₂ + k % 2)) =
        B (2 * i + k % 2) * ∏ k₂ ∈ Ico (i + 1) m, A (2 * k₂ + k % 2) := by
      field_simp [hFne]
    exact this
  rw [← hmul (5 * s + k / 2), ← hmul (5 * s + 1 + k / 2), mul_div_mul_left _ _ hFne]

end ClosedFormSolution

end Papers.arxiv_2409_19244
