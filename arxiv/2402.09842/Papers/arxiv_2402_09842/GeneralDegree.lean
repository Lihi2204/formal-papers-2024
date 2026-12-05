module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvin Kiprono, János Tóth, "Symbolic
   Solution of Systems of Polynomial Differential Equations Via The Cauchy-Riemann Equations.
   Applications to Kinetic Differential Equations", arXiv:2402.09842 (v1),
   https://arxiv.org/abs/2402.09842. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09842.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# General Rth-Degree Cauchy--Riemann Polynomial Differential Systems

Formalization of Section 3.4 of Kiprono and Tóth, *Symbolic Solution of Systems of Polynomial
Differential Equations Via The Cauchy-Riemann Equations. Applications to Kinetic Differential
Equations* (`arXiv:2402.09842v1`): bivariate polynomial representation `poly2`, Cauchy--Riemann
coefficient recurrences (`eq:direct1`--`eq:recyodd`), homogeneous complex-power identities, the
general-degree reduction theorem (`thm:main`), and the converse plus exact `2R + 2` parameter
dimension theorem for Remark L578--580.

## Main declarations

- `Papers.arxiv_2402_09842.poly2`, `Papers.arxiv_2402_09842.eval_poly2`,
  `Papers.arxiv_2402_09842.coeff_poly2`
- `Papers.arxiv_2402_09842.coeff_A_eq_direct1`, `Papers.arxiv_2402_09842.coeff_A_eq_direct2`,
  `Papers.arxiv_2402_09842.coeff_a_step_two`, `Papers.arxiv_2402_09842.coeff_a_even`,
  `Papers.arxiv_2402_09842.coeff_a_even_complex`, `Papers.arxiv_2402_09842.coeff_a_odd`,
  `Papers.arxiv_2402_09842.coeff_A_zero`, `Papers.arxiv_2402_09842.coeff_A_even`,
  `Papers.arxiv_2402_09842.coeff_A_odd`
- `Papers.arxiv_2402_09842.sum_a_eq_re_im_pow`, `Papers.arxiv_2402_09842.sum_A_eq_im_re_pow`,
  `Papers.arxiv_2402_09842.thm_main_eval`, `Papers.arxiv_2402_09842.thm_main_complex_eval`,
  `Papers.arxiv_2402_09842.thm_main_ode_real`, `Papers.arxiv_2402_09842.thm_main_ode`
- `Papers.arxiv_2402_09842.cauchyRiemannPolySubmodule`,
  `Papers.arxiv_2402_09842.polyPairOfComplexCoeffs`,
  `Papers.arxiv_2402_09842.cauchyRiemannPolySubmoduleEquiv`,
  `Papers.arxiv_2402_09842.finrank_cauchyRiemannPolySubmodule`

## Source correspondence

- `_main.tex` (`arXiv:2402.09842v1`), Section 3.4:
  - Polynomial definitions (L558--561): `poly2`, `eval_poly2`, `coeff_poly2`.
  - Proof steps 1--2 (`\label{eq:direct1}`--`\label{eq:recyodd}`, L584--632):
    `coeff_A_eq_direct1`, `coeff_A_eq_direct2`, `coeff_a_step_two`, `coeff_a_even`,
    `coeff_a_even_complex`, `coeff_a_odd`, `coeff_A_zero`, `coeff_A_even`, `coeff_A_odd`,
    `sum_a_eq_re_im_pow`, `sum_A_eq_im_re_pow`.
  - Main theorem (`\label{thm:main}`, L556--577): `thm_main_eval`, `thm_main_complex_eval`,
    `thm_main_ode_real`, `thm_main_ode`.
  - Remark (L578--580): `cauchyRiemannPolySubmodule`, `polyPairOfComplexCoeffs`,
    `cauchyRiemannPolySubmoduleEquiv`, `finrank_cauchyRiemannPolySubmodule`.

## Formalization Notes

- Remark L578--580 of `arXiv:2402.09842v1` gives `2R + 1` remaining independent real parameters;
  counting both constant terms `a₀⁰, A₀⁰` together with `aᵣ⁰, aᵣ¹` (`1 ≤ r ≤ R`) gives `2R + 2`,
  proved in `finrank_cauchyRiemannPolySubmodule`.
- Proof step 3 (L638--639) has typographical sign/imaginary-unit slips and starts the final sum at
  `r = 0`; the theorem statement (L570--575) is exact (`thm_main_eval`, `thm_main_ode`).
-/

public section

namespace Papers.arxiv_2402_09842

open Complex MvPolynomial

/-! ## Bivariate Degree-`≤ R` Polynomial Representation -/

/-- General bivariate real polynomial of total degree `≤ R` written in homogeneous slices:
`poly2 R a = ∑_{r=0}^R ∑_{s=0}^r a r s · X₀^{r - s} X₁^s`. -/
noncomputable def poly2 (R : ℕ) (a : ℕ → ℕ → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ r ∈ Finset.range (R + 1), ∑ s ∈ Finset.range (r + 1),
    C (a r s) * X 0 ^ (r - s) * X 1 ^ s

/-- Definitional unfolding of `poly2`. -/
theorem poly2_def (R : ℕ) (a : ℕ → ℕ → ℝ) :
    poly2 R a =
      ∑ r ∈ Finset.range (R + 1), ∑ s ∈ Finset.range (r + 1),
        C (a r s) * X 0 ^ (r - s) * X 1 ^ s := by rfl

/-- Evaluation of `poly2 R a` at `![x, y]`. -/
@[simp]
theorem eval_poly2 (R : ℕ) (a : ℕ → ℕ → ℝ) (x y : ℝ) :
    eval ![x, y] (poly2 R a) =
      ∑ r ∈ Finset.range (R + 1), ∑ s ∈ Finset.range (r + 1),
        a r s * x ^ (r - s) * y ^ s := by
  rw [poly2_def]
  simp [map_sum, eval_C, eval_X]

private lemma fin2_finsupp_eq_iff (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b = m ↔
      m 0 = a ∧ m 1 = b := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp at h0 h1
    exact ⟨h0.symm, h1.symm⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

private lemma coeff_term_poly2 (c : ℝ) (p q : ℕ) (m : Fin 2 →₀ ℕ) :
    (C c * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ p * X 1 ^ q).coeff m =
      if m 0 = p ∧ m 1 = q then c else 0 := by
  have hmon : C c * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ p * X 1 ^ q =
      monomial (Finsupp.single (0 : Fin 2) p + Finsupp.single (1 : Fin 2) q) c := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, mul_one,
      monomial_mul_monomial, mul_one]
  rw [hmon, coeff_monomial, if_congr (fin2_finsupp_eq_iff p q m) rfl rfl]

/-- Coefficient extraction for `poly2 R a`: the coefficient of `X₀^{m 0} X₁^{m 1}` is
`a (m 0 + m 1) (m 1)` when `m 0 + m 1 ≤ R`, and `0` otherwise. -/
@[simp]
theorem coeff_poly2 (R : ℕ) (a : ℕ → ℕ → ℝ) (m : Fin 2 →₀ ℕ) :
    (poly2 R a).coeff m = if m 0 + m 1 ≤ R then a (m 0 + m 1) (m 1) else 0 := by
  rw [poly2_def, coeff_sum]
  simp_rw [coeff_sum, coeff_term_poly2]
  have hinner : ∀ r : ℕ,
      (∑ s ∈ Finset.range (r + 1), if m 0 = r - s ∧ m 1 = s then a r s else 0) =
        if r = m 0 + m 1 then a (m 0 + m 1) (m 1) else 0 := by
    intro r
    split_ifs with hr
    · subst hr
      rw [Finset.sum_eq_single (m 1)]
      · simp
      · intro s _ hs; simp [hs.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      split_ifs with h
      · exact absurd (by omega) hr
      · rfl
  simp_rw [hinner]
  split_ifs with hle
  · rw [Finset.sum_eq_single (m 0 + m 1)]
    · simp
    · intro r _ hr; simp [hr]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrR : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp [show r ≠ m 0 + m 1 by omega]

/-- Every monomial in the support of `poly2 R a` has total degree `≤ R`. -/
theorem support_poly2_le (R : ℕ) (a : ℕ → ℕ → ℝ) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (poly2 R a).support) : m 0 + m 1 ≤ R := by
  by_contra h
  exact (mem_support_iff.mp hm) (by simp [coeff_poly2, h])

/-- Any polynomial `u ∈ ℝ[X₀, X₁]` of total degree `≤ R` is faithfully represented by `poly2 R`
using its monomial coefficients. -/
theorem poly2_coeff_eq_self {R : ℕ} {u : MvPolynomial (Fin 2) ℝ}
    (hu : ∀ m ∈ u.support, m 0 + m 1 ≤ R) :
    poly2 R (fun r s ↦ u.coeff (Finsupp.single 0 (r - s) + Finsupp.single 1 s)) = u := by
  ext m
  rw [coeff_poly2]
  split_ifs with hle
  · rw [(fin2_finsupp_eq_iff _ _ m).mpr ⟨by omega, rfl⟩]
  · by_contra hne
    exact hle (hu m (mem_support_iff.mpr (Ne.symm hne)))

private lemma coeff_pderiv_zero_poly2 (R : ℕ) (f : ℕ → ℕ → ℝ) (m : Fin 2 →₀ ℕ) :
    (pderiv 0 (poly2 R f)).coeff m =
      if m 0 + m 1 + 1 ≤ R then f (m 0 + m 1 + 1) (m 1) * ((m 0 : ℝ) + 1) else 0 := by
  rw [coeff_pderiv, coeff_poly2]
  have hs : (m + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 +
      (m + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1 = m 0 + m 1 + 1 := by simp; omega
  have h1 : (m + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1 = m 1 := by simp
  rw [hs, h1]; split_ifs <;> simp

private lemma coeff_pderiv_one_poly2 (R : ℕ) (f : ℕ → ℕ → ℝ) (m : Fin 2 →₀ ℕ) :
    (pderiv 1 (poly2 R f)).coeff m =
      if m 0 + m 1 + 1 ≤ R then f (m 0 + m 1 + 1) (m 1 + 1) * ((m 1 : ℝ) + 1) else 0 := by
  rw [coeff_pderiv, coeff_poly2]
  have hs : (m + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 +
      (m + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 = m 0 + m 1 + 1 := by simp; omega
  have h1 : (m + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 = m 1 + 1 := by simp
  rw [hs, h1]; split_ifs <;> simp

/-! ## Cauchy--Riemann Coefficient Recurrences -/

/-- Direct Cauchy--Riemann relation `(eq:direct1)`: from `∂u/∂x = ∂v/∂y`,
`A r s = ((r - s + 1) / s) * a r (s - 1)` for `1 ≤ s ≤ r ≤ R`. -/
theorem coeff_A_eq_direct1 {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A))
    {r s : ℕ} (hs1 : 1 ≤ s) (hsr : s ≤ r) (hr : r ≤ R) :
    A r s = ((r - s + 1 : ℝ) / (s : ℝ)) * a r (s - 1) := by
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 (r - s) + Finsupp.single 1 (s - 1)
  have hm := congrArg (fun p ↦ p.coeff m) (satisfiesCauchyRiemann2_iff.mp hcr).1
  rw [coeff_pderiv_zero_poly2, coeff_pderiv_one_poly2] at hm
  have hm0 : m 0 = r - s := by simp [m]
  have hm1 : m 1 = s - 1 := by simp [m]
  rw [show m 0 + m 1 + 1 = r by omega, hm0, hm1, show s - 1 + 1 = s by omega] at hm
  simp only [hr, ↓reduceIte] at hm
  have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : ((r - s : ℕ) : ℝ) + 1 = (r : ℝ) - (s : ℝ) + 1 := by rw [Nat.cast_sub hsr]
  have hc1 : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by rw [Nat.cast_sub hs1, Nat.cast_one]; ring
  rw [hc0, hc1] at hm
  field_simp [hsne]; linarith

/-- Direct Cauchy--Riemann relation `(eq:direct2)`: from `∂u/∂y = -∂v/∂x`,
`A r s = -(((s + 1) / (r - s)) * a r (s + 1))` for `s < r ≤ R`. -/
theorem coeff_A_eq_direct2 {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A))
    {r s : ℕ} (hsr : s < r) (hr : r ≤ R) :
    A r s = -(((s + 1 : ℝ) / ((r - s : ℕ) : ℝ)) * a r (s + 1)) := by
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 (r - s - 1) + Finsupp.single 1 s
  have hm := congrArg (fun p ↦ p.coeff m) (satisfiesCauchyRiemann2_iff.mp hcr).2
  rw [coeff_neg, coeff_pderiv_one_poly2, coeff_pderiv_zero_poly2] at hm
  have hm0 : m 0 = r - s - 1 := by simp [m]
  have hm1 : m 1 = s := by simp [m]
  rw [show m 0 + m 1 + 1 = r by omega, hm0, hm1] at hm
  simp only [hr, ↓reduceIte] at hm
  have hrsne : ((r - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : ((r - s - 1 : ℕ) : ℝ) + 1 = ((r - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ r - s), Nat.cast_one]; ring
  rw [hc0] at hm
  field_simp [hrsne]; linarith

/-- Two-step Cauchy--Riemann recurrence `(eq:indirect1)` for `a`: eliminating `A r (s - 1)` gives
`a r s = -((((r - s + 2) * (r - s + 1)) / (s * (s - 1))) * a r (s - 2))` for `2 ≤ s ≤ r ≤ R`. -/
theorem coeff_a_step_two {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A))
    {r s : ℕ} (hs2 : 2 ≤ s) (hsr : s ≤ r) (hr : r ≤ R) :
    a r s = -((((r - s + 2 : ℕ) * (r - s + 1 : ℕ) : ℝ) /
      ((s : ℝ) * ((s - 1 : ℕ) : ℝ))) * a r (s - 2)) := by
  have heq := (coeff_A_eq_direct1 hcr (r := r) (s := s - 1) (by omega) (by omega) hr).symm.trans
    (coeff_A_eq_direct2 hcr (r := r) (s := s - 1) (by omega) hr)
  rw [show s - 1 + 1 = s by omega, show s - 1 - 1 = s - 2 by omega,
    show r - (s - 1) = r - s + 1 by omega] at heq
  have hcs : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring
  have hcr2 : (r : ℝ) - ((s - 1 : ℕ) : ℝ) + 1 = ((r - s + 2 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hsr, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    norm_num; ring
  rw [hcs, hcr2] at heq
  have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs1ne : ((s - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1ne : ((r - s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hsne, hs1ne, hr1ne] at heq ⊢; linarith

private lemma choose_div_step (r s : ℕ) (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    ((r - s + 1 : ℝ) / (s : ℝ)) * (Nat.choose r (s - 1) : ℝ) = (Nat.choose r s : ℝ) := by
  have hch : Nat.choose r s * s = Nat.choose r (s - 1) * (r - (s - 1)) := by
    simpa only [show s - 1 + 1 = s by omega] using Nat.choose_succ_right_eq r (s - 1)
  have hchR : (Nat.choose r s : ℝ) * (s : ℝ) =
      (Nat.choose r (s - 1) : ℝ) * ((r - (s - 1) : ℕ) : ℝ) := by exact_mod_cast hch
  have hsub : ((r - (s - 1) : ℕ) : ℝ) = (r : ℝ) - (s : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : s - 1 ≤ r), Nat.cast_sub hs1, Nat.cast_one]; ring
  have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsub] at hchR; field_simp [hsne]; linarith

private lemma choose_div_step_two (r s : ℕ) (hs : s + 2 ≤ r) :
    (((r - (s + 2) + 2 : ℕ) * (r - (s + 2) + 1 : ℕ) : ℝ) /
      (((s + 2 : ℕ) : ℝ) * (((s + 2) - 1 : ℕ) : ℝ))) * (Nat.choose r s : ℝ) =
      (Nat.choose r (s + 2) : ℝ) := by
  have h1 := choose_div_step r (s + 1) (by omega) (by omega)
  have h2 := choose_div_step r (s + 2) (by omega) hs
  rw [show s + 1 - 1 = s by omega] at h1
  rw [show s + 2 - 1 = s + 1 by omega] at h2 ⊢
  have hr1 : ((r - (s + 2) + 1 : ℕ) : ℝ) = (r : ℝ) - ((s + 2 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hs]; push_cast; ring
  have hr2 : ((r - (s + 2) + 2 : ℕ) : ℝ) = (r : ℝ) - ((s + 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hs]; push_cast; ring
  rw [hr1, hr2]
  calc
    (((r : ℝ) - ((s + 1 : ℕ) : ℝ) + 1) * ((r : ℝ) - ((s + 2 : ℕ) : ℝ) + 1) /
        (((s + 2 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ))) * (Nat.choose r s : ℝ)
        = (((r : ℝ) - ((s + 2 : ℕ) : ℝ) + 1) / ((s + 2 : ℕ) : ℝ)) *
            ((((r : ℝ) - ((s + 1 : ℕ) : ℝ) + 1) / ((s + 1 : ℕ) : ℝ)) *
              (Nat.choose r s : ℝ)) := by ring
    _ = (Nat.choose r (s + 2) : ℝ) := by rw [h1, h2]

private lemma pow_I_two_mul (k : ℕ) : (I : ℂ) ^ (2 * k) = Complex.ofReal ((-1 : ℝ) ^ k) := by
  rw [pow_mul, I_sq]; simp

private lemma pow_I_two_mul_add_one (k : ℕ) :
    (I : ℂ) ^ (2 * k + 1) = Complex.ofReal ((-1 : ℝ) ^ k) * I := by
  rw [pow_succ, pow_I_two_mul]

/-- Closed-form even-index recurrence `(eq:recxeven)` for `a`:
`a r (2 * k) = (-1) ^ k * choose r (2 * k) * a r 0` for `2 * k ≤ r ≤ R`. -/
theorem coeff_a_even {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A))
    {r k : ℕ} (hk : 2 * k ≤ r) (hr : r ≤ R) :
    a r (2 * k) = (-1) ^ k * (Nat.choose r (2 * k) : ℝ) * a r 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := coeff_a_step_two hcr (r := r) (s := 2 * k + 2) (by omega) (by omega) hr
    have hch := choose_div_step_two r (2 * k) (by omega)
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, hstep, show 2 * k + 2 - 2 = 2 * k by omega,
      ih (by omega), pow_succ]
    linear_combination (-((-1 : ℝ) ^ k * a r 0)) * hch

/-- Complex-power form of `(eq:recxeven)`:
`(a r (2 * k) : ℂ) = I ^ (2 * k) * choose r (2 * k) * a r 0`. -/
theorem coeff_a_even_complex {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A))
    {r k : ℕ} (hk : 2 * k ≤ r) (hr : r ≤ R) :
    (a r (2 * k) : ℂ) = I ^ (2 * k) * (Nat.choose r (2 * k) : ℂ) * (a r 0 : ℂ) := by
  rw [coeff_a_even hcr hk hr, pow_I_two_mul]; push_cast; rfl

/-- Closed-form odd-index recurrence `(eq:recxodd)` for `a`:
`a r (2 * k + 1) = (-1) ^ k * (choose r (2 * k + 1) / r) * a r 1` for `2 * k + 1 ≤ r ≤ R`. -/
theorem coeff_a_odd {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A))
    {r k : ℕ} (hk : 2 * k + 1 ≤ r) (hr : r ≤ R) :
    a r (2 * k + 1) = (-1) ^ k * ((Nat.choose r (2 * k + 1) : ℝ) / (r : ℝ)) * a r 1 := by
  induction k with
  | zero => simp [div_self (Nat.cast_ne_zero.mpr (by omega : r ≠ 0) : (r : ℝ) ≠ 0)]
  | succ k ih =>
    have hstep := coeff_a_step_two hcr (r := r) (s := 2 * k + 3) (by omega) (by omega) hr
    have hch := choose_div_step_two r (2 * k + 1) (by omega)
    rw [show 2 * k + 1 + 2 = 2 * k + 3 by omega] at hch
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, hstep,
      show 2 * k + 3 - 2 = 2 * k + 1 by omega, ih (by omega), pow_succ]
    linear_combination (-((-1 : ℝ) ^ k * (a r 1 / (r : ℝ)))) * hch

/-- Constant-`y` coefficient relation for `A` at degree `1 ≤ r ≤ R`: `A r 0 = -(a r 1 / r)`. -/
theorem coeff_A_zero {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A))
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ R) :
    A r 0 = -(a r 1 / (r : ℝ)) := by
  have hd := coeff_A_eq_direct2 hcr (r := r) (s := 0) (by omega) hr
  simp only [Nat.cast_zero, zero_add, Nat.sub_zero] at hd
  rw [hd]; ring

/-- Closed-form even-index recurrence `(eq:recyeven)` for `A` (including `k = 0`):
`A r (2 * k) = (-1) ^ (k + 1) * (choose r (2 * k) / r) * a r 1` for `1 ≤ r ≤ R`, `2 * k ≤ r`. -/
theorem coeff_A_even {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A))
    {r k : ℕ} (hr1 : 1 ≤ r) (hk : 2 * k ≤ r) (hr : r ≤ R) :
    A r (2 * k) = (-1) ^ (k + 1) * ((Nat.choose r (2 * k) : ℝ) / (r : ℝ)) * a r 1 := by
  cases k with
  | zero =>
    rw [mul_zero, coeff_A_zero hcr hr1 hr]; simp; ring
  | succ k =>
    have hd1 := coeff_A_eq_direct1 hcr (r := r) (s := 2 * (k + 1)) (by omega) hk hr
    have hch := choose_div_step r (2 * (k + 1)) (by omega) hk
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at hd1 hch
    rw [hd1, coeff_a_odd hcr (by omega) hr, pow_succ, pow_succ]
    linear_combination ((-1 : ℝ) ^ k * (a r 1 / (r : ℝ))) * hch

/-- Closed-form odd-index recurrence `(eq:recyodd)` for `A`:
`A r (2 * k + 1) = (-1) ^ k * choose r (2 * k + 1) * a r 0` for `2 * k + 1 ≤ r ≤ R`. -/
theorem coeff_A_odd {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A))
    {r k : ℕ} (hk : 2 * k + 1 ≤ r) (hr : r ≤ R) :
    A r (2 * k + 1) = (-1) ^ k * (Nat.choose r (2 * k + 1) : ℝ) * a r 0 := by
  have hd1 := coeff_A_eq_direct1 hcr (r := r) (s := 2 * k + 1) (by omega) hk hr
  have hch := choose_div_step r (2 * k + 1) (by omega) hk
  rw [show 2 * k + 1 - 1 = 2 * k by omega] at hd1 hch
  rw [hd1, coeff_a_even hcr (by omega) hr]
  linear_combination ((-1 : ℝ) ^ k * a r 0) * hch

/-! ## Homogeneous Degree-`r` Complex Power Identities and Main Theorem -/

private lemma add_mul_I_pow_eq_sum (r : ℕ) (x y : ℝ) :
    ((x : ℂ) + (y : ℂ) * I) ^ r =
      ∑ s ∈ Finset.range (r + 1),
        (((Nat.choose r s : ℝ) * x ^ (r - s) * y ^ s : ℝ) : ℂ) * I ^ s := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_pow]; push_cast; ring

private lemma re_add_mul_I_pow (r : ℕ) (x y : ℝ) :
    (((x : ℂ) + (y : ℂ) * I) ^ r).re =
      ∑ s ∈ Finset.range (r + 1),
        (Nat.choose r s : ℝ) * x ^ (r - s) * y ^ s * (I ^ s).re := by
  rw [add_mul_I_pow_eq_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Complex.re_ofReal_mul _ _

private lemma im_add_mul_I_pow (r : ℕ) (x y : ℝ) :
    (((x : ℂ) + (y : ℂ) * I) ^ r).im =
      ∑ s ∈ Finset.range (r + 1),
        (Nat.choose r s : ℝ) * x ^ (r - s) * y ^ s * (I ^ s).im := by
  rw [add_mul_I_pow_eq_sum, Complex.im_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Complex.im_ofReal_mul _ _

/-- Degree-`r` homogeneous slice of `u(x, y)` expressed via `Re((x + i y)^r)` and
`Im((x + i y)^r)` (Section 3.4, proof step 1). -/
theorem sum_a_eq_re_im_pow {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A))
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ R) (x y : ℝ) :
    ∑ s ∈ Finset.range (r + 1), a r s * x ^ (r - s) * y ^ s =
      a r 0 * (((x : ℂ) + (y : ℂ) * I) ^ r).re +
        (a r 1 / (r : ℝ)) * (((x : ℂ) + (y : ℂ) * I) ^ r).im := by
  have hrne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ hrne
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hrne, re_add_mul_I_pow, im_add_mul_I_pow,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
  · rw [coeff_a_even hcr hsr hr, pow_I_two_mul, ofReal_re, ofReal_im]; ring
  · rw [coeff_a_odd hcr hsr hr, pow_I_two_mul_add_one, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im]
    field_simp [hrne]; ring

/-- Degree-`r` homogeneous slice of `v(x, y)` expressed via `Im((x + i y)^r)` and
`Re((x + i y)^r)` (Section 3.4, proof step 2). -/
theorem sum_A_eq_im_re_pow {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A))
    {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ R) (x y : ℝ) :
    ∑ s ∈ Finset.range (r + 1), A r s * x ^ (r - s) * y ^ s =
      a r 0 * (((x : ℂ) + (y : ℂ) * I) ^ r).im -
        (a r 1 / (r : ℝ)) * (((x : ℂ) + (y : ℂ) * I) ^ r).re := by
  rw [re_add_mul_I_pow, im_add_mul_I_pow, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
  · rw [coeff_A_even hcr hr1 hsr hr, pow_I_two_mul, ofReal_re, ofReal_im, pow_succ]; ring
  · rw [coeff_A_odd hcr hsr hr, pow_I_two_mul_add_one, mul_re, mul_im, ofReal_re, ofReal_im,
      I_re, I_im]; ring

private lemma sum_range_succ_eq_zero_add_Icc {α : Type*} [AddCommMonoid α] (R : ℕ) (f : ℕ → α) :
    ∑ r ∈ Finset.range (R + 1), f r = f 0 + ∑ r ∈ Finset.Icc 1 R, f r := by
  have hset : Finset.range (R + 1) = insert 0 (Finset.Icc 1 R) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert (by simp)]

/-- **Main Theorem (polynomial evaluation form, Section 3.4, `thm:main`)**: if the degree-`≤ R`
polynomials `u = poly2 R a` and `v = poly2 R A` satisfy the Cauchy--Riemann equations, then their
evaluations simplify to real and imaginary combinations of `(x + i y)^r` for `1 ≤ r ≤ R`. -/
theorem thm_main_eval {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A)) (x y : ℝ) :
    eval ![x, y] (poly2 R a) =
        a 0 0 + ∑ r ∈ Finset.Icc 1 R,
          (a r 0 * (((x : ℂ) + (y : ℂ) * I) ^ r).re +
            (a r 1 / (r : ℝ)) * (((x : ℂ) + (y : ℂ) * I) ^ r).im) ∧
      eval ![x, y] (poly2 R A) =
        A 0 0 + ∑ r ∈ Finset.Icc 1 R,
          (a r 0 * (((x : ℂ) + (y : ℂ) * I) ^ r).im -
            (a r 1 / (r : ℝ)) * (((x : ℂ) + (y : ℂ) * I) ^ r).re) := by
  constructor
  · rw [eval_poly2, sum_range_succ_eq_zero_add_Icc]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero,
      mul_one]
    exact congrArg (a 0 0 + ·) (Finset.sum_congr rfl fun r hr ↦
      sum_a_eq_re_im_pow hcr (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2 x y)
  · rw [eval_poly2, sum_range_succ_eq_zero_add_Icc]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero,
      mul_one]
    exact congrArg (A 0 0 + ·) (Finset.sum_congr rfl fun r hr ↦
      sum_A_eq_im_re_pow hcr (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2 x y)

/-- Complex combination of `thm_main_eval`: `u(x, y) + i v(x, y)` is the complex polynomial
`(a₀⁰ + i A₀⁰) + ∑_{r=1}^R (aᵣ⁰ - i (aᵣ¹ / r)) (x + i y)^r`. -/
theorem thm_main_complex_eval {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A)) (x y : ℝ) :
    (eval ![x, y] (poly2 R a) : ℂ) + (eval ![x, y] (poly2 R A) : ℂ) * I =
      (a 0 0 : ℂ) + (A 0 0 : ℂ) * I +
        ∑ r ∈ Finset.Icc 1 R,
          ((a r 0 : ℂ) - ((a r 1 / (r : ℝ) : ℝ) : ℂ) * I) *
            ((x : ℂ) + (y : ℂ) * I) ^ r := by
  obtain ⟨hu, hv⟩ := thm_main_eval hcr x y
  apply Complex.ext
  · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, sub_zero, Complex.re_sum, sub_re, sub_im, mul_im, zero_sub, neg_mul,
      sub_neg_eq_add]
    exact hu
  · simp only [add_im, ofReal_im, mul_im, I_im, mul_one, ofReal_re, I_re, mul_zero, add_zero,
      zero_add, Complex.im_sum, sub_re, sub_im, mul_re, sub_self, zero_sub, neg_mul]
    rw [hv]
    exact congrArg (A 0 0 + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- **Main Theorem (real ODE form, Section 3.4, `thm:main`)**: under the Cauchy--Riemann condition,
the planar polynomial ODE system `x' = u(x, y)`, `y' = v(x, y)` simplifies to the real and
imaginary parts of powers of `x + i y`. -/
theorem thm_main_ode_real {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A))
    {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (eval ![x t, y t] (poly2 R a)) t)
    (hy : HasDerivAt y (eval ![x t, y t] (poly2 R A)) t) :
    HasDerivAt x
        (a 0 0 + ∑ r ∈ Finset.Icc 1 R,
          (a r 0 * (((x t : ℂ) + (y t : ℂ) * I) ^ r).re +
            (a r 1 / (r : ℝ)) * (((x t : ℂ) + (y t : ℂ) * I) ^ r).im)) t ∧
      HasDerivAt y
        (A 0 0 + ∑ r ∈ Finset.Icc 1 R,
          (a r 0 * (((x t : ℂ) + (y t : ℂ) * I) ^ r).im -
            (a r 1 / (r : ℝ)) * (((x t : ℂ) + (y t : ℂ) * I) ^ r).re)) t := by
  obtain ⟨hu, hv⟩ := thm_main_eval hcr (x t) (y t)
  exact ⟨hu ▸ hx, hv ▸ hy⟩

/-- **Main Theorem (complex ODE reduction, Section 3.4, `thm:main`)**: if `u = poly2 R a` and
`v = poly2 R A` satisfy the Cauchy--Riemann equations and `(x, y)` solves `x' = u(x, y)`,
`y' = v(x, y)` at `t`, then `z(s) = x(s) + i y(s)` satisfies the scalar complex polynomial ODE
`z' = (a₀⁰ + i A₀⁰) + ∑_{r=1}^R (aᵣ⁰ - i (aᵣ¹ / r)) z^r` at `t`. -/
theorem thm_main_ode {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A))
    {x y : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (eval ![x t, y t] (poly2 R a)) t)
    (hy : HasDerivAt y (eval ![x t, y t] (poly2 R A)) t) :
    HasDerivAt (fun s ↦ (x s : ℂ) + (y s : ℂ) * I)
      ((a 0 0 : ℂ) + (A 0 0 : ℂ) * I +
        ∑ r ∈ Finset.Icc 1 R,
          ((a r 0 : ℂ) - ((a r 1 / (r : ℝ) : ℝ) : ℂ) * I) *
            ((x t : ℂ) + (y t : ℂ) * I) ^ r) t := by
  rw [← thm_main_complex_eval hcr (x t) (y t)]
  exact hasDerivAt_complex_of_real_pair.mpr ⟨hx, hy⟩

/-! ## Converse, Linear Equivalence, and Parameter-Count Dimension Theorem -/

/-- The real vector subspace of pairs `(u, v) ∈ ℝ[X₀, X₁] × ℝ[X₀, X₁]` of total degree `≤ R`
satisfying the two-variable Cauchy--Riemann equations. -/
noncomputable def cauchyRiemannPolySubmodule (R : ℕ) :
    Submodule ℝ (MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ) where
  carrier := {p |
    (∀ m ∈ p.1.support, m 0 + m 1 ≤ R) ∧
    (∀ m ∈ p.2.support, m 0 + m 1 ≤ R) ∧
    SatisfiesCauchyRiemann2 p.1 p.2}
  zero_mem' := by
    refine ⟨by simp, by simp, ?_⟩
    rw [satisfiesCauchyRiemann2_iff]; simp
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨hu₁, hv₁, hcr₁⟩ ⟨hu₂, hv₂, hcr₂⟩
    refine ⟨fun m hm ↦ (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hu₁ m) (hu₂ m),
      fun m hm ↦ (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim (hv₁ m) (hv₂ m), ?_⟩
    simp only [satisfiesCauchyRiemann2_iff] at hcr₁ hcr₂ ⊢
    exact ⟨by simp [map_add, hcr₁.1, hcr₂.1], by simp [map_add, hcr₁.2, hcr₂.2, add_comm]⟩
  smul_mem' := by
    rintro c ⟨u, v⟩ ⟨hu, hv, hcr⟩
    refine ⟨fun m hm ↦ hu m (mem_support_iff.mpr fun h0 ↦ (mem_support_iff.mp hm) (by simp [h0])),
      fun m hm ↦ hv m (mem_support_iff.mpr fun h0 ↦ (mem_support_iff.mp hm) (by simp [h0])), ?_⟩
    simp only [satisfiesCauchyRiemann2_iff] at hcr ⊢
    exact ⟨by simp [hcr.1], by simp [hcr.2]⟩

/-- Membership criterion for `cauchyRiemannPolySubmodule R`. -/
@[simp]
theorem mem_cauchyRiemannPolySubmodule {R : ℕ}
    {p : MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ} :
    p ∈ cauchyRiemannPolySubmodule R ↔
      (∀ m ∈ p.1.support, m 0 + m 1 ≤ R) ∧
      (∀ m ∈ p.2.support, m 0 + m 1 ≤ R) ∧
      SatisfiesCauchyRiemann2 p.1 p.2 := by rfl

/-- Real and imaginary polynomial pair associated to complex polynomial coefficients
`c : Fin (R + 1) → ℂ`, representing `∑_{r=0}^R c_r (x + i y)^r`. -/
noncomputable def polyPairOfComplexCoeffs (R : ℕ) (c : Fin (R + 1) → ℂ) :
    MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ :=
  (poly2 R fun r s ↦
      if h : r ≤ R then (Nat.choose r s : ℝ) * (c ⟨r, Nat.lt_succ_of_le h⟩ * I ^ s).re else 0,
    poly2 R fun r s ↦
      if h : r ≤ R then (Nat.choose r s : ℝ) * (c ⟨r, Nat.lt_succ_of_le h⟩ * I ^ s).im else 0)

/-- Definitional unfolding of `polyPairOfComplexCoeffs`. -/
theorem polyPairOfComplexCoeffs_def (R : ℕ) (c : Fin (R + 1) → ℂ) :
    polyPairOfComplexCoeffs R c =
      (poly2 R fun r s ↦
          if h : r ≤ R then (Nat.choose r s : ℝ) * (c ⟨r, Nat.lt_succ_of_le h⟩ * I ^ s).re else 0,
        poly2 R fun r s ↦
          if h : r ≤ R then (Nat.choose r s : ℝ) * (c ⟨r, Nat.lt_succ_of_le h⟩ * I ^ s).im
          else 0) := by rfl

private lemma choose_succ_mul_real (a b : ℕ) :
    (Nat.choose (a + b + 1) (b + 1) : ℝ) * ((b : ℝ) + 1) =
      (Nat.choose (a + b + 1) b : ℝ) * ((a : ℝ) + 1) := by
  have h : Nat.choose (a + b + 1) (b + 1) * (b + 1) = Nat.choose (a + b + 1) b * (a + 1) := by
    simpa only [show a + b + 1 - b = a + 1 by omega] using Nat.choose_succ_right_eq (a + b + 1) b
  exact_mod_cast h

/-- **Converse of `thm:main`**: for every choice of complex coefficients `c : Fin (R + 1) → ℂ`,
`polyPairOfComplexCoeffs R c` has total degree `≤ R` and satisfies the Cauchy--Riemann
equations. -/
theorem polyPairOfComplexCoeffs_mem (R : ℕ) (c : Fin (R + 1) → ℂ) :
    polyPairOfComplexCoeffs R c ∈ cauchyRiemannPolySubmodule R := by
  rw [mem_cauchyRiemannPolySubmodule, polyPairOfComplexCoeffs_def]
  refine ⟨fun _ hm ↦ support_poly2_le R _ hm, fun _ hm ↦ support_poly2_le R _ hm, ?_⟩
  rw [satisfiesCauchyRiemann2_iff]
  constructor
  · ext m
    rw [coeff_pderiv_zero_poly2, coeff_pderiv_one_poly2]
    split_ifs with hr
    · have him : (c ⟨m 0 + m 1 + 1, Nat.lt_succ_of_le hr⟩ * I ^ (m 1 + 1)).im =
          (c ⟨m 0 + m 1 + 1, Nat.lt_succ_of_le hr⟩ * I ^ (m 1)).re := by
        rw [pow_succ, ← mul_assoc, mul_im, I_re, I_im]; ring
      rw [him]
      linear_combination -(c ⟨m 0 + m 1 + 1, Nat.lt_succ_of_le hr⟩ * I ^ m 1).re *
        choose_succ_mul_real (m 0) (m 1)
    · rfl
  · ext m
    rw [coeff_neg, coeff_pderiv_one_poly2, coeff_pderiv_zero_poly2]
    split_ifs with hr
    · have hre : (c ⟨m 0 + m 1 + 1, Nat.lt_succ_of_le hr⟩ * I ^ (m 1 + 1)).re =
          -(c ⟨m 0 + m 1 + 1, Nat.lt_succ_of_le hr⟩ * I ^ (m 1)).im := by
        rw [pow_succ, ← mul_assoc, mul_re, I_re, I_im]; ring
      rw [hre]
      linear_combination -(c ⟨m 0 + m 1 + 1, Nat.lt_succ_of_le hr⟩ * I ^ m 1).im *
        choose_succ_mul_real (m 0) (m 1)
    · simp

/-- Complex evaluation of `polyPairOfComplexCoeffs R c` recovers `∑ r, c r * (x + i y)^r`. -/
theorem eval_polyPairOfComplexCoeffs (R : ℕ) (c : Fin (R + 1) → ℂ) (x y : ℝ) :
    (eval ![x, y] (polyPairOfComplexCoeffs R c).1 : ℂ) +
        (eval ![x, y] (polyPairOfComplexCoeffs R c).2 : ℂ) * I =
      ∑ r : Fin (R + 1), c r * ((x : ℂ) + (y : ℂ) * I) ^ (r : ℕ) := by
  have hrhs : ∑ r : Fin (R + 1), c r * ((x : ℂ) + (y : ℂ) * I) ^ (r : ℕ) =
      ∑ r ∈ Finset.range (R + 1),
        if h : r ≤ R then c ⟨r, Nat.lt_succ_of_le h⟩ * ((x : ℂ) + (y : ℂ) * I) ^ r else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Nat.le_of_lt_succ r.isLt]
  rw [polyPairOfComplexCoeffs_def, eval_poly2, eval_poly2, hrhs]
  simp only [ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrR : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  simp only [hrR, ↓reduceDIte]
  rw [add_mul_I_pow_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hreim := Complex.re_add_im (c ⟨r, Nat.lt_succ_of_le hrR⟩ * I ^ s)
  calc
    (((Nat.choose r s : ℝ) * (c ⟨r, Nat.lt_succ_of_le hrR⟩ * I ^ s).re *
        x ^ (r - s) * y ^ s : ℝ) : ℂ) +
      (((Nat.choose r s : ℝ) * (c ⟨r, Nat.lt_succ_of_le hrR⟩ * I ^ s).im *
        x ^ (r - s) * y ^ s : ℝ) : ℂ) * I
        = (((Nat.choose r s : ℝ) * x ^ (r - s) * y ^ s : ℝ) : ℂ) *
            (((c ⟨r, Nat.lt_succ_of_le hrR⟩ * I ^ s).re : ℂ) +
              ((c ⟨r, Nat.lt_succ_of_le hrR⟩ * I ^ s).im : ℂ) * I) := by push_cast; ring
    _ = c ⟨r, Nat.lt_succ_of_le hrR⟩ *
          ((((Nat.choose r s : ℝ) * x ^ (r - s) * y ^ s : ℝ) : ℂ) * I ^ s) := by
            rw [hreim]; ring

private lemma cr_coeff_re_im_recovery {R : ℕ} {a A : ℕ → ℕ → ℝ}
    (hcr : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A))
    {r s : ℕ} (hsr : s ≤ r) (hr : r ≤ R) :
    (Nat.choose r s : ℝ) * (((a r 0 : ℂ) + (A r 0 : ℂ) * I) * I ^ s).re = a r s ∧
      (Nat.choose r s : ℝ) * (((a r 0 : ℂ) + (A r 0 : ℂ) * I) * I ^ s).im = A r s := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · have hs0 : s = 0 := by omega
    subst hs0; simp
  · rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
    · rw [pow_I_two_mul, coeff_a_even hcr hsr hr, coeff_A_even hcr hr1 hsr hr,
        coeff_A_zero hcr hr1 hr, pow_succ]
      constructor <;>
        (simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
          mul_zero, mul_one, sub_self, add_zero, zero_add]; ring)
    · rw [pow_I_two_mul_add_one, coeff_a_odd hcr hsr hr, coeff_A_odd hcr hsr hr,
        coeff_A_zero hcr hr1 hr]
      constructor <;>
        (simp only [← mul_assoc, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re,
          I_im, mul_zero, mul_one, sub_self, add_zero, zero_add]; ring)

/-- Explicit `ℝ`-linear isomorphism between degree-`≤ R` Cauchy--Riemann polynomial pairs and
complex coefficient tuples `Fin (R + 1) → ℂ`, sending `(u, v)` to the `x^r`-coefficients
`u.coeff (single 0 r) + i * v.coeff (single 0 r)`. -/
noncomputable def cauchyRiemannPolySubmoduleEquiv (R : ℕ) :
    cauchyRiemannPolySubmodule R ≃ₗ[ℝ] (Fin (R + 1) → ℂ) where
  toFun p r :=
    (p.1.1.coeff (Finsupp.single 0 (r : ℕ)) : ℂ) +
      (p.1.2.coeff (Finsupp.single 0 (r : ℕ)) : ℂ) * I
  map_add' p q := by
    ext r
    simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Pi.add_apply, ofReal_add]
    ring
  map_smul' t p := by
    ext r
    simp only [Submodule.coe_smul_of_tower, Prod.smul_fst, Prod.smul_snd, coeff_smul,
      smul_eq_mul, RingHom.id_apply, Pi.smul_apply, Complex.real_smul, ofReal_mul]
    ring
  invFun c := ⟨polyPairOfComplexCoeffs R c, polyPairOfComplexCoeffs_mem R c⟩
  left_inv p := by
    rcases p with ⟨⟨u, v⟩, hp⟩
    obtain ⟨hu, hv, hcr⟩ := mem_cauchyRiemannPolySubmodule.mp hp
    apply Subtype.ext
    dsimp only
    let a : ℕ → ℕ → ℝ := fun r s ↦ u.coeff (Finsupp.single 0 (r - s) + Finsupp.single 1 s)
    let A : ℕ → ℕ → ℝ := fun r s ↦ v.coeff (Finsupp.single 0 (r - s) + Finsupp.single 1 s)
    have hu_eq : poly2 R a = u := poly2_coeff_eq_self hu
    have hv_eq : poly2 R A = v := poly2_coeff_eq_self hv
    have hcr' : SatisfiesCauchyRiemann2 (poly2 R a) (poly2 R A) := by
      rw [hu_eq, hv_eq]; exact hcr
    have h0 : ∀ r, u.coeff (Finsupp.single (0 : Fin 2) r) = a r 0 ∧
        v.coeff (Finsupp.single (0 : Fin 2) r) = A r 0 := fun r ↦ by simp [a, A]
    apply Prod.ext
    · rw [polyPairOfComplexCoeffs_def, ← hu_eq]
      ext m; rw [coeff_poly2, coeff_poly2]
      split_ifs with hm
      · rw [hu_eq, (h0 (m 0 + m 1)).1, (h0 (m 0 + m 1)).2]
        exact (cr_coeff_re_im_recovery hcr' (by omega) hm).1
      · rfl
    · rw [polyPairOfComplexCoeffs_def, ← hv_eq]
      ext m; rw [coeff_poly2, coeff_poly2]
      split_ifs with hm
      · rw [hv_eq, (h0 (m 0 + m 1)).1, (h0 (m 0 + m 1)).2]
        exact (cr_coeff_re_im_recovery hcr' (by omega) hm).2
      · rfl
  right_inv c := by
    ext r
    have hle : (r : ℕ) ≤ R := Nat.le_of_lt_succ r.isLt
    simp only [polyPairOfComplexCoeffs_def, coeff_poly2, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, hle, ↓reduceIte,
      ↓reduceDIte, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Fin.eta]
    exact Complex.re_add_im (c r)

/-- Evaluation of the forward map of `cauchyRiemannPolySubmoduleEquiv R`. -/
@[simp]
theorem cauchyRiemannPolySubmoduleEquiv_apply (R : ℕ)
    (p : cauchyRiemannPolySubmodule R) (r : Fin (R + 1)) :
    cauchyRiemannPolySubmoduleEquiv R p r =
      (p.1.1.coeff (Finsupp.single 0 (r : ℕ)) : ℂ) +
        (p.1.2.coeff (Finsupp.single 0 (r : ℕ)) : ℂ) * I := by rfl

/-- Evaluation of the inverse map of `cauchyRiemannPolySubmoduleEquiv R`. -/
@[simp]
theorem cauchyRiemannPolySubmoduleEquiv_symm_apply (R : ℕ) (c : Fin (R + 1) → ℂ) :
    ((cauchyRiemannPolySubmoduleEquiv R).symm c :
        MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ) =
      polyPairOfComplexCoeffs R c := by rfl

/-- **Parameter-Count Dimension Theorem (Section 3.4, Remark L578--580)**: the real vector space of
degree-`≤ R` Cauchy--Riemann polynomial pairs has real dimension `2 * R + 2` (two constant-term
parameters `a₀⁰, A₀⁰` plus two parameters `aᵣ⁰, aᵣ¹` for each degree `1 ≤ r ≤ R`). -/
theorem finrank_cauchyRiemannPolySubmodule (R : ℕ) :
    Module.finrank ℝ (cauchyRiemannPolySubmodule R) = 2 * R + 2 := by
  rw [(cauchyRiemannPolySubmoduleEquiv R).finrank_eq, Module.finrank_pi_fintype,
    Complex.finrank_real_complex]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- For every `R : ℕ`, the real dimension of `cauchyRiemannPolySubmodule R` is strictly `2 * R + 2`
and therefore differs from the `2 * R + 1` stated in Remark L579 of `arXiv:2402.09842v1`. -/
theorem finrank_cauchyRiemannPolySubmodule_ne_two_mul_add_one (R : ℕ) :
    Module.finrank ℝ (cauchyRiemannPolySubmodule R) ≠ 2 * R + 1 := by
  rw [finrank_cauchyRiemannPolySubmodule]
  omega

end Papers.arxiv_2402_09842
