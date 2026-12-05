module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Darlla, Ö. Yeşiltaş, J. Furtado,
   "Massless fermions in black string spacetime", arXiv:2403.17604 (v1),
   https://arxiv.org/abs/2403.17604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17604.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Decoupling, Liouville Transformation, and Near-Point Expansion

Formalizes the radial decoupling of the massless Weyl system (`main.tex:189–207`), the Liouville
transformation to the Schrödinger-like equation (`main.tex:215–225`) including the three-term
discrepancy in printed `main.tex:223–224`, and the exact regular-point Taylor coefficients
`C₁, C₂, C₃` from Appendix A (`arXiv:2403.17604v1`).

## Main declarations

* `decoupling_eq196_of_branch`, `decoupling_eq197_of_branch`, `decoupling_eq196`,
  `decoupling_eq197`, `blackString_decoupling_eq196`, `blackString_decoupling_eq197`:
  decoupling of the first-order coupled Weyl equations (`main.tex:189–190`) into
  `main.tex:196–197` with potentials `blackStringV1` and `blackStringV2`.
* `printed_eq197_counterexample`: genuine black-string solution (`α = 1`, `μ = 1/8`) satisfying
  repaired `main.tex:197` while failing the printed index-mismatched `main.tex:197`.
* `liouvilleRho1`, `two_sq_mul_liouvilleRho1`, `eq196_iff_liouville_eq219`: exact Liouville
  transformation from `main.tex:196` to `main.tex:219` with `liouvilleExactPotential`.
* `liouvillePrintedPotential_sub_exact`, `liouvillePrintedPotential_ne_exact_witness`:
  three-term discrepancy between `liouvillePrintedPotential` and `liouvilleExactPotential`.
* `liouvilleExactPotential_eq_nearPointC1`, `deriv_liouvilleExactPotential_eq_nearPointC2`,
  `half_deriv2_liouvilleExactPotential_eq_nearPointC3`: exact identification of `U(a)`, `U'(a)`,
  and `½ U''(a)` with `nearPointC1`, `nearPointC2`, `nearPointC3` at any regular point `a ≠ 0`
  with `blackStringLapse α μ a ≠ 0` (in particular `a > horizonRadius α μ`).
-/

public section

namespace Papers.arxiv_2403_17604

open Complex

noncomputable section

/-! ### Complex Square-Root Branch Identities and Differentiation -/

private theorem ofReal_cpow_half_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]; norm_num

private theorem ofReal_cpow_half_of_neg {x : ℝ} (hx : x < 0) :
    (x : ℂ) ^ (1 / 2 : ℂ) = I * (Real.sqrt (-x) : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne
  rw [Complex.cpow_def_of_ne_zero hx0]
  have hlog : Complex.log (x : ℂ) = (Real.log (-x) : ℂ) + (Real.pi : ℂ) * I := by
    apply Complex.ext
    · simp [Complex.log_re, Real.norm_eq_abs, abs_of_neg hx]
    · simp [Complex.log_im, Complex.arg_ofReal_of_neg hx]
  have hexp : Complex.exp ((Real.log (-x) : ℂ) * (1 / 2 : ℂ)) = (Real.sqrt (-x) : ℂ) := by
    have h1 : (Real.log (-x) : ℂ) * (1 / 2 : ℂ) = ((Real.log (-x) * (1 / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (neg_pos.mpr hx)]
  rw [show Complex.log (x : ℂ) * (1 / 2 : ℂ) =
      (Real.log (-x) : ℂ) * (1 / 2 : ℂ) + (Real.pi : ℂ) / 2 * I by rw [hlog]; ring,
    Complex.exp_add, hexp, Complex.exp_pi_div_two_mul_I, mul_comm]

private theorem ofReal_cpow_half_sq {x : ℝ} (hx : x ≠ 0) :
    ((x : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (x : ℂ) := by
  rw [sq, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx)]; norm_num

private theorem ofReal_cpow_half_ne_zero {x : ℝ} (hx : x ≠ 0) :
    (x : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h
  have hsq := ofReal_cpow_half_sq hx
  rw [h, zero_pow (by norm_num)] at hsq
  exact Complex.ofReal_ne_zero.mpr hx hsq.symm

private theorem ofReal_cpow_three_halves {x : ℝ} (hx : x ≠ 0) :
    (x : ℂ) ^ (3 / 2 : ℂ) = (x : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) := by
  rw [show (3 / 2 : ℂ) = 1 + 1 / 2 by norm_num,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx), Complex.cpow_one]

private theorem hasDerivAt_ofReal_cpow_half {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hfx : f x ≠ 0) :
    HasDerivAt (fun t ↦ (f t : ℂ) ^ (1 / 2 : ℂ))
      ((f' : ℂ) / (2 * (f x : ℂ) ^ (1 / 2 : ℂ))) x := by
  rcases hfx.lt_or_gt with hneg | hpos
  · have hev : ∀ᶠ t in nhds x, f t < 0 :=
      hf.continuousAt.eventually_lt continuousAt_const hneg
    have hsq := (Real.hasDerivAt_sqrt (neg_pos.mpr hneg).ne').comp x hf.neg
    refine (hsq.ofReal_comp.const_mul I).congr_of_eventuallyEq
      (hev.mono fun t ht ↦ ofReal_cpow_half_of_neg ht) |>.congr_deriv ?_
    have hrt : (Real.sqrt (-f x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (neg_pos.mpr hneg))
    rw [ofReal_cpow_half_of_neg hneg]; push_cast; field_simp [hrt]; ring_nf; simp [Complex.I_sq]
  · have hslit := Complex.ofReal_mem_slitPlane.mpr hpos
    have hcp := (Complex.hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ)) hslit).hasDerivAt
    refine (hcp.scomp x hf.ofReal_comp).congr_deriv ?_
    have hne := ofReal_cpow_half_ne_zero hpos.ne'
    rw [smul_eq_mul, show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by norm_num, Complex.cpow_neg]
    field_simp [hne]

private theorem hasDerivAt_ofReal_sqrt {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hfx : 0 < f x) :
    HasDerivAt (fun t ↦ (Real.sqrt (f t) : ℂ))
      ((f' : ℂ) / (2 * (Real.sqrt (f x) : ℂ))) x := by
  refine ((Real.hasDerivAt_sqrt hfx.ne').comp x hf).ofReal_comp.congr_deriv ?_
  push_cast; ring

/-! ### Radial Decoupling of the First-Order Weyl System (`main.tex:189–207`) -/

/-- Decoupling of the first spinor component `ψ₁` into `main.tex:196` for an arbitrary
differentiable square-root branch `sqA` satisfying `sqA r ^ 2 = A r` and
`HasDerivAt sqA (A' r / (2 * sqA r)) r`. -/
theorem decoupling_eq196_of_branch {m k α E r : ℝ} {A A' S : ℝ → ℝ} {sqA ψ₁ ψ₂ : ℝ → ℂ}
    (hα : α ≠ 0) (hr : r ≠ 0)
    (hA : HasDerivAt A (A' r) r) (hS : HasDerivAt S (deriv S r) r)
    (hsq_sq : sqA r ^ 2 = (A r : ℂ)) (hsq_ne : sqA r ≠ 0)
    (hsq_deriv : HasDerivAt sqA ((A' r : ℂ) / (2 * sqA r)) r)
    (hψ₁ : HasDerivAt ψ₁ (deriv ψ₁ r) r) (hψ₁' : HasDerivAt (deriv ψ₁) (deriv (deriv ψ₁) r) r)
    (hψ₂ : HasDerivAt ψ₂ (deriv ψ₂ r) r)
    (heq189 : (E : ℂ) * ψ₁ r = -I * (A r : ℂ) * deriv ψ₂ r +
      (I / 4 * (S r : ℂ) + ((m : ℂ) - (k : ℂ) / (α : ℂ)) * sqA r / (r : ℂ)) * ψ₂ r)
    (heq190 : ∀ᶠ x in nhds r, (E : ℂ) * ψ₂ x = -I * (A x : ℂ) * deriv ψ₁ x +
      (I / 4 * (S x : ℂ) - ((m : ℂ) - (k : ℂ) / (α : ℂ)) * sqA x / (x : ℂ)) * ψ₁ x) :
    -((A r : ℂ) ^ 2) * deriv (deriv ψ₁) r +
        ((1 / 2 : ℂ) * (A r : ℂ) * (S r : ℂ) - (A r : ℂ) * (A' r : ℂ)) * deriv ψ₁ r +
        (-((k - m * α : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (α : ℂ) ^ 2)) * (A r : ℂ) -
          I / (r : ℂ) ^ 2 * ((A r : ℂ) * sqA r) * ((m : ℂ) - (k : ℂ) / (α : ℂ)) -
          (S r : ℂ) ^ 2 / 16 +
          I * ((m : ℂ) - (k : ℂ) / (α : ℂ)) / (2 * (r : ℂ)) * (A' r : ℂ) * sqA r +
          (1 / 4 : ℂ) * (A r : ℂ) * ((deriv S r : ℝ) : ℂ)) * ψ₁ r =
      (E : ℂ) ^ 2 * ψ₁ r := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  let K : ℂ := (m : ℂ) - (k : ℂ) / (α : ℂ)
  have h1 := (hA.ofReal_comp.const_mul (-I)).mul hψ₁'
  have hP := (hS.ofReal_comp.const_mul (I / 4)).sub
    ((hsq_deriv.div (hasDerivAt_id r).ofReal_comp hrC).const_mul K)
  have h2 : HasDerivAt (fun x ↦ (I / 4 * (S x : ℂ) - K * (sqA x / (x : ℂ))) * ψ₁ x) _ r :=
    hP.mul hψ₁
  have h2' : (fun x ↦ (I / 4 * (S x : ℂ) - K * (sqA x / (x : ℂ))) * ψ₁ x) =
      (fun x ↦ (I / 4 * (S x : ℂ) - K * sqA x / (x : ℂ)) * ψ₁ x) := by ext x; ring
  have heqDeriv : (E : ℂ) * deriv ψ₂ r = _ :=
    ((hψ₂.const_mul (E : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.mono heq190 fun _ h ↦ h.symm)).unique (h1.add (h2' ▸ h2))
  have heq190r := Filter.Eventually.self_of_nhds (x := r) heq190
  have heq189E : (E : ℂ) ^ 2 * ψ₁ r =
      -I * (A r : ℂ) * ((E : ℂ) * deriv ψ₂ r) +
        (I / 4 * (S r : ℂ) + K * sqA r / (r : ℂ)) * ((E : ℂ) * ψ₂ r) := by
    calc (E : ℂ) ^ 2 * ψ₁ r = (E : ℂ) * ((E : ℂ) * ψ₁ r) := by ring
      _ = _ := by rw [heq189]; ring
  rw [heqDeriv, heq190r] at heq189E
  rw [heq189E, ← hsq_sq]
  dsimp only [K, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, id_eq]
  push_cast
  field_simp [hαC, hrC, hsq_ne]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Decoupling of the second spinor component `ψ₂` into repaired `main.tex:197` for an arbitrary
differentiable square-root branch `sqA`. -/
theorem decoupling_eq197_of_branch {m k α E r : ℝ} {A A' S : ℝ → ℝ} {sqA ψ₁ ψ₂ : ℝ → ℂ}
    (hα : α ≠ 0) (hr : r ≠ 0)
    (hA : HasDerivAt A (A' r) r) (hS : HasDerivAt S (deriv S r) r)
    (hsq_sq : sqA r ^ 2 = (A r : ℂ)) (hsq_ne : sqA r ≠ 0)
    (hsq_deriv : HasDerivAt sqA ((A' r : ℂ) / (2 * sqA r)) r)
    (hψ₁ : HasDerivAt ψ₁ (deriv ψ₁ r) r) (hψ₂ : HasDerivAt ψ₂ (deriv ψ₂ r) r)
    (hψ₂' : HasDerivAt (deriv ψ₂) (deriv (deriv ψ₂) r) r)
    (heq189 : ∀ᶠ x in nhds r, (E : ℂ) * ψ₁ x = -I * (A x : ℂ) * deriv ψ₂ x +
      (I / 4 * (S x : ℂ) + ((m : ℂ) - (k : ℂ) / (α : ℂ)) * sqA x / (x : ℂ)) * ψ₂ x)
    (heq190 : (E : ℂ) * ψ₂ r = -I * (A r : ℂ) * deriv ψ₁ r +
      (I / 4 * (S r : ℂ) - ((m : ℂ) - (k : ℂ) / (α : ℂ)) * sqA r / (r : ℂ)) * ψ₁ r) :
    -((A r : ℂ) ^ 2) * deriv (deriv ψ₂) r +
        ((1 / 2 : ℂ) * (A r : ℂ) * (S r : ℂ) - (A r : ℂ) * (A' r : ℂ)) * deriv ψ₂ r +
        (-((k - m * α : ℂ) ^ 2 / ((r : ℂ) ^ 2 * (α : ℂ) ^ 2)) * (A r : ℂ) +
          I / (r : ℂ) ^ 2 * ((A r : ℂ) * sqA r) * ((m : ℂ) - (k : ℂ) / (α : ℂ)) -
          (S r : ℂ) ^ 2 / 16 -
          I * ((m : ℂ) - (k : ℂ) / (α : ℂ)) / (2 * (r : ℂ)) * (A' r : ℂ) * sqA r +
          (1 / 4 : ℂ) * (A r : ℂ) * ((deriv S r : ℝ) : ℂ)) * ψ₂ r =
      (E : ℂ) ^ 2 * ψ₂ r := by
  have heq190' : (E : ℂ) * ψ₂ r = -I * (A r : ℂ) * deriv ψ₁ r +
      (I / 4 * (S r : ℂ) + (((-m : ℝ) : ℂ) - ((-k : ℝ) : ℂ) / (α : ℂ)) * sqA r / (r : ℂ)) *
        ψ₁ r := by convert heq190 using 3; push_cast; ring
  have heq189' : ∀ᶠ x in nhds r, (E : ℂ) * ψ₁ x = -I * (A x : ℂ) * deriv ψ₂ x +
      (I / 4 * (S x : ℂ) - (((-m : ℝ) : ℂ) - ((-k : ℝ) : ℂ) / (α : ℂ)) * sqA x / (x : ℂ)) *
        ψ₂ x := heq189.mono fun x hx ↦ by convert hx using 3; push_cast; ring
  convert decoupling_eq196_of_branch (m := -m) (k := -k) hα hr hA hS hsq_sq hsq_ne
    hsq_deriv hψ₂ hψ₂' hψ₁ heq190' heq189' using 2
  push_cast; ring

/-- Decoupling of `ψ₁` into `main.tex:196` with `blackStringV1` for any regular point `r ≠ 0` with
`α ≠ 0` and `A r ≠ 0` (both `A r > 0` and `A r < 0`). -/
theorem decoupling_eq196 {m k α E r : ℝ} {A A' S : ℝ → ℝ} {ψ₁ ψ₂ : ℝ → ℂ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hAr : A r ≠ 0)
    (hA : HasDerivAt A (A' r) r) (hS : HasDerivAt S (deriv S r) r)
    (hψ₁ : HasDerivAt ψ₁ (deriv ψ₁ r) r) (hψ₁' : HasDerivAt (deriv ψ₁) (deriv (deriv ψ₁) r) r)
    (hψ₂ : HasDerivAt ψ₂ (deriv ψ₂ r) r)
    (heq189 : (E : ℂ) * ψ₁ r = -I * (A r : ℂ) * deriv ψ₂ r +
      (I / 4 * (S r : ℂ) +
        ((m : ℂ) - (k : ℂ) / (α : ℂ)) * (A r : ℂ) ^ (1 / 2 : ℂ) / (r : ℂ)) * ψ₂ r)
    (heq190 : ∀ᶠ x in nhds r, (E : ℂ) * ψ₂ x = -I * (A x : ℂ) * deriv ψ₁ x +
      (I / 4 * (S x : ℂ) -
        ((m : ℂ) - (k : ℂ) / (α : ℂ)) * (A x : ℂ) ^ (1 / 2 : ℂ) / (x : ℂ)) * ψ₁ x) :
    -((A r : ℂ) ^ 2) * deriv (deriv ψ₁) r +
        ((1 / 2 : ℂ) * (A r : ℂ) * (S r : ℂ) - (A r : ℂ) * (A' r : ℂ)) * deriv ψ₁ r +
        blackStringV1 m k α A A' S r * ψ₁ r = (E : ℂ) ^ 2 * ψ₁ r := by
  rw [blackStringV1_def, ofReal_cpow_three_halves hAr]
  exact decoupling_eq196_of_branch (sqA := fun t ↦ (A t : ℂ) ^ (1 / 2 : ℂ)) hα hr hA hS
    (ofReal_cpow_half_sq hAr) (ofReal_cpow_half_ne_zero hAr) (hasDerivAt_ofReal_cpow_half hA hAr)
    hψ₁ hψ₁' hψ₂ heq189 heq190

/-- Decoupling of `ψ₂` into repaired `main.tex:197` with `blackStringV2` for any regular point
`r ≠ 0`
with `α ≠ 0` and `A r ≠ 0` (both `A r > 0` and `A r < 0`). -/
theorem decoupling_eq197 {m k α E r : ℝ} {A A' S : ℝ → ℝ} {ψ₁ ψ₂ : ℝ → ℂ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hAr : A r ≠ 0)
    (hA : HasDerivAt A (A' r) r) (hS : HasDerivAt S (deriv S r) r)
    (hψ₁ : HasDerivAt ψ₁ (deriv ψ₁ r) r) (hψ₂ : HasDerivAt ψ₂ (deriv ψ₂ r) r)
    (hψ₂' : HasDerivAt (deriv ψ₂) (deriv (deriv ψ₂) r) r)
    (heq189 : ∀ᶠ x in nhds r, (E : ℂ) * ψ₁ x = -I * (A x : ℂ) * deriv ψ₂ x +
      (I / 4 * (S x : ℂ) +
        ((m : ℂ) - (k : ℂ) / (α : ℂ)) * (A x : ℂ) ^ (1 / 2 : ℂ) / (x : ℂ)) * ψ₂ x)
    (heq190 : (E : ℂ) * ψ₂ r = -I * (A r : ℂ) * deriv ψ₁ r +
      (I / 4 * (S r : ℂ) -
        ((m : ℂ) - (k : ℂ) / (α : ℂ)) * (A r : ℂ) ^ (1 / 2 : ℂ) / (r : ℂ)) * ψ₁ r) :
    -((A r : ℂ) ^ 2) * deriv (deriv ψ₂) r +
        ((1 / 2 : ℂ) * (A r : ℂ) * (S r : ℂ) - (A r : ℂ) * (A' r : ℂ)) * deriv ψ₂ r +
        blackStringV2 m k α A A' S r * ψ₂ r = (E : ℂ) ^ 2 * ψ₂ r := by
  rw [blackStringV2_def, ofReal_cpow_three_halves hAr]
  exact decoupling_eq197_of_branch (sqA := fun t ↦ (A t : ℂ) ^ (1 / 2 : ℂ)) hα hr hA hS
    (ofReal_cpow_half_sq hAr) (ofReal_cpow_half_ne_zero hAr) (hasDerivAt_ofReal_cpow_half hA hAr)
    hψ₁ hψ₂ hψ₂' heq189 heq190

/-- Exterior (`0 < A r`) decoupling of `ψ₁` and `ψ₂` using the real square root `√(A x)` in
`main.tex:189–190`. -/
theorem decoupling_eq196_eq197_of_pos {m k α E r : ℝ} {A A' S : ℝ → ℝ} {ψ₁ ψ₂ : ℝ → ℂ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hAr : 0 < A r)
    (hA : HasDerivAt A (A' r) r) (hS : HasDerivAt S (deriv S r) r)
    (hψ₁ : HasDerivAt ψ₁ (deriv ψ₁ r) r) (hψ₁' : HasDerivAt (deriv ψ₁) (deriv (deriv ψ₁) r) r)
    (hψ₂ : HasDerivAt ψ₂ (deriv ψ₂ r) r) (hψ₂' : HasDerivAt (deriv ψ₂) (deriv (deriv ψ₂) r) r)
    (heq189 : ∀ᶠ x in nhds r, (E : ℂ) * ψ₁ x = -I * (A x : ℂ) * deriv ψ₂ x +
      (I / 4 * (S x : ℂ) +
        ((m : ℂ) - (k : ℂ) / (α : ℂ)) * (Real.sqrt (A x) : ℂ) / (x : ℂ)) * ψ₂ x)
    (heq190 : ∀ᶠ x in nhds r, (E : ℂ) * ψ₂ x = -I * (A x : ℂ) * deriv ψ₁ x +
      (I / 4 * (S x : ℂ) -
        ((m : ℂ) - (k : ℂ) / (α : ℂ)) * (Real.sqrt (A x) : ℂ) / (x : ℂ)) * ψ₁ x) :
    (-((A r : ℂ) ^ 2) * deriv (deriv ψ₁) r +
        ((1 / 2 : ℂ) * (A r : ℂ) * (S r : ℂ) - (A r : ℂ) * (A' r : ℂ)) * deriv ψ₁ r +
        blackStringV1 m k α A A' S r * ψ₁ r = (E : ℂ) ^ 2 * ψ₁ r) ∧
      (-((A r : ℂ) ^ 2) * deriv (deriv ψ₂) r +
        ((1 / 2 : ℂ) * (A r : ℂ) * (S r : ℂ) - (A r : ℂ) * (A' r : ℂ)) * deriv ψ₂ r +
        blackStringV2 m k α A A' S r * ψ₂ r = (E : ℂ) ^ 2 * ψ₂ r) := by
  have hsq : (Real.sqrt (A r) : ℂ) ^ 2 = (A r : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hAr.le]
  have hne : (Real.sqrt (A r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hAr)
  have hd := hasDerivAt_ofReal_sqrt hA hAr
  have heq : (Real.sqrt (A r) : ℂ) = (A r : ℂ) ^ (1 / 2 : ℂ) :=
    (ofReal_cpow_half_of_nonneg hAr.le).symm
  refine ⟨?_, ?_⟩
  · have h1 := decoupling_eq196_of_branch hα hr hA hS hsq hne hd hψ₁ hψ₁' hψ₂
      (Filter.Eventually.self_of_nhds (x := r) heq189) heq190
    rwa [blackStringV1_def, ofReal_cpow_three_halves hAr.ne', ← heq]
  · have h2 := decoupling_eq197_of_branch hα hr hA hS hsq hne hd hψ₁ hψ₂ hψ₂'
      heq189 (Filter.Eventually.self_of_nhds (x := r) heq190)
    rwa [blackStringV2_def, ofReal_cpow_three_halves hAr.ne', ← heq]

/-- Specialization of radial decoupling (`main.tex:196–197`) to `blackStringLapse α μ` and
`blackStringS α μ (blackStringLapse α μ)` at any regular point `r ≠ 0` with `α ≠ 0` and
`blackStringLapse α μ r ≠ 0`. -/
theorem blackString_decoupling_eq196_eq197 {m k α μ E r : ℝ} {ψ₁ ψ₂ : ℝ → ℂ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hAr : blackStringLapse α μ r ≠ 0)
    (hψ₁ : HasDerivAt ψ₁ (deriv ψ₁ r) r) (hψ₁' : HasDerivAt (deriv ψ₁) (deriv (deriv ψ₁) r) r)
    (hψ₂ : HasDerivAt ψ₂ (deriv ψ₂ r) r) (hψ₂' : HasDerivAt (deriv ψ₂) (deriv (deriv ψ₂) r) r)
    (heq189 : ∀ᶠ x in nhds r, (E : ℂ) * ψ₁ x =
      -I * (blackStringLapse α μ x : ℂ) * deriv ψ₂ x +
        (I / 4 * (blackStringS α μ (blackStringLapse α μ) x : ℂ) +
          ((m : ℂ) - (k : ℂ) / (α : ℂ)) *
            (blackStringLapse α μ x : ℂ) ^ (1 / 2 : ℂ) / (x : ℂ)) * ψ₂ x)
    (heq190 : ∀ᶠ x in nhds r, (E : ℂ) * ψ₂ x =
      -I * (blackStringLapse α μ x : ℂ) * deriv ψ₁ x +
        (I / 4 * (blackStringS α μ (blackStringLapse α μ) x : ℂ) -
          ((m : ℂ) - (k : ℂ) / (α : ℂ)) *
            (blackStringLapse α μ x : ℂ) ^ (1 / 2 : ℂ) / (x : ℂ)) * ψ₁ x) :
    (-((blackStringLapse α μ r : ℂ) ^ 2) * deriv (deriv ψ₁) r +
        ((1 / 2 : ℂ) * (blackStringLapse α μ r : ℂ) *
            (blackStringS α μ (blackStringLapse α μ) r : ℂ) -
          (blackStringLapse α μ r : ℂ) * (blackStringLapseDeriv α μ r : ℂ)) * deriv ψ₁ r +
        blackStringV1 m k α (blackStringLapse α μ) (blackStringLapseDeriv α μ)
          (blackStringS α μ (blackStringLapse α μ)) r * ψ₁ r = (E : ℂ) ^ 2 * ψ₁ r) ∧
      (-((blackStringLapse α μ r : ℂ) ^ 2) * deriv (deriv ψ₂) r +
        ((1 / 2 : ℂ) * (blackStringLapse α μ r : ℂ) *
            (blackStringS α μ (blackStringLapse α μ) r : ℂ) -
          (blackStringLapse α μ r : ℂ) * (blackStringLapseDeriv α μ r : ℂ)) * deriv ψ₂ r +
        blackStringV2 m k α (blackStringLapse α μ) (blackStringLapseDeriv α μ)
          (blackStringS α μ (blackStringLapse α μ)) r * ψ₂ r = (E : ℂ) ^ 2 * ψ₂ r) := by
  have hA := hasDerivAt_blackStringLapse (μ := μ) hα hr
  have hS : HasDerivAt (blackStringS α μ (blackStringLapse α μ))
      (deriv (blackStringS α μ (blackStringLapse α μ)) r) r := by
    rw [deriv_blackStringS_on_lapse hα hr]; exact hasDerivAt_blackStringS_on_lapse hα hr
  exact ⟨decoupling_eq196 hα hr hAr hA hS hψ₁ hψ₁' hψ₂
      (Filter.Eventually.self_of_nhds (x := r) heq189) heq190,
    decoupling_eq197 hα hr hAr hA hS hψ₁ hψ₂ hψ₂' heq189
      (Filter.Eventually.self_of_nhds (x := r) heq190)⟩

/-- Index-mismatch characterization for `main.tex:197`: when `(ψ₁, ψ₂)` satisfies the repaired
`main.tex:197`, it satisfies printed `main.tex:197` (which wrote `ψ'₁, ψ₁` instead of `ψ'₂, ψ₂`)
iff the mismatch term vanishes. -/
theorem printed_eq197_iff_of_repaired {m k α E r : ℝ} {A A' S : ℝ → ℝ} {ψ₁ ψ₂ : ℝ → ℂ}
    (hrep : -((A r : ℂ) ^ 2) * deriv (deriv ψ₂) r +
      ((1 / 2 : ℂ) * (A r : ℂ) * (S r : ℂ) - (A r : ℂ) * (A' r : ℂ)) * deriv ψ₂ r +
      blackStringV2 m k α A A' S r * ψ₂ r = (E : ℂ) ^ 2 * ψ₂ r) :
    (-((A r : ℂ) ^ 2) * deriv (deriv ψ₂) r +
        ((1 / 2 : ℂ) * (A r : ℂ) * (S r : ℂ) - (A r : ℂ) * (A' r : ℂ)) * deriv ψ₁ r +
        blackStringV2 m k α A A' S r * ψ₁ r = (E : ℂ) ^ 2 * ψ₂ r) ↔
      ((1 / 2 : ℂ) * (A r : ℂ) * (S r : ℂ) - (A r : ℂ) * (A' r : ℂ)) *
          (deriv ψ₁ r - deriv ψ₂ r) +
        blackStringV2 m k α A A' S r * (ψ₁ r - ψ₂ r) = 0 :=
  ⟨fun hpr ↦ by linear_combination hpr - hrep, fun hm ↦ by linear_combination hrep + hm⟩

/-- Concrete genuine black-string counterexample (`α = 1`, `μ = 1/8`, `m = 0`, `k = 0`, `E = 0`,
`r = 1`) showing that `(ψ₁, ψ₂)` with `ψ₁ = 0` and `ψ₂(x) = (x⁴ A(x))^(1/8)` satisfies the
coupled system `main.tex:189–190` near `r = 1` and repaired `main.tex:197` at `r = 1`, yet fails
the printed `main.tex:197` containing `ψ'₁` and `V₂ ψ₁`. -/
theorem printed_eq197_counterexample :
    let α : ℝ := 1
    let μ : ℝ := 1 / 8
    let A : ℝ → ℝ := blackStringLapse α μ
    let A' : ℝ → ℝ := blackStringLapseDeriv α μ
    let S : ℝ → ℝ := blackStringS α μ A
    let ψ₁ : ℝ → ℂ := fun _ ↦ 0
    let ψ₂ : ℝ → ℂ := fun x ↦ Complex.ofReal ((x ^ 6 - (1 / 2 : ℝ) * x ^ 3) ^ (1 / 8 : ℝ))
    (∀ᶠ x in nhds (1 : ℝ),
      (0 : ℂ) * ψ₁ x = -I * (A x : ℂ) * deriv ψ₂ x +
        (I / 4 * (S x : ℂ) + ((0 : ℂ) - (0 : ℂ) / (α : ℂ)) *
          (A x : ℂ) ^ (1 / 2 : ℂ) / (x : ℂ)) * ψ₂ x) ∧
      (∀ᶠ x in nhds (1 : ℝ),
        (0 : ℂ) * ψ₂ x = -I * (A x : ℂ) * deriv ψ₁ x +
          (I / 4 * (S x : ℂ) - ((0 : ℂ) - (0 : ℂ) / (α : ℂ)) *
            (A x : ℂ) ^ (1 / 2 : ℂ) / (x : ℂ)) * ψ₁ x) ∧
      (-((A 1 : ℂ) ^ 2) * deriv (deriv ψ₂) 1 +
          ((1 / 2 : ℂ) * (A 1 : ℂ) * (S 1 : ℂ) - (A 1 : ℂ) * (A' 1 : ℂ)) * deriv ψ₂ 1 +
          blackStringV2 0 0 α A A' S 1 * ψ₂ 1 = (0 : ℂ) ^ 2 * ψ₂ 1) ∧
      (-((A 1 : ℂ) ^ 2) * deriv (deriv ψ₂) 1 +
          ((1 / 2 : ℂ) * (A 1 : ℂ) * (S 1 : ℂ) - (A 1 : ℂ) * (A' 1 : ℂ)) * deriv ψ₁ 1 +
          blackStringV2 0 0 α A A' S 1 * ψ₁ 1 ≠ (0 : ℂ) ^ 2 * ψ₂ 1) := by
  intro α μ A A' S ψ₁ ψ₂
  let F : ℝ → ℝ := fun x ↦ x ^ 6 - (1 / 2 : ℝ) * x ^ 3
  let F' : ℝ → ℝ := fun x ↦ 6 * x ^ 5 - (3 / 2 : ℝ) * x ^ 2
  let F'' : ℝ → ℝ := fun x ↦ 30 * x ^ 4 - 3 * x
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x ↦
    ((hasDerivAt_pow 6 x).sub ((hasDerivAt_pow 3 x).const_mul (1 / 2 : ℝ))).congr_deriv
      (by dsimp only [F']; ring)
  have hF'_deriv : HasDerivAt F' (F'' 1) 1 :=
    (((hasDerivAt_pow 5 (1 : ℝ)).const_mul 6).sub
      ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (3 / 2 : ℝ))).congr_deriv (by dsimp only [F'']; ring)
  have hF1 : 0 < F 1 := by dsimp only [F]; norm_num
  have hF_pos := continuousAt_const.eventually_lt (hF_deriv 1).continuousAt hF1
  have hA1 : A 1 = 1 / 2 := by dsimp only [A, α, μ]; rw [blackStringLapse_def]; norm_num
  have hA_ne : ∀ᶠ x in nhds (1 : ℝ), A x ≠ 0 :=
    (hasDerivAt_blackStringLapse (α := α) (μ := μ) one_ne_zero one_ne_zero
      |>.continuousAt).eventually_ne (by change A 1 ≠ 0; rw [hA1]; norm_num)
  have hψ₂_hasDeriv : ∀ᶠ x in nhds (1 : ℝ),
      HasDerivAt ψ₂ (((1 / 8 : ℝ) * F' x * F x ^ (-7 / 8 : ℝ) : ℝ) : ℂ) x :=
    hF_pos.mono fun x hx ↦ ((hF_deriv x).rpow_const (Or.inl hx.ne')).ofReal_comp.congr_deriv
      (by rw [show (1 / 8 - 1 : ℝ) = -7 / 8 by norm_num]; push_cast; ring)
  have hψ₂_deriv_eq := hψ₂_hasDeriv.mono fun x hx ↦ hx.deriv
  have hG_deriv : HasDerivAt (fun x ↦ (((1 / 8 : ℝ) * F' x * F x ^ (-7 / 8 : ℝ) : ℝ) : ℂ))
      ((((1 / 8 : ℝ) * (F'' 1 * F 1 ^ (-7 / 8 : ℝ) +
        F' 1 * (F' 1 * (-7 / 8 : ℝ) * F 1 ^ (-7 / 8 - 1 : ℝ))) : ℝ)) : ℂ) 1 :=
    ((hF'_deriv.const_mul (1 / 8 : ℝ)).mul
      ((hF_deriv 1).rpow_const (p := -7 / 8) (Or.inl hF1.ne'))).ofReal_comp.congr_deriv
        (by push_cast; ring)
  have hψ₂'_deriv : HasDerivAt (deriv ψ₂) (deriv (deriv ψ₂) 1) 1 := by
    have hd := hG_deriv.congr_of_eventuallyEq hψ₂_deriv_eq; rw [hd.deriv]; exact hd
  have hψ₂_dd : deriv (deriv ψ₂) 1 =
      (((-135 / 64 : ℝ) * (1 / 2 : ℝ) ^ (1 / 8 : ℝ) : ℝ) : ℂ) := by
    have hF1eq : F 1 = 1 / 2 := by dsimp only [F]; norm_num
    have hpow1 : F 1 ^ (-7 / 8 : ℝ) = 2 * (1 / 2 : ℝ) ^ (1 / 8 : ℝ) := by
      rw [hF1eq, show (-7 / 8 : ℝ) = -1 + 1 / 8 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_neg_one]; norm_num
    have hpow2 : F 1 ^ (-7 / 8 - 1 : ℝ) = 4 * (1 / 2 : ℝ) ^ (1 / 8 : ℝ) := by
      rw [hF1eq, show (-7 / 8 - 1 : ℝ) = -2 + 1 / 8 by norm_num, Real.rpow_add (by norm_num),
        show (-2 : ℝ) = (-(2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]; norm_num
    rw [(hG_deriv.congr_of_eventuallyEq hψ₂_deriv_eq).deriv, hpow1, hpow2,
      show F' 1 = 9 / 2 by dsimp only [F']; norm_num,
      show F'' 1 = 27 by dsimp only [F'']; norm_num]
    push_cast; ring
  have heq189 : ∀ᶠ x in nhds (1 : ℝ),
      (0 : ℂ) * ψ₁ x = -I * (A x : ℂ) * deriv ψ₂ x +
        (I / 4 * (S x : ℂ) + ((0 : ℂ) - (0 : ℂ) / (α : ℂ)) *
          (A x : ℂ) ^ (1 / 2 : ℂ) / (x : ℂ)) * ψ₂ x := by
    refine (hF_pos.and ((eventually_ne_nhds one_ne_zero).and (hA_ne.and hψ₂_deriv_eq))).mono ?_
    intro x ⟨hFx, hx0, _, hdx⟩
    have hpow_eq : F x ^ (-7 / 8 : ℝ) = F x ^ (1 / 8 : ℝ) / F x := by
      rw [show (-7 / 8 : ℝ) = -1 + 1 / 8 by norm_num, Real.rpow_add hFx, Real.rpow_neg_one]; ring
    have hreal : -A x * ((1 / 8 : ℝ) * F' x / F x) + (1 / 4 : ℝ) * S x = 0 := by
      dsimp only [A, S, α, μ, F, F'] at hFx ⊢
      rw [blackStringS_on_lapse one_ne_zero hx0, blackStringLapse_def]
      have hFx0 : x ^ 6 - 1 / 2 * x ^ 3 ≠ 0 := hFx.ne'
      have h2x : -1 + x ^ 3 * 2 ≠ 0 := fun h ↦ hFx0 (by linear_combination (x ^ 3 / 2) * h)
      field_simp [hx0, hFx0]; linear_combination (48 - 192 * x ^ 3) * inv_mul_cancel₀ h2x
    dsimp only [ψ₁, ψ₂]; rw [hdx, hpow_eq]
    have hcalc : -I * (A x : ℂ) * (((1 / 8 : ℝ) * F' x * (F x ^ (1 / 8 : ℝ) / F x) : ℝ) : ℂ) +
        (I / 4 * (S x : ℂ) + ((0 : ℂ) - (0 : ℂ) / (α : ℂ)) *
          (A x : ℂ) ^ (1 / 2 : ℂ) / (x : ℂ)) * Complex.ofReal (F x ^ (1 / 8 : ℝ)) =
        I * Complex.ofReal (F x ^ (1 / 8 : ℝ)) *
          ((-A x * ((1 / 8 : ℝ) * F' x / F x) + (1 / 4 : ℝ) * S x : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcalc, hreal]; simp
  have heq190 : ∀ᶠ x in nhds (1 : ℝ),
      (0 : ℂ) * ψ₂ x = -I * (A x : ℂ) * deriv ψ₁ x +
        (I / 4 * (S x : ℂ) - ((0 : ℂ) - (0 : ℂ) / (α : ℂ)) *
          (A x : ℂ) ^ (1 / 2 : ℂ) / (x : ℂ)) * ψ₁ x :=
    Filter.Eventually.of_forall fun x ↦ by
      have hderiv0 : deriv ψ₁ x = 0 := by simp [ψ₁]
      simp [ψ₁, hderiv0]
  have hψ₁_d : HasDerivAt ψ₁ (deriv ψ₁ 1) 1 := by
    have hd := hasDerivAt_const (1 : ℝ) (0 : ℂ); rw [hd.deriv]; exact hd
  have hψ₁'_d : HasDerivAt (deriv ψ₁) (deriv (deriv ψ₁) 1) 1 := by
    have hcon : deriv ψ₁ = fun _ : ℝ ↦ (0 : ℂ) := by ext x; simp [ψ₁]
    rw [hcon]; have hd := hasDerivAt_const (1 : ℝ) (0 : ℂ); rw [hd.deriv]; exact hd
  have hψ₂_d : HasDerivAt ψ₂ (deriv ψ₂ 1) 1 := by
    have hd := @Filter.Eventually.self_of_nhds ℝ _ 1 _ hψ₂_hasDeriv; rw [hd.deriv]; exact hd
  have hdec := (blackString_decoupling_eq196_eq197 (m := 0) (k := 0) (α := α) (μ := μ)
    (E := 0) (r := 1) one_ne_zero one_ne_zero (by change A 1 ≠ 0; rw [hA1]; norm_num)
    hψ₁_d hψ₁'_d hψ₂_d hψ₂'_deriv heq189 heq190).2
  refine ⟨heq189, heq190, hdec, ?_⟩
  rw [show deriv ψ₁ 1 = 0 by simp [ψ₁], show ψ₁ 1 = 0 from rfl, hA1, hψ₂_dd]
  intro hzero
  have h1 : (((135 / 256 : ℝ) * (1 / 2 : ℝ) ^ (1 / 8 : ℝ) : ℝ) : ℂ) = 0 := by
    push_cast at hzero ⊢; linear_combination hzero
  have hrpos : 0 < (1 / 2 : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  exact mul_ne_zero (by norm_num) hrpos.ne' (Complex.ofReal_eq_zero.mp h1)

/-! ### Liouville Transformation (`main.tex:215–225`) and Exact vs Printed Potential -/

/-- Logarithmic derivative weight `ρ₁(r)` in the Liouville transformation (`main.tex:215`):
`ρ₁(r) = (r³ α³ + 2 μ + 2 r α A(r) - 2 r² α A'(r)) / (4 r² α A(r))`. -/
def liouvilleRho1 (α μ : ℝ) (A A' : ℝ → ℝ) (r : ℝ) : ℝ :=
  (r ^ 3 * α ^ 3 + 2 * μ + 2 * r * α * A r - 2 * r ^ 2 * α * A' r) /
    (4 * r ^ 2 * α * A r)

/-- Definitional expansion of `liouvilleRho1`. -/
theorem liouvilleRho1_def (α μ : ℝ) (A A' : ℝ → ℝ) (r : ℝ) :
    liouvilleRho1 α μ A A' r =
      (r ^ 3 * α ^ 3 + 2 * μ + 2 * r * α * A r - 2 * r ^ 2 * α * A' r) /
        (4 * r ^ 2 * α * A r) := by
  rfl

/-- Expressing `liouvilleRho1` in terms of `blackStringS` and `A'`:
`ρ₁(r) = S(r) / (4 A(r)) - A'(r) / (2 A(r))`. -/
theorem liouvilleRho1_eq_S_sub_deriv {α μ r : ℝ} {A A' : ℝ → ℝ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hAr : A r ≠ 0) :
    liouvilleRho1 α μ A A' r = blackStringS α μ A r / (4 * A r) - A' r / (2 * A r) := by
  rw [liouvilleRho1_def, blackStringS_def]
  field_simp [hα, hr, hAr]
  ring

/-- Cancellation identity for the first-derivative coefficient in the Liouville transformation:
`2 A(r)² ρ₁(r) = ½ A(r) S(r) - A(r) A'(r)`. -/
theorem two_sq_mul_liouvilleRho1 {α μ r : ℝ} {A A' : ℝ → ℝ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hAr : A r ≠ 0) :
    2 * A r ^ 2 * liouvilleRho1 α μ A A' r =
      (1 / 2 : ℝ) * A r * blackStringS α μ A r - A r * A' r := by
  rw [liouvilleRho1_eq_S_sub_deriv hα hr hAr]
  field_simp [hAr]
  ring

private theorem hasDerivAt_blackStringS_of_hasDerivAt {α μ r : ℝ} {A A' : ℝ → ℝ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hA : HasDerivAt A (A' r) r) :
    HasDerivAt (blackStringS α μ A)
      (α ^ 2 - 4 * μ / (α * r ^ 3) + 2 * (A' r * r - A r) / r ^ 2) r := by
  have h1 := (hasDerivAt_id r).const_mul (α ^ 2)
  have h2 := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (2 * μ / α)
  have h3 := (hA.div (hasDerivAt_id r) hr).const_mul 2
  refine ((h1.add h2).add h3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    |>.congr_deriv ?_
  · dsimp only [Pi.add_apply, Pi.div_apply, Pi.inv_apply, id_eq]; rw [blackStringS_def]; ring
  · dsimp only [id_eq]; field_simp [hα, hr]; ring

/-- Derivative of `liouvilleRho1 α μ A A'` at any regular point `r ≠ 0` with `α ≠ 0`, `A r ≠ 0`. -/
theorem hasDerivAt_liouvilleRho1 {α μ r : ℝ} {A A' A'' : ℝ → ℝ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hAr : A r ≠ 0)
    (hA : HasDerivAt A (A' r) r) (hA' : HasDerivAt A' (A'' r) r) :
    HasDerivAt (liouvilleRho1 α μ A A')
      (deriv (blackStringS α μ A) r / (4 * A r) - blackStringS α μ A r * A' r / (4 * A r ^ 2) -
        A'' r / (2 * A r) + A' r ^ 2 / (2 * A r ^ 2)) r := by
  have hS : HasDerivAt (blackStringS α μ A) (deriv (blackStringS α μ A) r) r := by
    have hd := hasDerivAt_blackStringS_of_hasDerivAt (μ := μ) hα hr hA; rw [hd.deriv]; exact hd
  have heq : liouvilleRho1 α μ A A' =ᶠ[nhds r]
      fun x ↦ blackStringS α μ A x / (4 * A x) - A' x / (2 * A x) :=
    ((eventually_ne_nhds hr).and (hA.continuousAt.eventually_ne hAr)).mono
      fun _ ⟨hx0, hAx⟩ ↦ liouvilleRho1_eq_S_sub_deriv hα hx0 hAx
  have h1 := hS.div (hA.const_mul 4) (mul_ne_zero (by norm_num) hAr)
  have h2 := hA'.div (hA.const_mul 2) (mul_ne_zero (by norm_num) hAr)
  refine (h1.sub h2).congr_of_eventuallyEq heq |>.congr_deriv ?_; field_simp [hAr]; ring

/-- Exact Liouville equivalence between `main.tex:196` for `ψ₁(x) = exp(Φ(x)) Y₁(x)` (with
`Φ'(x) = liouvilleRho1 α μ A A' x`) and `main.tex:219` for `Y₁` with `liouvilleExactPotential`.
Holds at any regular point `r ≠ 0` with `α ≠ 0` and `A r ≠ 0` (both `A r > 0` and `A r < 0`). -/
theorem eq196_iff_liouville_eq219 {α μ m k E r : ℝ} {A A' A'' : ℝ → ℝ}
    {Φ Y₁ ψ₁ : ℝ → ℂ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hAr : A r ≠ 0)
    (hA : HasDerivAt A (A' r) r) (hA' : HasDerivAt A' (A'' r) r)
    (hΦ : ∀ᶠ x in nhds r, HasDerivAt Φ ((liouvilleRho1 α μ A A' x : ℝ) : ℂ) x)
    (hY₁_diff : ∀ᶠ x in nhds r, HasDerivAt Y₁ (deriv Y₁ x) x)
    (hY₁' : HasDerivAt (deriv Y₁) (deriv (deriv Y₁) r) r)
    (hψ₁ : ψ₁ =ᶠ[nhds r] fun x ↦ Complex.exp (Φ x) * Y₁ x) :
    (-((A r : ℂ) ^ 2) * deriv (deriv ψ₁) r +
        ((1 / 2 : ℂ) * (A r : ℂ) * (blackStringS α μ A r : ℂ) -
          (A r : ℂ) * (A' r : ℂ)) * deriv ψ₁ r +
        blackStringV1 m k α A A' (blackStringS α μ A) r * ψ₁ r = (E : ℂ) ^ 2 * ψ₁ r) ↔
      (deriv (deriv Y₁) r + liouvilleExactPotential α m k E A A' A'' r * Y₁ r = 0) := by
  let S := blackStringS α μ A
  let ρ₁ := liouvilleRho1 α μ A A'
  have hS : HasDerivAt S (deriv S r) r := by
    have hd := hasDerivAt_blackStringS_of_hasDerivAt (μ := μ) hα hr hA; rw [hd.deriv]; exact hd
  have hρ₁ := hasDerivAt_liouvilleRho1 (μ := μ) hα hr hAr hA hA'
  have hψ₁'_eq : deriv ψ₁ =ᶠ[nhds r]
      fun x ↦ Complex.exp (Φ x) * ((ρ₁ x : ℂ) * Y₁ x + deriv Y₁ x) :=
    (Filter.EventuallyEq.deriv hψ₁).trans ((hΦ.and hY₁_diff).mono fun x ⟨hΦx, hY₁x⟩ ↦
      ((hΦx.cexp.mul hY₁x).congr_deriv (by ring)).deriv)
  have hΦr : HasDerivAt Φ ((ρ₁ r : ℝ) : ℂ) r :=
    @Filter.Eventually.self_of_nhds ℝ _ r (fun x ↦ HasDerivAt Φ ((ρ₁ x : ℝ) : ℂ) x) hΦ
  have hY₁r : HasDerivAt Y₁ (deriv Y₁ r) r :=
    @Filter.Eventually.self_of_nhds ℝ _ r (fun x ↦ HasDerivAt Y₁ (deriv Y₁ x) x) hY₁_diff
  have hψ₁_d1 : deriv ψ₁ r = Complex.exp (Φ r) * ((ρ₁ r : ℂ) * Y₁ r + deriv Y₁ r) :=
    @Filter.Eventually.self_of_nhds ℝ _ r _ hψ₁'_eq
  have hψ₁r : ψ₁ r = Complex.exp (Φ r) * Y₁ r := @Filter.Eventually.self_of_nhds ℝ _ r _ hψ₁
  let ρ₁' : ℂ := ((deriv S r / (4 * A r) - S r * A' r / (4 * A r ^ 2) -
    A'' r / (2 * A r) + A' r ^ 2 / (2 * A r ^ 2) : ℝ) : ℂ)
  have hψ₁_d2 : deriv (deriv ψ₁) r =
      (Complex.exp (Φ r) * (ρ₁ r : ℂ)) * ((ρ₁ r : ℂ) * Y₁ r + deriv Y₁ r) +
        Complex.exp (Φ r) * ((ρ₁' * Y₁ r + (ρ₁ r : ℂ) * deriv Y₁ r) + deriv (deriv Y₁) r) :=
    ((hΦr.cexp.mul ((hρ₁.ofReal_comp.mul hY₁r).add hY₁')).congr_of_eventuallyEq hψ₁'_eq).deriv
  have hρ₁_val : (ρ₁ r : ℂ) = (S r : ℂ) / (4 * (A r : ℂ)) - (A' r : ℂ) / (2 * (A r : ℂ)) := by
    dsimp only [ρ₁, S]; rw [liouvilleRho1_eq_S_sub_deriv hα hr hAr]; push_cast; ring
  have hArC : (A r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAr
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hsq_ne := ofReal_cpow_half_ne_zero hAr
  have hbridge : -((A r : ℂ) ^ 2) * deriv (deriv ψ₁) r +
        ((1 / 2 : ℂ) * (A r : ℂ) * (S r : ℂ) - (A r : ℂ) * (A' r : ℂ)) * deriv ψ₁ r +
        blackStringV1 m k α A A' S r * ψ₁ r - (E : ℂ) ^ 2 * ψ₁ r =
      -Complex.exp (Φ r) * (A r : ℂ) ^ 2 *
        (deriv (deriv Y₁) r + liouvilleExactPotential α m k E A A' A'' r * Y₁ r) := by
    rw [hψ₁_d2, hψ₁_d1, hψ₁r, hρ₁_val]; dsimp only [ρ₁']
    rw [blackStringV1_def, liouvilleExactPotential_def, ofReal_cpow_three_halves hAr]; push_cast
    have hsq2 := ofReal_cpow_half_sq hAr
    generalize (A r : ℂ) ^ (1 / 2 : ℂ) = s at hsq_ne hsq2 ⊢
    rw [← hsq2]; field_simp [hαC, hrC, hsq_ne]; ring
  rw [← sub_eq_zero, hbridge, mul_eq_zero]; simp [hAr]

/-- Real-phase Liouville equivalence where `Φ : ℝ → ℝ` satisfies `Φ'(x) = ρ₁(x)` and
`ψ₁(x) = exp(Φ(x)) Y₁(x)`. -/
theorem eq196_iff_liouville_eq219_of_real {α μ m k E r : ℝ} {A A' A'' : ℝ → ℝ}
    {Φ : ℝ → ℝ} {Y₁ ψ₁ : ℝ → ℂ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hAr : A r ≠ 0)
    (hA : HasDerivAt A (A' r) r) (hA' : HasDerivAt A' (A'' r) r)
    (hΦ : ∀ᶠ x in nhds r, HasDerivAt Φ (liouvilleRho1 α μ A A' x) x)
    (hY₁_diff : ∀ᶠ x in nhds r, HasDerivAt Y₁ (deriv Y₁ x) x)
    (hY₁' : HasDerivAt (deriv Y₁) (deriv (deriv Y₁) r) r)
    (hψ₁ : ψ₁ =ᶠ[nhds r] fun x ↦ (Real.exp (Φ x) : ℂ) * Y₁ x) :
    (-((A r : ℂ) ^ 2) * deriv (deriv ψ₁) r +
        ((1 / 2 : ℂ) * (A r : ℂ) * (blackStringS α μ A r : ℂ) -
          (A r : ℂ) * (A' r : ℂ)) * deriv ψ₁ r +
        blackStringV1 m k α A A' (blackStringS α μ A) r * ψ₁ r = (E : ℂ) ^ 2 * ψ₁ r) ↔
      (deriv (deriv Y₁) r + liouvilleExactPotential α m k E A A' A'' r * Y₁ r = 0) :=
  eq196_iff_liouville_eq219 (Φ := fun x ↦ (Φ x : ℂ)) hα hr hAr hA hA'
    (hΦ.mono fun _ hx ↦ hx.ofReal_comp) hY₁_diff hY₁'
    (hψ₁.trans (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [Complex.ofReal_exp]))

/-- Specialization of the Liouville equivalence (`eq196_iff_liouville_eq219`) to the Lemos
black string lapse `blackStringLapse α μ` and its derivatives. -/
theorem blackString_eq196_iff_liouville_eq219 {α μ m k E r : ℝ} {Φ Y₁ ψ₁ : ℝ → ℂ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hAr : blackStringLapse α μ r ≠ 0)
    (hΦ : ∀ᶠ x in nhds r, HasDerivAt Φ
      ((liouvilleRho1 α μ (blackStringLapse α μ) (blackStringLapseDeriv α μ) x : ℝ) : ℂ) x)
    (hY₁_diff : ∀ᶠ x in nhds r, HasDerivAt Y₁ (deriv Y₁ x) x)
    (hY₁' : HasDerivAt (deriv Y₁) (deriv (deriv Y₁) r) r)
    (hψ₁ : ψ₁ =ᶠ[nhds r] fun x ↦ Complex.exp (Φ x) * Y₁ x) :
    (-((blackStringLapse α μ r : ℂ) ^ 2) * deriv (deriv ψ₁) r +
        ((1 / 2 : ℂ) * (blackStringLapse α μ r : ℂ) *
            (blackStringS α μ (blackStringLapse α μ) r : ℂ) -
          (blackStringLapse α μ r : ℂ) * (blackStringLapseDeriv α μ r : ℂ)) * deriv ψ₁ r +
        blackStringV1 m k α (blackStringLapse α μ) (blackStringLapseDeriv α μ)
          (blackStringS α μ (blackStringLapse α μ)) r * ψ₁ r = (E : ℂ) ^ 2 * ψ₁ r) ↔
      (deriv (deriv Y₁) r +
        liouvilleExactPotential α m k E (blackStringLapse α μ) (blackStringLapseDeriv α μ)
          (blackStringLapseDeriv2 α μ) r * Y₁ r = 0) :=
  eq196_iff_liouville_eq219 hα hr hAr (hasDerivAt_blackStringLapse hα hr)
    (hasDerivAt_blackStringLapseDeriv hα hr) hΦ hY₁_diff hY₁' hψ₁

/-- Exact three-term discrepancy between the printed Liouville potential (`main.tex:223–224`) and
the exact Liouville potential derived from `main.tex:196` via `main.tex:215`:
1. `(k - m α)² / (α² r² A²) * (1 - A)` (`A²` vs `A`),
2. `i (-k + m α) / (r² α A) * (1 - √A)` (`A` vs `A^(1/2)`),
3. `(3 / 4) A'² / A²` (`A'² / A²` vs `A'² / (4 A²)`). -/
theorem liouvillePrintedPotential_sub_exact {α m k E r : ℝ} {A A' A'' : ℝ → ℝ}
    (hα : α ≠ 0) (hr : r ≠ 0) (hAr : A r ≠ 0) :
    liouvillePrintedPotential α m k E A A' A'' r -
        liouvilleExactPotential α m k E A A' A'' r =
      ((k : ℂ) - (m : ℂ) * (α : ℂ)) ^ 2 /
          ((α : ℂ) ^ 2 * (r : ℂ) ^ 2 * (A r : ℂ) ^ 2) * (1 - (A r : ℂ)) +
        I * (-(k : ℂ) + (m : ℂ) * (α : ℂ)) / ((r : ℂ) ^ 2 * (α : ℂ) * (A r : ℂ)) *
          (1 - (A r : ℂ) ^ (1 / 2 : ℂ)) +
        (3 / 4 : ℂ) * (A' r : ℂ) ^ 2 / (A r : ℂ) ^ 2 := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hsq_ne := ofReal_cpow_half_ne_zero hAr
  have hsq2 := ofReal_cpow_half_sq hAr
  rw [liouvillePrintedPotential_def, liouvilleExactPotential_def, ofReal_cpow_three_halves hAr]
  generalize (A r : ℂ) ^ (1 / 2 : ℂ) = s at hsq_ne hsq2 ⊢
  rw [← hsq2]; field_simp [hαC, hrC, hsq_ne]; ring

/-- Concrete non-equality witness (`α = 1`, `μ = 1/8`, `m = 0`, `k = 1`, `E = 1`, `r = 1`) showing
that `liouvillePrintedPotential` differs from `liouvilleExactPotential`. -/
theorem liouvillePrintedPotential_ne_exact_witness :
    let α : ℝ := 1
    let μ : ℝ := 1 / 8
    let A := blackStringLapse α μ
    let A' := blackStringLapseDeriv α μ
    let A'' := blackStringLapseDeriv2 α μ
    liouvillePrintedPotential α 0 1 1 A A' A'' 1 ≠
      liouvilleExactPotential α 0 1 1 A A' A'' 1 := by
  intro α μ A A' A'' heq
  have hA1 : A 1 = 1 / 2 := by dsimp only [A, α, μ]; rw [blackStringLapse_def]; norm_num
  have hA'1 : A' 1 = 5 / 2 := by dsimp only [A', α, μ]; rw [blackStringLapseDeriv_def]; norm_num
  have hdiff := liouvillePrintedPotential_sub_exact (α := α) (m := 0) (k := 1) (E := 1)
    (r := 1) (A := A) (A' := A') (A'' := A'') one_ne_zero one_ne_zero (by rw [hA1]; norm_num)
  rw [sub_eq_zero.mpr heq, show (A 1 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (1 / 2) : ℂ) by
    rw [hA1, ofReal_cpow_half_of_nonneg (by norm_num)], hA1, hA'1] at hdiff
  have hre := congrArg Complex.re hdiff.symm
  push_cast at hre; simp [Complex.div_re] at hre; norm_num at hre

/-! ### Appendix A Regular-Point Taylor Coefficients `C₁, C₂, C₃` (`main.tex:231, 346–352`) -/

private def apxR (α μ : ℝ) (x : ℝ) : ℂ := (x : ℂ) ^ 4 * (α : ℂ) ^ 3 - 4 * (x : ℂ) * (μ : ℂ)
private def apxR' (α μ : ℝ) (x : ℝ) : ℂ := 4 * (α : ℂ) ^ 3 * (x : ℂ) ^ 3 - 4 * (μ : ℂ)
private def apxR'' (α : ℝ) (x : ℝ) : ℂ := 12 * (α : ℂ) ^ 3 * (x : ℂ) ^ 2

private theorem apxR_eq {α μ x : ℝ} (hα : α ≠ 0) (hx : x ≠ 0) :
    apxR α μ x = (x : ℂ) ^ 2 * (α : ℂ) * (blackStringLapse α μ x : ℂ) := by
  dsimp only [apxR]; rw [blackStringLapse_def]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hα, Complex.ofReal_ne_zero.mpr hx]

private theorem apxR_ne {α μ x : ℝ} (hα : α ≠ 0) (hx : x ≠ 0)
    (hAx : blackStringLapse α μ x ≠ 0) : apxR α μ x ≠ 0 := by
  rw [apxR_eq hα hx]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx))
    (Complex.ofReal_ne_zero.mpr hα)) (Complex.ofReal_ne_zero.mpr hAx)

private theorem apx_mu_eq {α μ x : ℝ} {s : ℂ} (hα : α ≠ 0) (hx : x ≠ 0)
    (hs2 : s ^ 2 = (blackStringLapse α μ x : ℂ)) :
    (μ : ℂ) = ((x : ℂ) ^ 3 * (α : ℂ) ^ 3 - (x : ℂ) * (α : ℂ) * s ^ 2) / 4 ∧
      apxR α μ x = (x : ℂ) ^ 2 * (α : ℂ) * s ^ 2 := by
  have hR : apxR α μ x = (x : ℂ) ^ 2 * (α : ℂ) * s ^ 2 := by rw [apxR_eq hα hx, hs2]
  refine ⟨?_, hR⟩
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have h0 : (x : ℂ) ^ 4 * (α : ℂ) ^ 3 - 4 * (x : ℂ) * (μ : ℂ) = apxR α μ x := rfl
  rw [hR] at h0; field_simp; exact mul_left_cancel₀ hxC (by linear_combination -h0)

private theorem hasDerivAt_apxR (α μ x : ℝ) : HasDerivAt (apxR α μ) (apxR' α μ x) x :=
  (((hasDerivAt_pow 4 x).ofReal_comp.mul_const ((α : ℂ) ^ 3)).sub
    ((hasDerivAt_id x).ofReal_comp.const_mul (4 * (μ : ℂ)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [apxR, Pi.sub_apply, id_eq]; push_cast; ring) |>.congr_deriv
    (by dsimp only [apxR', id_eq]; push_cast; ring)

private theorem hasDerivAt_apxR' (α μ x : ℝ) : HasDerivAt (apxR' α μ) (apxR'' α x) x :=
  (((hasDerivAt_pow 3 x).ofReal_comp.const_mul (4 * (α : ℂ) ^ 3)).sub
    (hasDerivAt_const x (4 * (μ : ℂ)))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [apxR', Pi.sub_apply, id_eq]; push_cast; ring) |>.congr_deriv
    (by dsimp only [apxR'', id_eq]; push_cast; ring)

private def apxN (α μ m k E : ℝ) (x : ℝ) : ℂ :=
  (α : ℂ) ^ 3 * (x : ℂ) ^ 4 * ((E : ℂ) ^ 2 + ((k : ℂ) - (α : ℂ) * (m : ℂ)) ^ 2) +
    12 * (α : ℂ) ^ 4 * (μ : ℂ) * (x : ℂ) ^ 3 -
    4 * (x : ℂ) * (μ : ℂ) * ((k : ℂ) - (α : ℂ) * (m : ℂ)) ^ 2 - 12 * (α : ℂ) * (μ : ℂ) ^ 2

private def apxN' (α μ m k E : ℝ) (x : ℝ) : ℂ :=
  4 * (α : ℂ) ^ 3 * (x : ℂ) ^ 3 * ((E : ℂ) ^ 2 + ((k : ℂ) - (α : ℂ) * (m : ℂ)) ^ 2) +
    36 * (α : ℂ) ^ 4 * (μ : ℂ) * (x : ℂ) ^ 2 -
    4 * (μ : ℂ) * ((k : ℂ) - (α : ℂ) * (m : ℂ)) ^ 2

private def apxN'' (α μ m k E : ℝ) (x : ℝ) : ℂ :=
  12 * (α : ℂ) ^ 3 * (x : ℂ) ^ 2 * ((E : ℂ) ^ 2 + ((k : ℂ) - (α : ℂ) * (m : ℂ)) ^ 2) +
    72 * (α : ℂ) ^ 4 * (μ : ℂ) * (x : ℂ)

private def apxN₁ (α μ m k E : ℝ) (x : ℝ) : ℂ :=
  apxN' α μ m k E x * apxR α μ x - 2 * apxN α μ m k E x * apxR' α μ x

private def apxN₂ (α μ m k E : ℝ) (x : ℝ) : ℂ :=
  (apxN'' α μ m k E x * apxR α μ x - apxN' α μ m k E x * apxR' α μ x -
      2 * apxN α μ m k E x * apxR'' α x) * apxR α μ x -
    3 * apxN₁ α μ m k E x * apxR' α μ x

private theorem hasDerivAt_apxN (α μ m k E x : ℝ) :
    HasDerivAt (apxN α μ m k E) (apxN' α μ m k E x) x := by
  let c₄ : ℂ := (α : ℂ) ^ 3 * ((E : ℂ) ^ 2 + ((k : ℂ) - (α : ℂ) * (m : ℂ)) ^ 2)
  have h1 := ((hasDerivAt_pow 4 x).ofReal_comp.const_mul c₄).add
    ((hasDerivAt_pow 3 x).ofReal_comp.const_mul (12 * (α : ℂ) ^ 4 * (μ : ℂ)))
  have h2 := ((hasDerivAt_id x).ofReal_comp.const_mul
    (4 * (μ : ℂ) * ((k : ℂ) - (α : ℂ) * (m : ℂ)) ^ 2)).add
    (hasDerivAt_const x (12 * (α : ℂ) * (μ : ℂ) ^ 2))
  refine (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)
    |>.congr_deriv ?_ <;>
    (dsimp only [apxN, apxN', c₄, Pi.add_apply, Pi.sub_apply, id_eq]; push_cast; ring)

private theorem hasDerivAt_apxN' (α μ m k E x : ℝ) :
    HasDerivAt (apxN' α μ m k E) (apxN'' α μ m k E x) x := by
  let c₄ : ℂ := (α : ℂ) ^ 3 * ((E : ℂ) ^ 2 + ((k : ℂ) - (α : ℂ) * (m : ℂ)) ^ 2)
  have h1 := ((hasDerivAt_pow 3 x).ofReal_comp.const_mul (4 * c₄)).add
    ((hasDerivAt_pow 2 x).ofReal_comp.const_mul (36 * (α : ℂ) ^ 4 * (μ : ℂ)))
  refine (h1.sub (hasDerivAt_const x (4 * (μ : ℂ) * ((k : ℂ) - (α : ℂ) * (m : ℂ)) ^ 2)))
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_) |>.congr_deriv ?_ <;>
    (dsimp only [apxN', apxN'', c₄, Pi.add_apply, Pi.sub_apply, id_eq]; push_cast; ring)

private theorem hasDerivAt_apxUrat {α μ m k E x : ℝ} (hα : α ≠ 0) (hRx : apxR α μ x ≠ 0) :
    HasDerivAt (fun t ↦ apxN α μ m k E t / ((α : ℂ) * apxR α μ t ^ 2))
      (apxN₁ α μ m k E x / ((α : ℂ) * apxR α μ x ^ 3)) x := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hq := (hasDerivAt_apxN α μ m k E x).div
    (((hasDerivAt_apxR α μ x).pow 2).const_mul (α : ℂ)) (mul_ne_zero hαC (pow_ne_zero 2 hRx))
  refine hq.congr_deriv ?_; dsimp only [apxN₁, Pi.pow_apply]; field_simp [hαC, hRx]; ring

private theorem hasDerivAt_apxUrat1 {α μ m k E x : ℝ} (hα : α ≠ 0) (hRx : apxR α μ x ≠ 0) :
    HasDerivAt (fun t ↦ apxN₁ α μ m k E t / ((α : ℂ) * apxR α μ t ^ 3))
      (apxN₂ α μ m k E x / ((α : ℂ) * apxR α μ x ^ 4)) x := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hN₁ : HasDerivAt (apxN₁ α μ m k E)
      (apxN'' α μ m k E x * apxR α μ x - apxN' α μ m k E x * apxR' α μ x -
        2 * apxN α μ m k E x * apxR'' α x) x :=
    (((hasDerivAt_apxN' α μ m k E x).mul (hasDerivAt_apxR α μ x)).sub
      (((hasDerivAt_apxN α μ m k E x).const_mul 2).mul (hasDerivAt_apxR' α μ x))).congr_deriv
      (by ring)
  have hq := hN₁.div (((hasDerivAt_apxR α μ x).pow 3).const_mul (α : ℂ))
    (mul_ne_zero hαC (pow_ne_zero 3 hRx))
  refine hq.congr_deriv ?_; dsimp only [apxN₂, Pi.pow_apply]; field_simp [hαC, hRx]; ring

private def apxUsqrt (α μ m k : ℝ) (x : ℝ) : ℂ :=
  6 * I * (μ : ℂ) * ((k : ℂ) - (α : ℂ) * (m : ℂ)) /
    ((α : ℂ) * (x : ℂ) * apxR α μ x * (blackStringLapse α μ x : ℂ) ^ (1 / 2 : ℂ))

private def apxUsqrt1 (α μ m k : ℝ) (x : ℝ) : ℂ :=
  -36 * I * (μ : ℂ) * ((k : ℂ) - (α : ℂ) * (m : ℂ)) * ((α : ℂ) ^ 3 * (x : ℂ) ^ 3 - (μ : ℂ)) /
    ((α : ℂ) * (x : ℂ) * apxR α μ x ^ 2 * (blackStringLapse α μ x : ℂ) ^ (1 / 2 : ℂ))

private def apxUsqrt2 (α μ m k : ℝ) (x : ℝ) : ℂ :=
  36 * I * (μ : ℂ) * ((k : ℂ) - (α : ℂ) * (m : ℂ)) *
      (7 * (α : ℂ) ^ 6 * (x : ℂ) ^ 6 - 8 * (α : ℂ) ^ 3 * (x : ℂ) ^ 3 * (μ : ℂ) +
        10 * (μ : ℂ) ^ 2) /
    ((α : ℂ) * (x : ℂ) * apxR α μ x ^ 3 * (blackStringLapse α μ x : ℂ) ^ (1 / 2 : ℂ))

private theorem hasDerivAt_apxUsqrt {α μ m k x : ℝ} (hα : α ≠ 0) (hx : x ≠ 0)
    (hAx : blackStringLapse α μ x ≠ 0) : HasDerivAt (apxUsqrt α μ m k) (apxUsqrt1 α μ m k x) x := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hsq_ne := ofReal_cpow_half_ne_zero hAx
  have hden := (((hasDerivAt_id x).ofReal_comp.const_mul (α : ℂ)).mul (hasDerivAt_apxR α μ x)).mul
    (hasDerivAt_ofReal_cpow_half (hasDerivAt_blackStringLapse hα hx) hAx)
  have hinv := (hden.inv (mul_ne_zero (mul_ne_zero (mul_ne_zero hαC hxC)
    (apxR_ne hα hx hAx)) hsq_ne)).const_mul (6 * I * (μ : ℂ) * ((k : ℂ) - (α : ℂ) * (m : ℂ)))
  refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only [apxUsqrt, Pi.mul_apply, Pi.inv_apply, id_eq]; ring) |>.congr_deriv ?_
  dsimp only [apxUsqrt1, apxR', Pi.mul_apply, id_eq]; rw [blackStringLapseDeriv_def]; push_cast
  have hs2 := ofReal_cpow_half_sq hAx
  generalize (blackStringLapse α μ x : ℂ) ^ (1 / 2 : ℂ) = s at hs2 hsq_ne ⊢
  obtain ⟨hμ, hR⟩ := apx_mu_eq hα hx hs2
  rw [hR, hμ]; field_simp [hαC, hxC, hsq_ne]; ring

private theorem hasDerivAt_apxUsqrt1 {α μ m k x : ℝ} (hα : α ≠ 0) (hx : x ≠ 0)
    (hAx : blackStringLapse α μ x ≠ 0) :
    HasDerivAt (apxUsqrt1 α μ m k) (apxUsqrt2 α μ m k x) x := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hsq_ne := ofReal_cpow_half_ne_zero hAx
  let c : ℂ := -36 * I * (μ : ℂ) * ((k : ℂ) - (α : ℂ) * (m : ℂ))
  have hnum : HasDerivAt (fun t : ℝ ↦ c * ((α : ℂ) ^ 3 * (t : ℂ) ^ 3 - (μ : ℂ)))
      (c * (3 * (α : ℂ) ^ 3 * (x : ℂ) ^ 2)) x :=
    ((((hasDerivAt_pow 3 x).ofReal_comp.const_mul ((α : ℂ) ^ 3)).sub
      (hasDerivAt_const x (μ : ℂ))).const_mul c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; push_cast; ring)
      |>.congr_deriv (by push_cast; ring)
  have hden := (((hasDerivAt_id x).ofReal_comp.const_mul (α : ℂ)).mul
    ((hasDerivAt_apxR α μ x).pow 2)).mul
    (hasDerivAt_ofReal_cpow_half (hasDerivAt_blackStringLapse hα hx) hAx)
  have hq := hnum.div hden (mul_ne_zero (mul_ne_zero (mul_ne_zero hαC hxC)
    (pow_ne_zero 2 (apxR_ne hα hx hAx))) hsq_ne)
  refine hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only [apxUsqrt1, c, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, id_eq])
    |>.congr_deriv ?_
  dsimp only [apxUsqrt2, apxR', c, Pi.mul_apply, Pi.pow_apply, id_eq]
  rw [blackStringLapseDeriv_def]; push_cast
  have hs2 := ofReal_cpow_half_sq hAx
  generalize (blackStringLapse α μ x : ℂ) ^ (1 / 2 : ℂ) = s at hs2 hsq_ne ⊢
  obtain ⟨hμ, hR⟩ := apx_mu_eq hα hx hs2
  rw [hR, hμ]; field_simp [hαC, hxC, hsq_ne]; ring

private theorem liouvilleExactPotential_eq_apxU {α μ m k E x : ℝ}
    (hα : α ≠ 0) (hx : x ≠ 0) (hAx : blackStringLapse α μ x ≠ 0) :
    liouvilleExactPotential α m k E (blackStringLapse α μ) (blackStringLapseDeriv α μ)
        (blackStringLapseDeriv2 α μ) x =
      apxN α μ m k E x / ((α : ℂ) * apxR α μ x ^ 2) + apxUsqrt α μ m k x := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hsq_ne := ofReal_cpow_half_ne_zero hAx
  have hs2 := ofReal_cpow_half_sq hAx
  rw [liouvilleExactPotential_def, ofReal_cpow_three_halves hAx]
  dsimp only [apxN, apxUsqrt]; rw [blackStringLapseDeriv_def, blackStringLapseDeriv2_def]; push_cast
  generalize (blackStringLapse α μ x : ℂ) ^ (1 / 2 : ℂ) = s at hs2 hsq_ne ⊢
  obtain ⟨hμ, hR⟩ := apx_mu_eq hα hx hs2
  rw [← hs2, hR, hμ]; field_simp [hαC, hxC, hsq_ne]; ring

/-- Evaluation of the exact Liouville potential at any regular point `a ≠ 0` (`α ≠ 0`,
`blackStringLapse α μ a ≠ 0`) equals Appendix A coefficient `nearPointC1`. -/
theorem liouvilleExactPotential_eq_nearPointC1 {α μ m k E a : ℝ}
    (hα : α ≠ 0) (ha : a ≠ 0) (hAa : blackStringLapse α μ a ≠ 0) :
    liouvilleExactPotential α m k E (blackStringLapse α μ) (blackStringLapseDeriv α μ)
        (blackStringLapseDeriv2 α μ) a = nearPointC1 α μ m k E a := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hsq_ne := ofReal_cpow_half_ne_zero hAa
  have hs2 := ofReal_cpow_half_sq hAa
  rw [liouvilleExactPotential_eq_apxU hα ha hAa, nearPointC1_def]; dsimp only [apxN, apxUsqrt]
  generalize (blackStringLapse α μ a : ℂ) ^ (1 / 2 : ℂ) = s at hs2 hsq_ne ⊢
  obtain ⟨hμ, hR⟩ := apx_mu_eq hα ha hs2
  rw [hR, hμ]; field_simp [hαC, haC, hsq_ne]; ring

private theorem hasDerivAt_liouvilleExactPotential_and_second {α μ m k E a : ℝ}
    (hα : α ≠ 0) (ha : a ≠ 0) (hAa : blackStringLapse α μ a ≠ 0) :
    HasDerivAt (liouvilleExactPotential α m k E (blackStringLapse α μ)
        (blackStringLapseDeriv α μ) (blackStringLapseDeriv2 α μ))
      (apxN₁ α μ m k E a / ((α : ℂ) * apxR α μ a ^ 3) + apxUsqrt1 α μ m k a) a ∧
    HasDerivAt (deriv (liouvilleExactPotential α m k E (blackStringLapse α μ)
        (blackStringLapseDeriv α μ) (blackStringLapseDeriv2 α μ)))
      (apxN₂ α μ m k E a / ((α : ℂ) * apxR α μ a ^ 4) + apxUsqrt2 α μ m k a) a := by
  have hnear : ∀ᶠ x in nhds a, x ≠ 0 ∧ blackStringLapse α μ x ≠ 0 :=
    (eventually_ne_nhds ha).and
      ((hasDerivAt_blackStringLapse hα ha).continuousAt.eventually_ne hAa)
  have heqU := hnear.mono fun x ⟨hx0, hAx⟩ ↦
    liouvilleExactPotential_eq_apxU (m := m) (k := k) (E := E) hα hx0 hAx
  have hU_near : ∀ᶠ x in nhds a,
      HasDerivAt (liouvilleExactPotential α m k E (blackStringLapse α μ)
          (blackStringLapseDeriv α μ) (blackStringLapseDeriv2 α μ))
        (apxN₁ α μ m k E x / ((α : ℂ) * apxR α μ x ^ 3) + apxUsqrt1 α μ m k x) x :=
    ((hnear.mono fun x ⟨hx0, hAx⟩ ↦ (hasDerivAt_apxUrat hα (apxR_ne hα hx0 hAx)).add
      (hasDerivAt_apxUsqrt hα hx0 hAx)).and (eventually_eventually_nhds.mpr heqU)).mono
      fun _ ⟨hx, hxeq⟩ ↦ hx.congr_of_eventuallyEq hxeq
  have hU1 : HasDerivAt (liouvilleExactPotential α m k E (blackStringLapse α μ)
        (blackStringLapseDeriv α μ) (blackStringLapseDeriv2 α μ))
      (apxN₁ α μ m k E a / ((α : ℂ) * apxR α μ a ^ 3) + apxUsqrt1 α μ m k a) a :=
    @Filter.Eventually.self_of_nhds ℝ _ a
      (fun x ↦ HasDerivAt (liouvilleExactPotential α m k E (blackStringLapse α μ)
          (blackStringLapseDeriv α μ) (blackStringLapseDeriv2 α μ))
        (apxN₁ α μ m k E x / ((α : ℂ) * apxR α μ x ^ 3) + apxUsqrt1 α μ m k x) x)
      hU_near
  have hd_eq := hU_near.mono fun _ hx ↦ hx.deriv
  exact ⟨hU1, ((hasDerivAt_apxUrat1 hα (apxR_ne hα ha hAa)).add
    (hasDerivAt_apxUsqrt1 hα ha hAa)).congr_of_eventuallyEq hd_eq⟩

/-- First derivative `U'(a)` of the exact Liouville potential at any regular point `a ≠ 0` (`α ≠ 0`,
`blackStringLapse α μ a ≠ 0`) equals Appendix A coefficient `nearPointC2`. -/
theorem deriv_liouvilleExactPotential_eq_nearPointC2 {α μ m k E a : ℝ}
    (hα : α ≠ 0) (ha : a ≠ 0) (hAa : blackStringLapse α μ a ≠ 0) :
    deriv (liouvilleExactPotential α m k E (blackStringLapse α μ)
        (blackStringLapseDeriv α μ) (blackStringLapseDeriv2 α μ)) a = nearPointC2 α μ m k E a := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hsq_ne := ofReal_cpow_half_ne_zero hAa
  have hs2 := ofReal_cpow_half_sq hAa
  rw [(hasDerivAt_liouvilleExactPotential_and_second hα ha hAa).1.deriv, nearPointC2_def]
  dsimp only [apxN₁, apxN', apxN, apxR', apxUsqrt1]
  generalize (blackStringLapse α μ a : ℂ) ^ (1 / 2 : ℂ) = s at hs2 hsq_ne ⊢
  obtain ⟨hμ, hR⟩ := apx_mu_eq hα ha hs2
  rw [hR, hμ]; field_simp [hαC, haC, hsq_ne]; ring

/-- Half the second derivative `½ U''(a)` of the exact Liouville potential at any regular point
`a ≠ 0` (`α ≠ 0`, `blackStringLapse α μ a ≠ 0`) equals Appendix A coefficient `nearPointC3`. -/
theorem half_deriv2_liouvilleExactPotential_eq_nearPointC3 {α μ m k E a : ℝ}
    (hα : α ≠ 0) (ha : a ≠ 0) (hAa : blackStringLapse α μ a ≠ 0) :
    (1 / 2 : ℂ) * deriv (deriv (liouvilleExactPotential α m k E (blackStringLapse α μ)
        (blackStringLapseDeriv α μ) (blackStringLapseDeriv2 α μ))) a =
      nearPointC3 α μ m k E a := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hsq_ne := ofReal_cpow_half_ne_zero hAa
  have hs2 := ofReal_cpow_half_sq hAa
  rw [(hasDerivAt_liouvilleExactPotential_and_second hα ha hAa).2.deriv, nearPointC3_def]
  dsimp only [apxN₂, apxN₁, apxN'', apxN', apxN, apxR'', apxR', apxUsqrt2]
  generalize (blackStringLapse α μ a : ℂ) ^ (1 / 2 : ℂ) = s at hs2 hsq_ne ⊢
  obtain ⟨hμ, hR⟩ := apx_mu_eq hα ha hs2
  rw [hR, hμ]; field_simp [hαC, haC, hsq_ne]; ring

/-- Exterior regular-point Taylor identification (`a > horizonRadius α μ`, so `0 < A a`) for
Appendix A coefficients `C₁, C₂, C₃`. -/
theorem nearPoint_coeffs_of_gt_horizonRadius {α μ m k E a : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (ha : horizonRadius α μ < a) :
    let U := liouvilleExactPotential α m k E (blackStringLapse α μ)
      (blackStringLapseDeriv α μ) (blackStringLapseDeriv2 α μ)
    U a = nearPointC1 α μ m k E a ∧ deriv U a = nearPointC2 α μ m k E a ∧
      (1 / 2 : ℂ) * deriv (deriv U) a = nearPointC3 α μ m k E a := by
  have ha0 : 0 < a := (horizonRadius_pos hα hμ).trans ha
  have hAa := (blackStringLapse_pos_iff hα hμ ha0).2 ha
  exact ⟨liouvilleExactPotential_eq_nearPointC1 hα.ne' ha0.ne' hAa.ne',
    deriv_liouvilleExactPotential_eq_nearPointC2 hα.ne' ha0.ne' hAa.ne',
    half_deriv2_liouvilleExactPotential_eq_nearPointC3 hα.ne' ha0.ne' hAa.ne'⟩

/-- Singularity of Appendix A denominators at the horizon `r = horizonRadius α μ`: whereas
`main.tex:231` writes `r_h`, the lapse and the Appendix A denominator `a³ α³ - 4 μ` vanish at
`horizonRadius α μ`, so the expansion is centered at a regular point `a` with `A(a) ≠ 0`. -/
theorem nearPoint_horizonRadius_singularity {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    blackStringLapse α μ (horizonRadius α μ) = 0 ∧
      ((horizonRadius α μ : ℂ) ^ 3 * (α : ℂ) ^ 3 - 4 * (μ : ℂ) = 0) := by
  refine ⟨blackStringLapse_horizonRadius hα hμ, ?_⟩
  have h3 : (horizonRadius α μ : ℝ) ^ 3 * α ^ 3 - 4 * μ = 0 := by
    rw [horizonRadius_pow_three hα hμ.le]; field_simp [hα.ne']; ring
  exact_mod_cast h3

end

end Papers.arxiv_2403_17604
