module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernard Akwei, Bobita Atkins, Rachel Bailey, Ashka Dalal, Natalie Dinin, Jonathan Kerby-White,
Tess McGuinness, Tonya Patricks, Luke Rogers, Genevieve Romanelli, Yiheng Su, Alexander Teplyaev,
"Convergence, optimization and stability of singular eigenmaps", arXiv:2406.19510v2 (2024-08-06),
https://arxiv.org/abs/2406.19510. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interval Boundary Conditions and Eigenfunctions on `[-1, 1]`

Formalization of Section 4.1 of Akwei et al., *Convergence, optimization and stability of singular
eigenmaps* (`arXiv:2406.19510v2`): Green's second identity and boundary pairings on `[-1, 1]`,
Dirichlet/Neumann/Robin/periodic/anti-periodic self-adjointness characterizations, Robin eigenvalue
equations, forward and converse ODE eigenfunction classifications, and the periodic circle eigenmap.
All declarations live in `namespace Papers.arxiv_2406_19510` under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_19510

open MeasureTheory Set

/-! ### 1. Integration-by-Parts Boundary Pairing and Boundary Conditions -/

section BoundaryPairing

/-- Boundary pairing `(g f' - f g')(1) - (g f' - f g')(-1)` for second derivatives on `[-1, 1]`.
-/
def intervalSecondDerivBoundaryPairing (f f' g g' : ℝ → ℝ) : ℝ :=
  (g 1 * f' 1 - f 1 * g' 1) - (g (-1) * f' (-1) - f (-1) * g' (-1))

lemma intervalSecondDerivBoundaryPairing_def (f f' g g' : ℝ → ℝ) :
    intervalSecondDerivBoundaryPairing f f' g g' =
      (g 1 * f' 1 - f 1 * g' 1) - (g (-1) * f' (-1) - f (-1) * g' (-1)) := rfl

@[simp, grind =]
lemma intervalSecondDerivBoundaryPairing_apply (f f' g g' : ℝ → ℝ) :
    intervalSecondDerivBoundaryPairing f f' g g' =
      (g 1 * f' 1 - f 1 * g' 1) - (g (-1) * f' (-1) - f (-1) * g' (-1)) := rfl

/-- Green's second identity on `[-1, 1]`:
`∫_{-1}^1 (f'' g - f g'') = (g f' - f g')(1) - (g f' - f g')(-1)`. -/
theorem integral_secondDeriv_sub_eq_boundaryPairing {f f' f'' g g' g'' : ℝ → ℝ}
    (hf : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt f' (f'' x) x)
    (hg : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt g' (g'' x) x)
    (hint : IntervalIntegrable (fun x ↦ f'' x * g x - f x * g'' x) volume (-1) 1) :
    ∫ x in (-1 : ℝ)..1, (f'' x * g x - f x * g'' x) =
      intervalSecondDerivBoundaryPairing f f' g g' := by
  rw [intervalSecondDerivBoundaryPairing_apply]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ g t * f' t - f t * g' t) (fun x hx ↦ ?_) hint
  have h1 := ((hg x hx).mul (hf' x hx)).sub ((hf x hx).mul (hg' x hx))
  have hr : g' x * f' x + g x * f'' x - (f' x * g' x + f x * g'' x) =
      f'' x * g x - f x * g'' x := by ring
  rwa [hr] at h1

/-- Negated Green's second identity on `[-1, 1]`:
`∫_{-1}^1 (-f'' g + f g'') = -((g f' - f g')(1) - (g f' - f g')(-1))`. -/
theorem integral_neg_secondDeriv_add_eq_neg_boundaryPairing {f f' f'' g g' g'' : ℝ → ℝ}
    (hf : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt f' (f'' x) x)
    (hg : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg' : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt g' (g'' x) x)
    (hint : IntervalIntegrable (fun x ↦ f'' x * g x - f x * g'' x) volume (-1) 1) :
    ∫ x in (-1 : ℝ)..1, (-f'' x * g x + f x * g'' x) =
      -intervalSecondDerivBoundaryPairing f f' g g' := by
  have hc : (fun x ↦ -f'' x * g x + f x * g'' x) = fun x ↦ -(f'' x * g x - f x * g'' x) := by
    funext x; ring
  rw [hc, intervalIntegral.integral_neg,
    integral_secondDeriv_sub_eq_boundaryPairing hf hf' hg hg' hint]

/-- Erratum witness: `∫_{-1}^1 (-f'' g + f g'')` has opposite sign to
`(g f' - f g')(1) - (g f' - f g')(-1)`, witnessed by `f(x) = x^2` and `g(x) = 1` (`-4 ≠ 4`). -/
theorem erratum_boundaryPairing_sign_counterexample :
    (∫ x in (-1 : ℝ)..1, (-(2 : ℝ) * 1 + x ^ 2 * 0)) ≠
      intervalSecondDerivBoundaryPairing (fun x ↦ x ^ 2) (fun x ↦ 2 * x)
        (fun _ ↦ 1) (fun _ ↦ 0) := by
  simp only [mul_one, mul_zero, add_zero, intervalIntegral.integral_const, smul_eq_mul,
    intervalSecondDerivBoundaryPairing_apply]; norm_num

theorem boundaryPairing_eq_zero_of_dirichlet {f f' g g' : ℝ → ℝ}
    (hfL : f (-1) = 0) (hfR : f 1 = 0) (hgL : g (-1) = 0) (hgR : g 1 = 0) :
    intervalSecondDerivBoundaryPairing f f' g g' = 0 := by simp [hfL, hfR, hgL, hgR]

theorem dirichlet_of_boundaryPairing_eq_zero {g g' : ℝ → ℝ}
    (h : ∀ f f' : ℝ → ℝ, f (-1) = 0 → f 1 = 0 →
      intervalSecondDerivBoundaryPairing f f' g g' = 0) : g (-1) = 0 ∧ g 1 = 0 := by
  have hL := h (fun _ ↦ 0) (fun x ↦ if x = -1 then 1 else 0) rfl rfl
  have hR := h (fun _ ↦ 0) (fun x ↦ if x = 1 then 1 else 0) rfl rfl
  simp only [intervalSecondDerivBoundaryPairing_apply] at hL hR; norm_num at hL hR; exact ⟨hL, hR⟩

theorem boundaryPairing_eq_zero_of_neumann {f f' g g' : ℝ → ℝ}
    (hfL : f' (-1) = 0) (hfR : f' 1 = 0) (hgL : g' (-1) = 0) (hgR : g' 1 = 0) :
    intervalSecondDerivBoundaryPairing f f' g g' = 0 := by simp [hfL, hfR, hgL, hgR]

theorem neumann_of_boundaryPairing_eq_zero {g g' : ℝ → ℝ}
    (h : ∀ f f' : ℝ → ℝ, f' (-1) = 0 → f' 1 = 0 →
      intervalSecondDerivBoundaryPairing f f' g g' = 0) : g' (-1) = 0 ∧ g' 1 = 0 := by
  have hL := h (fun x ↦ if x = -1 then 1 else 0) (fun _ ↦ 0) rfl rfl
  have hR := h (fun x ↦ if x = 1 then 1 else 0) (fun _ ↦ 0) rfl rfl
  simp only [intervalSecondDerivBoundaryPairing_apply] at hL hR; norm_num at hL hR; exact ⟨hL, hR⟩

theorem boundaryPairing_eq_zero_of_robin {a b : ℝ} {f f' g g' : ℝ → ℝ}
    (hfL : f' (-1) = a * f (-1)) (hfR : f' 1 = b * f 1)
    (hgL : g' (-1) = a * g (-1)) (hgR : g' 1 = b * g 1) :
    intervalSecondDerivBoundaryPairing f f' g g' = 0 := by
  rw [intervalSecondDerivBoundaryPairing_apply, hfL, hfR, hgL, hgR]; ring

theorem robin_of_boundaryPairing_eq_zero {a b : ℝ} {g g' : ℝ → ℝ}
    (h : ∀ f f' : ℝ → ℝ, f' (-1) = a * f (-1) → f' 1 = b * f 1 →
      intervalSecondDerivBoundaryPairing f f' g g' = 0) :
    g' (-1) = a * g (-1) ∧ g' 1 = b * g 1 := by
  have hL := h (fun x ↦ if x = -1 then 1 else 0) (fun x ↦ if x = -1 then a else 0)
    (by simp) (by norm_num)
  have hR := h (fun x ↦ if x = 1 then 1 else 0) (fun x ↦ if x = 1 then b else 0)
    (by norm_num) (by simp)
  simp only [intervalSecondDerivBoundaryPairing_apply] at hL hR
  norm_num at hL hR; exact ⟨by linarith, by linarith⟩

theorem boundaryPairing_eq_zero_of_periodic {f f' g g' : ℝ → ℝ}
    (hf : f (-1) = f 1) (hf' : f' (-1) = f' 1) (hg : g (-1) = g 1) (hg' : g' (-1) = g' 1) :
    intervalSecondDerivBoundaryPairing f f' g g' = 0 := by
  rw [intervalSecondDerivBoundaryPairing_apply, hf, hf', hg, hg']; ring

theorem periodic_of_boundaryPairing_eq_zero {g g' : ℝ → ℝ}
    (h : ∀ f f' : ℝ → ℝ, f (-1) = f 1 → f' (-1) = f' 1 →
      intervalSecondDerivBoundaryPairing f f' g g' = 0) : g (-1) = g 1 ∧ g' (-1) = g' 1 := by
  have h1 := h (fun _ ↦ 0) (fun _ ↦ 1) rfl rfl
  have h2 := h (fun _ ↦ 1) (fun _ ↦ 0) rfl rfl
  simp only [intervalSecondDerivBoundaryPairing_apply] at h1 h2; exact ⟨by linarith, by linarith⟩

theorem boundaryPairing_eq_zero_of_antiperiodic {f f' g g' : ℝ → ℝ}
    (hf : f (-1) = -f 1) (hf' : f' (-1) = -f' 1) (hg : g (-1) = -g 1) (hg' : g' (-1) = -g' 1) :
    intervalSecondDerivBoundaryPairing f f' g g' = 0 := by
  rw [intervalSecondDerivBoundaryPairing_apply, hf, hf', hg, hg']; ring

theorem antiperiodic_of_boundaryPairing_eq_zero {g g' : ℝ → ℝ}
    (h : ∀ f f' : ℝ → ℝ, f (-1) = -f 1 → f' (-1) = -f' 1 →
      intervalSecondDerivBoundaryPairing f f' g g' = 0) : g (-1) = -g 1 ∧ g' (-1) = -g' 1 := by
  have h1 := h (fun _ ↦ 0) (fun x ↦ x) (by norm_num) (by norm_num)
  have h2 := h (fun x ↦ x) (fun _ ↦ 0) (by norm_num) (by norm_num)
  simp only [intervalSecondDerivBoundaryPairing_apply] at h1 h2; exact ⟨by linarith, by linarith⟩

/-- Under the mixed boundary conditions `f(-1) = f(1) = 0`, `f'(-1) = -f'(1)`, the boundary
pairing reduces to `(g(1) + g(-1)) * f'(1)`, which vanishes whenever `g(-1) = -g(1)`. -/
theorem boundaryPairing_of_mixed_left {f f' g g' : ℝ → ℝ}
    (hfL : f (-1) = 0) (hfR : f 1 = 0) (hf' : f' (-1) = -f' 1) :
    intervalSecondDerivBoundaryPairing f f' g g' = (g 1 + g (-1)) * f' 1 := by
  rw [intervalSecondDerivBoundaryPairing_apply, hfL, hfR, hf']; ring

/-- Erratum witness: `f(-1) = f(1) = 0, f'(-1) = -f'(1)` is strictly symmetric rather than
self-adjoint, since `g(x) = x` annihilates the boundary pairing while `g(1) ≠ 0`, `g(-1) ≠ 0`. -/
theorem erratum_mixedBC_not_selfAdjoint :
    (∀ f f' : ℝ → ℝ, f (-1) = 0 → f 1 = 0 → f' (-1) = -f' 1 →
      intervalSecondDerivBoundaryPairing f f' (fun x ↦ x) (fun _ ↦ 1) = 0) ∧
      ((fun x : ℝ ↦ x) 1 ≠ 0 ∧ (fun x : ℝ ↦ x) (-1) ≠ 0) :=
  ⟨fun _ _ hfL hfR hf' ↦ by rw [boundaryPairing_of_mixed_left hfL hfR hf']; ring, by norm_num⟩

end BoundaryPairing

/-! ### 2. Neumann, Dirichlet, and Periodic Eigenfunctions on `[-1, 1]` -/

section IntervalEigenfunctions

private lemma hasDerivAt_cos_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (c * t)) (-c * Real.sin (c * x)) x := by
  simpa [mul_comm, neg_mul] using ((hasDerivAt_id x).const_mul c).cos

private lemma hasDerivAt_sin_mul (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) (c * Real.cos (c * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).sin

private lemma hasDerivAt_cos_mul_div_two (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (a * t / 2)) (-(a / 2) * Real.sin (a * x / 2)) x := by
  have h := hasDerivAt_cos_mul (a / 2) x
  have hfn : (fun t : ℝ ↦ Real.cos (a / 2 * t)) = fun t ↦ Real.cos (a * t / 2) :=
    funext fun t ↦ by congr 1; ring
  have hval : -(a / 2) * Real.sin (a / 2 * x) = -(a / 2) * Real.sin (a * x / 2) := by
    congr 2; ring
  rwa [hfn, hval] at h

private lemma hasDerivAt_sin_mul_div_two (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (a * t / 2)) ((a / 2) * Real.cos (a * x / 2)) x := by
  have h := hasDerivAt_sin_mul (a / 2) x
  have hfn : (fun t : ℝ ↦ Real.sin (a / 2 * t)) = fun t ↦ Real.sin (a * t / 2) :=
    funext fun t ↦ by congr 1; ring
  have hval : (a / 2) * Real.cos (a / 2 * x) = (a / 2) * Real.cos (a * x / 2) := by
    congr 2; ring
  rwa [hfn, hval] at h

private lemma arg_even_neg_one (m : ℕ) :
    (((m + m : ℕ) : ℝ) * Real.pi * (-1) / 2) = -((m : ℝ) * Real.pi) := by push_cast; ring

private lemma arg_odd_neg_one (m : ℕ) :
    (((2 * m + 1 : ℕ) : ℝ) * Real.pi * (-1) / 2) = -(Real.pi / 2 + (m : ℝ) * Real.pi) := by
  push_cast; ring

private lemma arg_even_one (m : ℕ) :
    (((m + m : ℕ) : ℝ) * Real.pi * 1 / 2) = (m : ℝ) * Real.pi := by push_cast; ring

private lemma arg_odd_one (m : ℕ) :
    (((2 * m + 1 : ℕ) : ℝ) * Real.pi * 1 / 2) = Real.pi / 2 + (m : ℝ) * Real.pi := by
  push_cast; ring

/-- Canonical Neumann eigenfunction on `[-1, 1]`:
`φ_k(x) = cos(kπx / 2)` for `k` even and `sin(kπx / 2)` for `k` odd. -/
def neumannEigenfun (k : ℕ) (x : ℝ) : ℝ :=
  if Even k then Real.cos ((k : ℝ) * Real.pi * x / 2)
  else Real.sin ((k : ℝ) * Real.pi * x / 2)

lemma neumannEigenfun_def (k : ℕ) (x : ℝ) :
    neumannEigenfun k x =
      if Even k then Real.cos ((k : ℝ) * Real.pi * x / 2)
      else Real.sin ((k : ℝ) * Real.pi * x / 2) := rfl

@[simp, grind =]
lemma neumannEigenfun_apply (k : ℕ) (x : ℝ) :
    neumannEigenfun k x =
      if Even k then Real.cos ((k : ℝ) * Real.pi * x / 2)
      else Real.sin ((k : ℝ) * Real.pi * x / 2) := rfl

lemma neumannEigenfun_even {k : ℕ} (hk : Even k) (x : ℝ) :
    neumannEigenfun k x = Real.cos ((k : ℝ) * Real.pi * x / 2) := by simp [hk]

lemma neumannEigenfun_odd {k : ℕ} (hk : Odd k) (x : ℝ) :
    neumannEigenfun k x = Real.sin ((k : ℝ) * Real.pi * x / 2) := by
  simp [Nat.not_even_iff_odd.mpr hk]

lemma neumannEigenfun_zero (x : ℝ) : neumannEigenfun 0 x = 1 := by simp
lemma neumannEigenfun_one (x : ℝ) : neumannEigenfun 1 x = Real.sin (Real.pi * x / 2) := by simp
lemma neumannEigenfun_two (x : ℝ) : neumannEigenfun 2 x = Real.cos (Real.pi * x) := by
  have hev : Even (2 : ℕ) := even_two
  simp only [neumannEigenfun_apply, hev, ↓reduceIte, Nat.cast_ofNat]; congr 1; ring

lemma abs_neumannEigenfun_le_one (k : ℕ) (x : ℝ) : |neumannEigenfun k x| ≤ 1 := by
  rw [neumannEigenfun_apply]; split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

/-- At the left endpoint `x = -1`, every Neumann eigenfunction has `|φ_k(-1)| = 1`. -/
lemma abs_neumannEigenfun_neg_one (k : ℕ) : |neumannEigenfun k (-1)| = 1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [neumannEigenfun_even ⟨m, rfl⟩, arg_even_neg_one, Real.cos_neg, Real.cos_nat_mul_pi,
      abs_pow, abs_neg, abs_one, one_pow]
  · rw [neumannEigenfun_odd ⟨m, rfl⟩, arg_odd_neg_one, Real.sin_neg, Real.sin_add_nat_mul_pi,
      Real.sin_pi_div_two, mul_one, abs_neg, abs_pow, abs_neg, abs_one, one_pow]

theorem hasDerivAt_neumannEigenfun (k : ℕ) (x : ℝ) :
    HasDerivAt (neumannEigenfun k)
      (if Even k then -((k : ℝ) * Real.pi / 2) * Real.sin ((k : ℝ) * Real.pi * x / 2)
      else ((k : ℝ) * Real.pi / 2) * Real.cos ((k : ℝ) * Real.pi * x / 2)) x := by
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte]
    exact (hasDerivAt_cos_mul_div_two ((k : ℝ) * Real.pi) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ neumannEigenfun_even hk t)
  · simp only [hk, ↓reduceIte]
    exact (hasDerivAt_sin_mul_div_two ((k : ℝ) * Real.pi) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ neumannEigenfun_odd (Nat.not_even_iff_odd.mp hk) t)

theorem deriv_neumannEigenfun (k : ℕ) (x : ℝ) :
    deriv (neumannEigenfun k) x =
      if Even k then -((k : ℝ) * Real.pi / 2) * Real.sin ((k : ℝ) * Real.pi * x / 2)
      else ((k : ℝ) * Real.pi / 2) * Real.cos ((k : ℝ) * Real.pi * x / 2) :=
  (hasDerivAt_neumannEigenfun k x).deriv

theorem hasDerivAt_deriv_neumannEigenfun (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (neumannEigenfun k))
      (-(((k : ℝ) * Real.pi / 2) ^ 2) * neumannEigenfun k x) x := by
  by_cases hk : Even k
  · have h :=
      (hasDerivAt_sin_mul_div_two ((k : ℝ) * Real.pi) x).const_mul (-((k : ℝ) * Real.pi / 2))
    rw [show -((k : ℝ) * Real.pi / 2) *
        (((k : ℝ) * Real.pi / 2) * Real.cos ((k : ℝ) * Real.pi * x / 2)) =
        -(((k : ℝ) * Real.pi / 2) ^ 2) * neumannEigenfun k x by
          rw [neumannEigenfun_even hk]; ring] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      rw [deriv_neumannEigenfun]; simp only [hk, ↓reduceIte])
  · have h := (hasDerivAt_cos_mul_div_two ((k : ℝ) * Real.pi) x).const_mul ((k : ℝ) * Real.pi / 2)
    rw [show ((k : ℝ) * Real.pi / 2) *
        (-((k : ℝ) * Real.pi / 2) * Real.sin ((k : ℝ) * Real.pi * x / 2)) =
        -(((k : ℝ) * Real.pi / 2) ^ 2) * neumannEigenfun k x by
          rw [neumannEigenfun_odd (Nat.not_even_iff_odd.mp hk)]; ring] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      rw [deriv_neumannEigenfun]; simp only [hk, ↓reduceIte])

theorem deriv_deriv_neumannEigenfun (k : ℕ) (x : ℝ) :
    deriv (deriv (neumannEigenfun k)) x = -(((k : ℝ) * Real.pi / 2) ^ 2) * neumannEigenfun k x :=
  (hasDerivAt_deriv_neumannEigenfun k x).deriv

theorem half_deriv_deriv_neumannEigenfun (k : ℕ) (x : ℝ) :
    (1 / 2 : ℝ) * deriv (deriv (neumannEigenfun k)) x =
      -(1 / 2 : ℝ) * ((k : ℝ) * Real.pi / 2) ^ 2 * neumannEigenfun k x := by
  rw [deriv_deriv_neumannEigenfun]; ring

/-- Left Neumann boundary condition `φ_k'(-1) = 0`. -/
theorem deriv_neumannEigenfun_neg_one (k : ℕ) : deriv (neumannEigenfun k) (-1) = 0 := by
  rw [deriv_neumannEigenfun]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp only [show Even (m + m) from ⟨m, rfl⟩, ↓reduceIte, arg_even_neg_one, Real.sin_neg,
      Real.sin_nat_mul_pi, neg_zero, mul_zero]
  · simp only [Nat.not_even_iff_odd.mpr ⟨m, rfl⟩, ↓reduceIte, arg_odd_neg_one, Real.cos_neg,
      Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]

/-- Right Neumann boundary condition `φ_k'(1) = 0`. -/
theorem deriv_neumannEigenfun_one (k : ℕ) : deriv (neumannEigenfun k) 1 = 0 := by
  rw [deriv_neumannEigenfun]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp only [show Even (m + m) from ⟨m, rfl⟩, ↓reduceIte, arg_even_one,
      Real.sin_nat_mul_pi, mul_zero]
  · simp only [Nat.not_even_iff_odd.mpr ⟨m, rfl⟩, ↓reduceIte, arg_odd_one,
      Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]

private lemma continuous_neumannEigenfun (k : ℕ) : Continuous (neumannEigenfun k) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_neumannEigenfun k x).continuousAt

/-- `L²([-1, 1])`-orthogonality of distinct Neumann eigenfunctions via Green's second identity. -/
theorem integral_neumannEigenfun_mul_eq_zero {j k : ℕ} (hjk : j ≠ k) :
    ∫ x in (-1 : ℝ)..1, neumannEigenfun j x * neumannEigenfun k x = 0 := by
  let lam : ℕ → ℝ := fun m ↦ ((m : ℝ) * Real.pi / 2) ^ 2
  have hcont : Continuous fun x : ℝ ↦
      (-lam j * neumannEigenfun j x) * neumannEigenfun k x -
        neumannEigenfun j x * (-lam k * neumannEigenfun k x) := by
    have := continuous_neumannEigenfun j; have := continuous_neumannEigenfun k; fun_prop
  have hibp := integral_secondDeriv_sub_eq_boundaryPairing
    (f := neumannEigenfun j) (f' := deriv (neumannEigenfun j))
    (f'' := fun x ↦ -lam j * neumannEigenfun j x)
    (g := neumannEigenfun k) (g' := deriv (neumannEigenfun k))
    (g'' := fun x ↦ -lam k * neumannEigenfun k x)
    (fun x _ ↦ (hasDerivAt_neumannEigenfun j x).differentiableAt.hasDerivAt)
    (fun x _ ↦ hasDerivAt_deriv_neumannEigenfun j x)
    (fun x _ ↦ (hasDerivAt_neumannEigenfun k x).differentiableAt.hasDerivAt)
    (fun x _ ↦ hasDerivAt_deriv_neumannEigenfun k x) (hcont.intervalIntegrable (-1) 1)
  rw [boundaryPairing_eq_zero_of_neumann (deriv_neumannEigenfun_neg_one j)
    (deriv_neumannEigenfun_one j) (deriv_neumannEigenfun_neg_one k)
    (deriv_neumannEigenfun_one k)] at hibp
  have hf : (fun x : ℝ ↦ (-lam j * neumannEigenfun j x) * neumannEigenfun k x -
      neumannEigenfun j x * (-lam k * neumannEigenfun k x)) =
      fun x ↦ (lam k - lam j) * (neumannEigenfun j x * neumannEigenfun k x) := by funext x; ring
  rw [hf, intervalIntegral.integral_const_mul] at hibp
  have hne : lam k - lam j ≠ 0 := fun h0 ↦ by
    have heq := (sq_eq_sq₀ (by positivity) (by positivity)).mp
      (show ((k : ℝ) * Real.pi / 2) ^ 2 = ((j : ℝ) * Real.pi / 2) ^ 2 by
        dsimp only [lam] at h0; linarith)
    exact hjk (Nat.cast_injective (mul_right_cancel₀ Real.pi_pos.ne' (by linarith))).symm
  exact (mul_eq_zero.mp hibp).resolve_left hne

/-- Exact `L²([-1, 1])` squared norm of `neumannEigenfun k`: `2` if `k = 0`, `1` if `k ≥ 1`. -/
theorem integral_neumannEigenfun_sq (k : ℕ) :
    ∫ x in (-1 : ℝ)..1, (neumannEigenfun k x) ^ 2 = if k = 0 then 2 else 1 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [intervalIntegral.integral_const]; norm_num
  · simp only [hk0, ↓reduceIte]
    have hkpi : (k : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk0) Real.pi_pos.ne'
    have hcont : Continuous fun x : ℝ ↦ (neumannEigenfun k x) ^ 2 :=
      (continuous_neumannEigenfun k).pow 2
    by_cases hke : Even k
    · let F : ℝ → ℝ := fun x ↦ x / 2 + Real.sin ((k : ℝ) * Real.pi * x) / (2 * (k : ℝ) * Real.pi)
      have hF : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt F ((neumannEigenfun k x) ^ 2) x := fun x _ ↦ by
        have h : HasDerivAt F
            (1 / 2 + ((k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * x)) /
              (2 * (k : ℝ) * Real.pi)) x :=
          ((hasDerivAt_id x).div_const 2).add
            ((hasDerivAt_sin_mul ((k : ℝ) * Real.pi) x).div_const (2 * (k : ℝ) * Real.pi))
        have hval : 1 / 2 + ((k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * x)) /
            (2 * (k : ℝ) * Real.pi) = (neumannEigenfun k x) ^ 2 := by
          rw [neumannEigenfun_even hke]
          have hcos : Real.cos ((k : ℝ) * Real.pi * x) =
              2 * Real.cos ((k : ℝ) * Real.pi * x / 2) ^ 2 - 1 := by
            simpa [show 2 * ((k : ℝ) * Real.pi * x / 2) = (k : ℝ) * Real.pi * x by ring] using
              Real.cos_two_mul ((k : ℝ) * Real.pi * x / 2)
          rw [hcos]; field_simp [hkpi]; ring
        rwa [hval] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable (-1) 1)]
      simp only [F, mul_one, mul_neg, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero, zero_div,
        add_zero]; norm_num
    · let F : ℝ → ℝ := fun x ↦ x / 2 - Real.sin ((k : ℝ) * Real.pi * x) / (2 * (k : ℝ) * Real.pi)
      have hF : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt F ((neumannEigenfun k x) ^ 2) x := fun x _ ↦ by
        have h : HasDerivAt F
            (1 / 2 - ((k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * x)) /
              (2 * (k : ℝ) * Real.pi)) x :=
          ((hasDerivAt_id x).div_const 2).sub
            ((hasDerivAt_sin_mul ((k : ℝ) * Real.pi) x).div_const (2 * (k : ℝ) * Real.pi))
        have hval : 1 / 2 - ((k : ℝ) * Real.pi * Real.cos ((k : ℝ) * Real.pi * x)) /
            (2 * (k : ℝ) * Real.pi) = (neumannEigenfun k x) ^ 2 := by
          rw [neumannEigenfun_odd (Nat.not_even_iff_odd.mp hke)]
          have hcos : Real.cos ((k : ℝ) * Real.pi * x) =
              1 - 2 * Real.sin ((k : ℝ) * Real.pi * x / 2) ^ 2 := by
            have h1 := Real.cos_two_mul' ((k : ℝ) * Real.pi * x / 2)
            rw [show 2 * ((k : ℝ) * Real.pi * x / 2) = (k : ℝ) * Real.pi * x by ring] at h1
            linarith [Real.sin_sq_add_cos_sq ((k : ℝ) * Real.pi * x / 2)]
          rw [hcos]; field_simp [hkpi]; ring
        rwa [hval] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable (-1) 1)]
      simp only [F, mul_one, mul_neg, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero, zero_div,
        sub_zero]; norm_num

theorem integral_neumannEigenfun_sq_pos (k : ℕ) :
    0 < ∫ x in (-1 : ℝ)..1, (neumannEigenfun k x) ^ 2 := by
  rw [integral_neumannEigenfun_sq]; split_ifs <;> norm_num

/-- Canonical Dirichlet eigenfunction on `[-1, 1]`:
`ψ_k(x) = sin(kπx / 2)` for `k` even and `cos(kπx / 2)` for `k` odd. -/
def dirichletEigenfun (k : ℕ) (x : ℝ) : ℝ :=
  if Even k then Real.sin ((k : ℝ) * Real.pi * x / 2)
  else Real.cos ((k : ℝ) * Real.pi * x / 2)

lemma dirichletEigenfun_def (k : ℕ) (x : ℝ) :
    dirichletEigenfun k x =
      if Even k then Real.sin ((k : ℝ) * Real.pi * x / 2)
      else Real.cos ((k : ℝ) * Real.pi * x / 2) := rfl

@[simp, grind =]
lemma dirichletEigenfun_apply (k : ℕ) (x : ℝ) :
    dirichletEigenfun k x =
      if Even k then Real.sin ((k : ℝ) * Real.pi * x / 2)
      else Real.cos ((k : ℝ) * Real.pi * x / 2) := rfl

lemma dirichletEigenfun_even {k : ℕ} (hk : Even k) (x : ℝ) :
    dirichletEigenfun k x = Real.sin ((k : ℝ) * Real.pi * x / 2) := by simp [hk]

lemma dirichletEigenfun_odd {k : ℕ} (hk : Odd k) (x : ℝ) :
    dirichletEigenfun k x = Real.cos ((k : ℝ) * Real.pi * x / 2) := by
  simp [Nat.not_even_iff_odd.mpr hk]

lemma dirichletEigenfun_one (x : ℝ) : dirichletEigenfun 1 x = Real.cos (Real.pi * x / 2) := by simp
lemma dirichletEigenfun_two (x : ℝ) : dirichletEigenfun 2 x = Real.sin (Real.pi * x) := by
  have hev : Even (2 : ℕ) := even_two
  simp only [dirichletEigenfun_apply, hev, ↓reduceIte, Nat.cast_ofNat]; congr 1; ring

theorem hasDerivAt_dirichletEigenfun (k : ℕ) (x : ℝ) :
    HasDerivAt (dirichletEigenfun k)
      (if Even k then ((k : ℝ) * Real.pi / 2) * Real.cos ((k : ℝ) * Real.pi * x / 2)
      else -((k : ℝ) * Real.pi / 2) * Real.sin ((k : ℝ) * Real.pi * x / 2)) x := by
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte]
    exact (hasDerivAt_sin_mul_div_two ((k : ℝ) * Real.pi) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ dirichletEigenfun_even hk t)
  · simp only [hk, ↓reduceIte]
    exact (hasDerivAt_cos_mul_div_two ((k : ℝ) * Real.pi) x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ dirichletEigenfun_odd (Nat.not_even_iff_odd.mp hk) t)

theorem deriv_dirichletEigenfun (k : ℕ) (x : ℝ) :
    deriv (dirichletEigenfun k) x =
      if Even k then ((k : ℝ) * Real.pi / 2) * Real.cos ((k : ℝ) * Real.pi * x / 2)
      else -((k : ℝ) * Real.pi / 2) * Real.sin ((k : ℝ) * Real.pi * x / 2) :=
  (hasDerivAt_dirichletEigenfun k x).deriv

theorem hasDerivAt_deriv_dirichletEigenfun (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv (dirichletEigenfun k))
      (-(((k : ℝ) * Real.pi / 2) ^ 2) * dirichletEigenfun k x) x := by
  by_cases hk : Even k
  · have h := (hasDerivAt_cos_mul_div_two ((k : ℝ) * Real.pi) x).const_mul ((k : ℝ) * Real.pi / 2)
    rw [show ((k : ℝ) * Real.pi / 2) *
        (-((k : ℝ) * Real.pi / 2) * Real.sin ((k : ℝ) * Real.pi * x / 2)) =
        -(((k : ℝ) * Real.pi / 2) ^ 2) * dirichletEigenfun k x by
          rw [dirichletEigenfun_even hk]; ring] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      rw [deriv_dirichletEigenfun]; simp only [hk, ↓reduceIte])
  · have h := (hasDerivAt_sin_mul_div_two ((k : ℝ) * Real.pi) x).const_mul
      (-((k : ℝ) * Real.pi / 2))
    rw [show -((k : ℝ) * Real.pi / 2) *
        (((k : ℝ) * Real.pi / 2) * Real.cos ((k : ℝ) * Real.pi * x / 2)) =
        -(((k : ℝ) * Real.pi / 2) ^ 2) * dirichletEigenfun k x by
          rw [dirichletEigenfun_odd (Nat.not_even_iff_odd.mp hk)]; ring] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      rw [deriv_dirichletEigenfun]; simp only [hk, ↓reduceIte])

theorem deriv_deriv_dirichletEigenfun (k : ℕ) (x : ℝ) :
    deriv (deriv (dirichletEigenfun k)) x =
      -(((k : ℝ) * Real.pi / 2) ^ 2) * dirichletEigenfun k x :=
  (hasDerivAt_deriv_dirichletEigenfun k x).deriv

/-- Left Dirichlet boundary condition `ψ_k(-1) = 0`. -/
theorem dirichletEigenfun_neg_one (k : ℕ) : dirichletEigenfun k (-1) = 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [dirichletEigenfun_even ⟨m, rfl⟩, arg_even_neg_one, Real.sin_neg, Real.sin_nat_mul_pi,
      neg_zero]
  · rw [dirichletEigenfun_odd ⟨m, rfl⟩, arg_odd_neg_one, Real.cos_neg, Real.cos_add_nat_mul_pi,
      Real.cos_pi_div_two, mul_zero]

/-- Right Dirichlet boundary condition `ψ_k(1) = 0`. -/
theorem dirichletEigenfun_at_one (k : ℕ) : dirichletEigenfun k 1 = 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [dirichletEigenfun_even ⟨m, rfl⟩, arg_even_one, Real.sin_nat_mul_pi]
  · rw [dirichletEigenfun_odd ⟨m, rfl⟩, arg_odd_one, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two,
      mul_zero]

/-- Periodic cosine eigenfunction `cos(kπx)` satisfies `φ'' = -(kπ)^2 φ` and periodic BCs. -/
theorem periodicCos_eigenfun (k : ℕ) :
    (∀ x : ℝ, deriv (deriv (fun t ↦ Real.cos ((k : ℝ) * Real.pi * t))) x =
        -(((k : ℝ) * Real.pi) ^ 2) * Real.cos ((k : ℝ) * Real.pi * x)) ∧
      Real.cos ((k : ℝ) * Real.pi * (-1)) = Real.cos ((k : ℝ) * Real.pi * 1) ∧
      deriv (fun t ↦ Real.cos ((k : ℝ) * Real.pi * t)) (-1) =
        deriv (fun t ↦ Real.cos ((k : ℝ) * Real.pi * t)) 1 := by
  have hfn : deriv (fun t ↦ Real.cos ((k : ℝ) * Real.pi * t)) =
      fun t ↦ -((k : ℝ) * Real.pi) * Real.sin ((k : ℝ) * Real.pi * t) :=
    funext fun t ↦ (hasDerivAt_cos_mul ((k : ℝ) * Real.pi) t).deriv
  refine ⟨fun x ↦ ?_, by simp [mul_neg, Real.cos_neg], by
    rw [hfn]; simp [mul_neg, Real.sin_neg, Real.sin_nat_mul_pi]⟩
  rw [hfn]; simpa [sq, mul_assoc, neg_mul] using
    ((hasDerivAt_sin_mul ((k : ℝ) * Real.pi) x).const_mul (-((k : ℝ) * Real.pi))).deriv

/-- Periodic sine eigenfunction `sin(kπx)` satisfies `φ'' = -(kπ)^2 φ` and periodic BCs. -/
theorem periodicSin_eigenfun (k : ℕ) :
    (∀ x : ℝ, deriv (deriv (fun t ↦ Real.sin ((k : ℝ) * Real.pi * t))) x =
        -(((k : ℝ) * Real.pi) ^ 2) * Real.sin ((k : ℝ) * Real.pi * x)) ∧
      Real.sin ((k : ℝ) * Real.pi * (-1)) = Real.sin ((k : ℝ) * Real.pi * 1) ∧
      deriv (fun t ↦ Real.sin ((k : ℝ) * Real.pi * t)) (-1) =
        deriv (fun t ↦ Real.sin ((k : ℝ) * Real.pi * t)) 1 := by
  have hfn : deriv (fun t ↦ Real.sin ((k : ℝ) * Real.pi * t)) =
      fun t ↦ ((k : ℝ) * Real.pi) * Real.cos ((k : ℝ) * Real.pi * t) :=
    funext fun t ↦ (hasDerivAt_sin_mul ((k : ℝ) * Real.pi) t).deriv
  refine ⟨fun x ↦ ?_, by simp [mul_neg, Real.sin_neg, Real.sin_nat_mul_pi], by
    rw [hfn]; simp [mul_neg, Real.cos_neg]⟩
  rw [hfn]; simpa [sq, mul_assoc, mul_neg, neg_mul] using
    ((hasDerivAt_cos_mul ((k : ℝ) * Real.pi) x).const_mul ((k : ℝ) * Real.pi)).deriv

/-- The periodic eigenmap `x ↦ (cos(πx), sin(πx))` maps `[-1, 1]` onto the unit circle. -/
theorem image_periodicEigenmap_Icc :
    (fun x : ℝ ↦ (Real.cos (Real.pi * x), Real.sin (Real.pi * x))) '' Set.Icc (-1 : ℝ) 1 =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = 1} := by
  ext ⟨u, v⟩; simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨x, _, rfl, rfl⟩; exact Real.cos_sq_add_sin_sq (Real.pi * x)
  · intro huv
    have huL : -1 ≤ u := by nlinarith [sq_nonneg v]
    have huR : u ≤ 1 := by nlinarith [sq_nonneg v]
    have hpi := Real.pi_pos
    have h0 : 0 ≤ Real.arccos u / Real.pi := div_nonneg (Real.arccos_nonneg u) hpi.le
    have h1 : Real.arccos u / Real.pi ≤ 1 := (div_le_one hpi).mpr (Real.arccos_le_pi u)
    by_cases hv : 0 ≤ v
    · refine ⟨Real.arccos u / Real.pi, ⟨by linarith, h1⟩,
        by rw [mul_div_cancel₀ _ hpi.ne', Real.cos_arccos huL huR],
        by rw [mul_div_cancel₀ _ hpi.ne', Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith,
          Real.sqrt_sq hv]⟩
    · push Not at hv
      refine ⟨-(Real.arccos u / Real.pi), ⟨by linarith, by linarith⟩,
        by rw [mul_neg, Real.cos_neg, mul_div_cancel₀ _ hpi.ne', Real.cos_arccos huL huR],
        by rw [mul_neg, Real.sin_neg, mul_div_cancel₀ _ hpi.ne', Real.sin_arccos,
          show 1 - u ^ 2 = (-v) ^ 2 by linarith, Real.sqrt_sq (by linarith), neg_neg]⟩

/-- Exact parabolic identity `φ_2(x) = 1 - 2 φ_1(x)^2` for the first two non-constant Neumann
eigenfunctions. -/
theorem neumannEigenfun_two_eq (x : ℝ) :
    neumannEigenfun 2 x = 1 - 2 * (neumannEigenfun 1 x) ^ 2 := by
  rw [neumannEigenfun_two, neumannEigenfun_one]
  have h1 := Real.cos_two_mul' (Real.pi * x / 2)
  rw [show 2 * (Real.pi * x / 2) = Real.pi * x by ring] at h1
  linarith [Real.sin_sq_add_cos_sq (Real.pi * x / 2)]

/-- Erratum witness: at `x = 1/3`, `φ_1(1/3) = 1/2` and `φ_2(1/3) = 1/2 ≠ 0 = 1 - 4 φ_1(1/3)^2`,
showing the prose coefficient `1 - 4y^2` is a typo for `1 - 2y^2`. -/
theorem erratum_neumann_parabola_coeff :
    neumannEigenfun 2 (1 / 3) ≠ 1 - 4 * (neumannEigenfun 1 (1 / 3)) ^ 2 := by
  rw [neumannEigenfun_two_eq, neumannEigenfun_one,
    show Real.pi * (1 / 3 : ℝ) / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]; norm_num

/-! ### 3. Robin Eigenvalue Equations and Converse ODE Classifications -/

private lemma differentiable_deriv_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by norm_num)

private lemma exists_nat_of_sin_eq_zero {lam : ℝ} (hlam : 0 < lam) (hsin : Real.sin lam = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ lam = (n : ℝ) * Real.pi := by
  obtain ⟨z, hz⟩ := Real.sin_eq_zero_iff.mp hsin
  have hzpos : 0 < z := by
    by_contra hle; push Not at hle
    have : (z : ℝ) * Real.pi ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) Real.pi_pos.le
    linarith
  lift z to ℕ using hzpos.le; push_cast at hz; exact ⟨z, by omega, hz.symm⟩

private lemma exists_nat_of_cos_eq_zero {lam : ℝ} (hlam : 0 < lam) (hcos : Real.cos lam = 0) :
    ∃ n : ℕ, lam = ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2 := by
  obtain ⟨m, _, hm⟩ := exists_nat_of_sin_eq_zero (by linarith : 0 < 2 * lam)
    (by rw [Real.sin_two_mul, hcos]; ring)
  rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exfalso; have hlam' : lam = (n : ℝ) * Real.pi := by push_cast at hm; linarith
    have : Real.cos lam = (-1 : ℝ) ^ n := by rw [hlam', Real.cos_nat_mul_pi]
    exact pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0) (by linarith)
  · exact ⟨n, by push_cast at hm ⊢; linarith⟩

private lemma sin_cos_mode_dichotomy {lam A B : ℝ} (hlam : 0 < lam) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hAsin : A * Real.sin lam = 0) (hBcos : B * Real.cos lam = 0) :
    (∃ n : ℕ, lam = ((2 * n : ℕ) : ℝ) * Real.pi / 2 ∧ B = 0 ∧ A ≠ 0) ∨
    (∃ n : ℕ, lam = ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2 ∧ A = 0 ∧ B ≠ 0) := by
  rcases hAB with hA | hB
  · obtain ⟨n, _, hn⟩ := exists_nat_of_sin_eq_zero hlam ((mul_eq_zero.mp hAsin).resolve_left hA)
    have hB0 : B = 0 := (mul_eq_zero.mp hBcos).resolve_right (by
      rw [hn, Real.cos_nat_mul_pi]; exact pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))
    exact Or.inl ⟨n, by push_cast; linarith, hB0, hA⟩
  · obtain ⟨n, hn⟩ := exists_nat_of_cos_eq_zero hlam ((mul_eq_zero.mp hBcos).resolve_left hB)
    have hA0 : A = 0 := (mul_eq_zero.mp hAsin).resolve_right (by
      rw [hn, show ((2 * n + 1 : ℕ) : ℝ) * Real.pi / 2 = Real.pi / 2 + (n : ℝ) * Real.pi by
        push_cast; ring, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
      exact pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))
    exact Or.inr ⟨n, hn, hA0, hB⟩

/-- Complex exponential Robin eigenvalue equation on `[-1, 1]`: for `a, b, λ ∈ ℝ` with `λ ≠ 0`,
nontrivial solutions `(A, B) ≠ (0, 0)` of the Robin boundary system satisfy
`exp(4 i λ) = ((a - i λ)(b + i λ)) / ((a + i λ)(b - i λ))`. -/
theorem robin_exp_eigenvalue_eq {a b lam : ℝ} {A B : ℂ} (hlam : lam ≠ 0)
    (hAB : (A, B) ≠ (0, 0))
    (hL : Complex.I * lam * (A - B * Complex.exp (2 * Complex.I * lam)) =
      a * (A + B * Complex.exp (2 * Complex.I * lam)))
    (hR : Complex.I * lam * (A - B * Complex.exp (-2 * Complex.I * lam)) =
      b * (A + B * Complex.exp (-2 * Complex.I * lam))) :
    Complex.exp (4 * Complex.I * lam) =
      ((a - Complex.I * lam) * (b + Complex.I * lam)) /
        ((a + Complex.I * lam) * (b - Complex.I * lam)) := by
  have ha : (a : ℂ) + Complex.I * lam ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp [hlam] at him
  have hb : (b : ℂ) - Complex.I * lam ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp [hlam] at him
  have h1 : -(a - Complex.I * lam) * A =
    (a + Complex.I * lam) * B * Complex.exp (2 * Complex.I * lam) := by
    linear_combination hL
  have h2 : -(b - Complex.I * lam) * A =
    (b + Complex.I * lam) * B * Complex.exp (-2 * Complex.I * lam) := by
    linear_combination hR
  have hB : B ≠ 0 := fun hB0 ↦ hAB (Prod.ext (by
    rw [hB0, mul_zero, zero_mul, neg_mul, neg_eq_zero,
      mul_eq_zero] at h2; exact h2.resolve_left hb) hB0)
  have hcross : ((a +
    Complex.I * lam) * (b - Complex.I * lam)) * Complex.exp (2 * Complex.I * lam) =
      ((a - Complex.I * lam) * (b + Complex.I * lam)) * Complex.exp (-2 * Complex.I * lam) := by
    have h12 : (a +
      Complex.I * lam) * (b - Complex.I * lam) * B * Complex.exp (2 * Complex.I * lam) =
        (a - Complex.I * lam) * (b + Complex.I * lam) * B * Complex.exp (-2 * Complex.I * lam) := by
      calc _ = (b - Complex.I * lam) * (-(a - Complex.I * lam) * A) := by rw [h1]; ring
        _ = (a - Complex.I * lam) * (-(b - Complex.I * lam) * A) := by ring
        _ = _ := by rw [h2]; ring
    exact mul_right_cancel₀ hB (by linear_combination h12)
  have hexp : Complex.exp (2 * Complex.I * lam) * Complex.exp (2 * Complex.I * lam) =
      Complex.exp (4 * Complex.I * lam) := by rw [← Complex.exp_add]; congr 1; ring
  have hexp1 : Complex.exp (-2 * Complex.I * lam) * Complex.exp (2 * Complex.I * lam) = 1 := by
    rw [← Complex.exp_add, show -2 * Complex.I * lam + 2 * Complex.I * lam =
      0 by ring, Complex.exp_zero]
  have hmul : ((a + Complex.I * lam) * (b - Complex.I * lam)) * Complex.exp (4 * Complex.I * lam) =
      (a - Complex.I * lam) * (b + Complex.I * lam) := by
    calc _ = (((a + Complex.I * lam) * (b - Complex.I * lam)) * Complex.exp (2 * Complex.I * lam)) *
          Complex.exp (2 * Complex.I * lam) := by rw [← hexp]; ring
      _ = ((a - Complex.I * lam) * (b + Complex.I * lam)) *
          (Complex.exp (-2 * Complex.I * lam) * Complex.exp (2 * Complex.I * lam)) := by
            rw [hcross]; ring
      _ = _ := by rw [hexp1, mul_one]
  exact eq_div_of_mul_eq (mul_ne_zero ha hb) (by linear_combination hmul)

private lemma constOn_Icc_of_deriv_eq_zero {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, deriv g x = 0) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, g x = g (-1) :=
  fun _ hx ↦ Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (-1 : ℝ) 1) hg.differentiableOn
    (fun y hy ↦ by
      rw [(hg y).fderivWithin (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) y hy)]
      ext; simp [hderiv y hy])
    hx ⟨by norm_num, by norm_num⟩

private lemma ode_neg_solution_on_Icc {f : ℝ → ℝ} {lam : ℝ} (hf : ContDiff ℝ 2 f) (hlam : lam ≠ 0)
    (hode : ∀ x ∈ Set.Icc (-1 : ℝ) 1, deriv (deriv f) x = -(lam ^ 2) * f x) :
    ∃ A B : ℝ,
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = A * Real.cos (lam * x) + B * Real.sin (lam * x)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        deriv f x = lam * (-A * Real.sin (lam * x) + B * Real.cos (lam * x))) := by
  have hd1 := hf.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hd2 := differentiable_deriv_of_contDiff2 hf
  let u : ℝ → ℝ := fun x ↦ f x * Real.cos (lam * x) - lam⁻¹ * deriv f x * Real.sin (lam * x)
  let v : ℝ → ℝ := fun x ↦ f x * Real.sin (lam * x) + lam⁻¹ * deriv f x * Real.cos (lam * x)
  have hu : ∀ x ∈ Set.Icc (-1 : ℝ) 1, u x = u (-1) := constOn_Icc_of_deriv_eq_zero
    (fun x ↦ (((hd1 x).hasDerivAt.mul (hasDerivAt_cos_mul lam x)).sub
      (((hd2 x).hasDerivAt.const_mul lam⁻¹).mul (hasDerivAt_sin_mul lam x))).differentiableAt)
    fun x hx ↦ by
      have h := (((hd1 x).hasDerivAt.mul (hasDerivAt_cos_mul lam x)).sub
        (((hd2 x).hasDerivAt.const_mul lam⁻¹).mul (hasDerivAt_sin_mul lam x))).deriv
      rw [hode x hx] at h; convert h using 1; field_simp [hlam]; ring
  have hv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, v x = v (-1) := constOn_Icc_of_deriv_eq_zero
    (fun x ↦ (((hd1 x).hasDerivAt.mul (hasDerivAt_sin_mul lam x)).add
      (((hd2 x).hasDerivAt.const_mul lam⁻¹).mul (hasDerivAt_cos_mul lam x))).differentiableAt)
    fun x hx ↦ by
      have h := (((hd1 x).hasDerivAt.mul (hasDerivAt_sin_mul lam x)).add
        (((hd2 x).hasDerivAt.const_mul lam⁻¹).mul (hasDerivAt_cos_mul lam x))).deriv
      rw [hode x hx] at h; convert h using 1; field_simp [hlam]; ring
  refine ⟨u (-1), v (-1), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hsc := Real.sin_sq_add_cos_sq (lam * x); have h1 := hu x hx; have h2 := hv x hx
    calc f x = f x * (Real.sin (lam * x) ^ 2 + Real.cos (lam * x) ^ 2) := by rw [hsc, mul_one]
      _ = u x * Real.cos (lam * x) + v x * Real.sin (lam * x) := by dsimp only [u, v]; ring
      _ = u (-1) * Real.cos (lam * x) + v (-1) * Real.sin (lam * x) := by rw [h1, h2]
  · have hsc := Real.sin_sq_add_cos_sq (lam * x); have h1 := hu x hx; have h2 := hv x hx
    have hinv : deriv f x = lam * (lam⁻¹ * deriv f x) := by field_simp [hlam]
    calc deriv f x = lam * ((lam⁻¹ * deriv f x) *
          (Real.sin (lam * x) ^ 2 + Real.cos (lam * x) ^ 2)) := by rw [hsc, mul_one, ← hinv]
      _ = lam * (-u x * Real.sin (lam * x) + v x * Real.cos (lam * x)) := by dsimp only [u, v]; ring
      _ = lam * (-u (-1) * Real.sin (lam * x) + v (-1) * Real.cos (lam * x)) := by rw [h1, h2]

private lemma ode_spectral_dichotomy {f : ℝ → ℝ} {μ : ℝ} (hf : ContDiff ℝ 2 f)
    (hode : ∀ x ∈ Set.Icc (-1 : ℝ) 1, deriv (deriv f) x = μ * f x)
    (hbc : deriv f 1 * f 1 - deriv f (-1) * f (-1) = 0)
    (hne : ∃ x ∈ Set.Icc (-1 : ℝ) 1, f x ≠ 0) :
    (μ = 0 ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = f (-1) + deriv f (-1) * (x + 1)) ∨
    (∃ lam : ℝ, 0 < lam ∧ μ = -(lam ^ 2) ∧ ∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = A * Real.cos (lam * x) + B * Real.sin (lam * x)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        deriv f x = lam * (-A * Real.sin (lam * x) + B * Real.cos (lam * x)))) := by
  have hd1 := hf.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hd2 := differentiable_deriv_of_contDiff2 hf
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · right; set lam : ℝ := Real.sqrt (-μ)
    have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by linarith)
    have hlam_sq : lam ^ 2 = -μ := Real.sq_sqrt (by linarith)
    obtain ⟨A, B, hf_eq, hdf_eq⟩ := ode_neg_solution_on_Icc hf hlam_pos.ne' fun x hx ↦ by
      rw [hode x hx, hlam_sq]; ring
    have hAB : A ≠ 0 ∨ B ≠ 0 := by
      by_contra hall; push Not at hall; obtain ⟨x₀, hx₀, hfx₀⟩ := hne
      apply hfx₀; rw [hf_eq x₀ hx₀, hall.1, hall.2]; ring
    exact ⟨lam, hlam_pos, by linarith, A, B, hAB, hf_eq, hdf_eq⟩
  · left
    have h' := constOn_Icc_of_deriv_eq_zero hd2 fun x hx ↦ by simpa using hode x hx
    have hg := constOn_Icc_of_deriv_eq_zero (g := fun t ↦ f t - deriv f (-1) * t)
      (fun x ↦ ((hd1 x).hasDerivAt.sub
        ((hasDerivAt_id x).const_mul (deriv f (-1)))).differentiableAt)
      fun x hx ↦ ((hd1 x).hasDerivAt.sub ((hasDerivAt_id x).const_mul (deriv f (-1)))).deriv.trans
        (by rw [h' x hx]; ring)
    exact ⟨rfl, fun x hx ↦ by linarith [hg x hx]⟩
  · exfalso
    have hint : Continuous fun x : ℝ ↦ μ * f x ^ 2 + deriv f x ^ 2 := by
      have := hd1.continuous; have := hd2.continuous; fun_prop
    have h0 : ∫ x in (-1 : ℝ)..1, (μ * f x ^ 2 + deriv f x ^ 2) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ deriv f t * f t)
        (fun x hx ↦ by
          rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
          have h := (hd2 x).hasDerivAt.mul (hd1 x).hasDerivAt
          rw [hode x hx] at h; convert h using 1; ring)
        (hint.intervalIntegrable (-1) 1), hbc]
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ by positivity)
        hint.integrableOn_Ioc, Measure.restrict_congr_set Ioc_ae_eq_Icc] at h0
    have heq := MeasureTheory.Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (-1 : ℝ) ≠ 1)
      h0 hint.continuousOn continuousOn_const
    obtain ⟨x₀, hx₀, hfx₀⟩ := hne
    have hsum : μ * f x₀ ^ 2 + deriv f x₀ ^ 2 = 0 := heq hx₀
    have hsq : f x₀ ^ 2 ≤ 0 := by nlinarith [sq_nonneg (deriv f x₀)]
    exact hfx₀ (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg (f x₀))))

/-- Real trigonometric Robin eigenvalue equation on `[-1, 1]`: for any nontrivial `C^2` solution of
`f'' = -λ^2 f` satisfying `f'(-1) = a f(-1)` and `f'(1) = b f(1)`,
`(λ^2 + a b) sin(2λ) = (a - b) λ cos(2λ)`. -/
theorem robin_trig_eigenvalue_eq {a b lam : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hode : ∀ x ∈ Set.Icc (-1 : ℝ) 1, deriv (deriv f) x = -(lam ^ 2) * f x)
    (hL : deriv f (-1) = a * f (-1)) (hR : deriv f 1 = b * f 1)
    (hne : ∃ x ∈ Set.Icc (-1 : ℝ) 1, f x ≠ 0) :
    (lam ^ 2 + a * b) * Real.sin (2 * lam) = (a - b) * lam * Real.cos (2 * lam) := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  obtain ⟨A, B, hf_eq, hdf_eq⟩ := ode_neg_solution_on_Icc hf hlam hode
  have hxL : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hxR : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra hall; push Not at hall; obtain ⟨x₀, hx₀, hfx₀⟩ := hne
    apply hfx₀; rw [hf_eq x₀ hx₀, hall.1, hall.2]; ring
  have h1 : lam * (A * Real.sin lam + B * Real.cos lam) =
    a * (A * Real.cos lam - B * Real.sin lam) := by
    have hL' := hL; rw [hdf_eq (-1) hxL, hf_eq (-1) hxL] at hL'
    simpa [mul_neg, Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using hL'
  have h2 : lam * (-A * Real.sin lam + B * Real.cos lam) =
    b * (A * Real.cos lam + B * Real.sin lam) := by
    have hR' := hR; rw [hdf_eq 1 hxR, hf_eq 1 hxR] at hR'; simpa [mul_one] using hR'
  have hdetA : A * ((lam ^ 2 + a * b) * Real.sin (2 * lam) - (a - b) * lam * Real.cos (2 * lam)) =
    0 := by
    rw [Real.sin_two_mul lam, Real.cos_two_mul' lam]
    linear_combination (lam * Real.cos lam - b * Real.sin lam) * h1 -
      (lam * Real.cos lam + a * Real.sin lam) * h2
  have hdetB : B * ((lam ^ 2 + a * b) * Real.sin (2 * lam) - (a - b) * lam * Real.cos (2 * lam)) =
    0 := by
    rw [Real.sin_two_mul lam, Real.cos_two_mul' lam]
    linear_combination (lam * Real.sin lam + b * Real.cos lam) * h1 +
      (lam * Real.sin lam - a * Real.cos lam) * h2
  have hdet : (lam ^ 2 + a * b) * Real.sin (2 * lam) - (a - b) * lam * Real.cos (2 * lam) = 0 := by
    rcases hAB with hA | hB
    · exact (mul_eq_zero.mp hdetA).resolve_left hA
    · exact (mul_eq_zero.mp hdetB).resolve_left hB
  linarith

/-- Converse ODE classification for the Neumann Laplacian on `[-1, 1]`: every nontrivial `C^2`
eigenfunction of `d²/dx²` with `f'(-1) = f'(1) = 0` is a nonzero scalar multiple of
`neumannEigenfun k` with eigenvalue `-(kπ / 2)^2` for some `k : ℕ`. -/
theorem neumannEigenfun_classification_of_ode {f : ℝ → ℝ} {μ : ℝ} (hf : ContDiff ℝ 2 f)
    (hode : ∀ x ∈ Set.Icc (-1 : ℝ) 1, deriv (deriv f) x = μ * f x)
    (hL : deriv f (-1) = 0) (hR : deriv f 1 = 0)
    (hne : ∃ x ∈ Set.Icc (-1 : ℝ) 1, f x ≠ 0) :
    ∃ k : ℕ, μ = -((k : ℝ) * Real.pi / 2) ^ 2 ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = c * neumannEigenfun k x := by
  have hxL : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hxR : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases ode_spectral_dichotomy hf hode (by simp [hL, hR]) hne with
    ⟨rfl, hlin⟩ | ⟨lam, hlam, rfl, A, B, hAB, hf_eq, hdf_eq⟩
  · obtain ⟨x₀, hx₀, hfx₀⟩ := hne
    have hconst : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = f (-1) := fun x hx ↦ by rw [hlin x hx, hL]; ring
    refine ⟨0, by simp, f (-1), fun h0 ↦ hfx₀ ((hconst x₀ hx₀).trans h0), fun x hx ↦ ?_⟩
    rw [hconst x hx, neumannEigenfun_zero, mul_one]
  · have h1 : A * Real.sin lam + B * Real.cos lam = 0 := by
      have hL' := hL; rw [hdf_eq (-1) hxL] at hL'
      simp only [mul_neg, mul_one, Real.sin_neg, Real.cos_neg, neg_mul, neg_neg,
        mul_eq_zero, hlam.ne', false_or] at hL'; exact hL'
    have h2 : -A * Real.sin lam + B * Real.cos lam = 0 := by
      have hR' := hR; rw [hdf_eq 1 hxR] at hR'
      simp only [mul_one, mul_eq_zero, hlam.ne', false_or] at hR'; exact hR'
    rcases sin_cos_mode_dichotomy hlam hAB (by linarith) (by linarith) with
      ⟨n, hn, hB0, hA⟩ | ⟨n, hn, hA0, hB⟩
    · refine ⟨2 * n, by nlinarith [hn], A, hA, fun x hx ↦ ?_⟩
      rw [hf_eq x hx, hB0, zero_mul, add_zero, neumannEigenfun_even ⟨n, by ring⟩, hn]
      congr 1; push_cast; ring
    · refine ⟨2 * n + 1, by nlinarith [hn], B, hB, fun x hx ↦ ?_⟩
      rw [hf_eq x hx, hA0, zero_mul, zero_add, neumannEigenfun_odd ⟨n, rfl⟩, hn]
      congr 1; push_cast; ring

/-- Converse ODE classification for the Dirichlet Laplacian on `[-1, 1]`: every nontrivial `C^2`
eigenfunction of `d²/dx²` with `f(-1) = f(1) = 0` is a nonzero scalar multiple of
`dirichletEigenfun k` with eigenvalue `-(kπ / 2)^2` for some `k ≥ 1`. -/
theorem dirichletEigenfun_classification_of_ode {f : ℝ → ℝ} {μ : ℝ} (hf : ContDiff ℝ 2 f)
    (hode : ∀ x ∈ Set.Icc (-1 : ℝ) 1, deriv (deriv f) x = μ * f x)
    (hL : f (-1) = 0) (hR : f 1 = 0) (hne : ∃ x ∈ Set.Icc (-1 : ℝ) 1, f x ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ μ = -((k : ℝ) * Real.pi / 2) ^ 2 ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = c * dirichletEigenfun k x := by
  have hxL : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hxR : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases ode_spectral_dichotomy hf hode (by simp [hL, hR]) hne with
    ⟨rfl, hlin⟩ | ⟨lam, hlam, rfl, A, B, hAB, hf_eq, _⟩
  · exfalso; have h1 := hlin 1 hxR; rw [hL, hR] at h1
    have hd0 : deriv f (-1) = 0 := by linarith
    obtain ⟨x₀, hx₀, hfx₀⟩ := hne; apply hfx₀; rw [hlin x₀ hx₀, hL, hd0]; ring
  · have h1 : A * Real.cos lam - B * Real.sin lam = 0 := by
      have hL' := hL; rw [hf_eq (-1) hxL] at hL'
      simpa [mul_neg, Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using hL'
    have h2 : A * Real.cos lam + B * Real.sin lam = 0 := by
      have hR' := hR; rw [hf_eq 1 hxR] at hR'; simpa [mul_one] using hR'
    rcases sin_cos_mode_dichotomy hlam hAB.symm (by linarith) (by linarith) with
      ⟨n, hn, hA0, hB⟩ | ⟨n, hn, hB0, hA⟩
    · have hn1 : 1 ≤ n := by by_contra h0; push Not at h0; interval_cases n; simp at hn; linarith
      refine ⟨2 * n, by omega, by nlinarith [hn], B, hB, fun x hx ↦ ?_⟩
      rw [hf_eq x hx, hA0, zero_mul, zero_add, dirichletEigenfun_even ⟨n, by ring⟩, hn]
      congr 1; push_cast; ring
    · refine ⟨2 * n + 1, by omega, by nlinarith [hn], A, hA, fun x hx ↦ ?_⟩
      rw [hf_eq x hx, hB0, zero_mul, add_zero, dirichletEigenfun_odd ⟨n, rfl⟩, hn]
      congr 1; push_cast; ring

/-- Converse ODE classification for the periodic Laplacian on `[-1, 1]`: every nontrivial `C^2`
eigenfunction of `d²/dx²` with `f(-1) = f(1)` and `f'(-1) = f'(1)` lies in
`span{cos(kπx), sin(kπx)}` with eigenvalue `-(kπ)^2` for some `k : ℕ`. -/
theorem periodicEigenfun_classification_of_ode {f : ℝ → ℝ} {μ : ℝ} (hf : ContDiff ℝ 2 f)
    (hode : ∀ x ∈ Set.Icc (-1 : ℝ) 1, deriv (deriv f) x = μ * f x)
    (hL : f (-1) = f 1) (hR : deriv f (-1) = deriv f 1)
    (hne : ∃ x ∈ Set.Icc (-1 : ℝ) 1, f x ≠ 0) :
    ∃ k : ℕ, μ = -((k : ℝ) * Real.pi) ^ 2 ∧
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          f x = a * Real.cos ((k : ℝ) * Real.pi * x) + b * Real.sin ((k : ℝ) * Real.pi * x) := by
  have hxL : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hxR : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases ode_spectral_dichotomy hf hode (by rw [hL, hR]; ring) hne with
    ⟨rfl, hlin⟩ | ⟨lam, hlam, rfl, A, B, hAB, hf_eq, hdf_eq⟩
  · have h1 := hlin 1 hxR; rw [← hL] at h1
    have hd0 : deriv f (-1) = 0 := by linarith
    have hconst : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = f (-1) := fun x hx ↦ by rw [hlin x hx, hd0]; ring
    obtain ⟨x₀, hx₀, hfx₀⟩ := hne
    refine ⟨0, by simp, f (-1), 0, Or.inl (fun h0 ↦ hfx₀ ((hconst x₀ hx₀).trans h0)), fun x hx ↦ ?_⟩
    rw [hconst x hx]; simp
  · have hBsin : B * Real.sin lam = 0 := by
      have hL' := hL; rw [hf_eq (-1) hxL, hf_eq 1 hxR] at hL'
      simp only [mul_neg, mul_one, Real.cos_neg, Real.sin_neg] at hL'; linarith
    have hAsin : A * Real.sin lam = 0 := by
      have hR' := hR; rw [hdf_eq (-1) hxL, hdf_eq 1 hxR] at hR'
      simp only [mul_neg, mul_one, Real.cos_neg, Real.sin_neg] at hR'
      have : lam * (2 * A * Real.sin lam) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hlam.ne'; linarith
    have hsin0 : Real.sin lam = 0 := by
      rcases hAB with hA | hB
      · exact (mul_eq_zero.mp hAsin).resolve_left hA
      · exact (mul_eq_zero.mp hBsin).resolve_left hB
    obtain ⟨n, _, hn⟩ := exists_nat_of_sin_eq_zero hlam hsin0
    refine ⟨n, by nlinarith [hn], A, B, hAB, fun x hx ↦ ?_⟩
    rw [hf_eq x hx, hn]

end IntervalEigenfunctions

end Papers.arxiv_2406_19510

end
