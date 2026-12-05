/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Borichev, Karine Fouchet, Rachid
   Zarouf, "On the Fourier coefficients of powers of a finite Blaschke product",
   arXiv:2401.17520 (v1), https://arxiv.org/abs/2401.17520. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2401_17520.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.Coprime.Basic

/-!
# Low-Degree Blaschke Products with Maximal Critical Orders $N = 3, 5, 7$

Establishes the exact maximal critical order `blaschkeMaxOrder` for the low-degree Blaschke
product constructions of Section 2 and Sections 5.2–5.3:

* Every degree-$1$ Blaschke product with a single nonzero root $a \in \mathbb{D} \setminus \{0\}$
  satisfies `blaschkeMaxOrder ![a] = 3`.
* Two degree-$2$ families (`example1Zeros` with conjugate-pair zeros of equal modulus, and
  `example2Zeros` with real zeros on a diameter) satisfy `blaschkeMaxOrder σ = 5`, with explicit
  witnesses $w = 2 + \mathrm{i}$ and $(w_1, w_2) = (1/2, (1 + \sqrt{13})/4)$.
* A degree-$4$ conjugate-symmetric family (`example3Zeros`) satisfies `blaschkeMaxOrder σ = 7`,
  with explicit witness $(w_1, w_2) = (1 + (2/\sqrt{3})\mathrm{i}, 2 + (1/\sqrt{3})\mathrm{i})$.

## Main declarations

* `Papers.arxiv_2401_17520.blaschkeMaxOrder_singleton_eq_three`: maximal critical order $3$ for
  every nontrivial degree-$1$ Blaschke product.
* `Papers.arxiv_2401_17520.example1Zeros`, `Papers.arxiv_2401_17520.example1Zeros_def`,
  `Papers.arxiv_2401_17520.example1Zeros_mem_ball_and_ne_zero`,
  `Papers.arxiv_2401_17520.blaschkeMaxOrder_example1_eq_five`,
  `Papers.arxiv_2401_17520.example1_witness_satisfies`: Example 1 ($N = 5$, degree $2$).
* `Papers.arxiv_2401_17520.example2Zeros`, `Papers.arxiv_2401_17520.example2Zeros_def`,
  `Papers.arxiv_2401_17520.example2Zeros_mem_ball_and_ne_zero`,
  `Papers.arxiv_2401_17520.blaschkeMaxOrder_example2_eq_five`,
  `Papers.arxiv_2401_17520.example2_witness_satisfies`: Example 2 ($N = 5$, degree $2$).
* `Papers.arxiv_2401_17520.example3Zeros`, `Papers.arxiv_2401_17520.example3Zeros_def`,
  `Papers.arxiv_2401_17520.example3Zeros_mem_ball_and_ne_zero`,
  `Papers.arxiv_2401_17520.blaschkeMaxOrder_example3_eq_seven`,
  `Papers.arxiv_2401_17520.example3_witness_satisfies`: Example 3 ($N = 7$, degree $4$).

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (Theorem 2(1)): `blaschkeMaxOrder_singleton_eq_three`.
- Section 5.2.1 (Example 1, $N = 5$, degree $2$): `example1Zeros`,
  `example1Zeros_mem_ball_and_ne_zero`, `blaschkeMaxOrder_example1_eq_five`,
  `example1_witness_satisfies`.
- Section 5.2.2 (Example 2, $N = 5$, degree $2$): `example2Zeros`,
  `example2Zeros_mem_ball_and_ne_zero`, `blaschkeMaxOrder_example2_eq_five`,
  `example2_witness_satisfies`.
- Section 5.3 (case $N = 7$, degree $4$): `example3Zeros`, `example3Zeros_mem_ball_and_ne_zero`,
  `blaschkeMaxOrder_example3_eq_seven`, `example3_witness_satisfies`.
-/

@[expose] public section

noncomputable section

open Filter Metric Polynomial Set Topology
open scoped ComplexConjugate Real

namespace Papers.arxiv_2401_17520

/-! ### Section 1: Case $N = 3$, Degree $1$ -/

private lemma blaschkeMaxOrder_singleton_ofReal_eq_three {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    blaschkeMaxOrder ![(r : ℂ)] = 3 := by
  have hσ : ∀ j : Fin 1, ![(r : ℂ)] j ∈ ball (0 : ℂ) 1 := fun j ↦ by
    fin_cases j
    simpa [mem_ball_zero_iff, abs_of_pos hr0] using hr1
  have hne : ∃ j : Fin 1, ![(r : ℂ)] j ≠ 0 := ⟨0, by simpa using hr0.ne'⟩
  let D : ℝ → ℝ := fun θ ↦ 1 + r ^ 2 - 2 * r * Real.cos θ
  have hD_pos : ∀ θ : ℝ, 0 < D θ := fun θ ↦ by
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsq : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
    dsimp only [D]; nlinarith
  have hderiv1 : blaschkeArgDeriv ![(r : ℂ)] = fun θ ↦ (1 - r ^ 2) / D θ := by
    ext θ
    rw [blaschkeArgDeriv_eq_poissonSum, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, Complex.norm_of_nonneg hr0.le, Complex.conj_ofReal]
    have hden : ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = D θ := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
          (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
        rw [mul_comm, Complex.exp_mul_I]; norm_cast
      rw [hexp]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.add_re, Complex.I_re, mul_zero, sub_zero, Complex.ofReal_im, Complex.add_im,
        Complex.I_im, mul_one, zero_add, Complex.sub_im, Complex.one_im, Complex.mul_im]
      dsimp only [D]; nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hden]
  have hD_deriv : ∀ θ : ℝ, HasDerivAt D (2 * r * Real.sin θ) θ := fun θ ↦ by
    have h := ((Real.hasDerivAt_cos θ).const_mul (2 * r)).const_sub (1 + r ^ 2)
    refine h.congr_deriv ?_; ring
  have hderiv2 : ∀ θ : ℝ, iteratedDeriv 2 (blaschkeArg ![(r : ℂ)]) θ =
      -2 * r * (1 - r ^ 2) * Real.sin θ / (D θ) ^ 2 := fun θ ↦ by
    rw [iteratedDeriv_succ_blaschkeArg hσ 1, iteratedDeriv_one, hderiv1]
    have hd : HasDerivAt (fun t ↦ (1 - r ^ 2) / D t)
        (-2 * r * (1 - r ^ 2) * Real.sin θ / (D θ) ^ 2) θ := by
      refine ((hasDerivAt_const θ (1 - r ^ 2)).div (hD_deriv θ) (hD_pos θ).ne').congr_deriv ?_
      ring
    exact hd.deriv
  have hderiv3 : ∀ θ : ℝ, iteratedDeriv 3 (blaschkeArg ![(r : ℂ)]) θ =
      -2 * r * (1 - r ^ 2) * (Real.cos θ * D θ - 4 * r * (Real.sin θ) ^ 2) / (D θ) ^ 3 :=
    fun θ ↦ by
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv 2 (blaschkeArg ![(r : ℂ)]) =
          fun t ↦ -2 * r * (1 - r ^ 2) * Real.sin t / (D t) ^ 2 := funext hderiv2
      rw [hfun]
      have hnum : HasDerivAt (fun t ↦ -2 * r * (1 - r ^ 2) * Real.sin t)
          (-2 * r * (1 - r ^ 2) * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).const_mul _
      have hden : HasDerivAt (fun t ↦ (D t) ^ 2) (2 * D θ * (2 * r * Real.sin θ)) θ := by
        simpa [pow_one] using (hD_deriv θ).fun_pow 2
      have hd := hnum.fun_div hden (pow_ne_zero 2 (hD_pos θ).ne')
      rw [hd.deriv]
      have hDne : D θ ≠ 0 := (hD_pos θ).ne'
      field_simp [hDne]; ring
  have hc_ne : -2 * r * (1 - r ^ 2) ≠ 0 := by nlinarith
  rw [blaschkeMaxOrder_eq_iff hσ hne]
  refine ⟨⟨0, ⟨le_rfl, by positivity⟩, ?_⟩, fun θ _ ↦ ?_⟩
  · rw [blaschkeOrderAt_eq_iff hσ hne (by omega : 2 ≤ 3)]
    refine ⟨fun k hk2 hk3 ↦ ?_, ?_⟩
    · have hk : k = 2 := by omega
      subst hk; rw [hderiv2]; simp
    · rw [hderiv3]; simp only [Real.cos_zero, Real.sin_zero, zero_pow two_ne_zero, mul_zero,
        sub_zero, one_mul]
      exact div_ne_zero (mul_ne_zero hc_ne (hD_pos 0).ne') (pow_ne_zero 3 (hD_pos 0).ne')
  · by_cases hsin : Real.sin θ = 0
    · refine ⟨3, by omega, le_rfl, ?_⟩
      rw [hderiv3, hsin]
      have hcos : Real.cos θ ≠ 0 := fun hc ↦ by
        have h1 := Real.sin_sq_add_cos_sq θ
        rw [hsin, hc] at h1; norm_num at h1
      simp only [zero_pow two_ne_zero, mul_zero, sub_zero]
      exact div_ne_zero (mul_ne_zero hc_ne (mul_ne_zero hcos (hD_pos θ).ne'))
        (pow_ne_zero 3 (hD_pos θ).ne')
    · exact ⟨2, le_rfl, by omega, by
        rw [hderiv2]; exact div_ne_zero (mul_ne_zero hc_ne hsin) (pow_ne_zero 2 (hD_pos θ).ne')⟩

/-- Every degree-$1$ Blaschke product with a nonzero root $a \in \mathbb{D} \setminus \{0\}$ has
maximal critical order $3$. -/
theorem blaschkeMaxOrder_singleton_eq_three {a : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) (ha0 : a ≠ 0) :
    blaschkeMaxOrder ![a] = 3 := by
  have hσ : ∀ j : Fin 1, ![a] j ∈ ball (0 : ℂ) 1 := fun j ↦ by fin_cases j; exact ha
  have hne : ∃ j : Fin 1, ![a] j ≠ 0 := ⟨0, ha0⟩
  rw [← blaschkeMaxOrder_rotateZeros a.arg hσ hne]
  have hrot : rotateZeros a.arg ![a] = ![(‖a‖ : ℂ)] := by
    ext j; fin_cases j
    rw [rotateZeros_def]
    change Complex.exp (-(Complex.I * (a.arg : ℂ))) * a = (‖a‖ : ℂ)
    have hpolar := Complex.norm_mul_exp_arg_mul_I a
    calc Complex.exp (-(Complex.I * (a.arg : ℂ))) * a
        = Complex.exp (-(Complex.I * (a.arg : ℂ))) *
            ((‖a‖ : ℂ) * Complex.exp ((a.arg : ℂ) * Complex.I)) := by rw [hpolar]
      _ = (‖a‖ : ℂ) * (Complex.exp (-(Complex.I * (a.arg : ℂ))) *
            Complex.exp ((a.arg : ℂ) * Complex.I)) := by ring
      _ = (‖a‖ : ℂ) := by
          rw [← Complex.exp_add]
          have h0 : -(Complex.I * (a.arg : ℂ)) + (a.arg : ℂ) * Complex.I = 0 := by ring
          rw [h0, Complex.exp_zero, mul_one]
  rw [hrot]
  exact blaschkeMaxOrder_singleton_ofReal_eq_three (norm_pos_iff.mpr ha0) (mem_ball_zero_iff.mp ha)

/-! ### Section 2: Shared Cayley-Rational Order Infrastructure -/

private lemma hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ (f t).re) f'.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma iteratedDeriv_ofReal_eq {g : ℝ → ℝ} {x : ℝ} (hg : ContDiffAt ℝ ⊤ g x) (r : ℕ) :
    iteratedDeriv r (fun t : ℝ ↦ (g t : ℂ)) x = ((iteratedDeriv r g x : ℝ) : ℂ) := by
  induction r generalizing g with
  | zero => simp
  | succ r ih =>
    have hderiv_ev :
        deriv (fun t : ℝ ↦ (g t : ℂ)) =ᶠ[𝓝 x] fun t : ℝ ↦ ((deriv g t : ℝ) : ℂ) := by
      filter_upwards [hg.eventually (by simp)] with t ht
      exact ((ht.differentiableAt (by simp)).hasDerivAt.ofReal_comp).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq r]
    exact ih (hg.derivWithin (by simp))

private lemma hasDerivAt_exp_I_real (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I
  simpa [mul_comm] using h1.cexp

private lemma blaschkeOrderAt_le_of_periodic {m : ℕ} {σ : Fin m → ℂ}
    (hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1) {N : ℕ}
    (hbound : ∀ θ ∈ Ioc (-Real.pi) Real.pi,
      ∃ r, 2 ≤ r ∧ r ≤ N ∧ iteratedDeriv r (blaschkeArg σ) θ ≠ 0) :
    ∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi),
      ∃ r, 2 ≤ r ∧ r ≤ N ∧ iteratedDeriv r (blaschkeArg σ) θ ≠ 0 := by
  intro θ hθ
  by_cases hle : θ ≤ Real.pi
  · exact hbound θ ⟨by linarith [hθ.1, Real.pi_pos], hle⟩
  · push Not at hle
    obtain ⟨r, hr2, hrN, hne⟩ := hbound (θ - 2 * Real.pi) ⟨by linarith, by linarith [hθ.2]⟩
    refine ⟨r, hr2, hrN, ?_⟩
    have hper := iteratedDeriv_blaschkeArg_periodic hσ (by omega : 1 ≤ r) (θ - 2 * Real.pi)
    rw [sub_add_cancel] at hper
    rwa [hper]

private lemma forall_iteratedDeriv_mul_eq_zero_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F u : 𝕜 → 𝕜} {x₀ : 𝕜} (hF : ContDiffAt 𝕜 ⊤ F x₀) (hu : ContDiffAt 𝕜 ⊤ u x₀)
    (hu0 : u x₀ ≠ 0) (k : ℕ) :
    (∀ r < k, iteratedDeriv r (fun x ↦ F x * u x) x₀ = 0) ↔
      (∀ r < k, iteratedDeriv r F x₀ = 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    constructor <;> intro h
    · have hlt : ∀ r < k, iteratedDeriv r F x₀ = 0 := ih.mp fun r hr ↦ h r (by omega)
      intro r hr
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hrl
      · have hmul := iteratedDeriv_fun_mul (hF.of_le le_top) (hu.of_le le_top) (n := r)
        have hsum : ∑ i ∈ Finset.range (r + 1),
            (r.choose i : 𝕜) * iteratedDeriv i F x₀ * iteratedDeriv (r - i) u x₀ =
            iteratedDeriv r F x₀ * u x₀ := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro i hi hir
            rw [hlt i (by have := Finset.mem_range.mp hi; omega), mul_zero, zero_mul]
          · intro hr'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hr'
        have hr0 := h r (Nat.lt_succ_self r)
        rw [hmul, hsum] at hr0
        exact (mul_eq_zero.mp hr0).resolve_right hu0
      · exact hlt r hrl
    · intro r hr
      rw [iteratedDeriv_fun_mul (hF.of_le le_top) (hu.of_le le_top)]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [h i (by have := Finset.mem_range.mp hi; omega), mul_zero, zero_mul]

private lemma forall_iteratedDeriv_comp_eq_zero_iff {φ : ℝ → ℝ} {x₀ : ℝ}
    (hφ : ContDiffAt ℝ ⊤ φ x₀) (hφ' : deriv φ x₀ ≠ 0) (k : ℕ) :
    ∀ {g : ℝ → ℝ}, ContDiffAt ℝ ⊤ g (φ x₀) →
      ((∀ r < k, iteratedDeriv r (g ∘ φ) x₀ = 0) ↔
        (∀ r < k, iteratedDeriv r g (φ x₀) = 0)) := by
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro g hg
    have hcomp_deriv : deriv (g ∘ φ) =ᶠ[𝓝 x₀] fun x ↦ (deriv g ∘ φ) x * deriv φ x := by
      have hg_ev : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ g (φ x) :=
        (hφ.continuousAt.eventually (hg.eventually (by simp))).mono
          fun x hx ↦ hx.differentiableAt (by simp)
      have hφ_ev : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ φ x :=
        (hφ.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by simp)
      filter_upwards [hg_ev, hφ_ev] with x hgx hφx
      exact (hgx.hasDerivAt.comp x hφx.hasDerivAt).deriv
    have hdg : ContDiffAt ℝ ⊤ (deriv g) (φ x₀) := hg.derivWithin (by simp)
    have hdφ : ContDiffAt ℝ ⊤ (deriv φ) x₀ := hφ.derivWithin (by simp)
    have hstep : (∀ r < k, iteratedDeriv r (deriv (g ∘ φ)) x₀ = 0) ↔
        (∀ r < k, iteratedDeriv r (deriv g) (φ x₀) = 0) := by
      have hev : ∀ r, iteratedDeriv r (deriv (g ∘ φ)) x₀ =
          iteratedDeriv r (fun x ↦ (deriv g ∘ φ) x * deriv φ x) x₀ := fun r ↦
        hcomp_deriv.iteratedDeriv_eq r
      simp_rw [hev]
      rw [forall_iteratedDeriv_mul_eq_zero_iff (hdg.comp x₀ hφ) hdφ hφ' k]
      exact ih hdg
    constructor <;> intro h
    · intro r hr
      cases r with
      | zero => simpa using h 0 (Nat.succ_pos k)
      | succ r =>
        rw [iteratedDeriv_succ']
        exact hstep.mp (fun m hm ↦ by rw [← iteratedDeriv_succ']; exact h (m + 1) (by omega))
          r (by omega)
    · intro r hr
      cases r with
      | zero => simpa using h 0 (Nat.succ_pos k)
      | succ r =>
        rw [iteratedDeriv_succ']
        exact hstep.mpr (fun m hm ↦ by rw [← iteratedDeriv_succ']; exact h (m + 1) (by omega))
          r (by omega)

private lemma iteratedDeriv_mul_id_zero {F : ℝ → ℝ} (hF : ContDiffAt ℝ ⊤ F 0) (r : ℕ) :
    iteratedDeriv (r + 1) (fun x : ℝ ↦ x * F x) 0 = (r + 1 : ℝ) * iteratedDeriv r F 0 := by
  have hid : ContDiffAt ℝ (r + 1 : ℕ) (fun x : ℝ ↦ x) 0 := contDiffAt_id
  rw [iteratedDeriv_fun_mul hid (hF.of_le le_top), Finset.sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma iteratedDeriv_comp_sq_zero {f : ℝ → ℝ} (hf : ContDiffAt ℝ ⊤ f 0) :
    iteratedDeriv 0 (fun x : ℝ ↦ f (x ^ 2)) 0 = f 0 ∧
    iteratedDeriv 1 (fun x : ℝ ↦ f (x ^ 2)) 0 = 0 ∧
    iteratedDeriv 2 (fun x : ℝ ↦ f (x ^ 2)) 0 = 2 * deriv f 0 ∧
    iteratedDeriv 3 (fun x : ℝ ↦ f (x ^ 2)) 0 = 0 ∧
    iteratedDeriv 4 (fun x : ℝ ↦ f (x ^ 2)) 0 = 12 * iteratedDeriv 2 f 0 := by
  have hderiv_ev : ∀ g : ℝ → ℝ, ContDiffAt ℝ ⊤ g 0 →
      deriv (fun x : ℝ ↦ g (x ^ 2)) =ᶠ[𝓝 0] fun x : ℝ ↦ 2 * (x * deriv g (x ^ 2)) := by
    intro g hg
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ 2) 0 := by fun_prop
    have h0 : ((0 : ℝ) ^ 2) = 0 := by norm_num
    filter_upwards [hcont.eventually (h0 ▸ hg.eventually (by simp))] with x hx
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hg_at : HasDerivAt g (deriv g (x ^ 2)) ((fun t : ℝ ↦ t ^ 2) x) :=
      (hx.differentiableAt (by simp)).hasDerivAt
    have hc : HasDerivAt (fun t : ℝ ↦ g (t ^ 2)) (deriv g (x ^ 2) * (2 * x)) x :=
      hg_at.comp (h := fun t : ℝ ↦ t ^ 2) x hsq
    rw [hc.deriv]; ring
  have hsq_cd : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ x ^ 2) 0 := contDiffAt_id.pow 2
  have h1 : ∀ g : ℝ → ℝ, ContDiffAt ℝ ⊤ g 0 → iteratedDeriv 1 (fun x : ℝ ↦ g (x ^ 2)) 0 = 0 := by
    intro g hg
    rw [iteratedDeriv_one, (hderiv_ev g hg).eq_of_nhds]; simp
  have h2 : ∀ g : ℝ → ℝ, ContDiffAt ℝ ⊤ g 0 →
      iteratedDeriv 2 (fun x : ℝ ↦ g (x ^ 2)) 0 = 2 * deriv g 0 := by
    intro g hg
    have hdg0 : ContDiffAt ℝ ⊤ (deriv g) ((fun x : ℝ ↦ x ^ 2) 0) := by
      simpa using hg.derivWithin (m := ⊤) (by simp)
    have hdg : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ deriv g (x ^ 2)) 0 :=
      ContDiffAt.comp (f := fun x : ℝ ↦ x ^ 2) (g := deriv g) 0 hdg0 hsq_cd
    rw [iteratedDeriv_succ', (hderiv_ev g hg).iteratedDeriv_eq 1, iteratedDeriv_const_mul_field,
      iteratedDeriv_mul_id_zero hdg 0]
    simp
  have hdf : ContDiffAt ℝ ⊤ (deriv f) 0 := hf.derivWithin (by simp)
  have hdg0 : ContDiffAt ℝ ⊤ (deriv f) ((fun x : ℝ ↦ x ^ 2) 0) := by simpa using hdf
  have hdg : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ deriv f (x ^ 2)) 0 :=
    ContDiffAt.comp (f := fun x : ℝ ↦ x ^ 2) (g := deriv f) 0 hdg0 hsq_cd
  have h3 : iteratedDeriv 3 (fun x : ℝ ↦ f (x ^ 2)) 0 = 0 := by
    rw [iteratedDeriv_succ', (hderiv_ev f hf).iteratedDeriv_eq 2, iteratedDeriv_const_mul_field,
      iteratedDeriv_mul_id_zero hdg 1, h1 (deriv f) hdf]
    simp
  have h4 : iteratedDeriv 4 (fun x : ℝ ↦ f (x ^ 2)) 0 = 12 * iteratedDeriv 2 f 0 := by
    rw [iteratedDeriv_succ', (hderiv_ev f hf).iteratedDeriv_eq 3, iteratedDeriv_const_mul_field,
      iteratedDeriv_mul_id_zero hdg 2, h2 (deriv f) hdf, iteratedDeriv_succ', iteratedDeriv_one]
    ring
  exact ⟨by simp, h1 f hf, h2 f hf, h3, h4⟩

private lemma iteratedDeriv_poly_eval_real (Q : ℂ[X]) (r : ℕ) (x : ℝ) :
    iteratedDeriv r (fun y : ℝ ↦ Q.eval (y : ℂ)) x =
      (Polynomial.derivative^[r] Q).eval (x : ℂ) := by
  induction r generalizing Q with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun y : ℝ ↦ Q.eval (y : ℂ)) =
        fun y : ℝ ↦ (Polynomial.derivative Q).eval (y : ℂ) := by
      ext y
      exact ((Q.hasDerivAt (y : ℂ)).comp_ofReal).deriv
    rw [hderiv, ih (Polynomial.derivative Q), Function.iterate_succ_apply]

private lemma dvd_pow_sub_of_forall_deriv_eval_eq_zero (a : ℂ) (k : ℕ) :
    ∀ Q : ℂ[X], (∀ r < k, (Polynomial.derivative^[r] Q).eval a = 0) →
      (X - C a) ^ k ∣ Q := by
  induction k with
  | zero => intro Q _; simp
  | succ k ih =>
    intro Q hQ
    have hroot : Q.IsRoot a := by simpa using hQ 0 (Nat.succ_pos k)
    obtain ⟨R, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hlin : ∀ r : ℕ, (Polynomial.derivative^[r + 1] ((X - C a) * R)).eval a =
        ((r + 1 : ℕ) : ℂ) * (Polynomial.derivative^[r] R).eval a := by
      intro r
      have hiter : ∀ m : ℕ, ∀ P : ℂ[X],
          Polynomial.derivative^[m + 1] ((X - C a) * P) =
            (X - C a) * Polynomial.derivative^[m + 1] P +
              ((m + 1 : ℕ) : ℂ) • Polynomial.derivative^[m] P := by
        intro m
        induction m with
        | zero =>
          intro P
          simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_one,
            one_smul]
          rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C, sub_zero, one_mul]
          abel
        | succ m ihm =>
          intro P
          rw [Function.iterate_succ_apply', ihm P, map_add, Polynomial.derivative_mul,
            Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
            one_mul, map_smul, Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hsmul : ((m + 1 + 1 : ℕ) : ℂ) • Polynomial.derivative (Polynomial.derivative^[m] P) =
              ((m + 1 : ℕ) : ℂ) • Polynomial.derivative (Polynomial.derivative^[m] P) +
                Polynomial.derivative (Polynomial.derivative^[m] P) := by
            rw [Nat.cast_succ, add_smul, one_smul]
          rw [hsmul, Function.iterate_succ_apply']
          abel
      rw [hiter r R]
      simp [Algebra.smul_def]
    have hR : ∀ r < k, (Polynomial.derivative^[r] R).eval a = 0 := fun r hr ↦ by
      have h0 := hQ (r + 1) (by omega)
      rw [hlin r] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r))
    obtain ⟨S, rfl⟩ := ih R hR
    exact ⟨S, by rw [pow_succ']; ring⟩

private lemma cayley_mem_ball_and_ne_zero {w : ℂ} (hw1 : w ≠ 1) (hwre : 0 < w.re) :
    (w - 1) / (w + 1) ∈ ball (0 : ℂ) 1 ∧ (w - 1) / (w + 1) ≠ 0 := by
  have hden : w + 1 ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith
  refine ⟨?_, div_ne_zero (sub_ne_zero.mpr hw1) hden⟩
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  have hsq : ‖w - 1‖ ^ 2 < ‖w + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.add_re, Complex.add_im, add_zero]
    linarith
  nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]

private lemma cayley_denom_ne_zero {w : ℂ} (hwre : 0 < w.re) {y : ℝ} (hy : 0 ≤ y) :
    1 + w ^ 2 * (y : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.zero_re, Complex.add_im, Complex.one_im, zero_add, Complex.mul_im,
    Complex.zero_im, sq] at hre him
  rcases eq_or_lt_of_le hy with rfl | hypos
  · linarith
  · have hwim : w.im = 0 := by
      have : 2 * w.re * w.im * y = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · rcases mul_eq_zero.mp h1 with h3 | h4
        · linarith
        · exact h4
      · linarith
    rw [hwim] at hre
    nlinarith [sq_nonneg w.re]

private def cayleyH1 {d : ℕ} (w : Fin d → ℂ) (y : ℝ) : ℂ :=
  ∑ j : Fin d, w j * ((w j) ^ 2 - 1) / (1 + (w j) ^ 2 * (y : ℂ)) ^ 2

private lemma cayleyH1_real {d : ℕ} {w : Fin d → ℂ}
    (hconj : ∃ e : Equiv.Perm (Fin d), ∀ j, starRingEnd ℂ (w j) = w (e j)) (y : ℝ) :
    ((cayleyH1 w y).re : ℂ) = cayleyH1 w y := by
  obtain ⟨e, he⟩ := hconj
  have hself : starRingEnd ℂ (cayleyH1 w y) = cayleyH1 w y := by
    dsimp only [cayleyH1]
    rw [map_sum]
    calc ∑ j : Fin d, starRingEnd ℂ (w j * ((w j) ^ 2 - 1) / (1 + (w j) ^ 2 * (y : ℂ)) ^ 2)
        = ∑ j : Fin d, w (e j) * ((w (e j)) ^ 2 - 1) / (1 + (w (e j)) ^ 2 * (y : ℂ)) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [map_div₀, map_mul, map_sub, map_add, map_pow, map_one, Complex.conj_ofReal,
            he j]
      _ = ∑ j : Fin d, w j * ((w j) ^ 2 - 1) / (1 + (w j) ^ 2 * (y : ℂ)) ^ 2 :=
          Equiv.sum_comp e (fun j ↦ w j * ((w j) ^ 2 - 1) / (1 + (w j) ^ 2 * (y : ℂ)) ^ 2)
  exact Complex.conj_eq_iff_re.mp hself

private lemma cayleyH1_contDiffAt {d : ℕ} {w : Fin d → ℂ} (hre : ∀ j, 0 < (w j).re)
    {y : ℝ} (hy : 0 ≤ y) :
    ContDiffAt ℝ ⊤ (cayleyH1 w) y := by
  have hterm : ∀ j : Fin d, ContDiffAt ℝ ⊤
      (fun t : ℝ ↦ w j * ((w j) ^ 2 - 1) / (1 + (w j) ^ 2 * (t : ℂ)) ^ 2) y := fun j ↦ by
    have hden : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ (1 + (w j) ^ 2 * (t : ℂ)) ^ 2) y :=
      (contDiffAt_const.add (contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt)).pow 2
    have hinv : ContDiffAt ℝ ⊤ (fun t : ℝ ↦ ((1 + (w j) ^ 2 * (t : ℂ)) ^ 2)⁻¹) y :=
      hden.inv (pow_ne_zero 2 (cayley_denom_ne_zero (hre j) hy))
    simpa only [div_eq_mul_inv] using contDiffAt_const.mul hinv
  have hsum : ∀ s : Finset (Fin d), ContDiffAt ℝ ⊤ (fun t : ℝ ↦
      ∑ j ∈ s, w j * ((w j) ^ 2 - 1) / (1 + (w j) ^ 2 * (t : ℂ)) ^ 2) y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiffAt_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum Finset.univ

private lemma cayley_formulas {d : ℕ} {w : Fin d → ℂ} (hre : ∀ j, 0 < (w j).re)
    (hconj : ∃ e : Equiv.Perm (Fin d), ∀ j, starRingEnd ℂ (w j) = w (e j)) :
    let σ : Fin d → ℂ := fun j ↦ (w j - 1) / (w j + 1)
    (∀ j, σ j ∈ ball (0 : ℂ) 1) ∧
    (∀ x : ℝ, iteratedDeriv 2 (blaschkeArg σ) (-2 * Real.arctan x) =
      x * (1 + x ^ 2) * (cayleyH1 w (x ^ 2)).re) ∧
    iteratedDeriv 3 (blaschkeArg σ) Real.pi =
      (1 / 2 : ℝ) * ∑ j : Fin d, ((w j)⁻¹ - ((w j) ^ 3)⁻¹).re := by
  intro σ
  have hσ : ∀ j, σ j ∈ ball (0 : ℂ) 1 := fun j ↦ by
    by_cases hw1 : w j = 1
    · simp [σ, hw1]
    · exact (cayley_mem_ball_and_ne_zero hw1 (hre j)).1
  obtain ⟨e, he⟩ := hconj
  have hconj_σ : ∀ j, starRingEnd ℂ (σ j) = σ (e j) := fun j ↦ by
    dsimp only [σ]; simp [he j]
  have hden_ne : ∀ j (θ : ℝ), 1 - σ j * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := fun j θ ↦ by
    intro h0
    have hnorm : ‖σ j * Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_mul, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    linarith [mem_ball_zero_iff.mp (hσ j)]
  have harg1 : blaschkeArgDeriv σ = fun θ : ℝ ↦
      ∑ j : Fin d, ((1 + σ j * Complex.exp (Complex.I * (θ : ℂ))) /
        (1 - σ j * Complex.exp (Complex.I * (θ : ℂ)))).re := by
    ext θ
    rw [blaschkeArgDeriv_def]
    simp_rw [hconj_σ]
    exact Equiv.sum_comp e (fun j ↦ ((1 + σ j * Complex.exp (Complex.I * (θ : ℂ))) /
      (1 - σ j * Complex.exp (Complex.I * (θ : ℂ)))).re)
  have harg2 : ∀ θ : ℝ, iteratedDeriv 2 (blaschkeArg σ) θ =
      ∑ j : Fin d, (2 * Complex.I * σ j * Complex.exp (Complex.I * (θ : ℂ)) /
        (1 - σ j * Complex.exp (Complex.I * (θ : ℂ))) ^ 2).re := fun θ ↦ by
    rw [iteratedDeriv_succ_blaschkeArg hσ 1, iteratedDeriv_one, harg1]
    have hsum_d : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin d,
        ((1 + σ j * Complex.exp (Complex.I * (t : ℂ))) /
          (1 - σ j * Complex.exp (Complex.I * (t : ℂ)))).re)
        (∑ j : Fin d, (2 * Complex.I * σ j * Complex.exp (Complex.I * (θ : ℂ)) /
          (1 - σ j * Complex.exp (Complex.I * (θ : ℂ))) ^ 2).re) θ := by
      refine HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_re_comp ?_
      have hz := (hasDerivAt_exp_I_real θ).const_mul (σ j)
      refine ((hz.const_add 1).div (hz.const_sub 1) (hden_ne j θ)).congr_deriv ?_
      ring
    exact hsum_d.deriv
  have harg3 : ∀ θ : ℝ, iteratedDeriv 3 (blaschkeArg σ) θ =
      ∑ j : Fin d, (-2 * (σ j * Complex.exp (Complex.I * (θ : ℂ)) +
          (σ j * Complex.exp (Complex.I * (θ : ℂ))) ^ 2) /
        (1 - σ j * Complex.exp (Complex.I * (θ : ℂ))) ^ 3).re := fun θ ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 2 (blaschkeArg σ) = fun t : ℝ ↦
      ∑ j : Fin d, (2 * Complex.I * σ j * Complex.exp (Complex.I * (t : ℂ)) /
        (1 - σ j * Complex.exp (Complex.I * (t : ℂ))) ^ 2).re from funext harg2]
    have hsum_d : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin d,
        (2 * Complex.I * σ j * Complex.exp (Complex.I * (t : ℂ)) /
          (1 - σ j * Complex.exp (Complex.I * (t : ℂ))) ^ 2).re)
        (∑ j : Fin d, (-2 * (σ j * Complex.exp (Complex.I * (θ : ℂ)) +
            (σ j * Complex.exp (Complex.I * (θ : ℂ))) ^ 2) /
          (1 - σ j * Complex.exp (Complex.I * (θ : ℂ))) ^ 3).re) θ := by
      refine HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_re_comp ?_
      have he_d := hasDerivAt_exp_I_real θ
      have hnum : HasDerivAt (fun t : ℝ ↦ 2 * Complex.I * σ j * Complex.exp (Complex.I * (t : ℂ)))
          (2 * Complex.I * σ j * (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))) θ :=
        he_d.const_mul _
      have hden : HasDerivAt (fun t : ℝ ↦ (1 - σ j * Complex.exp (Complex.I * (t : ℂ))) ^ 2)
          (2 * (1 - σ j * Complex.exp (Complex.I * (θ : ℂ))) *
            -(σ j * (Complex.I * Complex.exp (Complex.I * (θ : ℂ))))) θ := by
        simpa [pow_one] using ((he_d.const_mul (σ j)).const_sub 1).fun_pow 2
      refine (hnum.fun_div hden (pow_ne_zero 2 (hden_ne j θ))).congr_deriv ?_
      have halg : ∀ z : ℂ, 1 - z ≠ 0 →
          (2 * Complex.I * (Complex.I * z) * (1 - z) ^ 2 -
            2 * Complex.I * z * (2 * (1 - z) * -(Complex.I * z))) / ((1 - z) ^ 2) ^ 2 =
          -2 * (z + z ^ 2) / (1 - z) ^ 3 := fun z hz ↦ by
        field_simp [hz]
        ring_nf; rw [Complex.I_sq]; ring
      have hspec := halg (σ j * Complex.exp (Complex.I * (θ : ℂ))) (hden_ne j θ)
      convert hspec using 2; ring
    exact hsum_d.deriv
  refine ⟨hσ, fun x ↦ ?_, ?_⟩
  · have hexp_cayley : Complex.exp (Complex.I * ((-2 * Real.arctan x : ℝ) : ℂ)) =
        (1 - Complex.I * (x : ℂ)) / (1 + Complex.I * (x : ℂ)) := by
      set u : ℝ := Real.arctan x
      have hcos : 0 < Real.cos u := Real.cos_arctan_pos x
      have htan : Real.sin u = x * Real.cos u := by
        rw [← Real.tan_arctan x, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos.ne']
      have hden_ix : (1 : ℂ) + Complex.I * (x : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this
      have hcos_c : (Real.cos u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos.ne'
      have h1 : Complex.exp (Complex.I * (u : ℂ)) =
          (Real.cos u : ℂ) * (1 + Complex.I * (x : ℂ)) := by
        rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, htan]
        push_cast; ring
      have h2 : Complex.exp (-(Complex.I * (u : ℂ))) =
          (Real.cos u : ℂ) * (1 - Complex.I * (x : ℂ)) := by
        rw [show -(Complex.I * (u : ℂ)) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg, htan]
        push_cast; ring
      have hsplit : Complex.exp (Complex.I * ((-2 * u : ℝ) : ℂ)) =
          Complex.exp (-(Complex.I * (u : ℂ))) / Complex.exp (Complex.I * (u : ℂ)) := by
        rw [← Complex.exp_sub]; congr 1; push_cast; ring
      rw [hsplit, h1, h2]
      field_simp [hcos_c, hden_ix]
    rw [harg2, hexp_cayley]
    have hstep1 : ∀ j : Fin d,
        2 * Complex.I * σ j * ((1 - Complex.I * (x : ℂ)) / (1 + Complex.I * (x : ℂ))) /
          (1 - σ j * ((1 - Complex.I * (x : ℂ)) / (1 + Complex.I * (x : ℂ)))) ^ 2 =
        (((1 + x ^ 2 : ℝ) : ℂ) / 2) *
          (Complex.I * ((w j) ^ 2 - 1) / (1 + Complex.I * w j * (x : ℂ)) ^ 2) := fun j ↦ by
      have hw_add : w j + 1 ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith [hre j]
      have h1ix : (1 : ℂ) + Complex.I * (x : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      have h1iwx : 1 + Complex.I * w j * (x : ℂ) ≠ 0 := fun h0 ↦ by
        have hmul : (1 + Complex.I * w j * (x : ℂ)) * (1 - Complex.I * w j * (x : ℂ)) =
            1 + (w j) ^ 2 * ((x ^ 2 : ℝ) : ℂ) := by
          push_cast; linear_combination -((w j) ^ 2 * (x : ℂ) ^ 2) * Complex.I_sq
        rw [h0, zero_mul] at hmul
        exact cayley_denom_ne_zero (hre j) (sq_nonneg x) hmul.symm
      have hden_id : 1 - (w j - 1) / (w j + 1) *
          ((1 - Complex.I * (x : ℂ)) / (1 + Complex.I * (x : ℂ))) =
          2 * (1 + Complex.I * w j * (x : ℂ)) / ((w j + 1) * (1 + Complex.I * (x : ℂ))) := by
        field_simp [hw_add, h1ix]; ring
      dsimp only [σ]
      rw [hden_id]
      field_simp [hw_add, h1ix, h1iwx]
      push_cast
      ring_nf; rw [Complex.I_sq]; ring
    simp_rw [hstep1]
    rw [← Complex.re_sum, ← Finset.mul_sum]
    have hsum_re : (∑ j : Fin d, Complex.I * ((w j) ^ 2 - 1) /
          (1 + Complex.I * w j * (x : ℂ)) ^ 2).re =
        (2 * x) * (cayleyH1 w (x ^ 2)).re := by
      have h2re : ((2 : ℂ) * ((∑ j : Fin d, Complex.I * ((w j) ^ 2 - 1) /
            (1 + Complex.I * w j * (x : ℂ)) ^ 2).re : ℂ)) =
          (4 * (x : ℂ)) * cayleyH1 w (x ^ 2) := by
        rw [Complex.re_eq_add_conj, mul_div_cancel₀ _ two_ne_zero, map_sum]
        have hconj_sum : ∑ j : Fin d, starRingEnd ℂ (Complex.I * ((w j) ^ 2 - 1) /
            (1 + Complex.I * w j * (x : ℂ)) ^ 2) =
            ∑ j : Fin d, -(Complex.I * ((w j) ^ 2 - 1) /
              (1 - Complex.I * w j * (x : ℂ)) ^ 2) := by
          calc ∑ j : Fin d, starRingEnd ℂ (Complex.I * ((w j) ^ 2 - 1) /
                  (1 + Complex.I * w j * (x : ℂ)) ^ 2)
              = ∑ j : Fin d, -(Complex.I * ((w (e j)) ^ 2 - 1) /
                  (1 - Complex.I * w (e j) * (x : ℂ)) ^ 2) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [map_div₀, map_mul, map_sub, map_add, map_pow, map_one, Complex.conj_I,
                  Complex.conj_ofReal, he j]; ring
            _ = ∑ j : Fin d, -(Complex.I * ((w j) ^ 2 - 1) /
                  (1 - Complex.I * w j * (x : ℂ)) ^ 2) :=
                Equiv.sum_comp e (fun j ↦ -(Complex.I * ((w j) ^ 2 - 1) /
                  (1 - Complex.I * w j * (x : ℂ)) ^ 2))
        dsimp only [cayleyH1]
        rw [hconj_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hprod : (1 + Complex.I * w j * (x : ℂ)) * (1 - Complex.I * w j * (x : ℂ)) =
            1 + (w j) ^ 2 * ((x ^ 2 : ℝ) : ℂ) := by
          push_cast; linear_combination -((w j) ^ 2 * (x : ℂ) ^ 2) * Complex.I_sq
        have hden1 : 1 + Complex.I * w j * (x : ℂ) ≠ 0 := fun h0 ↦
          cayley_denom_ne_zero (hre j) (sq_nonneg x) (by rw [← hprod, h0, zero_mul])
        have hden2 : 1 - Complex.I * w j * (x : ℂ) ≠ 0 := fun h0 ↦
          cayley_denom_ne_zero (hre j) (sq_nonneg x) (by rw [← hprod, h0, mul_zero])
        rw [← hprod, mul_pow]
        field_simp [hden1, hden2]
        ring_nf; rw [Complex.I_sq]; ring
      have hre_both := congrArg Complex.re h2re
      simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero, sub_zero] at hre_both
      linarith
    have hcoef : (((1 + x ^ 2 : ℝ) : ℂ) / 2) = (((1 + x ^ 2) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcoef, Complex.re_ofReal_mul, hsum_re]; ring
  · rw [harg3, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw_ne : w j ≠ 0 := fun h0 ↦ by
      have := hre j; rw [h0, Complex.zero_re] at this; exact lt_irrefl _ this
    have hw_add : w j + 1 ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith [hre j]
    have halg : -2 * (σ j * (-1) + (σ j * (-1)) ^ 2) / (1 - σ j * (-1)) ^ 3 =
        ((1 / 2 : ℝ) : ℂ) * ((w j)⁻¹ - ((w j) ^ 3)⁻¹) := by
      have hden_pi : 1 - (w j - 1) / (w j + 1) * (-1) = 2 * w j / (w j + 1) := by
        field_simp [hw_add]; ring
      dsimp only [σ]; rw [hden_pi]; push_cast; field_simp [hw_ne, hw_add]; ring
    rw [halg, Complex.re_ofReal_mul]

private lemma cayleyH1_derivs_zero {d : ℕ} {w : Fin d → ℂ} (hre : ∀ j, 0 < (w j).re) :
    cayleyH1 w 0 = ∑ j : Fin d, ((w j) ^ 3 - w j) ∧
    deriv (cayleyH1 w) 0 = -2 * ∑ j : Fin d, ((w j) ^ 5 - (w j) ^ 3) ∧
    iteratedDeriv 2 (cayleyH1 w) 0 = 6 * ∑ j : Fin d, ((w j) ^ 7 - (w j) ^ 5) := by
  have h1 : cayleyH1 w 0 = ∑ j : Fin d, ((w j) ^ 3 - w j) := by
    dsimp only [cayleyH1]; refine Finset.sum_congr rfl fun j _ ↦ by simp; ring
  have hderiv1 : ∀ y : ℝ, (∀ j : Fin d, 1 + (w j) ^ 2 * (y : ℂ) ≠ 0) →
      HasDerivAt (cayleyH1 w)
        (∑ j : Fin d, -2 * (w j) ^ 3 * ((w j) ^ 2 - 1) / (1 + (w j) ^ 2 * (y : ℂ)) ^ 3) y := by
    intro y hy
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hden_ne := hy j
    have hbase : HasDerivAt (fun t : ℝ ↦ 1 + (w j) ^ 2 * (t : ℂ)) ((w j) ^ 2) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul ((w j) ^ 2) |>.const_add 1
    have hden : HasDerivAt (fun t : ℝ ↦ (1 + (w j) ^ 2 * (t : ℂ)) ^ 2)
        (2 * (1 + (w j) ^ 2 * (y : ℂ)) * (w j) ^ 2) y := by
      simpa [pow_one] using hbase.fun_pow 2
    refine ((hasDerivAt_const y (w j * ((w j) ^ 2 - 1))).div hden
      (pow_ne_zero 2 hden_ne)).congr_deriv ?_
    field_simp [hden_ne]; ring
  have h2 : deriv (cayleyH1 w) 0 = -2 * ∑ j : Fin d, ((w j) ^ 5 - (w j) ^ 3) := by
    rw [(hderiv1 0 (fun j ↦ cayley_denom_ne_zero (hre j) le_rfl)).deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by simp; ring
  have h3 : iteratedDeriv 2 (cayleyH1 w) 0 = 6 * ∑ j : Fin d, ((w j) ^ 7 - (w j) ^ 5) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hopen : IsOpen {y : ℝ | ∀ j : Fin d, 1 + (w j) ^ 2 * (y : ℂ) ≠ 0} := by
      have : {y : ℝ | ∀ j : Fin d, 1 + (w j) ^ 2 * (y : ℂ) ≠ 0} =
          ⋂ j : Fin d, {y : ℝ | 1 + (w j) ^ 2 * (y : ℂ) ≠ 0} := by ext y; simp
      rw [this]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_ne.preimage (by fun_prop)
    have hderiv_ev : deriv (cayleyH1 w) =ᶠ[𝓝 0] fun y : ℝ ↦
        ∑ j : Fin d, -2 * (w j) ^ 3 * ((w j) ^ 2 - 1) / (1 + (w j) ^ 2 * (y : ℂ)) ^ 3 := by
      filter_upwards [hopen.mem_nhds (fun j ↦ by simp)] with y hy
      exact (hderiv1 y hy).deriv
    rw [hderiv_ev.deriv_eq]
    have hd2 : HasDerivAt (fun y : ℝ ↦
        ∑ j : Fin d, -2 * (w j) ^ 3 * ((w j) ^ 2 - 1) / (1 + (w j) ^ 2 * (y : ℂ)) ^ 3)
        (∑ j : Fin d, 6 * (w j) ^ 5 * ((w j) ^ 2 - 1)) 0 := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hbase : HasDerivAt (fun t : ℝ ↦ 1 + (w j) ^ 2 * (t : ℂ)) ((w j) ^ 2) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul ((w j) ^ 2)
          |>.const_add 1
      have hden : HasDerivAt (fun t : ℝ ↦ (1 + (w j) ^ 2 * (t : ℂ)) ^ 3)
          (3 * (1 + (w j) ^ 2 * ((0 : ℝ) : ℂ)) ^ 2 * (w j) ^ 2) 0 := by
        simpa using hbase.fun_pow 3
      refine ((hasDerivAt_const (0 : ℝ) _).div hden (by simp)).congr_deriv ?_
      simp; ring
    rw [hd2.deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  exact ⟨h1, h2, h3⟩

private lemma cayleyH1_not_vanish_nonzero {d : ℕ} {w : Fin d → ℂ}
    (hre : ∀ j, 0 < (w j).re)
    (hconj : ∃ e : Equiv.Perm (Fin d), ∀ j, starRingEnd ℂ (w j) = w (e j))
    {m k : ℕ} (hdeg : 2 * (d - 1) < m + k)
    (hvan0 : ∀ r < m, iteratedDeriv r (cayleyH1 w) 0 = 0)
    (hne0 : iteratedDeriv m (cayleyH1 w) 0 ≠ 0)
    {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ¬ ∀ r < k, iteratedDeriv r (fun y ↦ (cayleyH1 w y).re) y₀ = 0 := by
  intro hvan_y0
  let P : ℂ[X] := ∏ j : Fin d, (1 + C ((w j) ^ 2) * X) ^ 2
  let Q : ℂ[X] := ∑ j : Fin d,
    C (w j * ((w j) ^ 2 - 1)) * ∏ i ∈ Finset.univ.erase j, (1 + C ((w i) ^ 2) * X) ^ 2
  have hP_eval : ∀ y : ℝ, P.eval (y : ℂ) = ∏ j : Fin d, (1 + (w j) ^ 2 * (y : ℂ)) ^ 2 := fun y ↦ by
    dsimp only [P]; simp [Polynomial.eval_prod]
  have hP_cd : ∀ y : ℝ, ContDiffAt ℝ ⊤ (fun t : ℝ ↦ P.eval (t : ℂ)) y := fun y ↦ by
    have heq : (fun t : ℝ ↦ P.eval (t : ℂ)) =
        fun t : ℝ ↦ ∏ j : Fin d, (1 + (w j) ^ 2 * (t : ℂ)) ^ 2 := funext hP_eval
    rw [heq]
    have hfac : ∀ j : Fin d, ContDiffAt ℝ ⊤ (fun t : ℝ ↦ (1 + (w j) ^ 2 * (t : ℂ)) ^ 2) y :=
      fun j ↦ (contDiffAt_const.add
        (contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt)).pow 2
    have hprod : ∀ s : Finset (Fin d),
        ContDiffAt ℝ ⊤ (fun t : ℝ ↦ ∏ j ∈ s, (1 + (w j) ^ 2 * (t : ℂ)) ^ 2) y := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using contDiffAt_const
      | @insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hfac a).mul ih
    exact hprod Finset.univ
  have hopen : IsOpen {y : ℝ | ∀ j : Fin d, 1 + (w j) ^ 2 * (y : ℂ) ≠ 0} := by
    have : {y : ℝ | ∀ j : Fin d, 1 + (w j) ^ 2 * (y : ℂ) ≠ 0} =
        ⋂ j : Fin d, {y : ℝ | 1 + (w j) ^ 2 * (y : ℂ) ≠ 0} := by ext y; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_ne.preimage (by fun_prop)
  have hQ_ev : ∀ y : ℝ, 0 ≤ y →
      (fun t : ℝ ↦ Q.eval (t : ℂ)) =ᶠ[𝓝 y] fun t : ℝ ↦ P.eval (t : ℂ) * cayleyH1 w t := by
    intro y hy
    filter_upwards [hopen.mem_nhds (fun j ↦ cayley_denom_ne_zero (hre j) hy)] with t ht
    rw [hP_eval t]
    dsimp only [Q, cayleyH1]
    rw [show Polynomial.eval (t : ℂ) _ =
      ∑ j : Fin d, Polynomial.eval (t : ℂ)
        (C (w j * ((w j) ^ 2 - 1)) * ∏ i ∈ Finset.univ.erase j, (1 + C ((w i) ^ 2) * X) ^ 2) from
      map_sum (Polynomial.evalRingHom (t : ℂ)) _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (1 + (w i) ^ 2 * (t : ℂ)) ^ 2)
      (Finset.mem_univ j)]
    have hne : (1 + (w j) ^ 2 * (t : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (ht j)
    calc w j * ((w j) ^ 2 - 1) * ∏ i ∈ Finset.univ.erase j, (1 + (w i) ^ 2 * (t : ℂ)) ^ 2
        = ((1 + (w j) ^ 2 * (t : ℂ)) ^ 2 *
            (w j * ((w j) ^ 2 - 1) / (1 + (w j) ^ 2 * (t : ℂ)) ^ 2)) *
            ∏ i ∈ Finset.univ.erase j, (1 + (w i) ^ 2 * (t : ℂ)) ^ 2 := by
          rw [mul_div_cancel₀ _ hne]
      _ = ((1 + (w j) ^ 2 * (t : ℂ)) ^ 2 *
            ∏ i ∈ Finset.univ.erase j, (1 + (w i) ^ 2 * (t : ℂ)) ^ 2) *
            (w j * ((w j) ^ 2 - 1) / (1 + (w j) ^ 2 * (t : ℂ)) ^ 2) := by ring
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have h0 : iteratedDeriv m (fun t : ℝ ↦ Q.eval (t : ℂ)) 0 = 0 := by simp [hQ0]
    rw [(hQ_ev 0 le_rfl).iteratedDeriv_eq m,
      iteratedDeriv_fun_mul ((hP_cd 0).of_le le_top)
        ((cayleyH1_contDiffAt hre le_rfl).of_le le_top)] at h0
    have hsum : ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i (fun t : ℝ ↦ P.eval (t : ℂ)) 0 *
          iteratedDeriv (m - i) (cayleyH1 w) 0 =
        P.eval 0 * iteratedDeriv m (cayleyH1 w) 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i hi hi0
        have hi_lt : i < m + 1 := Finset.mem_range.mp hi
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · omega
        · rw [hvan0 (m - i) (by omega), mul_zero]
      · intro h0'; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0'
    rw [hsum, show P.eval (0 : ℂ) = 1 by rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hP_eval]; simp,
      one_mul] at h0
    exact hne0 h0
  have hdvd0 : (X - C (0 : ℂ)) ^ m ∣ Q := by
    refine dvd_pow_sub_of_forall_deriv_eval_eq_zero 0 m Q fun r hr ↦ ?_
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, ← iteratedDeriv_poly_eval_real Q r 0,
      (hQ_ev 0 le_rfl).iteratedDeriv_eq r,
      iteratedDeriv_fun_mul ((hP_cd 0).of_le le_top)
        ((cayleyH1_contDiffAt hre le_rfl).of_le le_top)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hvan0 (r - i) (by omega), mul_zero]
  have hvan_c : ∀ r < k, iteratedDeriv r (cayleyH1 w) y₀ = 0 := fun r hr ↦ by
    have hcd_re : ContDiffAt ℝ ⊤ (fun y ↦ (cayleyH1 w y).re) y₀ :=
      Complex.reCLM.contDiff.contDiffAt.comp y₀ (cayleyH1_contDiffAt hre hy₀.le)
    have heq : cayleyH1 w = fun y : ℝ ↦ ((cayleyH1 w y).re : ℂ) :=
      funext fun y ↦ (cayleyH1_real hconj y).symm
    rw [heq, iteratedDeriv_ofReal_eq hcd_re r, hvan_y0 r hr, Complex.ofReal_zero]
  have hdvd_y0 : (X - C (y₀ : ℂ)) ^ k ∣ Q := by
    refine dvd_pow_sub_of_forall_deriv_eval_eq_zero (y₀ : ℂ) k Q fun r hr ↦ ?_
    rw [← iteratedDeriv_poly_eval_real Q r y₀, (hQ_ev y₀ hy₀.le).iteratedDeriv_eq r,
      iteratedDeriv_fun_mul ((hP_cd y₀).of_le le_top)
        ((cayleyH1_contDiffAt hre hy₀.le).of_le le_top)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hvan_c (r - i) (by omega), mul_zero]
  have hcop : IsCoprime ((X - C (0 : ℂ)) ^ m) ((X - C (y₀ : ℂ)) ^ k) := by
    refine IsCoprime.pow ?_
    have hyc : (y₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy₀.ne'
    refine ⟨C ((y₀ : ℂ)⁻¹), C (-(y₀ : ℂ)⁻¹), ?_⟩
    have hcalc : C ((y₀ : ℂ)⁻¹) * (X - C (0 : ℂ)) + C (-(y₀ : ℂ)⁻¹) * (X - C (y₀ : ℂ)) =
        C ((y₀ : ℂ)⁻¹ * (y₀ : ℂ)) := by
      simp only [map_zero, sub_zero, map_neg, map_mul]; ring
    rw [hcalc, inv_mul_cancel₀ hyc, map_one]
  have hdvd_prod : (X - C (0 : ℂ)) ^ m * (X - C (y₀ : ℂ)) ^ k ∣ Q :=
    hcop.mul_dvd hdvd0 hdvd_y0
  have hdeg_ge : m + k ≤ Q.natDegree := by
    have h1 := Polynomial.natDegree_le_of_dvd hdvd_prod hQ_ne
    have hmon1 : ((X - C (0 : ℂ)) ^ m).Monic := (Polynomial.monic_X_sub_C 0).pow m
    have hmon2 : ((X - C (y₀ : ℂ)) ^ k).Monic := (Polynomial.monic_X_sub_C (y₀ : ℂ)).pow k
    rw [hmon1.natDegree_mul hmon2, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, mul_one, mul_one] at h1
    exact h1
  have hdeg_le : Q.natDegree ≤ 2 * (d - 1) := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ ↦ ?_⟩
    calc (C (w j * ((w j) ^ 2 - 1)) *
            ∏ i ∈ Finset.univ.erase j, (1 + C ((w i) ^ 2) * X) ^ 2).natDegree
        ≤ (C (w j * ((w j) ^ 2 - 1))).natDegree +
            (∏ i ∈ Finset.univ.erase j, (1 + C ((w i) ^ 2) * X) ^ 2).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + ∑ i ∈ Finset.univ.erase j, ((1 + C ((w i) ^ 2) * X) ^ 2).natDegree := by
          rw [Polynomial.natDegree_C]
          exact Nat.add_le_add_left (Polynomial.natDegree_prod_le _ _) 0
      _ ≤ ∑ _i ∈ Finset.univ.erase j, 2 := by
          rw [zero_add]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hlin : (C ((w i) ^ 2) * X).natDegree ≤ 1 := by
            rw [← pow_one (X : ℂ[X])]
            exact Polynomial.natDegree_C_mul_X_pow_le ((w i) ^ 2) 1
          calc ((1 + C ((w i) ^ 2) * X) ^ 2).natDegree
              ≤ 2 * (1 + C ((w i) ^ 2) * X).natDegree := Polynomial.natDegree_pow_le
            _ ≤ 2 * 1 := Nat.mul_le_mul_left 2
                ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) hlin))
            _ = 2 := mul_one 2
      _ = 2 * (d - 1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_comm]
  omega

private lemma cayley_exists_deriv_ne_zero_of_ne_zero {d : ℕ} {w : Fin d → ℂ}
    (hre : ∀ j, 0 < (w j).re)
    (hconj : ∃ e : Equiv.Perm (Fin d), ∀ j, starRingEnd ℂ (w j) = w (e j))
    {m k : ℕ} (hdeg : 2 * (d - 1) < m + k)
    (hvan0 : ∀ r < m, iteratedDeriv r (cayleyH1 w) 0 = 0)
    (hne0 : iteratedDeriv m (cayleyH1 w) 0 ≠ 0)
    {θ : ℝ} (hθ1 : -Real.pi < θ) (hθ2 : θ < Real.pi) (hθ0 : θ ≠ 0) :
    ∃ r, 2 ≤ r ∧ r ≤ k + 1 ∧
      iteratedDeriv r (blaschkeArg (fun j ↦ (w j - 1) / (w j + 1))) θ ≠ 0 := by
  let σ : Fin d → ℂ := fun j ↦ (w j - 1) / (w j + 1)
  obtain ⟨hσ, hcayley, _⟩ := cayley_formulas hre hconj
  let φ : ℝ → ℝ := fun x ↦ -2 * Real.arctan x
  have hφ_cd : ContDiff ℝ ⊤ φ := contDiff_const.mul Real.contDiff_arctan
  have hφ_ne : ∀ x : ℝ, deriv φ x ≠ 0 := fun x ↦ by
    have hd1 : HasDerivAt φ (-2 / (1 + x ^ 2)) x := by
      have h := (Real.hasDerivAt_arctan x).const_mul (-2)
      refine h.congr_deriv ?_; ring
    rw [hd1.deriv]; exact div_ne_zero (by norm_num) (by positivity)
  let g : ℝ → ℝ := iteratedDeriv 2 (blaschkeArg σ)
  have hg_cd : ContDiff ℝ ⊤ g := by
    dsimp only [g]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (contDiff_blaschkeArg hσ).deriv'.deriv'
  have hcomp_eq : g ∘ φ = fun x : ℝ ↦ (cayleyH1 w (x ^ 2)).re * (x * (1 + x ^ 2)) := by
    ext x; dsimp only [g, φ, Function.comp_def]; rw [hcayley x]; ring
  let x₀ : ℝ := -Real.tan (θ / 2)
  have hφx : φ x₀ = θ := by
    dsimp only [φ, x₀]
    rw [Real.arctan_neg, Real.arctan_tan (by linarith) (by linarith)]
    ring
  have hx₀_ne : x₀ ≠ 0 := fun hx0 ↦ hθ0 (by rw [← hφx, hx0]; simp [φ])
  have hy₀ : 0 < x₀ ^ 2 := sq_pos_of_ne_zero hx₀_ne
  have hnot := cayleyH1_not_vanish_nonzero hre hconj hdeg hvan0 hne0 hy₀
  have hH1_re_cd : ContDiffAt ℝ ⊤ (fun t ↦ (cayleyH1 w t).re) (x₀ ^ 2) :=
    Complex.reCLM.contDiff.contDiffAt.comp (x₀ ^ 2) (cayleyH1_contDiffAt hre hy₀.le)
  have hsq_cd : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ x ^ 2) x₀ := contDiffAt_id.pow 2
  have hsq_ne : deriv (fun x : ℝ ↦ x ^ 2) x₀ ≠ 0 := by
    rw [(show HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x₀) x₀ by
      simpa using hasDerivAt_pow 2 x₀).deriv]
    exact mul_ne_zero two_ne_zero hx₀_ne
  have hnot_q : ¬ ∀ r < k, iteratedDeriv r (fun x : ℝ ↦ (cayleyH1 w (x ^ 2)).re) x₀ = 0 :=
    fun hq ↦ hnot ((forall_iteratedDeriv_comp_eq_zero_iff hsq_cd hsq_ne k hH1_re_cd).mp hq)
  have hnot_comp : ¬ ∀ r < k, iteratedDeriv r (g ∘ φ) x₀ = 0 := fun hc ↦ by
    apply hnot_q
    have hfac_cd : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ x * (1 + x ^ 2)) x₀ :=
      contDiffAt_id.mul (contDiffAt_const.add (contDiffAt_id.pow 2))
    have hfac_ne : x₀ * (1 + x₀ ^ 2) ≠ 0 := mul_ne_zero hx₀_ne (by positivity)
    have hq_cd : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ (cayleyH1 w (x ^ 2)).re) x₀ :=
      ContDiffAt.comp (f := fun x : ℝ ↦ x ^ 2) (g := fun t ↦ (cayleyH1 w t).re) x₀ hH1_re_cd hsq_cd
    exact (forall_iteratedDeriv_mul_eq_zero_iff hq_cd hfac_cd hfac_ne k).mp (hcomp_eq ▸ hc)
  have hnot_g : ¬ ∀ r < k, iteratedDeriv r g θ = 0 := fun hg ↦
    hnot_comp ((forall_iteratedDeriv_comp_eq_zero_iff hφ_cd.contDiffAt (hφ_ne x₀) k
      (hφx ▸ hg_cd.contDiffAt)).mpr (hφx ▸ hg))
  push Not at hnot_g
  obtain ⟨r, hrk, hrne⟩ := hnot_g
  refine ⟨r + 2, by omega, by omega, ?_⟩
  have hshift : iteratedDeriv r g θ = iteratedDeriv (r + 2) (blaschkeArg σ) θ := by
    dsimp only [g]
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply]
  exact hshift ▸ hrne

private lemma cayley_orderAt_zero_eq {d : ℕ} {w : Fin d → ℂ}
    (hre : ∀ j, 0 < (w j).re)
    (hconj : ∃ e : Equiv.Perm (Fin d), ∀ j, starRingEnd ℂ (w j) = w (e j))
    (hne : ∃ j, (w j - 1) / (w j + 1) ≠ 0)
    {p : ℕ} (hq_van : ∀ r < p, iteratedDeriv r (fun x : ℝ ↦ (cayleyH1 w (x ^ 2)).re) 0 = 0)
    (hq_ne : iteratedDeriv p (fun x : ℝ ↦ (cayleyH1 w (x ^ 2)).re) 0 ≠ 0) :
    blaschkeOrderAt (fun j ↦ (w j - 1) / (w j + 1)) 0 = p + 3 := by
  let σ : Fin d → ℂ := fun j ↦ (w j - 1) / (w j + 1)
  obtain ⟨hσ, hcayley, _⟩ := cayley_formulas hre hconj
  let φ : ℝ → ℝ := fun x ↦ -2 * Real.arctan x
  have hφ_cd : ContDiff ℝ ⊤ φ := contDiff_const.mul Real.contDiff_arctan
  have hφ_ne : deriv φ 0 ≠ 0 := by
    have hd1 : HasDerivAt φ (-2 / (1 + (0 : ℝ) ^ 2)) 0 := by
      have h := (Real.hasDerivAt_arctan 0).const_mul (-2)
      refine h.congr_deriv ?_; ring
    rw [hd1.deriv]; norm_num
  have hφ0 : φ 0 = 0 := by simp [φ]
  let g : ℝ → ℝ := iteratedDeriv 2 (blaschkeArg σ)
  have hg_cd : ContDiff ℝ ⊤ g := by
    dsimp only [g]
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (contDiff_blaschkeArg hσ).deriv'.deriv'
  have hcomp_eq : g ∘ φ = fun x : ℝ ↦ x * ((1 + x ^ 2) * (cayleyH1 w (x ^ 2)).re) := by
    ext x; dsimp only [g, φ, Function.comp_def]; rw [hcayley x]; ring
  let q : ℝ → ℝ := fun x ↦ (cayleyH1 w (x ^ 2)).re
  have hH1_re_cd0 : ContDiffAt ℝ ⊤ (fun t ↦ (cayleyH1 w t).re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp 0 (cayleyH1_contDiffAt hre le_rfl)
  have hH1_re_cd : ContDiffAt ℝ ⊤ (fun t ↦ (cayleyH1 w t).re) ((fun x : ℝ ↦ x ^ 2) 0) := by
    simpa using hH1_re_cd0
  have hq_cd : ContDiffAt ℝ ⊤ q 0 :=
    ContDiffAt.comp (f := fun x : ℝ ↦ x ^ 2) (g := fun t ↦ (cayleyH1 w t).re) 0
      hH1_re_cd (contDiffAt_id.pow 2)
  have h1x_cd : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ 1 + x ^ 2) 0 :=
    contDiffAt_const.add (contDiffAt_id.pow 2)
  have hG_van : ∀ r < p, iteratedDeriv r (fun x : ℝ ↦ (1 + x ^ 2) * q x) 0 = 0 := by
    have hcomm : (fun x : ℝ ↦ (1 + x ^ 2) * q x) = fun x : ℝ ↦ q x * (1 + x ^ 2) := by
      ext x; ring
    rw [hcomm]
    exact (forall_iteratedDeriv_mul_eq_zero_iff hq_cd h1x_cd (by norm_num) p).mpr hq_van
  have hG_ne : iteratedDeriv p (fun x : ℝ ↦ (1 + x ^ 2) * q x) 0 ≠ 0 := by
    intro h0
    have hall : ∀ r < p + 1, iteratedDeriv r (fun x : ℝ ↦ q x * (1 + x ^ 2)) 0 = 0 := fun r hr ↦ by
      have hcomm : (fun x : ℝ ↦ q x * (1 + x ^ 2)) = fun x : ℝ ↦ (1 + x ^ 2) * q x := by
        ext x; ring
      rw [hcomm]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hrl
      · exact h0
      · exact hG_van r hrl
    exact hq_ne ((forall_iteratedDeriv_mul_eq_zero_iff hq_cd h1x_cd (by norm_num) (p + 1)).mp
      hall p (Nat.lt_succ_self p))
  have hcomp_van : ∀ r < p + 1, iteratedDeriv r (g ∘ φ) 0 = 0 := fun r hr ↦ by
    rw [hcomp_eq]
    cases r with
    | zero => simp
    | succ r =>
      rw [iteratedDeriv_mul_id_zero (h1x_cd.mul hq_cd) r, hG_van r (by omega), mul_zero]
  have hcomp_ne : iteratedDeriv (p + 1) (g ∘ φ) 0 ≠ 0 := by
    rw [hcomp_eq, iteratedDeriv_mul_id_zero (h1x_cd.mul hq_cd) p]
    exact mul_ne_zero (by positivity) hG_ne
  have hg_van : ∀ r < p + 1, iteratedDeriv r g 0 = 0 := by
    have h := (forall_iteratedDeriv_comp_eq_zero_iff hφ_cd.contDiffAt hφ_ne (p + 1)
      (hφ0 ▸ hg_cd.contDiffAt)).mp hcomp_van
    simpa [hφ0] using h
  have hshift : ∀ r : ℕ, iteratedDeriv (r + 2) (blaschkeArg σ) 0 = iteratedDeriv r g 0 := fun r ↦ by
    dsimp only [g]
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      ← Function.iterate_add_apply]
  rw [blaschkeOrderAt_eq_iff hσ hne (by omega : 2 ≤ p + 3)]
  refine ⟨fun r hr2 hrp ↦ ?_, ?_⟩
  · have : r = (r - 2) + 2 := by omega
    rw [this, hshift]; exact hg_van (r - 2) (by omega)
  · rw [show p + 3 = (p + 1) + 2 by omega, hshift]
    intro hgp
    have hg_all : ∀ r < p + 2, iteratedDeriv r g (φ 0) = 0 := fun r hr ↦ by
      rw [hφ0]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hrl
      · exact hgp
      · exact hg_van r hrl
    exact hcomp_ne ((forall_iteratedDeriv_comp_eq_zero_iff hφ_cd.contDiffAt hφ_ne (p + 2)
      (hφ0 ▸ hg_cd.contDiffAt)).mpr hg_all (p + 1) (Nat.lt_succ_self _))

private lemma cayley_blaschkeMaxOrder_eq_five {d : ℕ} (hd : d = 2) {w : Fin d → ℂ}
    (hw1 : ∀ j, w j ≠ 1) (hre : ∀ j, 0 < (w j).re)
    (hconj : ∃ e : Equiv.Perm (Fin d), ∀ j, starRingEnd ℂ (w j) = w (e j))
    (h13 : ∑ j : Fin d, ((w j) ^ 3 - w j) = 0)
    (h35 : ∑ j : Fin d, ((w j) ^ 5 - (w j) ^ 3) ≠ 0)
    (hinv : ∑ j : Fin d, ((w j)⁻¹ - ((w j) ^ 3)⁻¹).re ≠ 0) :
    blaschkeMaxOrder (fun j ↦ (w j - 1) / (w j + 1)) = 5 := by
  let σ : Fin d → ℂ := fun j ↦ (w j - 1) / (w j + 1)
  obtain ⟨hσ, _, hpi⟩ := cayley_formulas hre hconj
  have hne : ∃ j : Fin d, σ j ≠ 0 :=
    ⟨⟨0, by omega⟩, (cayley_mem_ball_and_ne_zero (hw1 _) (hre _)).2⟩
  obtain ⟨hh1_0, hh1_1, _⟩ := cayleyH1_derivs_zero hre
  have hH1_re_cd : ContDiffAt ℝ ⊤ (fun t ↦ (cayleyH1 w t).re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp 0 (cayleyH1_contDiffAt hre le_rfl)
  have hH1_0 : cayleyH1 w 0 = 0 := by rw [hh1_0, h13]
  have hH1_1 : deriv (cayleyH1 w) 0 ≠ 0 := by
    rw [hh1_1]; exact mul_ne_zero (by norm_num) h35
  have hH1_re_1 : deriv (fun y ↦ (cayleyH1 w y).re) 0 ≠ 0 := fun h0 ↦ hH1_1 (by
    have heq : cayleyH1 w = fun y : ℝ ↦ ((cayleyH1 w y).re : ℂ) :=
      funext fun y ↦ (cayleyH1_real hconj y).symm
    rw [heq, ← iteratedDeriv_one, iteratedDeriv_ofReal_eq hH1_re_cd 1,
      iteratedDeriv_one, h0, Complex.ofReal_zero])
  have hq_vals := iteratedDeriv_comp_sq_zero hH1_re_cd
  have hord0 : blaschkeOrderAt σ 0 = 5 :=
    cayley_orderAt_zero_eq hre hconj hne (p := 2)
      (fun r hr ↦ by
        interval_cases r
        · exact hq_vals.1.trans (by rw [hH1_0, Complex.zero_re])
        · exact hq_vals.2.1)
      (by rw [hq_vals.2.2.1]; exact mul_ne_zero two_ne_zero hH1_re_1)
  rw [blaschkeMaxOrder_eq_iff hσ hne]
  refine ⟨⟨0, ⟨le_rfl, by positivity⟩, hord0⟩, blaschkeOrderAt_le_of_periodic hσ fun θ hθ ↦ ?_⟩
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt_pi
  · exact ⟨3, by omega, by omega, by rw [hpi]; exact mul_ne_zero (by norm_num) hinv⟩
  · by_cases hθ0 : θ = 0
    · subst hθ0
      exact ⟨5, by omega, le_rfl, ((blaschkeOrderAt_eq_iff hσ hne (by omega)).mp hord0).2⟩
    · obtain ⟨r, hr2, hr4, hrne⟩ := cayley_exists_deriv_ne_zero_of_ne_zero hre hconj
        (m := 1) (k := 3) (by omega)
        (fun r hr ↦ by rw [show r = 0 by omega, iteratedDeriv_zero]; exact hH1_0)
        (by simpa using hH1_1) hθ.1 hlt_pi hθ0
      exact ⟨r, hr2, by omega, hrne⟩

/-! ### Section 3: Examples 1 & 2 ($N = 5$, Degree $2$) and Example 3 ($N = 7$, Degree $4$) -/

/-- Conjugate-pair degree-$2$ zero tuple associated to $w \in \mathbb{C}$:
$\lambda_1 = (w - 1)/(w + 1)$ and $\lambda_2 = (\overline{w} - 1)/(\overline{w} + 1)$. -/
def example1Zeros (w : ℂ) : Fin 2 → ℂ :=
  ![(w - 1) / (w + 1), (starRingEnd ℂ w - 1) / (starRingEnd ℂ w + 1)]

/-- Definitional unfolding of `example1Zeros`. -/
theorem example1Zeros_def (w : ℂ) :
    example1Zeros w = ![(w - 1) / (w + 1), (starRingEnd ℂ w - 1) / (starRingEnd ℂ w + 1)] :=
  rfl

/-- Every zero in `example1Zeros w` lies in $\mathbb{D} \setminus \{0\}$ whenever
$w \ne 1$ and $\mathrm{Re}\, w > 0$. -/
theorem example1Zeros_mem_ball_and_ne_zero {w : ℂ} (hw1 : w ≠ 1) (hwre : 0 < w.re) (j : Fin 2) :
    example1Zeros w j ∈ Metric.ball (0 : ℂ) 1 ∧ example1Zeros w j ≠ 0 := by
  fin_cases j
  · exact cayley_mem_ball_and_ne_zero hw1 hwre
  · refine cayley_mem_ball_and_ne_zero (fun h ↦ hw1 ?_) (by simpa using hwre)
    have := congrArg (starRingEnd ℂ) h; simpa using this

/-- The conjugate-pair degree-$2$ Blaschke product with Cayley parameter $w \in \mathbb{C}
\setminus \{1\}$ ($\mathrm{Re}\, w > 0$, $\mathrm{Re}\, w = \mathrm{Re}(w^3) \ne \mathrm{Re}(w^5)$,
$\mathrm{Re}(w^{-1}) \ne \mathrm{Re}(w^{-3})$) has maximal critical order $5$. -/
theorem blaschkeMaxOrder_example1_eq_five {w : ℂ} (hw1 : w ≠ 1) (hwre : 0 < w.re)
    (h13 : w.re = (w ^ 3).re) (h35 : (w ^ 3).re ≠ (w ^ 5).re)
    (hinv : w⁻¹.re ≠ (w ^ 3)⁻¹.re) :
    blaschkeMaxOrder (example1Zeros w) = 5 := by
  let ww : Fin 2 → ℂ := ![w, starRingEnd ℂ w]
  have heq : example1Zeros w = fun j ↦ (ww j - 1) / (ww j + 1) := by
    ext j; fin_cases j <;> rfl
  rw [heq]
  refine cayley_blaschkeMaxOrder_eq_five rfl ?_ ?_ ⟨Equiv.swap 0 1, ?_⟩ ?_ ?_ ?_
  · intro j; fin_cases j
    · exact hw1
    · intro h; apply hw1
      change starRingEnd ℂ w = 1 at h
      simpa using congrArg (starRingEnd ℂ) h
  · intro j; fin_cases j <;> simpa [ww] using hwre
  · intro j; fin_cases j <;> simp [ww]
  · simp only [Fin.sum_univ_two, ww, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : w ^ 3 - w + ((starRingEnd ℂ w) ^ 3 - starRingEnd ℂ w) =
        ((2 * ((w ^ 3).re - w.re) : ℝ) : ℂ) := by
      rw [← map_pow, ← map_sub]
      have h2 := Complex.add_conj (w ^ 3 - w)
      push_cast; simpa using h2
    rw [h1, ← h13]; simp
  · simp only [Fin.sum_univ_two, ww, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : w ^ 5 - w ^ 3 + ((starRingEnd ℂ w) ^ 5 - (starRingEnd ℂ w) ^ 3) =
        ((2 * ((w ^ 5).re - (w ^ 3).re) : ℝ) : ℂ) := by
      rw [← map_pow, ← map_pow, ← map_sub]
      have h2 := Complex.add_conj (w ^ 5 - w ^ 3)
      push_cast; simpa using h2
    rw [h1]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h35.symm))
  · simp only [Fin.sum_univ_two, ww, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← map_inv₀, ← map_pow, ← map_sub, Complex.conj_re]
    intro h; apply hinv
    simp only [Complex.sub_re] at h; linarith

/-- Explicit witness $w = 2 + \mathrm{i}$ satisfying all moment conditions of the conjugate-pair
degree-$2$ family with maximal critical order $5$. -/
theorem example1_witness_satisfies :
    let w : ℂ := 2 + Complex.I
    w ≠ 1 ∧ 0 < w.re ∧ w.re = (w ^ 3).re ∧ (w ^ 3).re ≠ (w ^ 5).re ∧
      w⁻¹.re ≠ (w ^ 3)⁻¹.re := by
  intro w
  have hwre : w.re = 2 := by simp [w]
  have hwim : w.im = 1 := by simp [w]
  have hw3 : w ^ 3 = 2 + 11 * Complex.I := by
    dsimp only [w]
    linear_combination (6 + Complex.I) * Complex.I_sq
  have hw5 : w ^ 5 = -38 + 41 * Complex.I := by
    rw [show w ^ 5 = w ^ 3 * (w ^ 2) by ring, hw3]
    dsimp only [w]
    linear_combination (46 + 11 * Complex.I) * Complex.I_sq
  have h1 : w ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [w] at this
  have hinv1 : w⁻¹.re = 2 / 5 := by
    rw [Complex.inv_re, Complex.normSq_apply, hwre, hwim]; norm_num
  have hinv3 : (w ^ 3)⁻¹.re = 2 / 125 := by
    rw [Complex.inv_re, hw3, Complex.normSq_apply]; simp; norm_num
  refine ⟨h1, by linarith, ?_, ?_, ?_⟩
  · rw [hw3]; simp [w]
  · rw [hw3, hw5]; simp; norm_num
  · rw [hinv1, hinv3]; norm_num

/-- Real-diameter degree-$2$ zero tuple associated to $w_1, w_2 \in \mathbb{R}$:
$\lambda_j = (w_j - 1)/(w_j + 1)$ for $j = 1, 2$. -/
def example2Zeros (w₁ w₂ : ℝ) : Fin 2 → ℂ :=
  ![(((w₁ - 1) / (w₁ + 1) : ℝ) : ℂ), (((w₂ - 1) / (w₂ + 1) : ℝ) : ℂ)]

/-- Definitional unfolding of `example2Zeros`. -/
theorem example2Zeros_def (w₁ w₂ : ℝ) :
    example2Zeros w₁ w₂ = ![(((w₁ - 1) / (w₁ + 1) : ℝ) : ℂ), (((w₂ - 1) / (w₂ + 1) : ℝ) : ℂ)] :=
  rfl

/-- Every zero in `example2Zeros w₁ w₂` lies in $\mathbb{D} \setminus \{0\}$ whenever
$w_1, w_2 \in (0, \infty) \setminus \{1\}$. -/
theorem example2Zeros_mem_ball_and_ne_zero {w₁ w₂ : ℝ}
    (hw₁0 : 0 < w₁) (hw₁1 : w₁ ≠ 1) (hw₂0 : 0 < w₂) (hw₂1 : w₂ ≠ 1) (j : Fin 2) :
    example2Zeros w₁ w₂ j ∈ Metric.ball (0 : ℂ) 1 ∧ example2Zeros w₁ w₂ j ≠ 0 := by
  fin_cases j
  · simpa [example2Zeros] using
      cayley_mem_ball_and_ne_zero (w := (w₁ : ℂ)) (by exact_mod_cast hw₁1) (by simpa using hw₁0)
  · simpa [example2Zeros] using
      cayley_mem_ball_and_ne_zero (w := (w₂ : ℂ)) (by exact_mod_cast hw₂1) (by simpa using hw₂0)

/-- The real-zero degree-$2$ Blaschke product with Cayley parameters
$w_1, w_2 \in (0, \infty) \setminus \{1\}$ satisfying
$w_1 + w_2 = w_1^3 + w_2^3 \ne w_1^5 + w_2^5$ and
$w_1^{-1} + w_2^{-1} \ne w_1^{-3} + w_2^{-3}$ has maximal critical order $5$. -/
theorem blaschkeMaxOrder_example2_eq_five {w₁ w₂ : ℝ}
    (hw₁0 : 0 < w₁) (hw₁1 : w₁ ≠ 1) (hw₂0 : 0 < w₂) (hw₂1 : w₂ ≠ 1)
    (h13 : w₁ + w₂ = w₁ ^ 3 + w₂ ^ 3) (h35 : w₁ ^ 3 + w₂ ^ 3 ≠ w₁ ^ 5 + w₂ ^ 5)
    (hinv : w₁⁻¹ + w₂⁻¹ ≠ w₁⁻¹ ^ 3 + w₂⁻¹ ^ 3) :
    blaschkeMaxOrder (example2Zeros w₁ w₂) = 5 := by
  let ww : Fin 2 → ℂ := ![(w₁ : ℂ), (w₂ : ℂ)]
  have heq : example2Zeros w₁ w₂ = fun j ↦ (ww j - 1) / (ww j + 1) := by
    ext j; fin_cases j <;> simp [example2Zeros, ww]
  rw [heq]
  refine cayley_blaschkeMaxOrder_eq_five rfl ?_ ?_ ⟨Equiv.refl _, ?_⟩ ?_ ?_ ?_
  · intro j; fin_cases j <;> simpa [ww] using (by assumption)
  · intro j; fin_cases j <;> simpa [ww] using (by assumption)
  · intro j; fin_cases j <;> simp [ww]
  · simp only [Fin.sum_univ_two, ww, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact_mod_cast (by linarith : (w₁ ^ 3 - w₁) + (w₂ ^ 3 - w₂) = 0)
  · simp only [Fin.sum_univ_two, ww, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : (w₁ ^ 5 - w₁ ^ 3) + (w₂ ^ 5 - w₂ ^ 3) ≠ 0 := fun h ↦ h35 (by linarith)
    exact_mod_cast hne
  · simp only [Fin.sum_univ_two, ww, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_re]
    intro h; apply hinv
    rw [inv_pow, inv_pow]; linarith

/-- Explicit witness $w_1 = 1/2$, $w_2 = (1 + \sqrt{13})/4$ satisfying all moment conditions of
the real-zero degree-$2$ family with maximal critical order $5$. -/
theorem example2_witness_satisfies :
    let w₁ : ℝ := 1 / 2
    let w₂ : ℝ := (1 + Real.sqrt 13) / 4
    0 < w₁ ∧ w₁ ≠ 1 ∧ 0 < w₂ ∧ w₂ ≠ 1 ∧
      w₁ + w₂ = w₁ ^ 3 + w₂ ^ 3 ∧ w₁ ^ 3 + w₂ ^ 3 ≠ w₁ ^ 5 + w₂ ^ 5 ∧
      w₁⁻¹ + w₂⁻¹ ≠ w₁⁻¹ ^ 3 + w₂⁻¹ ^ 3 := by
  intro w₁ w₂
  set s : ℝ := Real.sqrt 13
  have hs2 : s ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs3 : 3 < s := by
    have h1 : (3 : ℝ) ^ 2 < s ^ 2 := by rw [hs2]; norm_num
    nlinarith [Real.sqrt_nonneg 13]
  have hw₂_pos : 0 < w₂ := by dsimp only [w₂]; linarith
  have hw₂_ne1 : w₂ ≠ 1 := by dsimp only [w₂]; linarith
  have hval3 : ((1 + s) / 4) ^ 3 = (5 + 2 * s) / 8 := by
    linear_combination (3 + s) / 64 * hs2
  have hval5 : ((1 + s) / 4) ^ 5 = (61 + 19 * s) / 64 := by
    linear_combination (10 + 10 * s + 5 * s ^ 2 + s ^ 3 + 65 + 13 * s) / 1024 * hs2
  have h13 : w₁ + w₂ = w₁ ^ 3 + w₂ ^ 3 := by
    dsimp only [w₁, w₂]; rw [hval3]; linarith
  have h35 : w₁ ^ 3 + w₂ ^ 3 ≠ w₁ ^ 5 + w₂ ^ 5 := by
    dsimp only [w₁, w₂]; rw [hval3, hval5]; linarith
  have hinv : w₁⁻¹ + w₂⁻¹ ≠ w₁⁻¹ ^ 3 + w₂⁻¹ ^ 3 := by
    have hw₂_inv : w₂⁻¹ = (s - 1) / 3 := by
      refine inv_eq_of_mul_eq_one_right ?_
      dsimp only [w₂]; linear_combination (1 / 12 : ℝ) * hs2
    rw [show w₁⁻¹ = 2 by norm_num [w₁], hw₂_inv]
    have hcube : ((s - 1) / 3) ^ 3 = (16 * s - 40) / 27 := by
      linear_combination (s - 3) / 27 * hs2
    rw [hcube]; linarith
  exact ⟨by norm_num [w₁], by norm_num [w₁], hw₂_pos, hw₂_ne1, h13, h35, hinv⟩

/-- Conjugate-symmetric degree-$4$ zero tuple associated to $w_1, w_2 \in \mathbb{C}$:
two conjugate pairs $(w_j - 1)/(w_j + 1)$ and $(\overline{w_j} - 1)/(\overline{w_j} + 1)$
for $j = 1, 2$. -/
def example3Zeros (w₁ w₂ : ℂ) : Fin 4 → ℂ :=
  ![(w₁ - 1) / (w₁ + 1), (w₂ - 1) / (w₂ + 1),
    (starRingEnd ℂ w₁ - 1) / (starRingEnd ℂ w₁ + 1),
    (starRingEnd ℂ w₂ - 1) / (starRingEnd ℂ w₂ + 1)]

/-- Definitional unfolding of `example3Zeros`. -/
theorem example3Zeros_def (w₁ w₂ : ℂ) :
    example3Zeros w₁ w₂ =
      ![(w₁ - 1) / (w₁ + 1), (w₂ - 1) / (w₂ + 1),
        (starRingEnd ℂ w₁ - 1) / (starRingEnd ℂ w₁ + 1),
        (starRingEnd ℂ w₂ - 1) / (starRingEnd ℂ w₂ + 1)] :=
  rfl

/-- Every zero in `example3Zeros w₁ w₂` lies in $\mathbb{D} \setminus \{0\}$ whenever
$w_1, w_2 \in \mathbb{C} \setminus \{1\}$ have positive real parts. -/
theorem example3Zeros_mem_ball_and_ne_zero {w₁ w₂ : ℂ}
    (hw₁1 : w₁ ≠ 1) (hw₂1 : w₂ ≠ 1) (hw₁re : 0 < w₁.re) (hw₂re : 0 < w₂.re) (j : Fin 4) :
    example3Zeros w₁ w₂ j ∈ Metric.ball (0 : ℂ) 1 ∧ example3Zeros w₁ w₂ j ≠ 0 := by
  fin_cases j
  · exact cayley_mem_ball_and_ne_zero hw₁1 hw₁re
  · exact cayley_mem_ball_and_ne_zero hw₂1 hw₂re
  · exact cayley_mem_ball_and_ne_zero
      (fun h ↦ hw₁1 (by simpa using congrArg (starRingEnd ℂ) h)) (by simpa using hw₁re)
  · exact cayley_mem_ball_and_ne_zero
      (fun h ↦ hw₂1 (by simpa using congrArg (starRingEnd ℂ) h)) (by simpa using hw₂re)

/-- The conjugate-symmetric degree-$4$ Blaschke product with Cayley parameters
$w_1, w_2 \in \mathbb{C} \setminus \{1\}$ ($\mathrm{Re}\, w_1, \mathrm{Re}\, w_2 > 0$,
$\mathrm{Re}(w_1 + w_2) = \mathrm{Re}(w_1^3 + w_2^3) = \mathrm{Re}(w_1^5 + w_2^5) \ne
\mathrm{Re}(w_1^7 + w_2^7)$, $\mathrm{Re}(w_1^{-1} + w_2^{-1}) \ne
\mathrm{Re}(w_1^{-3} + w_2^{-3})$) has maximal critical order $7$. -/
theorem blaschkeMaxOrder_example3_eq_seven {w₁ w₂ : ℂ}
    (hw₁1 : w₁ ≠ 1) (hw₂1 : w₂ ≠ 1) (hw₁re : 0 < w₁.re) (hw₂re : 0 < w₂.re)
    (h13 : (w₁ + w₂).re = (w₁ ^ 3 + w₂ ^ 3).re)
    (h35 : (w₁ ^ 3 + w₂ ^ 3).re = (w₁ ^ 5 + w₂ ^ 5).re)
    (h57 : (w₁ ^ 5 + w₂ ^ 5).re ≠ (w₁ ^ 7 + w₂ ^ 7).re)
    (hinv : (w₁⁻¹ + w₂⁻¹).re ≠ (w₁⁻¹ ^ 3 + w₂⁻¹ ^ 3).re) :
    blaschkeMaxOrder (example3Zeros w₁ w₂) = 7 := by
  let ww : Fin 4 → ℂ := ![w₁, w₂, starRingEnd ℂ w₁, starRingEnd ℂ w₂]
  have heq : example3Zeros w₁ w₂ = fun j ↦ (ww j - 1) / (ww j + 1) := by
    ext j; fin_cases j <;> rfl
  rw [heq]
  have hre : ∀ j : Fin 4, 0 < (ww j).re := fun j ↦ by
    fin_cases j <;> simp [ww, hw₁re, hw₂re]
  let e : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hconj : ∃ e' : Equiv.Perm (Fin 4), ∀ j, starRingEnd ℂ (ww j) = ww (e' j) :=
    ⟨e, fun j ↦ by fin_cases j <;> simp [e, ww, Equiv.swap_apply_def]⟩
  obtain ⟨hσ, _, hpi⟩ := cayley_formulas hre hconj
  let σ : Fin 4 → ℂ := fun j ↦ (ww j - 1) / (ww j + 1)
  have hne : ∃ j : Fin 4, σ j ≠ 0 :=
    ⟨0, by rw [show σ 0 = example3Zeros w₁ w₂ 0 from (congrFun heq 0).symm]
           exact (example3Zeros_mem_ball_and_ne_zero hw₁1 hw₂1 hw₁re hw₂re 0).2⟩
  obtain ⟨hh1_0, hh1_1, hh1_2⟩ := cayleyH1_derivs_zero hre
  have hsum_pow : ∀ a b : ℕ, ∑ j : Fin 4, ((ww j) ^ a - (ww j) ^ b) =
      ((2 * ((w₁ ^ a + w₂ ^ a).re - (w₁ ^ b + w₂ ^ b).re) : ℝ) : ℂ) := fun a b ↦ by
    rw [Fin.sum_univ_four]
    change (w₁ ^ a - w₁ ^ b) + (w₂ ^ a - w₂ ^ b) +
        ((starRingEnd ℂ w₁) ^ a - (starRingEnd ℂ w₁) ^ b) +
        ((starRingEnd ℂ w₂) ^ a - (starRingEnd ℂ w₂) ^ b) = _
    have h1 := Complex.add_conj ((w₁ ^ a + w₂ ^ a) - (w₁ ^ b + w₂ ^ b))
    have h2 : (w₁ ^ a - w₁ ^ b) + (w₂ ^ a - w₂ ^ b) +
        ((starRingEnd ℂ w₁) ^ a - (starRingEnd ℂ w₁) ^ b) +
        ((starRingEnd ℂ w₂) ^ a - (starRingEnd ℂ w₂) ^ b) =
        ((w₁ ^ a + w₂ ^ a) - (w₁ ^ b + w₂ ^ b)) +
          starRingEnd ℂ ((w₁ ^ a + w₂ ^ a) - (w₁ ^ b + w₂ ^ b)) := by
      simp only [map_sub, map_add, map_pow]; ring
    rw [h2, h1]; push_cast; simp
  have hH1_0 : cayleyH1 ww 0 = 0 := by
    rw [hh1_0, show ∑ j : Fin 4, ((ww j) ^ 3 - ww j) = ∑ j : Fin 4, ((ww j) ^ 3 - (ww j) ^ 1) by
      simp, hsum_pow 3 1]; simp [h13]
  have hH1_1 : deriv (cayleyH1 ww) 0 = 0 := by
    rw [hh1_1, hsum_pow 5 3]; simp [h35]
  have hH1_2 : iteratedDeriv 2 (cayleyH1 ww) 0 ≠ 0 := by
    rw [hh1_2, hsum_pow 7 5]
    refine mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h57.symm)))
  have hH1_re_cd : ContDiffAt ℝ ⊤ (fun t ↦ (cayleyH1 ww t).re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp 0 (cayleyH1_contDiffAt hre le_rfl)
  have hH1_re_eq : ∀ r : ℕ, ((iteratedDeriv r (fun t ↦ (cayleyH1 ww t).re) 0 : ℝ) : ℂ) =
      iteratedDeriv r (cayleyH1 ww) 0 := fun r ↦ by
    have heq_fn : cayleyH1 ww = fun y : ℝ ↦ ((cayleyH1 ww y).re : ℂ) :=
      funext fun y ↦ (cayleyH1_real hconj y).symm
    conv_rhs => rw [heq_fn]
    exact (iteratedDeriv_ofReal_eq hH1_re_cd r).symm
  have hH1_re_1 : deriv (fun y ↦ (cayleyH1 ww y).re) 0 = 0 :=
    Complex.ofReal_injective (by simpa [hH1_1] using hH1_re_eq 1)
  have hH1_re_2 : iteratedDeriv 2 (fun y ↦ (cayleyH1 ww y).re) 0 ≠ 0 := fun h0 ↦
    hH1_2 (by rw [← hH1_re_eq 2, h0, Complex.ofReal_zero])
  have hq_vals := iteratedDeriv_comp_sq_zero hH1_re_cd
  have hord0 : blaschkeOrderAt σ 0 = 7 :=
    cayley_orderAt_zero_eq hre hconj hne (p := 4)
      (fun r hr ↦ by
        interval_cases r
        · exact hq_vals.1.trans (by rw [hH1_0, Complex.zero_re])
        · exact hq_vals.2.1
        · rw [hq_vals.2.2.1, hH1_re_1, mul_zero]
        · exact hq_vals.2.2.2.1)
      (by rw [hq_vals.2.2.2.2]; exact mul_ne_zero (by norm_num) hH1_re_2)
  rw [blaschkeMaxOrder_eq_iff hσ hne]
  refine ⟨⟨0, ⟨le_rfl, by positivity⟩, hord0⟩, blaschkeOrderAt_le_of_periodic hσ fun θ hθ ↦ ?_⟩
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt_pi
  · refine ⟨3, by omega, by omega, ?_⟩
    rw [hpi]
    refine mul_ne_zero (by norm_num) ?_
    rw [Fin.sum_univ_four]
    change (w₁⁻¹ - (w₁ ^ 3)⁻¹).re + (w₂⁻¹ - (w₂ ^ 3)⁻¹).re +
        ((starRingEnd ℂ w₁)⁻¹ - ((starRingEnd ℂ w₁) ^ 3)⁻¹).re +
        ((starRingEnd ℂ w₂)⁻¹ - ((starRingEnd ℂ w₂) ^ 3)⁻¹).re ≠ 0
    have hc : ∀ z : ℂ, ((starRingEnd ℂ z)⁻¹ - ((starRingEnd ℂ z) ^ 3)⁻¹).re =
        (z⁻¹ - (z ^ 3)⁻¹).re := fun z ↦ by
      rw [← map_pow, ← map_inv₀, ← map_inv₀, ← map_sub, Complex.conj_re]
    rw [hc w₁, hc w₂]
    intro h; apply hinv
    simp only [Complex.add_re, Complex.sub_re, inv_pow] at h ⊢; linarith
  · by_cases hθ0 : θ = 0
    · subst hθ0
      exact ⟨7, by omega, le_rfl, ((blaschkeOrderAt_eq_iff hσ hne (by omega)).mp hord0).2⟩
    · obtain ⟨r, hr2, hr6, hrne⟩ := cayley_exists_deriv_ne_zero_of_ne_zero hre hconj
        (m := 2) (k := 5) (by omega)
        (fun r hr ↦ by interval_cases r <;> simpa using (by assumption)) hH1_2 hθ.1 hlt_pi hθ0
      exact ⟨r, hr2, by omega, hrne⟩

/-- Explicit witness $w_1 = 1 + (2/\sqrt{3})\mathrm{i}$, $w_2 = 2 + (1/\sqrt{3})\mathrm{i}$
satisfying all moment conditions of the conjugate-symmetric degree-$4$ family with maximal
critical order $7$. -/
theorem example3_witness_satisfies :
    let w₁ : ℂ := 1 + ((2 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I
    let w₂ : ℂ := 2 + ((1 / Real.sqrt 3 : ℝ) : ℂ) * Complex.I
    w₁ ≠ 1 ∧ w₂ ≠ 1 ∧ 0 < w₁.re ∧ 0 < w₂.re ∧
      (w₁ + w₂).re = (w₁ ^ 3 + w₂ ^ 3).re ∧
      (w₁ ^ 3 + w₂ ^ 3).re = (w₁ ^ 5 + w₂ ^ 5).re ∧
      (w₁ ^ 5 + w₂ ^ 5).re ≠ (w₁ ^ 7 + w₂ ^ 7).re ∧
      (w₁⁻¹ + w₂⁻¹).re ≠ (w₁⁻¹ ^ 3 + w₂⁻¹ ^ 3).re := by
  intro w₁ w₂
  set s : ℝ := Real.sqrt 3
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1_re : w₁.re = 1 := by simp [w₁]
  have h1_im : w₁.im = 2 / s := by simp [w₁, s]
  have h2_re : w₂.re = 2 := by simp [w₂]
  have h2_im : w₂.im = 1 / s := by
    dsimp only [w₂, s]; simp only [Complex.add_im, Complex.im_ofNat, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
      add_zero, zero_add]
  have hw₁_ne1 : w₁ ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h; rw [h1_im, Complex.one_im] at this
    exact div_ne_zero two_ne_zero hs0.ne' this
  have hw₂_ne1 : w₂ ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; rw [h2_re, Complex.one_re] at this; norm_num at this
  have hre3 : ∀ z : ℂ, (z ^ 3).re = z.re ^ 3 - 3 * z.re * z.im ^ 2 := fun z ↦ by
    rw [pow_succ, pow_two]; simp [Complex.mul_re, Complex.mul_im]; ring
  have hre5 : ∀ z : ℂ, (z ^ 5).re =
      z.re ^ 5 - 10 * z.re ^ 3 * z.im ^ 2 + 5 * z.re * z.im ^ 4 := fun z ↦ by
    rw [show z ^ 5 = z * (z * (z * (z * z))) by ring]
    simp [Complex.mul_re, Complex.mul_im]; ring
  have hre7 : ∀ z : ℂ, (z ^ 7).re =
      z.re ^ 7 - 21 * z.re ^ 5 * z.im ^ 2 + 35 * z.re ^ 3 * z.im ^ 4 - 7 * z.re * z.im ^ 6 :=
    fun z ↦ by
      rw [show z ^ 7 = z * (z * (z * (z * (z * (z * z))))) by ring]
      simp [Complex.mul_re, Complex.mul_im]; ring
  have h13 : (w₁ + w₂).re = (w₁ ^ 3 + w₂ ^ 3).re := by
    simp only [Complex.add_re, hre3, h1_re, h1_im, h2_re, h2_im]
    field_simp [hs0.ne']; nlinarith [hs2]
  have h35 : (w₁ ^ 3 + w₂ ^ 3).re = (w₁ ^ 5 + w₂ ^ 5).re := by
    simp only [Complex.add_re, hre3, hre5, h1_re, h1_im, h2_re, h2_im]
    field_simp [hs0.ne']; nlinarith [hs2]
  have h57 : (w₁ ^ 5 + w₂ ^ 5).re ≠ (w₁ ^ 7 + w₂ ^ 7).re := by
    simp only [Complex.add_re, hre5, hre7, h1_re, h1_im, h2_re, h2_im]
    have hs4 : s ^ 4 = 9 := by nlinarith [hs2]
    have hs6 : s ^ 6 = 27 := by nlinarith [hs2, hs4]
    intro h
    have hmul := congrArg (· * s ^ 6) h
    field_simp [hs0.ne'] at hmul
    nlinarith [hs2, hs4, hs6]
  have hinv : (w₁⁻¹ + w₂⁻¹).re ≠ (w₁⁻¹ ^ 3 + w₂⁻¹ ^ 3).re := by
    have hns1 : Complex.normSq w₁ = 7 / 3 := by
      rw [Complex.normSq_apply, h1_re, h1_im]; field_simp [hs0.ne']; nlinarith [hs2]
    have hns2 : Complex.normSq w₂ = 13 / 3 := by
      rw [Complex.normSq_apply, h2_re, h2_im]; field_simp [hs0.ne']; nlinarith [hs2]
    have hi1 : w₁⁻¹.re = 3 / 7 := by rw [Complex.inv_re, h1_re, hns1]; norm_num
    have hi2 : w₂⁻¹.re = 6 / 13 := by rw [Complex.inv_re, h2_re, hns2]; norm_num
    have hi3_1 : (w₁⁻¹ ^ 3).re = -81 / 343 := by
      rw [inv_pow, Complex.inv_re, map_pow Complex.normSq, hns1, hre3, h1_re, h1_im]
      field_simp [hs0.ne']; nlinarith [hs2]
    have hi3_2 : (w₂⁻¹ ^ 3).re = 162 / 2197 := by
      rw [inv_pow, Complex.inv_re, map_pow Complex.normSq, hns2, hre3, h2_re, h2_im]
      field_simp [hs0.ne']; nlinarith [hs2]
    simp only [Complex.add_re, hi1, hi2, hi3_1, hi3_2]; norm_num
  exact ⟨hw₁_ne1, hw₂_ne1, by linarith, by linarith, h13, h35, h57, hinv⟩

end Papers.arxiv_2401_17520
