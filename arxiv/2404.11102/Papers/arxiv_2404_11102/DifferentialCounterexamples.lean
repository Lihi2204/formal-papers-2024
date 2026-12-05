module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Existence of Solutions to Systems of General Quadratic Functional Equations in
   $\mathbb{C}^n$", arXiv:2404.11102, https://arxiv.org/abs/2404.11102. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11102.DifferentialCorollaries
public import Papers.arxiv_2404_11102.DifferentialExamples

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness Counterexamples for Partial Differential-Difference Systems

This module formalizes under standard Lean axioms four hypothesis-sharpness counterexamples
accompanying Theorem 3.3 and Corollary 3.2 in Subsection 3.3 of `arXiv:2404.11102`:

* **Vanishing symmetric eigenvalue discriminant** (`counterexample_theorem_3_3_symEigenDiscr_zero`):
  for `(a, α, b, β, γ, C) = (3, I, 1, 0, 0, -1)` and `c = ![1, 1]`, we have
  $(a - b)^2 + 4\alpha^2 = 0$ and all diagonalization amplitudes $D_{11}, D_{12}$ vanish
  (denominator $K_{12} = 0$), yet the system admits an order-1 entire solution not representable
  by the trigonometric formulas of Theorem 3.3.
* **Non-affine $c$-periodic polynomial tail in $\mathbb{C}^3$**
  (`counterexample_theorem_3_3_periodic_tail_dim3`): in dimension `3` with
  `c = ![Real.sqrt 3, -2, 1]`, a quadratic $c$-periodic polynomial $\Psi(z) = (z_2 + 2z_3)^2$
  independent of $z_1$ produces an order-2 finite-order transcendental entire solution pair that
  cannot be written with any affine phase $L(z) + b'$.
* **Non-affine $c$-periodic polynomial tail in $\mathbb{C}^2$ when $c_2 = 0$**
  (`counterexample_theorem_3_3_periodic_tail_dim2_c1_zero`): in dimension `2` when `c 0 ≠ 0` and
  `c 1 = 0`, $\Psi(z) = z_2^2$ yields an order-2 finite-order transcendental entire solution pair
  with non-affine phase, showing that `c 1 ≠ 0` in `theorem_3_3_dim2` is sharp.
* **Vanishing diagonal quadratic coefficients $ab = 0$ in Corollary 3.2**
  (`counterexample_corollary_3_2_ab_zero`): for `(a, α, b) = (0, 1, 0)` and `c = ![1, 1]`,
  `homRatioR22Signed` and `homRatioR23Signed` vanish on both branches so Corollary 3.2's
  compatibility relations degenerate, while a continuous parametric family of order-1 entire
  solutions exists with unconstrained first-coordinate frequency $\kappa \neq 0$.

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2404.11102»`:

* `counterexample_theorem_3_3_symEigenDiscr_zero`
* `counterexample_theorem_3_3_periodic_tail_dim3`
* `counterexample_theorem_3_3_periodic_tail_dim2_c1_zero`
* `counterexample_corollary_3_2_ab_zero`

## Source correspondence

In `arXiv:2404.11102`, Subsection 3.3:
* Theorem 3.3 (`\label{th-2.3}`, lines 1019--1225):
  `counterexample_theorem_3_3_symEigenDiscr_zero`,
  `counterexample_theorem_3_3_periodic_tail_dim3`,
  `counterexample_theorem_3_3_periodic_tail_dim2_c1_zero`.
* Corollary 3.2 (`\label{cor-2.3}`, lines 1252--1282):
  `counterexample_corollary_3_2_ab_zero`.
-/

public section

namespace Papers.arxiv_2404_11102

open Complex

/-! ### Private Helpers for Exponential/Trigonometric Order and Polynomial-Phase Refutation -/

private lemma scvOrder_exp_linear_eq_one {n : ℕ} [NeZero n] (a_lin : Fin n → ℂ)
    (ha0 : a_lin 0 ≠ 0) (κ c₀ : ℂ) (hκ : κ ≠ 0) :
    let f : (Fin n → ℂ) → ℂ := fun z ↦ κ * Complex.exp (linearForm a_lin z + c₀)
    IsFiniteOrderTranscendentalEntire f ∧ scvOrder f = 1 := by
  intro f
  let P : MvPolynomial (Fin n) ℂ :=
    (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + MvPolynomial.C c₀
  have hPeval (z : Fin n → ℂ) : MvPolynomial.eval z P = linearForm a_lin z + c₀ := by
    simp [P, linearForm_def]
  have hP_deg : P.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    exact MvPolynomial.totalDegree_finsetSum_le fun r _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hf_eq : f = fun z ↦ κ * Complex.exp (MvPolynomial.eval z P) := by
    ext z; simp only [f, hPeval]
  have hf_diff : Differentiable ℂ f := by
    rw [hf_eq]
    exact (Complex.differentiable_exp.comp (MvPolynomial.differentiable_eval P)).const_mul κ
  have hupper : HasSCVOrderLE f ((1 : ℕ) : ℝ) := by
    have hdiff' : Differentiable ℂ (fun z ↦ κ * Complex.exp (MvPolynomial.eval z P)) :=
      hf_eq ▸ hf_diff
    rw [hf_eq, hasSCVOrderLE_iff_forall_exp_norm_bound hdiff' (Nat.cast_nonneg 1)]
    intro σ' hσ'
    have hexp_b := (hasSCVOrderLE_iff_forall_exp_norm_bound
      (Complex.differentiable_exp.comp (MvPolynomial.differentiable_eval P))
      (Nat.cast_nonneg P.totalDegree)).mp (hasSCVOrderLE_exp_mvPolynomial P) σ'
      ((Nat.cast_le.mpr hP_deg).trans_lt hσ')
    dsimp only [Function.comp] at hexp_b
    obtain ⟨C₁, hC₁, hb₁⟩ := hexp_b
    refine ⟨(‖κ‖ + 1) * C₁, mul_pos (by positivity) hC₁, fun z ↦ ?_⟩
    rw [norm_mul]
    calc ‖κ‖ * ‖Complex.exp (MvPolynomial.eval z P)‖
        ≤ (‖κ‖ + 1) * (C₁ * Real.exp (‖z‖ ^ σ')) :=
          mul_le_mul (by linarith) (hb₁ z) (norm_nonneg _) (by positivity)
      _ = (‖κ‖ + 1) * C₁ * Real.exp (‖z‖ ^ σ') := by ring
  let v : Fin n → ℂ := Pi.single 0 (1 / a_lin 0)
  have hv : v ≠ 0 := fun h0 ↦ by
    have hv0 := congr_fun h0 0
    simp only [v, Pi.single_eq_same, Pi.zero_apply] at hv0
    exact (div_ne_zero one_ne_zero ha0) hv0
  have hLv : linearForm a_lin v = 1 := by
    simp only [linearForm_def, v, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact mul_div_cancel₀ 1 ha0
  let A₀ : ℝ := ‖κ‖ * Real.exp c₀.re
  have hA₀_pos : 0 < A₀ := mul_pos (norm_pos_iff.mpr hκ) (Real.exp_pos _)
  have hray : ∀ t : ℝ, (0 : ℝ) ≤ t →
      (A₀ / 2) * Real.exp (1 * t ^ ((1 : ℕ) : ℝ)) ≤ ‖f ((t : ℂ) • v)‖ := by
    intro t ht
    have hsm : linearForm a_lin ((t : ℂ) • v) = (t : ℂ) := by
      simp only [linearForm_def, Pi.smul_apply, smul_eq_mul]
      have hfac : (∑ x : Fin n, a_lin x * ((t : ℂ) * v x)) = (t : ℂ) * linearForm a_lin v := by
        simp only [linearForm_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hfac, hLv, mul_one]
    have hnorm : ‖f ((t : ℂ) • v)‖ = A₀ * Real.exp t := by
      dsimp only [f]
      rw [hsm, norm_mul, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Real.exp_add]
      dsimp [A₀]; ring
    rw [hnorm, Nat.cast_one, Real.rpow_one, one_mul]
    linarith [mul_pos (half_pos hA₀_pos) (Real.exp_pos t)]
  simpa using isFiniteOrderTranscendentalEntire_of_hasSCVOrderLE_of_ray_lower_bound hf_diff
    (le_refl 1) hupper hv (half_pos hA₀_pos) zero_lt_one hray

private lemma hasSCVOrderLE_trig_mvPolynomial_ce {n : ℕ} [NeZero n] (P : MvPolynomial (Fin n) ℂ)
    (d₁ d₂ t₀ : ℂ) :
    HasSCVOrderLE
      (fun z ↦ d₁ * Complex.cos (MvPolynomial.eval z P) +
        d₂ * Complex.sin (MvPolynomial.eval z P) + t₀)
      P.totalDegree := by
  have hc_d : Differentiable ℂ (fun z ↦ Complex.cos (MvPolynomial.eval z P)) :=
    Complex.differentiable_cos.comp (MvPolynomial.differentiable_eval P)
  have hs_d : Differentiable ℂ (fun z ↦ Complex.sin (MvPolynomial.eval z P)) :=
    Complex.differentiable_sin.comp (MvPolynomial.differentiable_eval P)
  have hf_d : Differentiable ℂ (fun z ↦ d₁ * Complex.cos (MvPolynomial.eval z P) +
      d₂ * Complex.sin (MvPolynomial.eval z P) + t₀) :=
    ((hc_d.const_mul d₁).add (hs_d.const_mul d₂)).add (differentiable_const t₀)
  rw [hasSCVOrderLE_iff_forall_exp_norm_bound hf_d (Nat.cast_nonneg P.totalDegree)]
  intro σ' hσ'
  obtain ⟨C₁, _, hb₁⟩ := (hasSCVOrderLE_iff_forall_exp_norm_bound hc_d
    (Nat.cast_nonneg P.totalDegree)).mp (hasSCVOrderLE_cos_mvPolynomial P) σ' hσ'
  obtain ⟨C₂, _, hb₂⟩ := (hasSCVOrderLE_iff_forall_exp_norm_bound hs_d
    (Nat.cast_nonneg P.totalDegree)).mp (hasSCVOrderLE_sin_mvPolynomial P) σ' hσ'
  let C₀ : ℝ := ‖d₁‖ * C₁ + ‖d₂‖ * C₂ + ‖t₀‖ + 1
  refine ⟨C₀, by dsimp [C₀]; positivity, fun z ↦ ?_⟩
  have h1e : 1 ≤ Real.exp (‖z‖ ^ σ') := Real.one_le_exp (Real.rpow_nonneg (norm_nonneg z) σ')
  calc ‖d₁ * Complex.cos (MvPolynomial.eval z P) +
          d₂ * Complex.sin (MvPolynomial.eval z P) + t₀‖
      ≤ ‖d₁‖ * ‖Complex.cos (MvPolynomial.eval z P)‖ +
          ‖d₂‖ * ‖Complex.sin (MvPolynomial.eval z P)‖ + ‖t₀‖ := by
        rw [← norm_mul, ← norm_mul]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖d₁‖ * (C₁ * Real.exp (‖z‖ ^ σ')) + ‖d₂‖ * (C₂ * Real.exp (‖z‖ ^ σ')) +
          ‖t₀‖ * Real.exp (‖z‖ ^ σ') :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hb₁ z) (norm_nonneg d₁))
          (mul_le_mul_of_nonneg_left (hb₂ z) (norm_nonneg d₂)))
          (le_mul_of_one_le_right (norm_nonneg t₀) h1e)
    _ ≤ C₀ * Real.exp (‖z‖ ^ σ') := by
        have hfac : ‖d₁‖ * (C₁ * Real.exp (‖z‖ ^ σ')) + ‖d₂‖ * (C₂ * Real.exp (‖z‖ ^ σ')) +
            ‖t₀‖ * Real.exp (‖z‖ ^ σ') =
            (‖d₁‖ * C₁ + ‖d₂‖ * C₂ + ‖t₀‖) * Real.exp (‖z‖ ^ σ') := by ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) (Real.exp_pos _).le

private lemma scvOrder_trig_affine_eq_one_ce {n : ℕ} [NeZero n] (a_lin : Fin n → ℂ)
    (ha0 : a_lin 0 ≠ 0) (c₀ d₁ d₂ t₀ : ℂ) (hd : d₁ - I * d₂ ≠ 0) :
    let f : (Fin n → ℂ) → ℂ := fun z ↦
      d₁ * Complex.cos (linearForm a_lin z + c₀) +
        d₂ * Complex.sin (linearForm a_lin z + c₀) + t₀
    IsFiniteOrderTranscendentalEntire f ∧ scvOrder f = 1 := by
  intro f
  let P : MvPolynomial (Fin n) ℂ :=
    (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + MvPolynomial.C c₀
  have hPeval (z : Fin n → ℂ) : MvPolynomial.eval z P = linearForm a_lin z + c₀ := by
    simp [P, linearForm_def]
  have hP_deg : P.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    exact MvPolynomial.totalDegree_finsetSum_le fun r _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hf_eq : f = fun z ↦ d₁ * Complex.cos (MvPolynomial.eval z P) +
      d₂ * Complex.sin (MvPolynomial.eval z P) + t₀ := by
    ext z; simp only [f, hPeval]
  have hf_diff : Differentiable ℂ f := by
    rw [hf_eq]
    have hdP := MvPolynomial.differentiable_eval P
    exact (((Complex.differentiable_cos.comp hdP).const_mul d₁).add
      ((Complex.differentiable_sin.comp hdP).const_mul d₂)).add (differentiable_const t₀)
  have hupper : HasSCVOrderLE f ((1 : ℕ) : ℝ) := by
    rw [hf_eq]
    simpa only [Nat.cast_one] using
      (hasSCVOrderLE_trig_mvPolynomial_ce P d₁ d₂ t₀).mono (Nat.cast_le.mpr hP_deg)
  let v : Fin n → ℂ := Pi.single 0 (-I / a_lin 0)
  have hv : v ≠ 0 := fun h0 ↦ by
    have hv0 := congr_fun h0 0
    simp only [v, Pi.single_eq_same, Pi.zero_apply] at hv0
    exact (div_ne_zero (neg_ne_zero.mpr I_ne_zero) ha0) hv0
  have hLv : linearForm a_lin v = -I := by
    simp only [linearForm_def, v, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact mul_div_cancel₀ (-I) ha0
  let α₁ : ℂ := (d₁ - I * d₂) / 2
  let α₂ : ℂ := (d₁ + I * d₂) / 2
  have hα₁_ne : α₁ ≠ 0 := div_ne_zero hd two_ne_zero
  let A₀ : ℝ := ‖α₁‖ * Real.exp (I * c₀).re
  have hA₀_pos : 0 < A₀ := mul_pos (norm_pos_iff.mpr hα₁_ne) (Real.exp_pos _)
  let M : ℝ := ‖α₂‖ * Real.exp (-(I * c₀).re) + ‖t₀‖ + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hlin_t (t : ℝ) : I * (linearForm a_lin ((t : ℂ) • v) + c₀) = (t : ℂ) + I * c₀ := by
    have hsm : linearForm a_lin ((t : ℂ) • v) = (t : ℂ) * linearForm a_lin v := by
      simp only [linearForm_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsm, hLv]
    calc I * ((t : ℂ) * -I + c₀) = -(I ^ 2) * (t : ℂ) + I * c₀ := by ring
      _ = (t : ℂ) + I * c₀ := by rw [I_sq]; ring
  have hsplit (t : ℝ) :
      f ((t : ℂ) • v) =
        α₁ * Complex.exp ((t : ℂ) + I * c₀) +
          (α₂ * Complex.exp (-((t : ℂ) + I * c₀)) + t₀) := by
    dsimp only [f]
    set θ := linearForm a_lin ((t : ℂ) • v) + c₀
    have htrig : d₁ * Complex.cos θ + d₂ * Complex.sin θ + t₀ =
        α₁ * Complex.exp (I * θ) + (α₂ * Complex.exp (-I * θ) + t₀) := by
      rw [Complex.cos, Complex.sin, mul_comm θ I, show -θ * I = -I * θ by ring]
      dsimp [α₁, α₂]; ring
    rw [htrig, hlin_t t, show -I * θ = -(I * θ) by ring, hlin_t t]
  have hray : ∀ t : ℝ, max 0 (Real.log (2 * M / A₀) + 1) ≤ t →
      (A₀ / 2) * Real.exp (1 * t ^ ((1 : ℕ) : ℝ)) ≤ ‖f ((t : ℂ) • v)‖ := by
    intro t ht
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
    have hlog : Real.log (2 * M / A₀) ≤ t := by linarith [(le_max_right _ _).trans ht]
    have hnorm_lead : ‖α₁ * Complex.exp ((t : ℂ) + I * c₀)‖ = A₀ * Real.exp t := by
      rw [norm_mul, Complex.norm_exp]
      have hre : ((t : ℂ) + I * c₀).re = t + (I * c₀).re := by simp
      rw [hre, Real.exp_add]; dsimp [A₀]; ring
    have hnorm_rem : ‖α₂ * Complex.exp (-((t : ℂ) + I * c₀)) + t₀‖ ≤ M := by
      have hre : (-((t : ℂ) + I * c₀)).re = -t + -(I * c₀).re := by simp; ring
      have hle1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hterm : ‖α₂ * Complex.exp (-((t : ℂ) + I * c₀))‖ ≤
          ‖α₂‖ * Real.exp (-(I * c₀).re) := by
        rw [norm_mul, Complex.norm_exp, hre, Real.exp_add]
        have hm := mul_le_mul_of_nonneg_right hle1 (Real.exp_pos (-(I * c₀).re)).le
        rw [one_mul] at hm
        exact mul_le_mul_of_nonneg_left hm (norm_nonneg α₂)
      exact (norm_add_le _ _).trans (by dsimp [M]; linarith)
    have hdom : M ≤ (A₀ / 2) * Real.exp t := by
      have hbig : 2 * M / A₀ ≤ Real.exp t := by
        rw [← Real.exp_log (div_pos (mul_pos two_pos hM_pos) hA₀_pos)]
        exact Real.exp_le_exp.mpr hlog
      have hm := mul_le_mul_of_nonneg_left hbig (half_pos hA₀_pos).le
      have hlhs : (A₀ / 2) * (2 * M / A₀) = M := by field_simp [hA₀_pos.ne']
      linarith
    have hrev := norm_sub_norm_le (α₁ * Complex.exp ((t : ℂ) + I * c₀))
      (-(α₂ * Complex.exp (-((t : ℂ) + I * c₀)) + t₀))
    rw [sub_neg_eq_add, ← hsplit t, norm_neg, hnorm_lead] at hrev
    rw [Nat.cast_one, Real.rpow_one, one_mul]; linarith
  simpa using isFiniteOrderTranscendentalEntire_of_hasSCVOrderLE_of_ray_lower_bound hf_diff
    (le_refl 1) hupper hv (half_pos hA₀_pos) zero_lt_one hray

private lemma not_const_of_C_mul_nc_diff {n : ℕ} {u : ℂ} {P : MvPolynomial (Fin n) ℂ}
    (hu : u ≠ 0) (hP : ¬ ∃ w : ℂ, P = MvPolynomial.C w) :
    ¬ ∃ w : ℂ, MvPolynomial.C u * P = MvPolynomial.C w := by
  rintro ⟨w, hw⟩; refine hP ⟨u⁻¹ * w, ?_⟩
  calc P = MvPolynomial.C u⁻¹ * (MvPolynomial.C u * P) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
    _ = MvPolynomial.C (u⁻¹ * w) := by rw [hw, ← map_mul]

private lemma trig_poly_eq_implies_pm_const_diff {n : ℕ} {D₁₁ D₁₂ : ℂ}
    (hminus : I * D₁₁ - D₁₂ ≠ 0)
    {P Q : MvPolynomial (Fin n) ℂ} (hP_nc : ¬ ∃ w : ℂ, P = MvPolynomial.C w)
    (heq : ∀ z : Fin n → ℂ,
      D₁₁ * Complex.cos (MvPolynomial.eval z P) - D₁₂ * Complex.sin (MvPolynomial.eval z P) =
      D₁₁ * Complex.cos (MvPolynomial.eval z Q) - D₁₂ * Complex.sin (MvPolynomial.eval z Q)) :
    (∃ w : ℂ, P - Q = MvPolynomial.C w) ∨ (∃ w : ℂ, P + Q = MvPolynomial.C w) := by
  by_contra hboth
  have hsub_nc : ¬ ∃ w : ℂ, P - Q = MvPolynomial.C w := fun h ↦ hboth (Or.inl h)
  have hadd_nc : ¬ ∃ w : ℂ, P + Q = MvPolynomial.C w := fun h ↦ hboth (Or.inr h)
  let α₁ : ℂ := (D₁₁ + I * D₁₂) / 2; let α₂ : ℂ := (D₁₁ - I * D₁₂) / 2
  have hα₁_ne : α₁ ≠ 0 := fun h0 ↦ hminus <| by
    have h1 : D₁₁ + I * D₁₂ = 0 := by dsimp [α₁] at h0; linear_combination 2 * h0
    linear_combination I * h1 - D₁₂ * I_sq
  have htrig (θ : ℂ) : D₁₁ * Complex.cos θ - D₁₂ * Complex.sin θ =
      α₁ * Complex.exp (I * θ) + α₂ * Complex.exp (-I * θ) := by
    rw [Complex.cos, Complex.sin, mul_comm θ I, show -θ * I = -I * θ by ring]
    dsimp [α₁, α₂]; ring
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hm2I : (-2 : ℂ) * I ≠ 0 := mul_ne_zero (neg_ne_zero.mpr two_ne_zero) I_ne_zero
  have hQ_nc : ¬ ∃ w : ℂ, Q = MvPolynomial.C w := by
    rintro ⟨w, rfl⟩
    let Ps3 : Fin 3 → MvPolynomial (Fin n) ℂ :=
      ![MvPolynomial.C α₁, MvPolynomial.C α₂,
        MvPolynomial.C (-(D₁₁ * Complex.cos w - D₁₂ * Complex.sin w))]
    let Qs3 : Fin 3 → MvPolynomial (Fin n) ℂ :=
      ![MvPolynomial.C I * P, MvPolynomial.C (-I) * P, 0]
    have hQs3 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ Finset.univ, i ≠ j →
        ¬ ∃ c : ℂ, Qs3 i - Qs3 j = MvPolynomial.C c := by
      intro i _ j _ hij; fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change ¬ ∃ c, MvPolynomial.C I * P - MvPolynomial.C (-I) * P = MvPolynomial.C c
        rw [show MvPolynomial.C I * P - MvPolynomial.C (-I) * P = MvPolynomial.C (2 * I) * P by
          rw [← sub_mul, ← map_sub]; congr 2; ring]
        exact not_const_of_C_mul_nc_diff h2I hP_nc
      · change ¬ ∃ c, MvPolynomial.C I * P - (0 : MvPolynomial (Fin n) ℂ) = MvPolynomial.C c
        simpa using not_const_of_C_mul_nc_diff I_ne_zero hP_nc
      · change ¬ ∃ c, MvPolynomial.C (-I) * P - MvPolynomial.C I * P = MvPolynomial.C c
        rw [show MvPolynomial.C (-I) * P - MvPolynomial.C I * P = MvPolynomial.C (-2 * I) * P by
          rw [← sub_mul, ← map_sub]; congr 2; ring]
        exact not_const_of_C_mul_nc_diff hm2I hP_nc
      · exact absurd rfl hij
      · change ¬ ∃ c, MvPolynomial.C (-I) * P - (0 : MvPolynomial (Fin n) ℂ) = MvPolynomial.C c
        simpa using not_const_of_C_mul_nc_diff (neg_ne_zero.mpr I_ne_zero) hP_nc
      · change ¬ ∃ c, (0 : MvPolynomial (Fin n) ℂ) - MvPolynomial.C I * P = MvPolynomial.C c
        rw [show (0 : MvPolynomial (Fin n) ℂ) - MvPolynomial.C I * P =
          MvPolynomial.C (-I) * P by rw [zero_sub, ← neg_mul, ← map_neg]]
        exact not_const_of_C_mul_nc_diff (neg_ne_zero.mpr I_ne_zero) hP_nc
      · change ¬ ∃ c, (0 : MvPolynomial (Fin n) ℂ) - MvPolynomial.C (-I) * P = MvPolynomial.C c
        rw [show (0 : MvPolynomial (Fin n) ℂ) - MvPolynomial.C (-I) * P =
          MvPolynomial.C I * P by rw [zero_sub, ← neg_mul, ← map_neg, neg_neg]]
        exact not_const_of_C_mul_nc_diff I_ne_zero hP_nc
      · exact absurd rfl hij
    have hsum3 (z : Fin n → ℂ) :
        ∑ k : Fin 3,
          MvPolynomial.eval z (Ps3 k) * Complex.exp (MvPolynomial.eval z (Qs3 k)) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Ps3, Qs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_mul, map_zero, MvPolynomial.eval_C, Complex.exp_zero, mul_one]
      have hz := heq z; rw [htrig, MvPolynomial.eval_C] at hz; linear_combination hz
    have h0 := eq_zero_of_sum_mvPolynomial_mul_exp_eq_zero
      Finset.univ Ps3 Qs3 hQs3 hsum3 0 (Finset.mem_univ 0)
    exact hα₁_ne (by simpa [Ps3] using congr_arg (MvPolynomial.eval 0) h0)
  have hneg_sub : ¬ ∃ w : ℂ, Q - P = MvPolynomial.C w := fun ⟨w, hw⟩ ↦
    hsub_nc ⟨-w, by rw [show P - Q = -(Q - P) by abel, hw, map_neg]⟩
  have hneg_add : ¬ ∃ w : ℂ, Q + P = MvPolynomial.C w := fun ⟨w, hw⟩ ↦
    hadd_nc ⟨w, by rw [add_comm]; exact hw⟩
  let Ps : Fin 4 → MvPolynomial (Fin n) ℂ :=
    ![MvPolynomial.C α₁, MvPolynomial.C α₂, MvPolynomial.C (-α₁), MvPolynomial.C (-α₂)]
  let Qs : Fin 4 → MvPolynomial (Fin n) ℂ :=
    ![MvPolynomial.C I * P, MvPolynomial.C (-I) * P, MvPolynomial.C I * Q, MvPolynomial.C (-I) * Q]
  have hQs : ∀ i ∈ (Finset.univ : Finset (Fin 4)), ∀ j ∈ Finset.univ, i ≠ j →
      ¬ ∃ w : ℂ, Qs i - Qs j = MvPolynomial.C w := by
    intro i _ j _ hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change ¬ ∃ w, MvPolynomial.C I * P - MvPolynomial.C (-I) * P = MvPolynomial.C w
      rw [show MvPolynomial.C I * P - MvPolynomial.C (-I) * P = MvPolynomial.C (2 * I) * P by
        rw [← sub_mul, ← map_sub]; congr 2; ring]
      exact not_const_of_C_mul_nc_diff h2I hP_nc
    · change ¬ ∃ w, MvPolynomial.C I * P - MvPolynomial.C I * Q = MvPolynomial.C w
      rw [show MvPolynomial.C I * P - MvPolynomial.C I * Q = MvPolynomial.C I * (P - Q) by ring]
      exact not_const_of_C_mul_nc_diff I_ne_zero hsub_nc
    · change ¬ ∃ w, MvPolynomial.C I * P - MvPolynomial.C (-I) * Q = MvPolynomial.C w
      rw [show MvPolynomial.C I * P - MvPolynomial.C (-I) * Q = MvPolynomial.C I * (P + Q) by
        rw [map_neg]; ring]
      exact not_const_of_C_mul_nc_diff I_ne_zero hadd_nc
    · change ¬ ∃ w, MvPolynomial.C (-I) * P - MvPolynomial.C I * P = MvPolynomial.C w
      rw [show MvPolynomial.C (-I) * P - MvPolynomial.C I * P = MvPolynomial.C (-2 * I) * P by
        rw [← sub_mul, ← map_sub]; congr 2; ring]
      exact not_const_of_C_mul_nc_diff hm2I hP_nc
    · exact absurd rfl hij
    · change ¬ ∃ w, MvPolynomial.C (-I) * P - MvPolynomial.C I * Q = MvPolynomial.C w
      rw [show MvPolynomial.C (-I) * P - MvPolynomial.C I * Q = MvPolynomial.C (-I) * (P + Q) by
        rw [map_neg]; ring]
      exact not_const_of_C_mul_nc_diff (neg_ne_zero.mpr I_ne_zero) hadd_nc
    · change ¬ ∃ w, MvPolynomial.C (-I) * P - MvPolynomial.C (-I) * Q = MvPolynomial.C w
      rw [show MvPolynomial.C (-I) * P - MvPolynomial.C (-I) * Q =
        MvPolynomial.C (-I) * (P - Q) by ring]
      exact not_const_of_C_mul_nc_diff (neg_ne_zero.mpr I_ne_zero) hsub_nc
    · change ¬ ∃ w, MvPolynomial.C I * Q - MvPolynomial.C I * P = MvPolynomial.C w
      rw [show MvPolynomial.C I * Q - MvPolynomial.C I * P = MvPolynomial.C I * (Q - P) by ring]
      exact not_const_of_C_mul_nc_diff I_ne_zero hneg_sub
    · change ¬ ∃ w, MvPolynomial.C I * Q - MvPolynomial.C (-I) * P = MvPolynomial.C w
      rw [show MvPolynomial.C I * Q - MvPolynomial.C (-I) * P = MvPolynomial.C I * (Q + P) by
        rw [map_neg]; ring]
      exact not_const_of_C_mul_nc_diff I_ne_zero hneg_add
    · exact absurd rfl hij
    · change ¬ ∃ w, MvPolynomial.C I * Q - MvPolynomial.C (-I) * Q = MvPolynomial.C w
      rw [show MvPolynomial.C I * Q - MvPolynomial.C (-I) * Q = MvPolynomial.C (2 * I) * Q by
        rw [← sub_mul, ← map_sub]; congr 2; ring]
      exact not_const_of_C_mul_nc_diff h2I hQ_nc
    · change ¬ ∃ w, MvPolynomial.C (-I) * Q - MvPolynomial.C I * P = MvPolynomial.C w
      rw [show MvPolynomial.C (-I) * Q - MvPolynomial.C I * P = MvPolynomial.C (-I) * (Q + P) by
        rw [map_neg]; ring]
      exact not_const_of_C_mul_nc_diff (neg_ne_zero.mpr I_ne_zero) hneg_add
    · change ¬ ∃ w, MvPolynomial.C (-I) * Q - MvPolynomial.C (-I) * P = MvPolynomial.C w
      rw [show MvPolynomial.C (-I) * Q - MvPolynomial.C (-I) * P =
        MvPolynomial.C (-I) * (Q - P) by ring]
      exact not_const_of_C_mul_nc_diff (neg_ne_zero.mpr I_ne_zero) hneg_sub
    · change ¬ ∃ w, MvPolynomial.C (-I) * Q - MvPolynomial.C I * Q = MvPolynomial.C w
      rw [show MvPolynomial.C (-I) * Q - MvPolynomial.C I * Q = MvPolynomial.C (-2 * I) * Q by
        rw [← sub_mul, ← map_sub]; congr 2; ring]
      exact not_const_of_C_mul_nc_diff hm2I hQ_nc
    · exact absurd rfl hij
  have hsum4 (z : Fin n → ℂ) :
      ∑ k : Fin 4, MvPolynomial.eval z (Ps k) * Complex.exp (MvPolynomial.eval z (Qs k)) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [Ps, Qs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_mul, MvPolynomial.eval_C]
    have hz := heq z; rw [htrig, htrig] at hz; linear_combination hz
  have h0 := eq_zero_of_sum_mvPolynomial_mul_exp_eq_zero
    Finset.univ Ps Qs hQs hsum4 0 (Finset.mem_univ 0)
  exact hα₁_ne (by simpa [Ps] using congr_arg (MvPolynomial.eval 0) h0)

private lemma refute_affine_trig_from_quad_monomial {n : ℕ} {D₁₁ D₁₂ : ℂ} (T₁ : ℂ)
    (hminus : I * D₁₁ - D₁₂ ≠ 0) (P : MvPolynomial (Fin n) ℂ) (j : Fin n)
    (hp2 : MvPolynomial.pderiv j (MvPolynomial.pderiv j P) = 2) (a' : Fin n → ℂ) (b' : ℂ) :
    ¬ ∀ z : Fin n → ℂ,
      D₁₁ * Complex.cos (MvPolynomial.eval z P) - D₁₂ * Complex.sin (MvPolynomial.eval z P) + T₁ =
      D₁₁ * Complex.cos (linearForm a' z + b') - D₁₂ * Complex.sin (linearForm a' z + b') + T₁ := by
  intro heq
  let Q : MvPolynomial (Fin n) ℂ :=
    (∑ r : Fin n, MvPolynomial.C (a' r) * MvPolynomial.X r) + MvPolynomial.C b'
  have h2ne : (2 : MvPolynomial (Fin n) ℂ) ≠ 0 := fun h ↦ by
    have h0 := congr_arg (MvPolynomial.eval (fun _ ↦ 0)) h
    rw [map_ofNat] at h0
    norm_num at h0
  have hP_nc : ¬ ∃ w : ℂ, P = MvPolynomial.C w := by
    rintro ⟨w, rfl⟩
    simp only [MvPolynomial.pderiv_C, map_zero] at hp2
    exact h2ne hp2.symm
  have hQ_d2 : MvPolynomial.pderiv j (MvPolynomial.pderiv j Q) = 0 := by
    have hQ1 : MvPolynomial.pderiv j Q = MvPolynomial.C (a' j) := by
      simp [Q, MvPolynomial.pderiv_X, Pi.single_apply]
    rw [hQ1, MvPolynomial.pderiv_C]
  have hpm := trig_poly_eq_implies_pm_const_diff hminus hP_nc fun z ↦ by
    have hz := heq z
    have hQe : MvPolynomial.eval z Q = linearForm a' z + b' := by simp [Q, linearForm_def]
    rw [hQe]; linear_combination hz
  rcases hpm with ⟨w, hw⟩ | ⟨w, hw⟩
  · have hc := congr_arg (fun R ↦ MvPolynomial.pderiv j (MvPolynomial.pderiv j R)) hw
    simp only [map_sub, hp2, hQ_d2, sub_zero, MvPolynomial.pderiv_C, map_zero] at hc
    exact h2ne hc
  · have hc := congr_arg (fun R ↦ MvPolynomial.pderiv j (MvPolynomial.pderiv j R)) hw
    simp only [map_add, hp2, hQ_d2, add_zero, MvPolynomial.pderiv_C, map_zero] at hc
    exact h2ne hc

/-! ### 1. Vanishing Symmetric Eigenvalue Discriminant Counterexample -/

/-- **Counterexample when $(a - b)^2 + 4\alpha^2 = 0$ in Theorem 3.3**: for
`(a, α, b, β, γ, C) = (3, I, 1, 0, 0, -1)` and `c = ![1, 1]`, we have `symEigenDiscr 3 I 1 = 0` and
all diagonalization amplitudes `coeffD11Signed`, `coeffD12Signed` vanish (`K_{12} = 0`), yet the
pair `(f, f)` with `f z = exp (linearForm a_lin z) + (1 / 16) * exp (-linearForm a_lin z)` has
SCV order `1`, solves the partial differential-difference system, and fails every trigonometric
representation of Theorem 3.3. -/
theorem counterexample_theorem_3_3_symEigenDiscr_zero :
    let c : Fin 2 → ℂ := ![1, 1]
    let a_lin : Fin 2 → ℂ :=
      ![I * (Real.sqrt 3 : ℂ), (1 / 2 : ℂ) * Complex.log 3 - I * (Real.sqrt 3 : ℂ)]
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦
      Complex.exp (linearForm a_lin z) + (1 / 16 : ℂ) * Complex.exp (-linearForm a_lin z)
    c ≠ 0 ∧ (3 : ℂ) * 1 ≠ 0 ∧ companionDet 3 I 1 0 0 (-1) ≠ 0 ∧
      I ^ 2 ≠ 0 ∧ I ^ 2 ≠ (3 : ℂ) * 1 ∧ symEigenDiscr 3 I 1 = 0 ∧
      (∀ ε : ℂ, ε ^ 2 = 1 →
        coeffK12Signed ε 3 I 1 = 0 ∧
        coeffD11Signed ε 3 I 1 0 0 (-1) = 0 ∧
        coeffD12Signed ε 3 I 1 0 0 (-1) = 0) ∧
      IsFiniteOrderTranscendentalEntire f ∧ scvOrder f = 1 ∧
      (∀ z, quadPoly 3 I 1 0 0 (-1) (f (z + c)) (firstPartial f z) = 0) ∧
      (∀ (ε : ℂ), ε ^ 2 = 1 → ∀ (s : ℝ), s = 1 ∨ s = -1 →
        ∀ (P : MvPolynomial (Fin 2) ℂ) (t₀ : ℂ),
        ¬ ∀ z, f z =
          coeffD11Signed ε 3 I 1 0 0 (-1) * Complex.cos (MvPolynomial.eval z P) +
            (s : ℂ) * coeffD12Signed ε 3 I 1 0 0 (-1) * Complex.sin (MvPolynomial.eval z P) +
            t₀) := by
  intro c a_lin f
  have hc0 : c ≠ 0 := fun h0 ↦
    (by norm_num : (1 : ℂ) ≠ 0) (by simpa [c] using congr_fun h0 0)
  have hab : (3 : ℂ) * 1 ≠ 0 := by norm_num
  have hΔ : companionDet 3 I 1 0 0 (-1) ≠ 0 := by
    rw [companionDet_def, show (3 : ℂ) * 1 * (-1) + 2 * I * 0 * 0 - 3 * 0 ^ 2 - 1 * 0 ^ 2 -
      (-1) * I ^ 2 = -3 + I ^ 2 by ring, I_sq]
    norm_num
  have hα0 : I ^ 2 ≠ 0 := by rw [I_sq]; norm_num
  have hαab : I ^ 2 ≠ (3 : ℂ) * 1 := by rw [I_sq]; norm_num
  have hsym : symEigenDiscr 3 I 1 = 0 := by
    rw [symEigenDiscr_def, show ((3 : ℂ) - 1) ^ 2 + 4 * I ^ 2 = 4 + 4 * I ^ 2 by ring, I_sq]
    norm_num
  have hvanish : ∀ ε : ℂ, ε ^ 2 = 1 →
      coeffK12Signed ε 3 I 1 = 0 ∧
      coeffD11Signed ε 3 I 1 0 0 (-1) = 0 ∧
      coeffD12Signed ε 3 I 1 0 0 (-1) = 0 := by
    intro ε _
    have hK14 : coeffK14Signed ε 3 I 1 = -2 := by
      rw [coeffK14Signed_def, hsym, csqrt_zero]; ring
    have hK12 : coeffK12Signed ε 3 I 1 = 0 := by
      rw [coeffK12Signed_def, hK14, show (-2 : ℂ) ^ 2 + 4 * I ^ 2 = 4 + 4 * I ^ 2 by ring,
        I_sq, show (4 + 4 * (-1 : ℂ)) = 0 by ring, csqrt_zero]
    have hxi : xi1Signed ε 3 I 1 = 0 := by rw [xi1Signed_def, hK12, div_zero]
    have heta : eta1Signed ε 3 I 1 = 0 := by rw [eta1Signed_def, hK12, div_zero]
    refine ⟨hK12, ?_, ?_⟩
    · rw [coeffD11Signed_def, hxi, zero_div]
    · rw [coeffD12Signed_def, heta, zero_div]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs3_pos.ne'
  have hs3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have h3_ne : (3 : ℂ) ≠ 0 := by norm_num
  have hLc : linearForm a_lin c = (1 / 2 : ℂ) * Complex.log 3 := by
    simp only [a_lin, c, linearForm_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hexp_Lc : Complex.exp (linearForm a_lin c) = (Real.sqrt 3 : ℂ) := by
    rw [hLc, mul_comm, ← Complex.cpow_def_of_ne_zero h3_ne, ← csqrt_def,
      show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, csqrt_ofReal_nonneg (by norm_num)]
  have hexp_neg_Lc : Complex.exp (-linearForm a_lin c) = (Real.sqrt 3 : ℂ)⁻¹ := by
    rw [Complex.exp_neg, hexp_Lc]
  have hfp (z : Fin 2 → ℂ) :
      firstPartial f z =
        (I * (Real.sqrt 3 : ℂ)) *
          (Complex.exp (linearForm a_lin z) -
            (1 / 16 : ℂ) * Complex.exp (-linearForm a_lin z)) := by
    let P₁ : MvPolynomial (Fin 2) ℂ := ∑ r : Fin 2, MvPolynomial.C (a_lin r) * MvPolynomial.X r
    let P₂ : MvPolynomial (Fin 2) ℂ := -P₁
    have hP1e (w : Fin 2 → ℂ) : MvPolynomial.eval w P₁ = linearForm a_lin w := by
      simp [P₁, linearForm_def]
    have hP2e (w : Fin 2 → ℂ) : MvPolynomial.eval w P₂ = -linearForm a_lin w := by
      simp [P₂, hP1e]
    have hf_mv : f = fun w ↦
        Complex.exp (MvPolynomial.eval w P₁) +
          (1 / 16 : ℂ) * Complex.exp (MvPolynomial.eval w P₂) := by
      ext w; simp only [f, hP1e, hP2e]
    have hd1 : DifferentiableAt ℂ (fun w ↦ Complex.exp (MvPolynomial.eval w P₁)) z :=
      Complex.differentiable_exp.differentiableAt.comp z (MvPolynomial.differentiable_eval P₁ z)
    have hd2 : DifferentiableAt ℂ (fun w ↦ Complex.exp (MvPolynomial.eval w P₂)) z :=
      Complex.differentiable_exp.differentiableAt.comp z (MvPolynomial.differentiable_eval P₂ z)
    have hp1 : MvPolynomial.eval z (MvPolynomial.pderiv 0 P₁) = I * (Real.sqrt 3 : ℂ) := by
      simp [P₁, a_lin, MvPolynomial.pderiv_X]
    have hp2 : MvPolynomial.eval z (MvPolynomial.pderiv 0 P₂) = -(I * (Real.sqrt 3 : ℂ)) := by
      simp [P₂, hp1]
    rw [hf_mv, firstPartial_add hd1 (hd2.const_mul (1 / 16 : ℂ)),
      firstPartial_const_mul (1 / 16 : ℂ) hd2,
      firstPartial_exp_comp (MvPolynomial.differentiable_eval P₁ z),
      firstPartial_exp_comp (MvPolynomial.differentiable_eval P₂ z),
      firstPartial_mvPolynomial_eval, firstPartial_mvPolynomial_eval, hp1, hp2, hP1e, hP2e]
    ring
  have hsol : ∀ z, quadPoly 3 I 1 0 0 (-1) (f (z + c)) (firstPartial f z) = 0 := by
    intro z
    rw [quadPoly_def, hfp z]
    have hfc : f (z + c) =
        (Real.sqrt 3 : ℂ) * Complex.exp (linearForm a_lin z) +
          ((1 / 16 : ℂ) * (Real.sqrt 3 : ℂ)⁻¹) * Complex.exp (-linearForm a_lin z) := by
      dsimp only [f]
      rw [linearForm_add, neg_add, Complex.exp_add, Complex.exp_add, hexp_Lc, hexp_neg_Lc]; ring
    rw [hfc]
    set E := Complex.exp (linearForm a_lin z)
    have hEE : E * Complex.exp (-linearForm a_lin z) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    field_simp [hs3_ne]
    ring_nf
    rw [show (Real.sqrt 3 : ℂ) ^ 4 = ((Real.sqrt 3 : ℂ) ^ 2) ^ 2 by ring, hs3_sq, I_sq]
    ring_nf
    calc -768 + E * Complex.exp (-linearForm a_lin z) * 768
        = 768 * (E * Complex.exp (-linearForm a_lin z)) - 768 := by ring
      _ = 0 := by rw [hEE]; ring
  let b_lin : Fin 2 → ℂ := -I • a_lin
  have hb0 : b_lin 0 ≠ 0 := by
    dsimp [b_lin, a_lin]
    rw [show -I * (I * (Real.sqrt 3 : ℂ)) = -(I ^ 2) * (Real.sqrt 3 : ℂ) by ring, I_sq, neg_neg,
      one_mul]
    exact hs3_ne
  have hf_trig : f = fun z ↦
      (17 / 16 : ℂ) * Complex.cos (linearForm b_lin z + 0) +
        (15 * I / 16 : ℂ) * Complex.sin (linearForm b_lin z + 0) + 0 := by
    ext z
    have hbz : linearForm b_lin z = -I * linearForm a_lin z := by
      simp only [b_lin, linearForm_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    dsimp only [f]
    simp only [hbz, add_zero]
    rw [Complex.cos, Complex.sin, show -I * linearForm a_lin z * I =
        -(I ^ 2) * linearForm a_lin z by ring,
      show -(-I * linearForm a_lin z) * I = I ^ 2 * linearForm a_lin z by ring]
    ring_nf; rw [I_sq]; ring_nf
  have hd_ne : (17 / 16 : ℂ) - I * (15 * I / 16 : ℂ) ≠ 0 := by
    rw [show (17 / 16 : ℂ) - I * (15 * I / 16 : ℂ) = 17 / 16 - 15 / 16 * I ^ 2 by ring, I_sq]
    norm_num
  have hord := scvOrder_trig_affine_eq_one_ce b_lin hb0 0 (17 / 16 : ℂ) (15 * I / 16 : ℂ) 0 hd_ne
  rw [← hf_trig] at hord
  refine ⟨hc0, hab, hΔ, hα0, hαab, hsym, hvanish, hord.1, hord.2, hsol, ?_⟩
  intro ε hε s _ P t₀ heq
  obtain ⟨_, hD11, hD12⟩ := hvanish ε hε
  have hconst : f = fun _ ↦ t₀ := by
    ext z; have hz := heq z; rw [hD11, hD12] at hz; simpa using hz
  exact (isTranscendentalEntire_iff.mp hord.1.1).2 ⟨MvPolynomial.C t₀, fun z ↦ by simp [hconst]⟩

/-! ### 2. Non-Affine $c$-Periodic Polynomial Tail Counterexamples -/

/-- **Counterexample to purely affine phases in Theorem 3.3 for $n = 3$**: with
`(a, α, b, β, γ, C) = (2, 2, 3, -1, -1, -1)` and `c = ![Real.sqrt 3, -2, 1]`, the quadratic
$c$-periodic $z_1$-independent polynomial $\Psi(z) = (z_2 + 2z_3)^2$ yields an explicit
finite-order transcendental entire solution pair `(f₁, f₂)` whose phase is not affine. -/
theorem counterexample_theorem_3_3_periodic_tail_dim3 :
    let c : Fin 3 → ℂ := ![(Real.sqrt 3 : ℂ), -2, 1]
    let a_lin : Fin 3 → ℂ :=
      ![(Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ), -((Real.pi / 4 : ℝ) : ℂ), -(Real.sqrt 2 : ℂ)]
    let Ψ : MvPolynomial (Fin 3) ℂ := (MvPolynomial.X 1 + 2 * MvPolynomial.X 2) ^ 2
    let b₁ : ℂ :=
      (1 + Complex.log ((10 * I + (Real.sqrt 2 : ℂ)) / (10 * I - (Real.sqrt 2 : ℂ)))) / (2 * I)
    let b₂ : ℂ := 1 / (2 * I)
    let f₁ : (Fin 3 → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁
      coeffD11 2 2 3 (-1) (-1) (-1) * Complex.cos θ -
        coeffD12 2 2 3 (-1) (-1) (-1) * Complex.sin θ + shiftT1 2 2 3 (-1) (-1)
    let f₂ : (Fin 3 → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂
      coeffD11 2 2 3 (-1) (-1) (-1) * Complex.cos θ +
        coeffD12 2 2 3 (-1) (-1) (-1) * Complex.sin θ + shiftT1 2 2 3 (-1) (-1)
    c ≠ 0 ∧ (2 : ℂ) * 3 ≠ 0 ∧ companionDet 2 2 3 (-1) (-1) (-1) ≠ 0 ∧
      (2 : ℂ) ^ 2 ≠ 0 ∧ (2 : ℂ) ^ 2 ≠ 2 * 3 ∧ symEigenDiscr 2 2 3 ≠ 0 ∧
      IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, quadPoly 2 2 3 (-1) (-1) (-1) (f₁ (z + c)) (firstPartial f₂ z) = 0) ∧
      (∀ z, quadPoly 2 2 3 (-1) (-1) (-1) (f₂ (z + c)) (firstPartial f₁ z) = 0) ∧
      (¬ ∃ (a' : Fin 3 → ℂ) (b' : ℂ), ∀ z,
        f₁ z = coeffD11 2 2 3 (-1) (-1) (-1) * Complex.cos (linearForm a' z + b') -
          coeffD12 2 2 3 (-1) (-1) (-1) * Complex.sin (linearForm a' z + b') +
          shiftT1 2 2 3 (-1) (-1)) := by
  intro c a_lin Ψ b₁ b₂ f₁ f₂
  have hc0 : c ≠ 0 := fun h0 ↦ (by norm_num : (-2 : ℂ) ≠ 0) (by simpa [c] using congr_fun h0 1)
  have hab : (2 : ℂ) * 3 ≠ 0 := by norm_num
  have hΔ : companionDet 2 2 3 (-1) (-1) (-1) ≠ 0 := by rw [companionDet_def]; norm_num
  have hα0 : (2 : ℂ) ^ 2 ≠ 0 := by norm_num
  have hαab : (2 : ℂ) ^ 2 ≠ 2 * 3 := by norm_num
  have hsym : symEigenDiscr 2 2 3 ≠ 0 := by rw [symEigenDiscr_def]; norm_num
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hLc : linearForm a_lin c = (Real.pi / 2 : ℂ) := by
    simp only [a_lin, c, linearForm_def, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hs3_ne]; push_cast; ring
  have hper : IsShiftPeriodicPoly c Ψ := fun z ↦ by
    simp only [Ψ, c, map_pow, map_add, map_mul, map_ofNat, MvPolynomial.eval_X, Pi.add_apply,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hp0 : MvPolynomial.pderiv 0 Ψ = 0 := by
    dsimp [Ψ]
    rw [MvPolynomial.pderiv_pow, map_add, MvPolynomial.pderiv_X,
      show (2 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C 2 by simp only [map_ofNat],
      MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]
    simp
  have hT2 : shiftT2 2 2 3 (-1) (-1) = 0 := by rw [shiftT2_def]; norm_num
  have hw := ex32_pos_compat
  simp only [] at hw
  have hmain := pde_difference_system_of_branch_two (n := 3) (c := c) (a_lin := a_lin)
    (Ψ := Ψ) (b₁ := b₁) (b₂ := b₂) hab hΔ hα0 hαab hsym hT2 hper hp0
    (by simpa only [a_lin, Matrix.cons_val_zero, hLc] using hw.1)
    (by simpa only [a_lin, Matrix.cons_val_zero, hLc] using hw.2.1)
    (by simpa only [a_lin, Matrix.cons_val_zero, hLc] using hw.2.2.1)
    (by simpa only [a_lin, Matrix.cons_val_zero, hLc] using hw.2.2.2)
  refine ⟨hc0, hab, hΔ, hα0, hαab, hsym, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2, ?_⟩
  rintro ⟨a', b', heq⟩
  let P : MvPolynomial (Fin 3) ℂ :=
    (∑ r : Fin 3, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ +
      MvPolynomial.C (-linearForm a_lin c + b₁)
  have hminus : I * coeffD11 2 2 3 (-1) (-1) (-1) - coeffD12 2 2 3 (-1) (-1) (-1) ≠ 0 := by
    simpa only [coeffD11Signed_one, coeffD12Signed_one] using
      I_mul_coeffD11Signed_sub_ne_zero hab hΔ hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
  have hp2 : MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P) = 2 := by
    have hp1 : MvPolynomial.pderiv 1 P =
        MvPolynomial.C (a_lin 1) + 2 * (MvPolynomial.X 1 + 2 * MvPolynomial.X 2) := by
      dsimp [P, Ψ]
      rw [map_add, map_add, MvPolynomial.pderiv_pow, map_add, MvPolynomial.pderiv_X,
        show (2 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C 2 by simp only [map_ofNat],
        MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]
      simp only [Fin.isValue, zero_add, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul,
        MvPolynomial.derivation_C, mul_zero, add_zero, Nat.cast_ofNat, Nat.add_one_sub_one,
        pow_one, Pi.single_eq_same, ne_eq, Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne,
        mul_one, map_add, map_neg, neg_zero, Fin.sum_univ_three]
      simp only [map_ofNat]
    rw [hp1, map_add, MvPolynomial.pderiv_C, zero_add,
      show (2 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.C 2 by simp only [map_ofNat],
      MvPolynomial.pderiv_C_mul]
    simp [MvPolynomial.pderiv_X]
  refine refute_affine_trig_from_quad_monomial (shiftT1 2 2 3 (-1) (-1))
    hminus P 1 hp2 a' b' fun z ↦ ?_
  have hPe : MvPolynomial.eval z P = linearForm a_lin z + MvPolynomial.eval z Ψ -
      linearForm a_lin c + b₁ := by
    simp only [P, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      linearForm_def]
    ring
  have hz := heq z
  dsimp only [f₁] at hz
  rw [hPe]; exact hz

/-- **Counterexample to purely affine phases in Theorem 3.3 for $n = 2$ when $c_2 = 0$**: with
`(a, α, b, β, γ, C) = (2, 2, 3, -1, -1, -1)` and `c = ![(π / 2) * (√3 / √2), 0]` (so `c 0 ≠ 0` and
`c 1 = 0`), the $c$-periodic $z_1$-independent polynomial $\Psi(z) = z_2^2$ yields an explicit
finite-order transcendental entire solution pair `(f₁, f₂)` on `Fin 2 → ℂ` whose phase is not
affine. -/
theorem counterexample_theorem_3_3_periodic_tail_dim2_c1_zero :
    let c : Fin 2 → ℂ :=
      ![(Real.pi / 2 : ℂ) * ((Real.sqrt 3 : ℂ) / (Real.sqrt 2 : ℂ)), 0]
    let a_lin : Fin 2 → ℂ := ![(Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ), 0]
    let Ψ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1 ^ 2
    let b₁ : ℂ :=
      (1 + Complex.log ((10 * I + (Real.sqrt 2 : ℂ)) / (10 * I - (Real.sqrt 2 : ℂ)))) / (2 * I)
    let b₂ : ℂ := 1 / (2 * I)
    let f₁ : (Fin 2 → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁
      coeffD11 2 2 3 (-1) (-1) (-1) * Complex.cos θ -
        coeffD12 2 2 3 (-1) (-1) (-1) * Complex.sin θ + shiftT1 2 2 3 (-1) (-1)
    let f₂ : (Fin 2 → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂
      coeffD11 2 2 3 (-1) (-1) (-1) * Complex.cos θ +
        coeffD12 2 2 3 (-1) (-1) (-1) * Complex.sin θ + shiftT1 2 2 3 (-1) (-1)
    c ≠ 0 ∧ c 1 = 0 ∧ (2 : ℂ) * 3 ≠ 0 ∧ companionDet 2 2 3 (-1) (-1) (-1) ≠ 0 ∧
      (2 : ℂ) ^ 2 ≠ 0 ∧ (2 : ℂ) ^ 2 ≠ 2 * 3 ∧ symEigenDiscr 2 2 3 ≠ 0 ∧
      IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, quadPoly 2 2 3 (-1) (-1) (-1) (f₁ (z + c)) (firstPartial f₂ z) = 0) ∧
      (∀ z, quadPoly 2 2 3 (-1) (-1) (-1) (f₂ (z + c)) (firstPartial f₁ z) = 0) ∧
      (¬ ∃ (a' : Fin 2 → ℂ) (b' : ℂ), ∀ z,
        f₁ z = coeffD11 2 2 3 (-1) (-1) (-1) * Complex.cos (linearForm a' z + b') -
          coeffD12 2 2 3 (-1) (-1) (-1) * Complex.sin (linearForm a' z + b') +
          shiftT1 2 2 3 (-1) (-1)) := by
  intro c a_lin Ψ b₁ b₂ f₁ f₂
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi_ne : (Real.pi / 2 : ℂ) ≠ 0 :=
    div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have hc00 : c 0 = 0 := by simpa using congr_fun h0 0
    exact mul_ne_zero hpi_ne (div_ne_zero hs3_ne hs2_ne) hc00
  have hc1 : c 1 = 0 := rfl
  have hab : (2 : ℂ) * 3 ≠ 0 := by norm_num
  have hΔ : companionDet 2 2 3 (-1) (-1) (-1) ≠ 0 := by rw [companionDet_def]; norm_num
  have hα0 : (2 : ℂ) ^ 2 ≠ 0 := by norm_num
  have hαab : (2 : ℂ) ^ 2 ≠ 2 * 3 := by norm_num
  have hsym : symEigenDiscr 2 2 3 ≠ 0 := by rw [symEigenDiscr_def]; norm_num
  have hLc : linearForm a_lin c = (Real.pi / 2 : ℂ) := by
    simp only [a_lin, c, linearForm_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [hs2_ne, hs3_ne]; ring
  have hper : IsShiftPeriodicPoly c Ψ := fun z ↦ by
    simp only [Ψ, c, map_pow, MvPolynomial.eval_X, Pi.add_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, add_zero]
  have hp0 : MvPolynomial.pderiv 0 Ψ = 0 := by
    dsimp [Ψ]; rw [MvPolynomial.pderiv_pow]; simp [MvPolynomial.pderiv_X]
  have hT2 : shiftT2 2 2 3 (-1) (-1) = 0 := by rw [shiftT2_def]; norm_num
  have hw := ex32_pos_compat
  simp only [] at hw
  have hmain := pde_difference_system_of_branch_two (n := 2) (c := c) (a_lin := a_lin)
    (Ψ := Ψ) (b₁ := b₁) (b₂ := b₂) hab hΔ hα0 hαab hsym hT2 hper hp0
    (by simpa only [a_lin, Matrix.cons_val_zero, hLc] using hw.1)
    (by simpa only [a_lin, Matrix.cons_val_zero, hLc] using hw.2.1)
    (by simpa only [a_lin, Matrix.cons_val_zero, hLc] using hw.2.2.1)
    (by simpa only [a_lin, Matrix.cons_val_zero, hLc] using hw.2.2.2)
  refine ⟨hc0, hc1, hab, hΔ, hα0, hαab, hsym, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2, ?_⟩
  rintro ⟨a', b', heq⟩
  let P : MvPolynomial (Fin 2) ℂ :=
    (∑ r : Fin 2, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ +
      MvPolynomial.C (-linearForm a_lin c + b₁)
  have hminus : I * coeffD11 2 2 3 (-1) (-1) (-1) - coeffD12 2 2 3 (-1) (-1) (-1) ≠ 0 := by
    simpa only [coeffD11Signed_one, coeffD12Signed_one] using
      I_mul_coeffD11Signed_sub_ne_zero hab hΔ hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
  have hp2 : MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P) = 2 := by
    have hp1 : MvPolynomial.pderiv 1 P = MvPolynomial.C (a_lin 1) + 2 * MvPolynomial.X 1 := by
      dsimp [P, Ψ]
      rw [map_add, map_add, MvPolynomial.pderiv_pow]
      simp [MvPolynomial.pderiv_X]
    rw [hp1, map_add, MvPolynomial.pderiv_C, zero_add,
      show (2 : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C 2 by simp only [map_ofNat],
      MvPolynomial.pderiv_C_mul]
    simp [MvPolynomial.pderiv_X]
  refine refute_affine_trig_from_quad_monomial (shiftT1 2 2 3 (-1) (-1))
    hminus P 1 hp2 a' b' fun z ↦ ?_
  have hPe : MvPolynomial.eval z P = linearForm a_lin z + MvPolynomial.eval z Ψ -
      linearForm a_lin c + b₁ := by
    simp only [P, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      linearForm_def]
    ring
  have hz := heq z
  dsimp only [f₁] at hz
  rw [hPe]; exact hz

/-! ### 3. Vanishing $ab = 0$ Counterexample for Corollary 3.2 -/

/-- **Counterexample when $ab = 0$ in Corollary 3.2**: for `(a, α, b) = (0, 1, 0)` and
`c = ![1, 1]`, we have $\alpha^2 \neq 0$, $\alpha^2 \neq ab$, and $(a - b)^2 + 4\alpha^2 \neq 0$,
yet $ab = 0$, both `homRatioR22Signed ε 0 1 0` and `homRatioR23Signed ε 0 1 0` vanish on every
branch `ε ^ 2 = 1`, and for every nonzero frequency $\kappa \in \mathbb{C} \setminus \{0\}$ the
pure exponential pair `f₁ z = exp (linearForm a_lin z)`,
`f₂ z = (I / (2 * κ)) * exp (-linearForm a_lin z)` with `a_lin = ![κ, I * (π / 2) - κ]` solves the
homogeneous partial differential-difference system with exact SCV order `1`. -/
theorem counterexample_corollary_3_2_ab_zero :
    let c : Fin 2 → ℂ := ![1, 1]
    c ≠ 0 ∧ (1 : ℂ) ^ 2 ≠ 0 ∧ (1 : ℂ) ^ 2 ≠ (0 : ℂ) * 0 ∧
      symEigenDiscr 0 1 0 ≠ 0 ∧ (0 : ℂ) * 0 = 0 ∧
      (∀ ε : ℂ, ε ^ 2 = 1 →
        homRatioR22Signed ε 0 1 0 = 0 ∧ homRatioR23Signed ε 0 1 0 = 0) ∧
      (∀ κ : ℂ, κ ≠ 0 →
        let a_lin : Fin 2 → ℂ := ![κ, I * (Real.pi / 2 : ℂ) - κ]
        let f₁ : (Fin 2 → ℂ) → ℂ := fun z ↦ Complex.exp (linearForm a_lin z)
        let f₂ : (Fin 2 → ℂ) → ℂ := fun z ↦ (I / (2 * κ)) * Complex.exp (-linearForm a_lin z)
        IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
          scvOrder f₁ = 1 ∧ scvOrder f₂ = 1 ∧
          (∀ z, (0 : ℂ) * f₁ (z + c) ^ 2 + 2 * 1 * f₁ (z + c) * firstPartial f₂ z +
            (0 : ℂ) * firstPartial f₂ z ^ 2 = 1) ∧
          (∀ z, (0 : ℂ) * f₂ (z + c) ^ 2 + 2 * 1 * f₂ (z + c) * firstPartial f₁ z +
            (0 : ℂ) * firstPartial f₁ z ^ 2 = 1)) := by
  intro c
  have hc0 : c ≠ 0 := fun h0 ↦
    (by norm_num : (1 : ℂ) ≠ 0) (by simpa [c] using congr_fun h0 0)
  have hsym : symEigenDiscr 0 1 0 ≠ 0 := by rw [symEigenDiscr_def]; norm_num
  have hratios : ∀ ε : ℂ, ε ^ 2 = 1 →
      homRatioR22Signed ε 0 1 0 = 0 ∧ homRatioR23Signed ε 0 1 0 = 0 := by
    intro ε hε
    have hε_cases : ε = 1 ∨ ε = -1 := by
      have hfac : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    have hcsym : csqrt (symEigenDiscr 0 1 0) = 2 := by
      rw [symEigenDiscr_def]
      have h4 : ((0 : ℂ) - 0) ^ 2 + 4 * (1 : ℂ) ^ 2 = ((4 : ℝ) : ℂ) := by norm_num
      rw [h4, csqrt_ofReal_nonneg (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hK14 : coeffK14Signed ε 0 1 0 = 2 * ε := by
      rw [coeffK14Signed_def, hcsym]; ring
    have hK12 : coeffK12Signed ε 0 1 0 = 2 * (Real.sqrt 2 : ℂ) := by
      rw [coeffK12Signed_def, hK14]
      have hr : (2 * ε) ^ 2 + 4 * (1 : ℂ) ^ 2 = ((8 : ℝ) : ℂ) := by
        calc (2 * ε) ^ 2 + 4 * (1 : ℂ) ^ 2 = 4 * ε ^ 2 + 4 := by ring
          _ = 4 * 1 + 4 := by rw [hε]
          _ = ((8 : ℝ) : ℂ) := by norm_num
      rw [hr, csqrt_ofReal_nonneg (by norm_num)]
      have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      exact_mod_cast h8
    have hcsn1 : csqrt (-1 : ℂ) = I := by
      rw [csqrt_def, Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
        show (Real.pi : ℂ) * I * (1 / 2 : ℂ) = (Real.pi / 2 : ℂ) * I by ring,
        Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      simp
    have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hcs2 : csqrt (2 : ℂ) = (Real.sqrt 2 : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, csqrt_ofReal_nonneg (by norm_num)]
    have hcsn2 : csqrt (-2 : ℂ) = (Real.sqrt 2 : ℂ) * I := by
      have harg : (-1 : ℂ).arg + ((2 : ℝ) : ℂ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
        rw [Complex.arg_neg_one, Complex.arg_ofReal_of_nonneg (by norm_num), add_zero]
        exact ⟨by linarith [Real.pi_pos], le_rfl⟩
      have hlog : Complex.log (-2 : ℂ) = Complex.log (-1 : ℂ) + Complex.log ((2 : ℝ) : ℂ) := by
        rw [show (-2 : ℂ) = (-1 : ℂ) * ((2 : ℝ) : ℂ) by norm_num,
          Complex.log_mul (by norm_num) (by norm_num) harg]
      rw [csqrt_def, Complex.cpow_def_of_ne_zero (by norm_num), hlog, add_mul, Complex.exp_add,
        ← Complex.cpow_def_of_ne_zero (by norm_num),
        ← Complex.cpow_def_of_ne_zero (by norm_num),
        ← csqrt_def, ← csqrt_def, hcsn1, show ((2 : ℝ) : ℂ) = 2 by norm_num, hcs2, mul_comm]
    rcases hε_cases with rfl | rfl
    · have hK11 : coeffK11Signed 1 0 1 0 = (Real.sqrt 2 : ℂ) := by
        rw [coeffK11Signed_def, hcsym]; norm_num [hcs2]
      have hK13 : coeffK13Signed 1 0 1 0 = (Real.sqrt 2 : ℂ) * I := by
        rw [coeffK13Signed_def, hcsym]; norm_num [hcsn2]
      have hA_eq : coeffA11Signed 1 0 1 0 - I * coeffA12Signed 1 0 1 0 = 0 := by
        rw [coeffA11Signed_def, coeffA12Signed_def, hK11, hK13, hK12, hK14]
        field_simp [hs2_ne, I_ne_zero]; ring_nf
      have hB_eq : I * coeffB11Signed 1 0 1 0 + coeffB12Signed 1 0 1 0 = 0 := by
        rw [coeffB11Signed_def, coeffB12Signed_def, hK11, hK13, hK12, hK14]
        field_simp [hs2_ne, I_ne_zero]; ring_nf; rw [I_sq]; norm_num
      refine ⟨?_, ?_⟩
      · rw [homRatioR22Signed_def, hA_eq, zero_div]
      · rw [homRatioR23Signed_def, hB_eq, zero_div]
    · have hK11 : coeffK11Signed (-1) 0 1 0 = (Real.sqrt 2 : ℂ) * I := by
        rw [coeffK11Signed_def, hcsym]; norm_num [hcsn2]
      have hK13 : coeffK13Signed (-1) 0 1 0 = (Real.sqrt 2 : ℂ) := by
        rw [coeffK13Signed_def, hcsym]; norm_num [hcs2]
      have hA_eq : coeffA11Signed (-1) 0 1 0 - I * coeffA12Signed (-1) 0 1 0 = 0 := by
        rw [coeffA11Signed_def, coeffA12Signed_def, hK11, hK13, hK12, hK14]
        field_simp [hs2_ne, I_ne_zero]; ring_nf; rw [I_sq]; ring
      have hB_eq : I * coeffB11Signed (-1) 0 1 0 + coeffB12Signed (-1) 0 1 0 = 0 := by
        rw [coeffB11Signed_def, coeffB12Signed_def, hK11, hK13, hK12, hK14]
        field_simp [hs2_ne, I_ne_zero]; ring_nf
      refine ⟨?_, ?_⟩
      · rw [homRatioR22Signed_def, hA_eq, zero_div]
      · rw [homRatioR23Signed_def, hB_eq, zero_div]
  refine ⟨hc0, by norm_num, by norm_num, hsym, by norm_num, hratios, ?_⟩
  intro κ hκ a_lin f₁ f₂
  have ha0 : a_lin 0 ≠ 0 := hκ
  have hκ2_ne : I / (2 * κ) ≠ 0 := div_ne_zero I_ne_zero (mul_ne_zero two_ne_zero hκ)
  have hord1 : IsFiniteOrderTranscendentalEntire f₁ ∧ scvOrder f₁ = 1 := by
    have h := scvOrder_exp_linear_eq_one a_lin ha0 1 0 one_ne_zero
    simpa [f₁] using h
  have hord2 : IsFiniteOrderTranscendentalEntire f₂ ∧ scvOrder f₂ = 1 := by
    have h := scvOrder_exp_linear_eq_one (-a_lin) (neg_ne_zero.mpr ha0) (I / (2 * κ)) 0 hκ2_ne
    have hf2_eq : (fun z ↦ (I / (2 * κ)) * Complex.exp (linearForm (-a_lin) z + 0)) = f₂ := by
      ext z; simp only [f₂, add_zero, linearForm_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    rw [hf2_eq] at h; exact h
  have hLc : linearForm a_lin c = I * (Real.pi / 2 : ℂ) := by
    simp only [a_lin, c, linearForm_def, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hexp_Lc : Complex.exp (linearForm a_lin c) = I := by
    rw [hLc, mul_comm, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
  have hexp_neg_Lc : Complex.exp (-linearForm a_lin c) = -I := by
    rw [Complex.exp_neg, hexp_Lc, inv_I]
  have hfp1 (z : Fin 2 → ℂ) : firstPartial f₁ z = κ * Complex.exp (linearForm a_lin z) := by
    let P : MvPolynomial (Fin 2) ℂ := ∑ r : Fin 2, MvPolynomial.C (a_lin r) * MvPolynomial.X r
    have hPe (w : Fin 2 → ℂ) : MvPolynomial.eval w P = linearForm a_lin w := by
      simp [P, linearForm_def]
    have hf_mv : f₁ = fun w ↦ Complex.exp (MvPolynomial.eval w P) := by ext w; simp [f₁, hPe]
    have hp : MvPolynomial.eval z (MvPolynomial.pderiv 0 P) = κ := by
      simp [P, a_lin, MvPolynomial.pderiv_X]
    rw [hf_mv, firstPartial_exp_comp (MvPolynomial.differentiable_eval P z),
      firstPartial_mvPolynomial_eval, hp, hPe]
    ring
  have hfp2 (z : Fin 2 → ℂ) :
      firstPartial f₂ z = (-I / 2) * Complex.exp (-linearForm a_lin z) := by
    let P : MvPolynomial (Fin 2) ℂ := -(∑ r : Fin 2, MvPolynomial.C (a_lin r) * MvPolynomial.X r)
    have hPe (w : Fin 2 → ℂ) : MvPolynomial.eval w P = -linearForm a_lin w := by
      simp [P, linearForm_def]
    have hf_mv : f₂ = fun w ↦ (I / (2 * κ)) * Complex.exp (MvPolynomial.eval w P) := by
      ext w; simp [f₂, hPe]
    have hd : DifferentiableAt ℂ (fun w ↦ Complex.exp (MvPolynomial.eval w P)) z :=
      Complex.differentiable_exp.differentiableAt.comp z (MvPolynomial.differentiable_eval P z)
    have hp : MvPolynomial.eval z (MvPolynomial.pderiv 0 P) = -κ := by
      simp [P, a_lin, MvPolynomial.pderiv_X]
    rw [hf_mv, firstPartial_const_mul (I / (2 * κ)) hd,
      firstPartial_exp_comp (MvPolynomial.differentiable_eval P z),
      firstPartial_mvPolynomial_eval, hp, hPe]
    field_simp [hκ]
  refine ⟨hord1.1, hord2.1, hord1.2, hord2.2, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [hfp2 z]
    have hf1c : f₁ (z + c) = I * Complex.exp (linearForm a_lin z) := by
      dsimp only [f₁]; rw [linearForm_add, Complex.exp_add, hexp_Lc]; ring
    rw [hf1c, zero_mul, zero_mul, zero_add, add_zero]
    have hEE : Complex.exp (linearForm a_lin z) * Complex.exp (-linearForm a_lin z) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc 2 * 1 * (I * Complex.exp (linearForm a_lin z)) *
          ((-I / 2) * Complex.exp (-linearForm a_lin z))
        = -(I ^ 2) *
            (Complex.exp (linearForm a_lin z) * Complex.exp (-linearForm a_lin z)) := by ring
      _ = 1 := by rw [I_sq, hEE]; ring
  · rw [hfp1 z]
    have hf2c : f₂ (z + c) = (1 / (2 * κ)) * Complex.exp (-linearForm a_lin z) := by
      dsimp only [f₂]; rw [linearForm_add, neg_add, Complex.exp_add, hexp_neg_Lc]
      have hI2 : I * -I = 1 := by
        calc I * -I = -(I ^ 2) := by ring
          _ = 1 := by rw [I_sq]; ring
      calc (I / (2 * κ)) * (Complex.exp (-linearForm a_lin z) * -I)
          = ((I * -I) / (2 * κ)) * Complex.exp (-linearForm a_lin z) := by ring
        _ = (1 / (2 * κ)) * Complex.exp (-linearForm a_lin z) := by rw [hI2]
    rw [hf2c, zero_mul, zero_mul, zero_add, add_zero]
    have hEE : Complex.exp (-linearForm a_lin z) * Complex.exp (linearForm a_lin z) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hcancel : 2 * 1 * ((1 / (2 * κ)) * Complex.exp (-linearForm a_lin z)) *
        (κ * Complex.exp (linearForm a_lin z)) =
        Complex.exp (-linearForm a_lin z) * Complex.exp (linearForm a_lin z) := by
      field_simp [hκ]
    rw [hcancel, hEE]

end Papers.arxiv_2404_11102
