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

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differential-Difference Example 3.2: Positive Verification and Minus-Branch Analysis

This module formalizes under standard Lean axioms the illustrative example in Subsection 3.3
of `arXiv:2404.11102`:

* Positive Example 3.2 (`example_3_2_solution`): exact verification on `Fin 3 → ℂ` for the
  `+`-branch trigonometric formulas printed in Example 3.2, with exact SCV order `1`.
* Minus-branch analysis of Example 3.2 (`example_3_2_minus_branch_repaired`,
  `example_3_2_minus_branch_printed_fails`): shifting `b₁` by `π` gives a genuine `-`-branch
  solution of exact SCV order `1`, whereas the printed `-`-branch pair fails the system.

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2404.11102»`:

* `example_3_2_solution`, `example_3_2_minus_branch_repaired`,
  `example_3_2_minus_branch_printed_fails`

## Source correspondence

In `arXiv:2404.11102`, Subsection 3.3:
* Example 3.2 (lines 1231--1250): `example_3_2_solution`,
  `example_3_2_minus_branch_repaired`, `example_3_2_minus_branch_printed_fails`.
-/

public section

namespace Papers.arxiv_2404_11102

open Complex

/-! ### Order-1 Affine Trigonometric Helper and Vanishing Lemmas -/

private lemma hasSCVOrderLE_trig_mvPolynomial {n : ℕ} [NeZero n] (P : MvPolynomial (Fin n) ℂ)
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

private lemma scvOrder_trig_affine_eq_one {n : ℕ} [NeZero n] (a_lin : Fin n → ℂ)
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
      (hasSCVOrderLE_trig_mvPolynomial P d₁ d₂ t₀).mono (Nat.cast_le.mpr hP_deg)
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

private lemma eq_zero_of_trig_vanish_two {A B θ δ : ℂ} (hsin : Complex.sin δ ≠ 0)
    (h₁ : A * Complex.cos θ + B * Complex.sin θ = 0)
    (h₂ : A * Complex.cos (θ + δ) + B * Complex.sin (θ + δ) = 0) :
    A = 0 ∧ B = 0 := by
  have hB : B * Complex.sin δ = 0 := by
    have hsub : Complex.sin ((θ + δ) - θ) =
        Complex.sin (θ + δ) * Complex.cos θ - Complex.cos (θ + δ) * Complex.sin θ :=
      Complex.sin_sub (θ + δ) θ
    rw [add_sub_cancel_left] at hsub
    linear_combination Complex.cos θ * h₂ - Complex.cos (θ + δ) * h₁ + B * hsub
  have hA : A * Complex.sin δ = 0 := by
    have hsub : Complex.sin ((θ + δ) - θ) =
        Complex.sin (θ + δ) * Complex.cos θ - Complex.cos (θ + δ) * Complex.sin θ :=
      Complex.sin_sub (θ + δ) θ
    rw [add_sub_cancel_left] at hsub
    linear_combination Complex.sin (θ + δ) * h₁ - Complex.sin θ * h₂ + A * hsub
  exact ⟨(mul_eq_zero.mp hA).resolve_right hsin, (mul_eq_zero.mp hB).resolve_right hsin⟩

private lemma false_of_trig_mul_trig_eq_zero {A B C D φ₁ φ₂ : ℂ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hCD : C ≠ 0 ∨ D ≠ 0)
    (heq : ∀ t : ℂ,
      (A * Complex.cos (t + φ₁) + B * Complex.sin (t + φ₁)) *
        (C * Complex.cos (t + φ₂) + D * Complex.sin (t + φ₂)) = 0) : False := by
  let f : ℂ → ℂ := fun t ↦ A * Complex.cos (t + φ₁) + B * Complex.sin (t + φ₁)
  let g : ℂ → ℂ := fun t ↦ C * Complex.cos (t + φ₂) + D * Complex.sin (t + φ₂)
  have h0 : f 0 = 0 ∨ g 0 = 0 := mul_eq_zero.mp (heq 0)
  have hq : f ((Real.pi / 4 : ℝ) : ℂ) = 0 ∨ g ((Real.pi / 4 : ℝ) : ℂ) = 0 :=
    mul_eq_zero.mp (heq ((Real.pi / 4 : ℝ) : ℂ))
  have hh : f ((Real.pi / 2 : ℝ) : ℂ) = 0 ∨ g ((Real.pi / 2 : ℝ) : ℂ) = 0 :=
    mul_eq_zero.mp (heq ((Real.pi / 2 : ℝ) : ℂ))
  have hsin4 : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
    exact ofReal_ne_zero.mpr (div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num))
  have hsin2 : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; exact one_ne_zero
  have hAB0 : ¬ (A = 0 ∧ B = 0) := fun h ↦ by
    rcases hAB with ha | hb <;> [exact ha h.1; exact hb h.2]
  have hCD0 : ¬ (C = 0 ∧ D = 0) := fun h ↦ by
    rcases hCD with hc | hd <;> [exact hc h.1; exact hd h.2]
  have hf_kill (x y : ℝ) (hsin : Complex.sin ((y - x : ℝ) : ℂ) ≠ 0)
      (hx : f (x : ℂ) = 0) (hy : f (y : ℂ) = 0) : False := by
    refine hAB0 (eq_zero_of_trig_vanish_two hsin (θ := (x : ℂ) + φ₁) ?_ ?_)
    · simpa [f] using hx
    · have harg : (x : ℂ) + φ₁ + ((y - x : ℝ) : ℂ) = (y : ℂ) + φ₁ := by push_cast; ring
      rw [harg]; exact hy
  have hg_kill (x y : ℝ) (hsin : Complex.sin ((y - x : ℝ) : ℂ) ≠ 0)
      (hx : g (x : ℂ) = 0) (hy : g (y : ℂ) = 0) : False := by
    refine hCD0 (eq_zero_of_trig_vanish_two hsin (θ := (x : ℂ) + φ₂) ?_ ?_)
    · simpa [g] using hx
    · have harg : (x : ℂ) + φ₂ + ((y - x : ℝ) : ℂ) = (y : ℂ) + φ₂ := by push_cast; ring
      rw [harg]; exact hy
  have hs_40 : Complex.sin ((Real.pi / 4 - 0 : ℝ) : ℂ) ≠ 0 := by rw [sub_zero]; exact hsin4
  have hs_20 : Complex.sin ((Real.pi / 2 - 0 : ℝ) : ℂ) ≠ 0 := by rw [sub_zero]; exact hsin2
  have hs_24 : Complex.sin ((Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ) ≠ 0 := by
    rw [show (Real.pi / 2 - Real.pi / 4 : ℝ) = Real.pi / 4 by ring]; exact hsin4
  rcases h0 with hf0 | hg0 <;> rcases hq with hfq | hgq <;> rcases hh with hfh | hgh
  · exact hf_kill 0 (Real.pi / 4) hs_40 hf0 hfq
  · exact hf_kill 0 (Real.pi / 4) hs_40 hf0 hfq
  · exact hf_kill 0 (Real.pi / 2) hs_20 hf0 hfh
  · exact hg_kill (Real.pi / 4) (Real.pi / 2) hs_24 hgq hgh
  · exact hf_kill (Real.pi / 4) (Real.pi / 2) hs_24 hfq hfh
  · exact hg_kill 0 (Real.pi / 2) hs_20 hg0 hgh
  · exact hg_kill 0 (Real.pi / 4) hs_40 hg0 hgq
  · exact hg_kill 0 (Real.pi / 4) hs_40 hg0 hgq

/-! ### Explicit Radical Coefficients, Compatibility, and Minus-Branch Involution -/

private lemma ex32_coeffsSigned {ε₀ : ℝ} (hε₀ : ε₀ = 1 ∨ ε₀ = -1) :
    let ε : ℂ := (ε₀ : ℂ)
    coeffD11Signed ε 2 2 3 (-1) (-1) (-1) =
      4 * (Real.sqrt 3 : ℂ) / (Real.sqrt (204 + 44 * ε₀ * Real.sqrt 17) : ℂ) ∧
    coeffD12Signed ε 2 2 3 (-1) (-1) (-1) =
      (Real.sqrt 3 : ℂ) * (1 + ε * (Real.sqrt 17 : ℂ)) /
        (Real.sqrt (136 - 24 * ε₀ * Real.sqrt 17) : ℂ) := by
  intro ε
  have hs17_lt : Real.sqrt 17 < 5 :=
    Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5) |>.mpr (by norm_num)
  have hs17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hε0_sq : ε₀ ^ 2 = 1 := by rcases hε₀ with rfl | rfl <;> norm_num
  have h34_pos : 0 < 34 + 2 * ε₀ * Real.sqrt 17 := by
    rcases hε₀ with rfl | rfl <;> nlinarith [Real.sqrt_nonneg 17]
  have h5p_pos : 0 < 5 + ε₀ * Real.sqrt 17 := by
    rcases hε₀ with rfl | rfl <;> nlinarith [Real.sqrt_nonneg 17]
  have h5m_pos : 0 < 5 - ε₀ * Real.sqrt 17 := by
    rcases hε₀ with rfl | rfl <;> nlinarith [Real.sqrt_nonneg 17]
  have hsym_eq : csqrt (symEigenDiscr 2 2 3) = (Real.sqrt 17 : ℂ) := by
    rw [symEigenDiscr_def]
    have h17 : ((2 : ℂ) - 3) ^ 2 + 4 * (2 : ℂ) ^ 2 = ((17 : ℝ) : ℂ) := by norm_num
    rw [h17, csqrt_ofReal_nonneg (by norm_num)]
  have hK14_eq : coeffK14Signed ε 2 2 3 = (((1 + ε₀ * Real.sqrt 17 : ℝ)) : ℂ) := by
    rw [coeffK14Signed_def, hsym_eq]; push_cast [ε]; ring
  have hK12_eq :
      coeffK12Signed ε 2 2 3 = ((Real.sqrt (34 + 2 * ε₀ * Real.sqrt 17) : ℝ) : ℂ) := by
    rw [coeffK12Signed_def, hK14_eq]
    have hr_real : (1 + ε₀ * Real.sqrt 17) ^ 2 + 4 * 2 ^ 2 = 34 + 2 * ε₀ * Real.sqrt 17 := by
      linear_combination (ε₀ ^ 2) * hs17_sq + 17 * hε0_sq
    have hr : (((1 + ε₀ * Real.sqrt 17 : ℝ) : ℂ) ^ 2 + 4 * (2 : ℂ) ^ 2) =
        (((34 + 2 * ε₀ * Real.sqrt 17 : ℝ)) : ℂ) := by exact_mod_cast hr_real
    rw [hr, csqrt_ofReal_nonneg h34_pos.le]
  have hqA_eq :
      csqrt (quadDiscr 2 2 3 * eigASigned ε 2 2 3 / (-companionDet 2 2 3 (-1) (-1) (-1))) =
        ((Real.sqrt (5 + ε₀ * Real.sqrt 17) / Real.sqrt 3 : ℝ) : ℂ) := by
    have hval : quadDiscr 2 2 3 * eigASigned ε 2 2 3 / (-companionDet 2 2 3 (-1) (-1) (-1)) =
        (((5 + ε₀ * Real.sqrt 17) / 3 : ℝ) : ℂ) := by
      rw [quadDiscr_def, eigASigned_def, companionDet_def, hsym_eq]
      push_cast [ε]; ring
    rw [hval, csqrt_ofReal_nonneg (div_nonneg h5p_pos.le (by norm_num)),
      Real.sqrt_div h5p_pos.le 3]
  have hqB_eq :
      csqrt (quadDiscr 2 2 3 * eigBSigned ε 2 2 3 / (-companionDet 2 2 3 (-1) (-1) (-1))) =
        ((Real.sqrt (5 - ε₀ * Real.sqrt 17) / Real.sqrt 3 : ℝ) : ℂ) := by
    have hval : quadDiscr 2 2 3 * eigBSigned ε 2 2 3 / (-companionDet 2 2 3 (-1) (-1) (-1)) =
        (((5 - ε₀ * Real.sqrt 17) / 3 : ℝ) : ℂ) := by
      rw [quadDiscr_def, eigBSigned_def, companionDet_def, hsym_eq]
      push_cast [ε]; ring
    rw [hval, csqrt_ofReal_nonneg (div_nonneg h5m_pos.le (by norm_num)),
      Real.sqrt_div h5m_pos.le 3]
  have hprod_p : Real.sqrt (34 + 2 * ε₀ * Real.sqrt 17) * Real.sqrt (5 + ε₀ * Real.sqrt 17) =
      Real.sqrt (204 + 44 * ε₀ * Real.sqrt 17) := by
    rw [← Real.sqrt_mul h34_pos.le]
    congr 1; linear_combination 2 * (ε₀ ^ 2) * hs17_sq + 34 * hε0_sq
  have hprod_m : Real.sqrt (34 + 2 * ε₀ * Real.sqrt 17) * Real.sqrt (5 - ε₀ * Real.sqrt 17) =
      Real.sqrt (136 - 24 * ε₀ * Real.sqrt 17) := by
    rw [← Real.sqrt_mul h34_pos.le]
    congr 1; linear_combination -2 * (ε₀ ^ 2) * hs17_sq - 34 * hε0_sq
  have hK12_c : (Real.sqrt (34 + 2 * ε₀ * Real.sqrt 17) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h34_pos).ne'
  have h5p_c : (Real.sqrt (5 + ε₀ * Real.sqrt 17) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h5p_pos).ne'
  have h5m_c : (Real.sqrt (5 - ε₀ * Real.sqrt 17) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h5m_pos).ne'
  have h3_c : (Real.sqrt 3 : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_⟩
  · rw [coeffD11Signed_def, xi1Signed_def, hK12_eq, hqA_eq, ← hprod_p]
    push_cast; field_simp [hK12_c, h5p_c, h3_c]; ring
  · rw [coeffD12Signed_def, eta1Signed_def, hK14_eq, hK12_eq, hqB_eq, ← hprod_m]
    push_cast [ε]; field_simp [hK12_c, h5m_c, h3_c]

private lemma ex32_nondeg :
    (2 : ℂ) * 3 ≠ 0 ∧ companionDet 2 2 3 (-1) (-1) (-1) ≠ 0 ∧ (2 : ℂ) ^ 2 ≠ 0 ∧
      (2 : ℂ) ^ 2 ≠ 2 * 3 ∧ symEigenDiscr 2 2 3 ≠ 0 := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, ?_⟩
  · rw [companionDet_def]; norm_num
  · rw [symEigenDiscr_def]; norm_num

lemma ex32_pos_compat :
    let a₁ : ℂ := (Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)
    let w : ℂ := (10 * I + (Real.sqrt 2 : ℂ)) / (10 * I - (Real.sqrt 2 : ℂ))
    let b₁ : ℂ := (1 + Complex.log w) / (2 * I)
    let b₂ : ℂ := 1 / (2 * I)
    let Lc : ℂ := (Real.pi / 2 : ℂ)
    ratioR21 2 2 3 (-1) (-1) (-1) * a₁ * Complex.exp (I * (-Lc + b₁ - b₂)) = 1 ∧
    -ratioR21 2 2 3 (-1) (-1) (-1) * a₁ * Complex.exp (I * (Lc + b₁ - b₂)) = 1 ∧
    ratioR22 2 2 3 (-1) (-1) (-1) * a₁ * Complex.exp (I * (Lc - b₁ + b₂)) =
      ratioR23 2 2 3 (-1) (-1) (-1) ∧
    -ratioR22 2 2 3 (-1) (-1) (-1) * a₁ * Complex.exp (I * (-Lc - b₁ + b₂)) =
      ratioR23 2 2 3 (-1) (-1) (-1) := by
  intro a₁ w b₁ b₂ Lc
  obtain ⟨hab, hΔ, hα0, hαab, hsym⟩ := ex32_nondeg
  have hs17_sq : (Real.sqrt 17 : ℂ) ^ 2 = 17 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs3_sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hs17_lt : Real.sqrt 17 < 5 :=
    Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5) |>.mpr (by norm_num)
  have hs17_pos : 0 < Real.sqrt 17 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h34_pos : 0 < 34 + 2 * Real.sqrt 17 := by positivity
  have h5p_pos : 0 < 5 + Real.sqrt 17 := by positivity
  have h5m_pos : 0 < 5 - Real.sqrt 17 := by linarith
  have h204_pos : 0 < 204 + 44 * Real.sqrt 17 := by positivity
  have h136_pos : 0 < 136 - 24 * Real.sqrt 17 := by nlinarith
  have hcsym : csqrt (symEigenDiscr 2 2 3) = (Real.sqrt 17 : ℂ) := by
    rw [symEigenDiscr_def]
    have h17 : ((2 : ℂ) - 3) ^ 2 + 4 * (2 : ℂ) ^ 2 = ((17 : ℝ) : ℂ) := by norm_num
    rw [h17, csqrt_ofReal_nonneg (by norm_num)]
  have hcK12 : coeffK12 2 2 3 = (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ) := by
    rw [coeffK12_def, coeffK12Signed_def, coeffK14Signed_def, hcsym]
    have hr : (3 - 2 + 1 * (Real.sqrt 17 : ℂ)) ^ 2 + 4 * (2 : ℂ) ^ 2 =
        ((34 + 2 * Real.sqrt 17 : ℝ) : ℂ) := by push_cast; linear_combination hs17_sq
    rw [hr, csqrt_ofReal_nonneg h34_pos.le]
  have hqA_val :
      csqrt (quadDiscr 2 2 3 * eigA 2 2 3 / (-companionDet 2 2 3 (-1) (-1) (-1))) =
        ((Real.sqrt ((5 + Real.sqrt 17) / 3) : ℝ) : ℂ) := by
    rw [quadDiscr_def, eigA_def, eigASigned_def, companionDet_def, hcsym]
    have h : ((2 : ℂ) * 3 - 2 ^ 2) * (((2 : ℂ) + 3 + 1 * (Real.sqrt 17 : ℂ)) / 2) /
        -(((2 : ℂ) * 3 * (-1) + 2 * 2 * (-1) * (-1) - 2 * (-1) ^ 2 - 3 * (-1) ^ 2 -
          (-1) * 2 ^ 2)) = (((5 + Real.sqrt 17) / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [h, csqrt_ofReal_nonneg (div_nonneg h5p_pos.le (by norm_num))]
  have hqB_val :
      csqrt (quadDiscr 2 2 3 * eigB 2 2 3 / (-companionDet 2 2 3 (-1) (-1) (-1))) =
        ((Real.sqrt ((5 - Real.sqrt 17) / 3) : ℝ) : ℂ) := by
    rw [quadDiscr_def, eigB_def, eigBSigned_def, companionDet_def, hcsym]
    have h : ((2 : ℂ) * 3 - 2 ^ 2) * (((2 : ℂ) + 3 - 1 * (Real.sqrt 17 : ℂ)) / 2) /
        -(((2 : ℂ) * 3 * (-1) + 2 * 2 * (-1) * (-1) - 2 * (-1) ^ 2 - 3 * (-1) ^ 2 -
          (-1) * 2 ^ 2)) = (((5 - Real.sqrt 17) / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [h, csqrt_ofReal_nonneg (div_nonneg h5m_pos.le (by norm_num))]
  set D11 := coeffD11 2 2 3 (-1) (-1) (-1)
  set D12 := coeffD12 2 2 3 (-1) (-1) (-1)
  set E11 := coeffE11 2 2 3 (-1) (-1) (-1)
  set E12 := coeffE12 2 2 3 (-1) (-1) (-1)
  obtain ⟨hD11_eq, hD12_eq⟩ := ex32_coeffsSigned (ε₀ := 1) (Or.inl rfl)
  simp only [coeffD11Signed_one, coeffD12Signed_one, one_mul, mul_one, ofReal_one]
    at hD11_eq hD12_eq
  have hD11_pos : 0 < D11.re ∧ D11.im = 0 := by
    dsimp [D11]; rw [hD11_eq]
    have hr : (4 * (Real.sqrt 3 : ℂ) / (Real.sqrt (204 + 44 * Real.sqrt 17) : ℂ)) =
        (((4 * Real.sqrt 3 / Real.sqrt (204 + 44 * Real.sqrt 17) : ℝ)) : ℂ) := by push_cast; rfl
    rw [hr, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨div_pos (mul_pos (by norm_num) hs3_pos) (Real.sqrt_pos.mpr h204_pos), rfl⟩
  have hD12_pos : 0 < D12.re ∧ D12.im = 0 := by
    dsimp [D12]; rw [hD12_eq]
    have hr : ((Real.sqrt 3 : ℂ) * (1 + (Real.sqrt 17 : ℂ)) /
        (Real.sqrt (136 - 24 * Real.sqrt 17) : ℂ)) =
        (((Real.sqrt 3 * (1 + Real.sqrt 17) /
          Real.sqrt (136 - 24 * Real.sqrt 17) : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hr, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨div_pos (mul_pos hs3_pos (by linarith)) (Real.sqrt_pos.mpr h136_pos), rfl⟩
  have hcK12s : coeffK12Signed 1 2 2 3 = (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ) := by
    simpa only [coeffK12_def] using hcK12
  have hqAs :
      csqrt (quadDiscr 2 2 3 * eigASigned 1 2 2 3 / (-companionDet 2 2 3 (-1) (-1) (-1))) =
        ((Real.sqrt ((5 + Real.sqrt 17) / 3) : ℝ) : ℂ) := by
    simpa only [eigA_def] using hqA_val
  have hqBs :
      csqrt (quadDiscr 2 2 3 * eigBSigned 1 2 2 3 / (-companionDet 2 2 3 (-1) (-1) (-1))) =
        ((Real.sqrt ((5 - Real.sqrt 17) / 3) : ℝ) : ℂ) := by
    simpa only [eigB_def] using hqB_val
  have hE11_pos : 0 < E11.re ∧ E11.im = 0 := by
    dsimp [E11]
    rw [coeffE11_def, coeffE11Signed_def, eta1Signed_def, coeffK14Signed_def, hcsym, hcK12s, hqAs]
    have hr : ((3 - 2 + 1 * (Real.sqrt 17 : ℂ)) / (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ) /
        (Real.sqrt ((5 + Real.sqrt 17) / 3) : ℂ)) =
        ((((1 + Real.sqrt 17) / Real.sqrt (34 + 2 * Real.sqrt 17) /
          Real.sqrt ((5 + Real.sqrt 17) / 3) : ℝ)) : ℂ) := by push_cast; ring
    rw [hr, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨div_pos (div_pos (by linarith) (Real.sqrt_pos.mpr h34_pos))
      (Real.sqrt_pos.mpr (div_pos h5p_pos (by norm_num))), rfl⟩
  have hE12_pos : 0 < E12.re ∧ E12.im = 0 := by
    dsimp [E12]
    rw [coeffE12_def, coeffE12Signed_def, xi1Signed_def, hcK12s, hqBs]
    have hr : (2 * (2 : ℂ) / (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ) /
        (Real.sqrt ((5 - Real.sqrt 17) / 3) : ℂ)) =
        (((4 / Real.sqrt (34 + 2 * Real.sqrt 17) /
          Real.sqrt ((5 - Real.sqrt 17) / 3) : ℝ)) : ℂ) := by push_cast; ring
    rw [hr, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨div_pos (div_pos (by norm_num) (Real.sqrt_pos.mpr h34_pos))
      (Real.sqrt_pos.mpr (div_pos h5m_pos (by norm_num))), rfl⟩
  have hD11_sq : D11 ^ 2 = 9 / 8 - 33 * (Real.sqrt 17 : ℂ) / 136 := by
    dsimp [D11]; rw [hD11_eq, div_pow, mul_pow]
    have hden_sq : ((Real.sqrt (204 + 44 * Real.sqrt 17) : ℂ)) ^ 2 =
        204 + 44 * (Real.sqrt 17 : ℂ) := by
      exact_mod_cast Real.sq_sqrt h204_pos.le
    have hden_ne : (204 + 44 * (Real.sqrt 17 : ℂ)) ≠ 0 := by
      rw [← hden_sq]; exact pow_ne_zero 2 (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h204_pos).ne')
    rw [hden_sq, hs3_sq]
    field_simp [hden_ne]
    ring_nf; rw [hs17_sq]; ring
  have hD12_sq : D12 ^ 2 = 9 / 8 + 33 * (Real.sqrt 17 : ℂ) / 136 := by
    have hsum : D11 ^ 2 + D12 ^ 2 = 9 / 4 := by
      have h := coeffD11Signed_sq_add_coeffD12Signed_sq (ε := 1) (a := 2) (α := 2) (b := 3)
        (β := -1) (γ := -1) (C := -1) hΔ hα0 hαab hsym (by norm_num)
      rw [coeffD11Signed_one, coeffD12Signed_one, companionDet_def, quadDiscr_def] at h
      convert h using 1; norm_num
    linear_combination hsum - hD11_sq
  have hE12_sq : E12 ^ 2 = 3 / 4 + 9 * (Real.sqrt 17 : ℂ) / 68 := by
    have hE12_f : E12 = 4 * (Real.sqrt 3 : ℂ) / (Real.sqrt (136 - 24 * Real.sqrt 17) : ℂ) := by
      dsimp [E12]; rw [coeffE12_def, coeffE12Signed_def, xi1Signed_def, hcK12s, hqBs]
      have hprod : Real.sqrt (34 + 2 * Real.sqrt 17) * Real.sqrt (5 - Real.sqrt 17) =
          Real.sqrt (136 - 24 * Real.sqrt 17) := by
        rw [← Real.sqrt_mul h34_pos.le]; congr 1
        have h17r : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
        linear_combination -2 * h17r
      rw [Real.sqrt_div h5m_pos.le 3, ← hprod]
      have h34_c : (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h34_pos).ne'
      have h5m_c : (Real.sqrt (5 - Real.sqrt 17) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h5m_pos).ne'
      have h3_c : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs3_pos.ne'
      push_cast; field_simp [h34_c, h5m_c, h3_c]; ring
    rw [hE12_f, div_pow, mul_pow]
    have hden_sq : ((Real.sqrt (136 - 24 * Real.sqrt 17) : ℂ)) ^ 2 =
        136 - 24 * (Real.sqrt 17 : ℂ) := by
      exact_mod_cast Real.sq_sqrt h136_pos.le
    have hden_ne : (136 - 24 * (Real.sqrt 17 : ℂ)) ≠ 0 := by
      rw [← hden_sq]; exact pow_ne_zero 2 (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h136_pos).ne')
    rw [hden_sq, hs3_sq]
    field_simp [hden_ne]
    ring_nf; rw [hs17_sq]; ring
  have hE11_sq : E11 ^ 2 = 3 / 4 - 9 * (Real.sqrt 17 : ℂ) / 68 := by
    have hsum : E11 ^ 2 + E12 ^ 2 = 3 / 2 := by
      have h := coeffE11Signed_sq_add_coeffE12Signed_sq (ε := 1) (a := 2) (α := 2) (b := 3)
        (β := -1) (γ := -1) (C := -1) hΔ hα0 hαab hsym (by norm_num)
      rw [coeffE11Signed_one, coeffE12Signed_one, companionDet_def, quadDiscr_def] at h
      convert h using 1; norm_num
    linear_combination hsum - hE12_sq
  have hE_sum_sq : E11 ^ 2 + E12 ^ 2 = 3 / 2 := by rw [hE11_sq, hE12_sq]; ring
  have hqAqB : Real.sqrt ((5 + Real.sqrt 17) / 3) * Real.sqrt ((5 - Real.sqrt 17) / 3) =
      2 * Real.sqrt 2 / 3 := by
    rw [← Real.sqrt_mul (div_nonneg h5p_pos.le (by norm_num))]
    have h : ((5 + Real.sqrt 17) / 3) * ((5 - Real.sqrt 17) / 3) = (2 * Real.sqrt 2 / 3) ^ 2 := by
      have h17r : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
      have h2r : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      ring_nf; rw [h2r, h17r]; ring
    rw [h, Real.sqrt_sq (by positivity)]
  have hDE_prod : D11 * D12 = 3 * (Real.sqrt 17 : ℂ) * (Real.sqrt 2 : ℂ) / 34 ∧
      E11 * E12 = 3 * (Real.sqrt 17 : ℂ) * (Real.sqrt 2 : ℂ) / 34 := by
    have hmul : coeffD11 2 2 3 (-1) (-1) (-1) * coeffD12 2 2 3 (-1) (-1) (-1) =
        coeffE11 2 2 3 (-1) (-1) (-1) * coeffE12 2 2 3 (-1) (-1) (-1) := by
      simp only [coeffD11_def, coeffD11Signed_def, coeffD12_def, coeffD12Signed_def,
        coeffE11_def, coeffE11Signed_def, coeffE12_def, coeffE12Signed_def]; ring
    have hval : D11 * D12 = 3 * (Real.sqrt 17 : ℂ) * (Real.sqrt 2 : ℂ) / 34 := by
      dsimp [D11, D12]
      rw [coeffD11_def, coeffD11Signed_def, coeffD12_def, coeffD12Signed_def, xi1Signed_def,
        eta1Signed_def, coeffK14Signed_def, hcsym, hcK12s, hqAs, hqBs]
      have hq_c : (Real.sqrt ((5 + Real.sqrt 17) / 3) : ℂ) *
          (Real.sqrt ((5 - Real.sqrt 17) / 3) : ℂ) = 2 * (Real.sqrt 2 : ℂ) / 3 := by
        exact_mod_cast hqAqB
      have hK12_c : (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h34_pos).ne'
      have hqA_c : (Real.sqrt ((5 + Real.sqrt 17) / 3) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos h5p_pos (by norm_num))).ne'
      have hqB_c : (Real.sqrt ((5 - Real.sqrt 17) / 3) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos h5m_pos (by norm_num))).ne'
      have hnum : (2 * (2 : ℂ) / (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ) /
          (Real.sqrt ((5 + Real.sqrt 17) / 3) : ℂ)) *
          ((3 - 2 + 1 * (Real.sqrt 17 : ℂ)) / (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ) /
          (Real.sqrt ((5 - Real.sqrt 17) / 3) : ℂ)) =
          (4 * (1 + (Real.sqrt 17 : ℂ))) /
          (((Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ) ^ 2) *
            ((Real.sqrt ((5 + Real.sqrt 17) / 3) : ℂ) *
              (Real.sqrt ((5 - Real.sqrt 17) / 3) : ℂ))) := by
        field_simp [hK12_c, hqA_c, hqB_c]; ring
      have hKsq_c : (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ) ^ 2 =
          34 + 2 * (Real.sqrt 17 : ℂ) := by
        exact_mod_cast Real.sq_sqrt h34_pos.le
      rw [hnum, hKsq_c, hq_c]
      have h34_34_ne : (34 + 2 * (Real.sqrt 17 : ℂ)) ≠ 0 := by
        rw [← hKsq_c]; exact pow_ne_zero 2 hK12_c
      have hs2_c : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs2_pos.ne'
      have h34_34_ne' : (34 + (Real.sqrt 17 : ℂ) * 2) ≠ 0 := by
        simpa [mul_comm] using h34_34_ne
      field_simp [h34_34_ne', hs2_c]
      ring_nf
      rw [hs17_sq, hs2_sq]; ring
    exact ⟨hval, hmul.symm.trans hval⟩
  have ha₁_sq : a₁ ^ 2 = 2 / 3 := by dsimp [a₁]; rw [div_pow, hs2_sq, hs3_sq]
  have hw_den_ne : 10 * I - (Real.sqrt 2 : ℂ) ≠ 0 := fun h0 ↦ by
    have him := congr_arg Complex.im h0; simp at him
  have hw_num_ne : 10 * I + (Real.sqrt 2 : ℂ) ≠ 0 := fun h0 ↦ by
    have him := congr_arg Complex.im h0; simp at him
  have hw_ne : w ≠ 0 := div_ne_zero hw_num_ne hw_den_ne
  have hR21_sq : (ratioR21 2 2 3 (-1) (-1) (-1) * a₁) ^ 2 = -w⁻¹ := by
    rw [mul_pow, ha₁_sq, ratioR21_def, ratioR21Signed_def, div_pow]
    simp only [coeffD11Signed_one, coeffD12Signed_one, coeffE11Signed_one, coeffE12Signed_one]
    change ((-D11 - I * D12) ^ 2 / (I * E11 - E12) ^ 2) * (2 / 3) = _
    have hnum : (-D11 - I * D12) ^ 2 =
        (3 * (Real.sqrt 17 : ℂ) / 68) * (-11 + 4 * (Real.sqrt 2 : ℂ) * I) := by
      have h1 : (-D11 - I * D12) ^ 2 = (D11 ^ 2 - D12 ^ 2) + 2 * I * (D11 * D12) := by
        calc (-D11 - I * D12) ^ 2 = D11 ^ 2 + I ^ 2 * D12 ^ 2 + 2 * I * (D11 * D12) := by ring
          _ = (D11 ^ 2 - D12 ^ 2) + 2 * I * (D11 * D12) := by rw [I_sq]; ring
      rw [h1, hD11_sq, hD12_sq, hDE_prod.1]; ring
    have hden : (I * E11 - E12) ^ 2 =
        (3 * (Real.sqrt 17 : ℂ) / 68) * (6 - 4 * (Real.sqrt 2 : ℂ) * I) := by
      have h1 : (I * E11 - E12) ^ 2 = (E12 ^ 2 - E11 ^ 2) - 2 * I * (E11 * E12) := by
        calc (I * E11 - E12) ^ 2 = E12 ^ 2 + I ^ 2 * E11 ^ 2 - 2 * I * (E11 * E12) := by ring
          _ = (E12 ^ 2 - E11 ^ 2) - 2 * I * (E11 * E12) := by rw [I_sq]; ring
      rw [h1, hE12_sq, hE11_sq, hDE_prod.2]; ring
    have hEm : I * E11 - E12 ≠ 0 := by
      have h0 := I_mul_coeffE11Signed_sub_ne_zero hab hΔ hα0 hαab hsym
        (by norm_num : (1 : ℂ) ^ 2 = 1)
      simpa only [E11, E12, coeffE11_def, coeffE12_def] using h0
    have hden_ne : (I * E11 - E12) ^ 2 ≠ 0 := pow_ne_zero 2 hEm
    have hscale_ne : 3 * (Real.sqrt 17 : ℂ) / 68 ≠ 0 :=
      div_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hs17_pos.ne')) (by norm_num)
    have h6_ne : (6 - 4 * (Real.sqrt 2 : ℂ) * I) ≠ 0 := fun h0 ↦
      hden_ne (by rw [hden, h0, mul_zero])
    rw [hnum, hden, mul_div_mul_left _ _ hscale_ne]
    dsimp only [w]; rw [inv_div]
    calc (-11 + 4 * (Real.sqrt 2 : ℂ) * I) / (6 - 4 * (Real.sqrt 2 : ℂ) * I) * (2 / 3)
        = (2 * (-11 + 4 * (Real.sqrt 2 : ℂ) * I)) /
            (3 * (6 - 4 * (Real.sqrt 2 : ℂ) * I)) := by rw [div_mul_div_comm]; ring
      _ = (-(10 * I - (Real.sqrt 2 : ℂ))) / (10 * I + (Real.sqrt 2 : ℂ)) := by
          rw [div_eq_div_iff (mul_ne_zero three_ne_zero h6_ne) hw_num_ne]
          ring_nf; rw [I_sq, hs2_sq]; ring
      _ = -((10 * I - (Real.sqrt 2 : ℂ)) / (10 * I + (Real.sqrt 2 : ℂ))) := by ring
  have hexp_split : Complex.exp (I * (-Lc + b₁ - b₂)) = (-I) * csqrt w := by
    have harg : I * (-Lc + b₁ - b₂) = -((Real.pi / 2 : ℂ)) * I + Complex.log w * (1 / 2 : ℂ) := by
      dsimp only [Lc, b₁, b₂]
      field_simp [I_ne_zero]
      ring
    have hexp1 : Complex.exp (-((Real.pi / 2 : ℂ)) * I) = -I := by
      rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two,
        Complex.sin_pi_div_two]
      simp
    rw [harg, Complex.exp_add, hexp1, csqrt_def, Complex.cpow_def_of_ne_zero hw_ne]
  let z₁ : ℂ := ratioR21 2 2 3 (-1) (-1) (-1) * a₁ * Complex.exp (I * (-Lc + b₁ - b₂))
  have hz₁_sq : z₁ ^ 2 = 1 := by
    dsimp [z₁]
    rw [hexp_split, show (ratioR21 2 2 3 (-1) (-1) (-1) * a₁ * (-I * csqrt w)) ^ 2 =
        (ratioR21 2 2 3 (-1) (-1) (-1) * a₁) ^ 2 * (-I) ^ 2 * (csqrt w) ^ 2 by ring,
      hR21_sq, csqrt_sq]
    have hnegI_sq : (-I : ℂ) ^ 2 = -1 := by rw [neg_sq, I_sq]
    rw [hnegI_sq]
    field_simp [hw_ne]
  have hw_eq : w = (((49 / 51 : ℝ) : ℂ) + (((-10 * Real.sqrt 2 / 51 : ℝ) : ℂ)) * I) := by
    dsimp [w]
    field_simp [hw_den_ne]
    push_cast
    ring_nf; rw [I_sq, hs2_sq]; ring
  have hw_re : 0 < w.re := by rw [hw_eq]; simp
  have hw_im : w.im < 0 := by
    rw [hw_eq]; simp; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hw_arg_lt : w.arg < 0 := Complex.arg_neg_iff.mpr hw_im
  have hw_arg_gt : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
  have hcs_quad : 0 < (csqrt w).re ∧ (csqrt w).im < 0 := by
    rw [csqrt_def, Complex.cpow_def_of_ne_zero hw_ne]
    have hmul : Complex.log w * (1 / 2 : ℂ) =
        (((Real.log ‖w‖ / 2 : ℝ) : ℂ) + ((w.arg / 2 : ℝ) : ℂ) * I) := by
      apply Complex.ext
      · simp [Complex.log_re, div_eq_mul_inv]
      · simp [Complex.log_im, div_eq_mul_inv]
    rw [hmul, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    have hcos_pos : 0 < Real.cos (w.arg / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin_neg : Real.sin (w.arg / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have hexp_pos : 0 < Real.exp (Real.log ‖w‖ / 2) := Real.exp_pos _
    have hmul_c : ((Real.exp (Real.log ‖w‖ / 2) : ℝ) : ℂ) *
        (((Real.cos (w.arg / 2) : ℝ) : ℂ) + ((Real.sin (w.arg / 2) : ℝ) : ℂ) * I) =
        (((Real.exp (Real.log ‖w‖ / 2) * Real.cos (w.arg / 2) : ℝ) : ℂ) +
          ((Real.exp (Real.log ‖w‖ / 2) * Real.sin (w.arg / 2) : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [hmul_c]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one,
      zero_add, add_zero]
    exact ⟨mul_pos hexp_pos hcos_pos, mul_neg_of_pos_of_neg hexp_pos hsin_neg⟩
  have hRa_quad : (ratioR21 2 2 3 (-1) (-1) (-1) * a₁).re < 0 ∧
      0 < (ratioR21 2 2 3 (-1) (-1) (-1) * a₁).im := by
    have hR21_eq : ratioR21 2 2 3 (-1) (-1) (-1) =
        (2 / 3 : ℂ) * ((D11 * E12 - D12 * E11) + I * (D11 * E11 + D12 * E12)) := by
      rw [ratioR21_def, ratioR21Signed_def]
      simp only [coeffD11Signed_one, coeffD12Signed_one, coeffE11Signed_one, coeffE12Signed_one]
      change (-D11 - I * D12) / (I * E11 - E12) = _
      have hEm : I * E11 - E12 ≠ 0 := by
        have h0 := I_mul_coeffE11Signed_sub_ne_zero hab hΔ hα0 hαab hsym
          (by norm_num : (1 : ℂ) ^ 2 = 1)
        simpa only [E11, E12, coeffE11_def, coeffE12_def] using h0
      rw [show (2 / 3 : ℂ) * ((D11 * E12 - D12 * E11) + I * (D11 * E11 + D12 * E12)) =
          ((D11 * E12 - D12 * E11) + I * (D11 * E11 + D12 * E12)) / (3 / 2) by ring, ← hE_sum_sq]
      have hE2_ne : E11 ^ 2 + E12 ^ 2 ≠ 0 := by rw [hE_sum_sq]; norm_num
      field_simp [hEm, hE2_ne]
      ring_nf; rw [I_sq]; ring
    have hprod_neg : (D11 * E12 - D12 * E11).re < 0 := by
      have hdiff_sq : D11.re * E12.re < D12.re * E11.re := by
        have hsq : (D11.re * E12.re) ^ 2 < (D12.re * E11.re) ^ 2 := by
          have hD11r : D11.re ^ 2 = 9 / 8 - 33 * Real.sqrt 17 / 136 := by
            have := congr_arg Complex.re hD11_sq
            simpa [sq, hD11_pos.2] using this
          have hD12r : D12.re ^ 2 = 9 / 8 + 33 * Real.sqrt 17 / 136 := by
            have := congr_arg Complex.re hD12_sq
            simpa [sq, hD12_pos.2] using this
          have hE11r : E11.re ^ 2 = 3 / 4 - 9 * Real.sqrt 17 / 68 := by
            have := congr_arg Complex.re hE11_sq
            simpa [sq, hE11_pos.2] using this
          have hE12r : E12.re ^ 2 = 3 / 4 + 9 * Real.sqrt 17 / 68 := by
            have := congr_arg Complex.re hE12_sq
            simpa [sq, hE12_pos.2] using this
          rw [mul_pow, mul_pow, hD11r, hE12r, hD12r, hE11r]
          have h17r : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
          nlinarith [hs17_pos]
        exact (abs_lt_of_sq_lt_sq' (lt_of_le_of_lt (by nlinarith [hD11_pos.1, hE12_pos.1]) hsq)
          (mul_pos hD12_pos.1 hE11_pos.1).le).2
      simp only [Complex.sub_re, Complex.mul_re, hD11_pos.2, hE12_pos.2, hD12_pos.2, hE11_pos.2,
        mul_zero, sub_zero]
      linarith
    have ha₁_pos : 0 < a₁.re ∧ a₁.im = 0 := by
      have ha : a₁ = ((Real.sqrt 2 / Real.sqrt 3 : ℝ) : ℂ) := by push_cast [a₁]; rfl
      rw [ha, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨div_pos hs2_pos hs3_pos, rfl⟩
    have him1 : (D11 * E12 - D12 * E11).im = 0 := by
      simp [Complex.sub_im, Complex.mul_im, hD11_pos.2, hE12_pos.2, hD12_pos.2, hE11_pos.2]
    have him2 : (D11 * E11 + D12 * E12).im = 0 := by
      simp [Complex.add_im, Complex.mul_im, hD11_pos.2, hE11_pos.2, hD12_pos.2, hE12_pos.2]
    have hre2 : (D11 * E11 + D12 * E12).re = D11.re * E11.re + D12.re * E12.re := by
      simp [Complex.add_re, Complex.mul_re, hD11_pos.2, hE11_pos.2, hD12_pos.2, hE12_pos.2]
    have hR21_re_lt : (ratioR21 2 2 3 (-1) (-1) (-1)).re < 0 := by
      have hre : (ratioR21 2 2 3 (-1) (-1) (-1)).re =
          (2 / 3 : ℝ) * (D11 * E12 - D12 * E11).re := by
        rw [hR21_eq]; simp [him1, him2, hre2]
      linarith
    have hR21_im_gt : 0 < (ratioR21 2 2 3 (-1) (-1) (-1)).im := by
      rw [hR21_eq]; simp [him1, him2, hre2]
      nlinarith [hD11_pos.1, hE11_pos.1, hD12_pos.1, hE12_pos.1]
    simp only [Complex.mul_re, Complex.mul_im, ha₁_pos.2, mul_zero, sub_zero, zero_add]
    exact ⟨mul_neg_of_neg_of_pos hR21_re_lt ha₁_pos.1, mul_pos hR21_im_gt ha₁_pos.1⟩
  have hz₁_re : 0 < z₁.re := by
    dsimp [z₁]; rw [hexp_split]
    have hIc_re : ((-I) * csqrt w).re = (csqrt w).im := by simp
    have hIc_im : ((-I) * csqrt w).im = -(csqrt w).re := by simp
    rw [Complex.mul_re, hIc_re, hIc_im]
    nlinarith [hRa_quad.1, hRa_quad.2, hcs_quad.1, hcs_quad.2]
  have hz₁_eq : z₁ = 1 := by
    have hfac : (z₁ - 1) * (z₁ + 1) = 0 := by linear_combination hz₁_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso; have hre := congr_arg Complex.re h2; simp at hre; linarith
  have h1 : ratioR21 2 2 3 (-1) (-1) (-1) * a₁ * Complex.exp (I * (-Lc + b₁ - b₂)) = 1 := hz₁_eq
  have hpi : Complex.exp (I * (Real.pi : ℂ)) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
  have hpi_neg : Complex.exp (-I * (Real.pi : ℂ)) = -1 := by
    rw [neg_mul, Complex.exp_neg, hpi, inv_neg, inv_one]
  have h2 : -ratioR21 2 2 3 (-1) (-1) (-1) * a₁ * Complex.exp (I * (Lc + b₁ - b₂)) = 1 := by
    have hexp : Complex.exp (I * (Lc + b₁ - b₂)) =
        Complex.exp (I * (Real.pi : ℂ)) * Complex.exp (I * (-Lc + b₁ - b₂)) := by
      rw [← Complex.exp_add]; congr 1; dsimp [Lc]; ring
    rw [hexp, hpi]; linear_combination h1
  have hrat : ratioR23 2 2 3 (-1) (-1) (-1) /
      (ratioR21 2 2 3 (-1) (-1) (-1) * ratioR22 2 2 3 (-1) (-1) (-1)) = a₁ ^ 2 := by
    rw [ratioR23_div_mul hab hΔ hα0 hαab hsym, ha₁_sq]
  have hR21_ne : ratioR21 2 2 3 (-1) (-1) (-1) ≠ 0 := by
    simpa only [ratioR21Signed_one] using
      ratioR21Signed_ne_zero hab hΔ hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
  have hR22_ne : ratioR22 2 2 3 (-1) (-1) (-1) ≠ 0 := by
    simpa only [ratioR22Signed_one] using
      ratioR22Signed_ne_zero hab hΔ hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
  have h3 : ratioR22 2 2 3 (-1) (-1) (-1) * a₁ * Complex.exp (I * (Lc - b₁ + b₂)) =
      ratioR23 2 2 3 (-1) (-1) (-1) := by
    have hexp_inv : Complex.exp (I * (Lc - b₁ + b₂)) * Complex.exp (I * (-Lc + b₁ - b₂)) = 1 := by
      rw [← Complex.exp_add, show I * (Lc - b₁ + b₂) + I * (-Lc + b₁ - b₂) = 0 by ring,
        Complex.exp_zero]
    have hmul : ratioR21 2 2 3 (-1) (-1) (-1) * ratioR22 2 2 3 (-1) (-1) (-1) * a₁ ^ 2 =
        ratioR23 2 2 3 (-1) (-1) (-1) := by
      have hm := congr_arg
        (· * (ratioR21 2 2 3 (-1) (-1) (-1) * ratioR22 2 2 3 (-1) (-1) (-1))) hrat
      rw [div_mul_cancel₀ _ (mul_ne_zero hR21_ne hR22_ne)] at hm
      linear_combination -hm
    apply mul_right_cancel₀ (Complex.exp_ne_zero (I * (-Lc + b₁ - b₂)))
    calc ratioR22 2 2 3 (-1) (-1) (-1) * a₁ * Complex.exp (I * (Lc - b₁ + b₂)) *
          Complex.exp (I * (-Lc + b₁ - b₂))
        = ratioR22 2 2 3 (-1) (-1) (-1) * a₁ *
            (Complex.exp (I * (Lc - b₁ + b₂)) * Complex.exp (I * (-Lc + b₁ - b₂))) := by ring
      _ = ratioR22 2 2 3 (-1) (-1) (-1) * a₁ := by rw [hexp_inv, mul_one]
      _ = (ratioR22 2 2 3 (-1) (-1) (-1) * a₁) *
            (ratioR21 2 2 3 (-1) (-1) (-1) * a₁ * Complex.exp (I * (-Lc + b₁ - b₂))) := by
          rw [h1, mul_one]
      _ = (ratioR21 2 2 3 (-1) (-1) (-1) * ratioR22 2 2 3 (-1) (-1) (-1) * a₁ ^ 2) *
            Complex.exp (I * (-Lc + b₁ - b₂)) := by ring
      _ = ratioR23 2 2 3 (-1) (-1) (-1) * Complex.exp (I * (-Lc + b₁ - b₂)) := by rw [hmul]
  have h4 : -ratioR22 2 2 3 (-1) (-1) (-1) * a₁ * Complex.exp (I * (-Lc - b₁ + b₂)) =
      ratioR23 2 2 3 (-1) (-1) (-1) := by
    have hexp : Complex.exp (I * (-Lc - b₁ + b₂)) =
        Complex.exp (-I * (Real.pi : ℂ)) * Complex.exp (I * (Lc - b₁ + b₂)) := by
      rw [← Complex.exp_add]; congr 1; dsimp [Lc]; ring
    rw [hexp, hpi_neg]; linear_combination h3
  exact ⟨h1, h2, h3, h4⟩

private lemma ex32_branch_verify {ε d1 d2 b₁ b₂ : ℂ} (hε : ε ^ 2 = 1)
    (hD11 : coeffD11Signed ε 2 2 3 (-1) (-1) (-1) = d1)
    (hD12 : coeffD12Signed ε 2 2 3 (-1) (-1) (-1) = d2)
    (hd1_ne : d1 ≠ 0) (hd1_im : d1.im = 0) (hd2_im : d2.im = 0)
    (h21_a : ratioR21Signed ε 2 2 3 (-1) (-1) (-1) * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
      Complex.exp (I * (-(Real.pi / 2 : ℂ) + b₁ - b₂)) = 1)
    (h21_b : -ratioR21Signed ε 2 2 3 (-1) (-1) (-1) * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
      Complex.exp (I * ((Real.pi / 2 : ℂ) + b₁ - b₂)) = 1)
    (h22_a : ratioR22Signed ε 2 2 3 (-1) (-1) (-1) * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
      Complex.exp (I * ((Real.pi / 2 : ℂ) - b₁ + b₂)) = ratioR23Signed ε 2 2 3 (-1) (-1) (-1))
    (h22_b : -ratioR22Signed ε 2 2 3 (-1) (-1) (-1) * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
      Complex.exp (I * (-(Real.pi / 2 : ℂ) - b₁ + b₂)) = ratioR23Signed ε 2 2 3 (-1) (-1) (-1)) :
    let c : Fin 3 → ℂ := ![(Real.sqrt 3 : ℂ), -2, 1]
    let L : (Fin 3 → ℂ) → ℂ := fun z ↦
      ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) * z 0 - ((Real.pi / 4 : ℝ) : ℂ) * z 1 -
        (Real.sqrt 2 : ℂ) * z 2
    let θ₁ := fun z : Fin 3 → ℂ ↦ L z - (Real.pi / 2 : ℂ) + b₁
    let θ₂ := fun z : Fin 3 → ℂ ↦ L z - (Real.pi / 2 : ℂ) + b₂
    let f₁ := fun z : Fin 3 → ℂ ↦ d1 * Complex.cos (θ₁ z) - d2 * Complex.sin (θ₁ z) + 1 / 2
    let f₂ := fun z : Fin 3 → ℂ ↦ d1 * Complex.cos (θ₂ z) + d2 * Complex.sin (θ₂ z) + 1 / 2
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      scvOrder f₁ = 1 ∧ scvOrder f₂ = 1 ∧
      (∀ z, quadPoly 2 2 3 (-1) (-1) (-1) (f₁ (z + c)) (firstPartial f₂ z) = 0) ∧
      (∀ z, quadPoly 2 2 3 (-1) (-1) (-1) (f₂ (z + c)) (firstPartial f₁ z) = 0) := by
  intro c L θ₁ θ₂ f₁ f₂
  obtain ⟨hab, hΔ, hα0, hαab, hsym⟩ := ex32_nondeg
  have hT2 : shiftT2 2 2 3 (-1) (-1) = 0 := by rw [shiftT2_def]; norm_num
  have hT1 : shiftT1 2 2 3 (-1) (-1) = 1 / 2 := by rw [shiftT1_def]; norm_num
  let a_lin : Fin 3 → ℂ :=
    ![(Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ), -((Real.pi / 4 : ℝ) : ℂ), -(Real.sqrt 2 : ℂ)]
  have hL_eq (z : Fin 3 → ℂ) : L z = linearForm a_lin z := by
    simp only [L, a_lin, linearForm_def, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hLc : linearForm a_lin c = (Real.pi / 2 : ℂ) := by
    simp only [a_lin, c, linearForm_def, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hs3_ne]; push_cast; ring
  have hmain := pde_difference_system_of_branch_twoSigned (n := 3) (c := c) (a_lin := a_lin)
    (Ψ := 0) (b₁ := b₁) (b₂ := b₂) hab hΔ hα0 hαab hsym hε hT2
    (fun z ↦ by simp) (map_zero (MvPolynomial.pderiv 0))
    (by simpa only [a_lin, Matrix.cons_val_zero, hLc] using h21_a)
    (by simpa only [a_lin, Matrix.cons_val_zero, hLc] using h21_b)
    (by simpa only [a_lin, Matrix.cons_val_zero, hLc] using h22_a)
    (by simpa only [a_lin, Matrix.cons_val_zero, hLc] using h22_b)
  have hf1_eq : f₁ = fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z (0 : MvPolynomial (Fin 3) ℂ) -
        linearForm a_lin c + b₁
      coeffD11Signed ε 2 2 3 (-1) (-1) (-1) * Complex.cos θ -
        coeffD12Signed ε 2 2 3 (-1) (-1) (-1) * Complex.sin θ + shiftT1 2 2 3 (-1) (-1) := by
    ext z; simp only [f₁, θ₁, hL_eq, hLc, hD11, hD12, hT1, map_zero, add_zero]
  have hf2_eq : f₂ = fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z (0 : MvPolynomial (Fin 3) ℂ) -
        linearForm a_lin c + b₂
      coeffD11Signed ε 2 2 3 (-1) (-1) (-1) * Complex.cos θ +
        coeffD12Signed ε 2 2 3 (-1) (-1) (-1) * Complex.sin θ + shiftT1 2 2 3 (-1) (-1) := by
    ext z; simp only [f₂, θ₂, hL_eq, hLc, hD11, hD12, hT1, map_zero, add_zero]
  have ha0_ne : a_lin 0 ≠ 0 := by
    dsimp [a_lin]
    exact div_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne') hs3_ne
  have hd_minus_ne : d1 - I * (-d2) ≠ 0 := fun h0 ↦ hd1_ne <| by
    have hre : d1.re = 0 := by simpa [hd2_im] using congr_arg Complex.re h0
    exact Complex.ext hre hd1_im
  have hd_plus_ne : d1 - I * d2 ≠ 0 := fun h0 ↦ hd1_ne <| by
    have hre : d1.re = 0 := by simpa [hd2_im] using congr_arg Complex.re h0
    exact Complex.ext hre hd1_im
  have hord1 := scvOrder_trig_affine_eq_one a_lin ha0_ne (-(Real.pi / 2 : ℂ) + b₁) d1 (-d2) (1 / 2)
    hd_minus_ne
  have hord2 := scvOrder_trig_affine_eq_one a_lin ha0_ne (-(Real.pi / 2 : ℂ) + b₂) d1 d2 (1 / 2)
    hd_plus_ne
  have hf1_c : f₁ = fun z ↦ d1 * Complex.cos (linearForm a_lin z + (-(Real.pi / 2 : ℂ) + b₁)) +
      (-d2) * Complex.sin (linearForm a_lin z + (-(Real.pi / 2 : ℂ) + b₁)) + 1 / 2 := by
    ext z
    have harg : θ₁ z = linearForm a_lin z + (-(Real.pi / 2 : ℂ) + b₁) := by
      simp only [θ₁, hL_eq]; ring
    simp only [f₁, harg]; ring
  have hf2_c : f₂ = fun z ↦ d1 * Complex.cos (linearForm a_lin z + (-(Real.pi / 2 : ℂ) + b₂)) +
      d2 * Complex.sin (linearForm a_lin z + (-(Real.pi / 2 : ℂ) + b₂)) + 1 / 2 := by
    ext z
    have harg : θ₂ z = linearForm a_lin z + (-(Real.pi / 2 : ℂ) + b₂) := by
      simp only [θ₂, hL_eq]; ring
    simp only [f₂, harg]
  have hf1_at (w : Fin 3 → ℂ) := congr_fun hf1_eq w
  have hf2_at (w : Fin 3 → ℂ) := congr_fun hf2_eq w
  simp only [← hf1_at, ← hf2_at] at hmain
  rw [← hf1_c] at hord1
  rw [← hf2_c] at hord2
  exact ⟨hord1.1, hord2.1, hord1.2, hord2.2, hmain.2.2.1, hmain.2.2.2⟩

private lemma ex32_minus_involution :
    coeffD11Signed (-1) 2 2 3 (-1) (-1) (-1) = coeffD12 2 2 3 (-1) (-1) (-1) ∧
    coeffD12Signed (-1) 2 2 3 (-1) (-1) (-1) = -coeffD11 2 2 3 (-1) (-1) (-1) ∧
    coeffE11Signed (-1) 2 2 3 (-1) (-1) (-1) = -coeffE12 2 2 3 (-1) (-1) (-1) ∧
    coeffE12Signed (-1) 2 2 3 (-1) (-1) (-1) = coeffE11 2 2 3 (-1) (-1) (-1) := by
  have hs17_lt : Real.sqrt 17 < 5 :=
    Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5) |>.mpr (by norm_num)
  have hs17_gt : 1 < Real.sqrt 17 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have h34p : 0 < 34 + 2 * Real.sqrt 17 := by positivity
  have h34m : 0 < 34 - 2 * Real.sqrt 17 := by nlinarith [Real.sqrt_nonneg 17]
  have hcsym : csqrt (symEigenDiscr 2 2 3) = (Real.sqrt 17 : ℂ) := by
    rw [symEigenDiscr_def]
    have h17 : ((2 : ℂ) - 3) ^ 2 + 4 * (2 : ℂ) ^ 2 = ((17 : ℝ) : ℂ) := by norm_num
    rw [h17, csqrt_ofReal_nonneg (by norm_num)]
  have hK12p : coeffK12 2 2 3 = (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ) := by
    rw [coeffK12_def, coeffK12Signed_def, coeffK14Signed_def, hcsym]
    have h17s : (Real.sqrt 17 : ℂ) ^ 2 = 17 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hr : (3 - 2 + 1 * (Real.sqrt 17 : ℂ)) ^ 2 + 4 * (2 : ℂ) ^ 2 =
        ((34 + 2 * Real.sqrt 17 : ℝ) : ℂ) := by push_cast; linear_combination h17s
    rw [hr, csqrt_ofReal_nonneg h34p.le]
  have hK12m : coeffK12Signed (-1) 2 2 3 = (Real.sqrt (34 - 2 * Real.sqrt 17) : ℂ) := by
    rw [coeffK12Signed_def, coeffK14Signed_def, hcsym]
    have h17s : (Real.sqrt 17 : ℂ) ^ 2 = 17 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hr : (3 - 2 + (-1 : ℂ) * (Real.sqrt 17 : ℂ)) ^ 2 + 4 * (2 : ℂ) ^ 2 =
        ((34 - 2 * Real.sqrt 17 : ℝ) : ℂ) := by push_cast; linear_combination h17s
    rw [hr, csqrt_ofReal_nonneg h34m.le]
  have hcross : 4 * Real.sqrt (34 + 2 * Real.sqrt 17) =
      (1 + Real.sqrt 17) * Real.sqrt (34 - 2 * Real.sqrt 17) := by
    have hsq : (4 * Real.sqrt (34 + 2 * Real.sqrt 17)) ^ 2 =
        ((1 + Real.sqrt 17) * Real.sqrt (34 - 2 * Real.sqrt 17)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h34p.le, Real.sq_sqrt h34m.le]
      have h17r : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
      ring_nf; rw [show Real.sqrt 17 ^ 3 = Real.sqrt 17 ^ 2 * Real.sqrt 17 by ring, h17r]; ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  have hK12p_ne : (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h34p).ne'
  have hK12m_ne : (Real.sqrt (34 - 2 * Real.sqrt 17) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h34m).ne'
  have hcross_c : 4 * (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ) =
      (1 + (Real.sqrt 17 : ℂ)) * (Real.sqrt (34 - 2 * Real.sqrt 17) : ℂ) := by
    exact_mod_cast hcross
  have hxi : xi1Signed (-1) 2 2 3 = eta1 2 2 3 := by
    rw [xi1Signed_def, eta1_def, eta1Signed_def, coeffK14Signed_def, hcsym, hK12m,
      ← coeffK12_def, hK12p]
    field_simp [hK12m_ne, hK12p_ne]; linear_combination hcross_c
  have heta : eta1Signed (-1) 2 2 3 = -xi1 2 2 3 := by
    rw [eta1Signed_def, xi1_def, xi1Signed_def, coeffK14Signed_def, hcsym, hK12m,
      ← coeffK12_def, hK12p]
    field_simp [hK12m_ne, hK12p_ne]
    have h17c : (Real.sqrt 17 : ℂ) ^ 2 = 17 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hmul : (1 + (Real.sqrt 17 : ℂ)) * (1 - (Real.sqrt 17 : ℂ)) = -16 := by
      linear_combination -h17c
    have h1p17_r : (1 + Real.sqrt 17 : ℝ) ≠ 0 := by
      have hpos : (0 : ℝ) < 1 + Real.sqrt 17 := by
        linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 17)]
      exact hpos.ne'
    have h1p17_ne : (1 + (Real.sqrt 17 : ℂ)) ≠ 0 := by exact_mod_cast h1p17_r
    apply mul_left_cancel₀ h1p17_ne
    have hlhs : (1 + (Real.sqrt 17 : ℂ)) * ((3 - 2 + -(Real.sqrt 17 : ℂ)) *
          (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ)) =
        -4 * (4 * (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ)) := by
      have hf : (1 + (Real.sqrt 17 : ℂ)) * ((3 - 2 + -(Real.sqrt 17 : ℂ)) *
            (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ)) =
          ((1 + (Real.sqrt 17 : ℂ)) * (1 - (Real.sqrt 17 : ℂ))) *
            (Real.sqrt (34 + 2 * Real.sqrt 17) : ℂ) := by ring
      rw [hf, hmul]; ring
    rw [hlhs, hcross_c]; ring
  have hAB : eigASigned (-1) 2 2 3 = eigB 2 2 3 ∧ eigBSigned (-1) 2 2 3 = eigA 2 2 3 := by
    refine ⟨?_, ?_⟩
    · simp [eigASigned_def, eigB_def, eigBSigned_def, sub_eq_add_neg]
    · simp [eigBSigned_def, eigA_def, eigASigned_def, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeffD11Signed_def, hxi, hAB.1, coeffD12_def, coeffD12Signed_def,
      eta1Signed_one, eigBSigned_one]
  · rw [coeffD12Signed_def, heta, hAB.2, coeffD11_def, coeffD11Signed_def, neg_div,
      xi1Signed_one, eigASigned_one]
  · rw [coeffE11Signed_def, heta, hAB.1, coeffE12_def, coeffE12Signed_def, neg_div,
      xi1Signed_one, eigBSigned_one]
  · rw [coeffE12Signed_def, hxi, hAB.2, coeffE11_def, coeffE11Signed_def,
      eta1Signed_one, eigASigned_one]

/-! ### Explicit Positive Verification and Repaired Minus-Branch Theorems -/

/-- **Positive verification of the upper-sign partial differential-difference system**: for
`c = ![Real.sqrt 3, -2, 1]` and the upper-sign trigonometric pair `(f₁, f₂)` with
`b₁ = (1 + Complex.log ((10 * I + Real.sqrt 2) / (10 * I - Real.sqrt 2))) / (2 * I)` and
`b₂ = 1 / (2 * I)`, both `f₁` and `f₂` are finite-order transcendental entire functions of exact
SCV order `1` solving the quadratic partial differential-difference system on `Fin 3 → ℂ`. -/
theorem example_3_2_solution :
    let c : Fin 3 → ℂ := ![(Real.sqrt 3 : ℂ), -2, 1]
    let d1 : ℂ := 4 * (Real.sqrt 3 : ℂ) / (Real.sqrt (204 + 44 * Real.sqrt 17) : ℂ)
    let d2 : ℂ :=
      (Real.sqrt 3 : ℂ) * (1 + (Real.sqrt 17 : ℂ)) / (Real.sqrt (136 - 24 * Real.sqrt 17) : ℂ)
    let L : (Fin 3 → ℂ) → ℂ := fun z ↦
      ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) * z 0 - ((Real.pi / 4 : ℝ) : ℂ) * z 1 -
        (Real.sqrt 2 : ℂ) * z 2
    let b₁ : ℂ :=
      (1 + Complex.log ((10 * I + (Real.sqrt 2 : ℂ)) / (10 * I - (Real.sqrt 2 : ℂ)))) / (2 * I)
    let b₂ : ℂ := 1 / (2 * I)
    let f₁ : (Fin 3 → ℂ) → ℂ := fun z ↦ d1 * Complex.cos (L z - (Real.pi / 2 : ℂ) + b₁) -
      d2 * Complex.sin (L z - (Real.pi / 2 : ℂ) + b₁) + 1 / 2
    let f₂ : (Fin 3 → ℂ) → ℂ := fun z ↦ d1 * Complex.cos (L z - (Real.pi / 2 : ℂ) + b₂) +
      d2 * Complex.sin (L z - (Real.pi / 2 : ℂ) + b₂) + 1 / 2
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      scvOrder f₁ = 1 ∧ scvOrder f₂ = 1 ∧
      (∀ z, 2 * f₁ (z + c) ^ 2 + 4 * f₁ (z + c) * firstPartial f₂ z +
        3 * firstPartial f₂ z ^ 2 - 2 * f₁ (z + c) - 2 * firstPartial f₂ z = 1) ∧
      (∀ z, 2 * f₂ (z + c) ^ 2 + 4 * f₂ (z + c) * firstPartial f₁ z +
        3 * firstPartial f₁ z ^ 2 - 2 * f₂ (z + c) - 2 * firstPartial f₁ z = 1) := by
  intro c d1 d2 L b₁ b₂ f₁ f₂
  obtain ⟨hD11_eq, hD12_eq⟩ := ex32_coeffsSigned (ε₀ := 1) (Or.inl rfl)
  simp only [ofReal_one, one_mul] at hD11_eq hD12_eq
  have hD11_fix : coeffD11Signed 1 2 2 3 (-1) (-1) (-1) = d1 := by simpa [d1] using hD11_eq
  have hD12_fix : coeffD12Signed 1 2 2 3 (-1) (-1) (-1) = d2 := by simpa [d2] using hD12_eq
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hd1_ne : d1 ≠ 0 := by
    dsimp [d1]
    exact div_ne_zero (mul_ne_zero (by norm_num) hs3_ne)
      (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have h1 : d1 = (((4 * Real.sqrt 3 / Real.sqrt (204 + 44 * Real.sqrt 17) : ℝ)) : ℂ) := by
    push_cast [d1]; rfl
  have h2 : d2 = (((Real.sqrt 3 * (1 + Real.sqrt 17) /
      Real.sqrt (136 - 24 * Real.sqrt 17) : ℝ)) : ℂ) := by
    push_cast [d2]; rfl
  have hcompat := ex32_pos_compat
  simp only [] at hcompat
  have h := ex32_branch_verify (ε := 1) (by norm_num) hD11_fix hD12_fix hd1_ne
    (by rw [h1, Complex.ofReal_im]) (by rw [h2, Complex.ofReal_im])
    (by simpa only [ratioR21Signed_one] using hcompat.1)
    (by simpa only [ratioR21Signed_one] using hcompat.2.1)
    (by simpa only [ratioR22Signed_one, ratioR23Signed_one] using hcompat.2.2.1)
    (by simpa only [ratioR22Signed_one, ratioR23Signed_one] using hcompat.2.2.2)
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun z ↦ ?_, fun z ↦ ?_⟩
  · have h1z := h.2.2.2.2.1 z; rw [quadPoly_def] at h1z; linear_combination h1z
  · have h2z := h.2.2.2.2.2 z; rw [quadPoly_def] at h2z; linear_combination h2z

/-- **Repaired lower-sign solution**: with the lower-sign (`-`) radical amplitudes and
`(a, α, b, β, γ, C) = (2, 2, 3, -1, -1, -1)` and `c = ![Real.sqrt 3, -2, 1]`, shifting `b₁` to
`b₁ + Real.pi` yields a valid finite-order transcendental entire solution pair `(f₁, f₂)` of exact
SCV order `1`. -/
theorem example_3_2_minus_branch_repaired :
    let c : Fin 3 → ℂ := ![(Real.sqrt 3 : ℂ), -2, 1]
    let d1 : ℂ := 4 * (Real.sqrt 3 : ℂ) / (Real.sqrt (204 - 44 * Real.sqrt 17) : ℂ)
    let d2 : ℂ :=
      (Real.sqrt 3 : ℂ) * (1 - (Real.sqrt 17 : ℂ)) / (Real.sqrt (136 + 24 * Real.sqrt 17) : ℂ)
    let L : (Fin 3 → ℂ) → ℂ := fun z ↦
      ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) * z 0 - ((Real.pi / 4 : ℝ) : ℂ) * z 1 -
        (Real.sqrt 2 : ℂ) * z 2
    let b₁ : ℂ :=
      (1 + Complex.log ((10 * I + (Real.sqrt 2 : ℂ)) / (10 * I - (Real.sqrt 2 : ℂ)))) / (2 * I) +
        (Real.pi : ℂ)
    let b₂ : ℂ := (1 : ℂ) / (2 * I)
    let f₁ : (Fin 3 → ℂ) → ℂ := fun z ↦ d1 * Complex.cos (L z - (Real.pi / 2 : ℂ) + b₁) -
      d2 * Complex.sin (L z - (Real.pi / 2 : ℂ) + b₁) + 1 / 2
    let f₂ : (Fin 3 → ℂ) → ℂ := fun z ↦ d1 * Complex.cos (L z - (Real.pi / 2 : ℂ) + b₂) +
      d2 * Complex.sin (L z - (Real.pi / 2 : ℂ) + b₂) + 1 / 2
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      scvOrder f₁ = 1 ∧ scvOrder f₂ = 1 ∧
      (∀ z, 2 * f₁ (z + c) ^ 2 + 4 * f₁ (z + c) * firstPartial f₂ z +
        3 * firstPartial f₂ z ^ 2 - 2 * f₁ (z + c) - 2 * firstPartial f₂ z = 1) ∧
      (∀ z, 2 * f₂ (z + c) ^ 2 + 4 * f₂ (z + c) * firstPartial f₁ z +
        3 * firstPartial f₁ z ^ 2 - 2 * f₂ (z + c) - 2 * firstPartial f₁ z = 1) := by
  intro c d1 d2 L b₁ b₂ f₁ f₂
  obtain ⟨hab, hΔ, hα0, hαab, hsym⟩ := ex32_nondeg
  obtain ⟨hd11, hd12, he11, he12⟩ := ex32_minus_involution
  have hEm_p : I * coeffE11 2 2 3 (-1) (-1) (-1) - coeffE12 2 2 3 (-1) (-1) (-1) ≠ 0 := by
    simpa only [coeffE11Signed_one, coeffE12Signed_one] using
      I_mul_coeffE11Signed_sub_ne_zero hab hΔ hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
  have hEm_m : I * coeffE11Signed (-1) 2 2 3 (-1) (-1) (-1) -
      coeffE12Signed (-1) 2 2 3 (-1) (-1) (-1) ≠ 0 :=
    I_mul_coeffE11Signed_sub_ne_zero hab hΔ hα0 hαab hsym (by norm_num : (-1 : ℂ) ^ 2 = 1)
  have hm : I * (-coeffE12 2 2 3 (-1) (-1) (-1)) - coeffE11 2 2 3 (-1) (-1) (-1) =
      I * (I * coeffE11 2 2 3 (-1) (-1) (-1) - coeffE12 2 2 3 (-1) (-1) (-1)) := by
    calc I * -coeffE12 2 2 3 (-1) (-1) (-1) - coeffE11 2 2 3 (-1) (-1) (-1)
        = -I * coeffE12 2 2 3 (-1) (-1) (-1) + I ^ 2 * coeffE11 2 2 3 (-1) (-1) (-1) := by
            rw [I_sq]; ring
      _ = _ := by ring
  have hR21m : ratioR21Signed (-1) 2 2 3 (-1) (-1) (-1) = -ratioR21 2 2 3 (-1) (-1) (-1) := by
    rw [ratioR21Signed_def, ratioR21_def, ratioR21Signed_def, hd11, hd12, he11, he12, hm]
    simp only [coeffD11Signed_one, coeffD12Signed_one, coeffE11Signed_one, coeffE12Signed_one]
    field_simp [mul_ne_zero I_ne_zero hEm_p, hEm_p]
    ring_nf; rw [I_sq]; ring
  have hR22m : ratioR22Signed (-1) 2 2 3 (-1) (-1) (-1) = ratioR22 2 2 3 (-1) (-1) (-1) := by
    rw [ratioR22Signed_def, ratioR22_def, ratioR22Signed_def, hd11, hd12, he11, he12, hm]
    simp only [coeffD11Signed_one, coeffD12Signed_one, coeffE11Signed_one, coeffE12Signed_one]
    field_simp [mul_ne_zero I_ne_zero hEm_p, hEm_p]
    ring_nf; rw [I_sq]; ring
  have hR23m : ratioR23Signed (-1) 2 2 3 (-1) (-1) (-1) = -ratioR23 2 2 3 (-1) (-1) (-1) := by
    rw [ratioR23Signed_def, ratioR23_def, ratioR23Signed_def, he11, he12, hm]
    simp only [coeffE11Signed_one, coeffE12Signed_one]
    field_simp [mul_ne_zero I_ne_zero hEm_p, hEm_p]
    linear_combination I_sq * coeffE11 2 2 3 (-1) (-1) (-1)
  let b₁₀ : ℂ :=
    (1 + Complex.log ((10 * I + (Real.sqrt 2 : ℂ)) / (10 * I - (Real.sqrt 2 : ℂ)))) / (2 * I)
  have hb₁_eq : b₁ = b₁₀ + (Real.pi : ℂ) := rfl
  have hpi : Complex.exp (I * (Real.pi : ℂ)) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
  have hpi_neg : Complex.exp (-I * (Real.pi : ℂ)) = -1 := by
    rw [neg_mul, Complex.exp_neg, hpi, inv_neg, inv_one]
  have hcompat := ex32_pos_compat
  simp only [] at hcompat
  have h21_a : ratioR21Signed (-1) 2 2 3 (-1) (-1) (-1) *
      ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
      Complex.exp (I * (-(Real.pi / 2 : ℂ) + b₁ - b₂)) = 1 := by
    have hexp : Complex.exp (I * (-(Real.pi / 2 : ℂ) + b₁ - b₂)) =
        Complex.exp (I * (Real.pi : ℂ)) *
          Complex.exp (I * (-(Real.pi / 2 : ℂ) + b₁₀ - b₂)) := by
      rw [← Complex.exp_add]; congr 1; rw [hb₁_eq]; ring
    rw [hR21m, hexp, hpi]
    have h1 := hcompat.1
    change ratioR21 2 2 3 (-1) (-1) (-1) * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
      Complex.exp (I * (-(Real.pi / 2 : ℂ) + b₁₀ - b₂)) = 1 at h1
    linear_combination h1
  have h21_b : -ratioR21Signed (-1) 2 2 3 (-1) (-1) (-1) *
      ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
      Complex.exp (I * ((Real.pi / 2 : ℂ) + b₁ - b₂)) = 1 := by
    have hexp : Complex.exp (I * ((Real.pi / 2 : ℂ) + b₁ - b₂)) =
        Complex.exp (I * (Real.pi : ℂ)) *
          Complex.exp (I * ((Real.pi / 2 : ℂ) + b₁₀ - b₂)) := by
      rw [← Complex.exp_add]; congr 1; rw [hb₁_eq]; ring
    rw [hR21m, hexp, hpi]
    have h2 := hcompat.2.1
    change -ratioR21 2 2 3 (-1) (-1) (-1) * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
      Complex.exp (I * ((Real.pi / 2 : ℂ) + b₁₀ - b₂)) = 1 at h2
    linear_combination h2
  have h22_a : ratioR22Signed (-1) 2 2 3 (-1) (-1) (-1) *
      ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
      Complex.exp (I * ((Real.pi / 2 : ℂ) - b₁ + b₂)) =
      ratioR23Signed (-1) 2 2 3 (-1) (-1) (-1) := by
    have hexp : Complex.exp (I * ((Real.pi / 2 : ℂ) - b₁ + b₂)) =
        Complex.exp (-I * (Real.pi : ℂ)) *
          Complex.exp (I * ((Real.pi / 2 : ℂ) - b₁₀ + b₂)) := by
      rw [← Complex.exp_add]; congr 1; rw [hb₁_eq]; ring
    rw [hR22m, hR23m, hexp, hpi_neg]
    have h3 := hcompat.2.2.1
    change ratioR22 2 2 3 (-1) (-1) (-1) * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
      Complex.exp (I * ((Real.pi / 2 : ℂ) - b₁₀ + b₂)) =
      ratioR23 2 2 3 (-1) (-1) (-1) at h3
    linear_combination -h3
  have h22_b : -ratioR22Signed (-1) 2 2 3 (-1) (-1) (-1) *
      ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
      Complex.exp (I * (-(Real.pi / 2 : ℂ) - b₁ + b₂)) =
      ratioR23Signed (-1) 2 2 3 (-1) (-1) (-1) := by
    have hexp : Complex.exp (I * (-(Real.pi / 2 : ℂ) - b₁ + b₂)) =
        Complex.exp (-I * (Real.pi : ℂ)) *
          Complex.exp (I * (-(Real.pi / 2 : ℂ) - b₁₀ + b₂)) := by
      rw [← Complex.exp_add]; congr 1; rw [hb₁_eq]; ring
    rw [hR22m, hR23m, hexp, hpi_neg]
    have h4 := hcompat.2.2.2
    change -ratioR22 2 2 3 (-1) (-1) (-1) * ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) *
      Complex.exp (I * (-(Real.pi / 2 : ℂ) - b₁₀ + b₂)) =
      ratioR23 2 2 3 (-1) (-1) (-1) at h4
    linear_combination -h4
  obtain ⟨hD11_eq, hD12_eq⟩ := ex32_coeffsSigned (ε₀ := -1) (Or.inr rfl)
  simp only [ofReal_neg, ofReal_one, neg_mul, one_mul] at hD11_eq hD12_eq
  have hD11_fix : coeffD11Signed (-1) 2 2 3 (-1) (-1) (-1) = d1 := by
    rw [hD11_eq]; dsimp [d1]; congr 2; congr 1; ring
  have hD12_fix : coeffD12Signed (-1) 2 2 3 (-1) (-1) (-1) = d2 := by
    rw [hD12_eq]; dsimp [d2]; congr 2; congr 1; ring
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hd1_ne : d1 ≠ 0 := by
    dsimp [d1]
    have h204m : 0 < 204 - 44 * Real.sqrt 17 := by
      have h17_lt : Real.sqrt 17 < 9 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
      linarith
    exact div_ne_zero (mul_ne_zero (by norm_num) hs3_ne)
      (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h204m).ne')
  have h1 : d1 = (((4 * Real.sqrt 3 / Real.sqrt (204 - 44 * Real.sqrt 17) : ℝ)) : ℂ) := by
    push_cast [d1]; rfl
  have h2 : d2 = (((Real.sqrt 3 * (1 - Real.sqrt 17) /
      Real.sqrt (136 + 24 * Real.sqrt 17) : ℝ)) : ℂ) := by
    push_cast [d2]; rfl
  have h := ex32_branch_verify (ε := -1) (by norm_num) hD11_fix hD12_fix hd1_ne
    (by rw [h1, Complex.ofReal_im]) (by rw [h2, Complex.ofReal_im]) h21_a h21_b h22_a h22_b
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun z ↦ ?_, fun z ↦ ?_⟩
  · have h1z := h.2.2.2.2.1 z; rw [quadPoly_def] at h1z; linear_combination h1z
  · have h2z := h.2.2.2.2.2 z; rw [quadPoly_def] at h2z; linear_combination h2z

/-- **Refutation of the unshifted lower-sign pair**: choosing the lower-sign (`-`) radicals
without shifting `b₁` by `Real.pi` fails the displayed quadratic partial differential-difference
system on `Fin 3 → ℂ`. -/
theorem example_3_2_minus_branch_printed_fails :
    let c : Fin 3 → ℂ := ![(Real.sqrt 3 : ℂ), -2, 1]
    let d1 : ℂ := 4 * (Real.sqrt 3 : ℂ) / (Real.sqrt (204 - 44 * Real.sqrt 17) : ℂ)
    let d2 : ℂ :=
      (Real.sqrt 3 : ℂ) * (1 - (Real.sqrt 17 : ℂ)) / (Real.sqrt (136 + 24 * Real.sqrt 17) : ℂ)
    let L : (Fin 3 → ℂ) → ℂ := fun z ↦
      ((Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)) * z 0 - ((Real.pi / 4 : ℝ) : ℂ) * z 1 -
        (Real.sqrt 2 : ℂ) * z 2
    let b₁ : ℂ :=
      (1 + Complex.log ((10 * I + (Real.sqrt 2 : ℂ)) / (10 * I - (Real.sqrt 2 : ℂ)))) / (2 * I)
    let b₂ : ℂ := 1 / (2 * I)
    let f₁ : (Fin 3 → ℂ) → ℂ := fun z ↦ d1 * Complex.cos (L z - (Real.pi / 2 : ℂ) + b₁) -
      d2 * Complex.sin (L z - (Real.pi / 2 : ℂ) + b₁) + 1 / 2
    let f₂ : (Fin 3 → ℂ) → ℂ := fun z ↦ d1 * Complex.cos (L z - (Real.pi / 2 : ℂ) + b₂) +
      d2 * Complex.sin (L z - (Real.pi / 2 : ℂ) + b₂) + 1 / 2
    ¬ ((∀ z, 2 * f₁ (z + c) ^ 2 + 4 * f₁ (z + c) * firstPartial f₂ z +
          3 * firstPartial f₂ z ^ 2 - 2 * f₁ (z + c) - 2 * firstPartial f₂ z = 1) ∧
       (∀ z, 2 * f₂ (z + c) ^ 2 + 4 * f₂ (z + c) * firstPartial f₁ z +
          3 * firstPartial f₁ z ^ 2 - 2 * f₂ (z + c) - 2 * firstPartial f₁ z = 1)) := by
  intro c d1 d2 L b₁ b₂ f₁ f₂ ⟨h1, _⟩
  have hrep := example_3_2_minus_branch_repaired.2.2.2.2.1
  dsimp only [] at hrep
  let g₁ : (Fin 3 → ℂ) → ℂ := fun z ↦
    d1 * Complex.cos (L z - (Real.pi / 2 : ℂ) + (b₁ + (Real.pi : ℂ))) -
      d2 * Complex.sin (L z - (Real.pi / 2 : ℂ) + (b₁ + (Real.pi : ℂ))) + 1 / 2
  have hg_rel (z : Fin 3 → ℂ) : g₁ z = 1 - f₁ z := by
    dsimp only [g₁, f₁]
    have harg : L z - (Real.pi / 2 : ℂ) + (b₁ + (Real.pi : ℂ)) =
        (L z - (Real.pi / 2 : ℂ) + b₁) + (Real.pi : ℂ) := by ring
    rw [harg, Complex.cos_add_pi, Complex.sin_add_pi]; ring
  have hprod0 (z : Fin 3 → ℂ) : (f₁ (z + c) - 1 / 2) * firstPartial f₂ z = 0 := by
    have ha := h1 z
    have hb := hrep z
    change 2 * g₁ (z + c) ^ 2 + 4 * g₁ (z + c) * firstPartial f₂ z +
      3 * firstPartial f₂ z ^ 2 - 2 * g₁ (z + c) - 2 * firstPartial f₂ z = 1 at hb
    rw [hg_rel] at hb
    linear_combination (ha - hb) / 8
  let a₁ : ℂ := (Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ)
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have ha₁_ne : a₁ ≠ 0 :=
    div_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne') hs3_ne
  let zray : ℂ → Fin 3 → ℂ := fun t ↦ ![t / a₁, 0, 0]
  have hLz (t : ℂ) : L (zray t) = t := by
    simp only [L, zray, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      sub_zero]
    exact mul_div_cancel₀ t ha₁_ne
  have hLzc (t : ℂ) : L (zray t + c) = t + (Real.pi / 2 : ℂ) := by
    have hadd : L (zray t + c) = L (zray t) + L c := by simp only [L, Pi.add_apply]; ring
    have hLc : L c = (Real.pi / 2 : ℂ) := by
      simp only [L, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hs3_ne]; push_cast; ring
    rw [hadd, hLz t, hLc]
  let P2 : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.C a₁ * MvPolynomial.X 0 -
      MvPolynomial.C ((Real.pi / 4 : ℝ) : ℂ) * MvPolynomial.X 1 -
      MvPolynomial.C (Real.sqrt 2 : ℂ) * MvPolynomial.X 2 + MvPolynomial.C (-(Real.pi / 2 : ℂ) + b₂)
  have hf2_mv : f₂ = fun z ↦
      (d1 * Complex.cos (MvPolynomial.eval z P2) - (-d2) * Complex.sin (MvPolynomial.eval z P2)) +
        1 / 2 := by
    ext z
    have harg : L z - (Real.pi / 2 : ℂ) + b₂ = MvPolynomial.eval z P2 := by
      simp only [L, P2, a₁, map_add, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      push_cast; ring
    simp only [f₂, harg]; ring
  have hfp2 (t : ℂ) :
      firstPartial f₂ (zray t) =
        (d2 * a₁) * Complex.cos (t + (-(Real.pi / 2 : ℂ) + b₂)) +
          (-d1 * a₁) * Complex.sin (t + (-(Real.pi / 2 : ℂ) + b₂)) := by
    have hdP := MvPolynomial.differentiable_eval P2 (zray t)
    have hdc : DifferentiableAt ℂ (fun w ↦ Complex.cos (MvPolynomial.eval w P2)) (zray t) :=
      Complex.differentiable_cos.differentiableAt.comp (zray t) hdP
    have hds : DifferentiableAt ℂ (fun w ↦ Complex.sin (MvPolynomial.eval w P2)) (zray t) :=
      Complex.differentiable_sin.differentiableAt.comp (zray t) hdP
    have hd1 : DifferentiableAt ℂ (fun w ↦ d1 * Complex.cos (MvPolynomial.eval w P2)) (zray t) :=
      hdc.const_mul d1
    have hd2 : DifferentiableAt ℂ
        (fun w ↦ (-d2) * Complex.sin (MvPolynomial.eval w P2)) (zray t) :=
      hds.const_mul (-d2)
    have hsub : DifferentiableAt ℂ
        (fun w ↦ d1 * Complex.cos (MvPolynomial.eval w P2) -
          (-d2) * Complex.sin (MvPolynomial.eval w P2)) (zray t) := hd1.sub hd2
    have hpP : MvPolynomial.eval (zray t) (MvPolynomial.pderiv 0 P2) = a₁ := by
      simp [P2, MvPolynomial.pderiv_X]
    rw [hf2_mv, firstPartial_add hsub (differentiableAt_const (1 / 2)),
      firstPartial_const, add_zero, firstPartial_sub hd1 hd2, firstPartial_const_mul d1 hdc,
      firstPartial_const_mul (-d2) hds, firstPartial_cos_comp hdP, firstPartial_sin_comp hdP,
      firstPartial_mvPolynomial_eval, hpP]
    have hP2e : MvPolynomial.eval (zray t) P2 = t + (-(Real.pi / 2 : ℂ) + b₂) := by
      have := hLz t
      simp only [L, zray, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
        sub_zero] at this
      simp only [P2, zray, a₁, map_add, map_sub, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
        sub_zero, this]
    rw [hP2e]; ring
  have hd1_ne : d1 ≠ 0 := by
    dsimp [d1]
    have h204m : 0 < 204 - 44 * Real.sqrt 17 := by
      have h17_lt : Real.sqrt 17 < 9 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
      linarith
    exact div_ne_zero (mul_ne_zero (by norm_num) hs3_ne)
      (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h204m).ne')
  refine false_of_trig_mul_trig_eq_zero (A := d1) (B := -d2) (C := d2 * a₁) (D := -d1 * a₁)
    (φ₁ := b₁) (φ₂ := -(Real.pi / 2 : ℂ) + b₂) (Or.inl hd1_ne)
    (Or.inr (mul_ne_zero (neg_ne_zero.mpr hd1_ne) ha₁_ne)) fun t ↦ ?_
  have hz := hprod0 (zray t)
  have hf1_val : f₁ (zray t + c) - 1 / 2 =
      d1 * Complex.cos (t + b₁) + (-d2) * Complex.sin (t + b₁) := by
    dsimp only [f₁]; rw [hLzc t]; ring_nf
  rw [← hf1_val, ← hfp2 t]; exact hz

end Papers.arxiv_2404_11102
