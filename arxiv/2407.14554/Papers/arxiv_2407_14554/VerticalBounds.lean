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

public import Papers.arxiv_2407_14554.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Vertical Stirling Decay and Sectorial Analyticity for $\hat{I}$-Functions

This module establishes the complex-analytic infrastructure needed for the Mellin--Barnes
contour integrals of Rathie's $I$-function and the $\hat{I}$-function in Section 1 of
D'Souza, Kurumujji, and Rathie (`arXiv:2407.14554v1`):

1. **Strip holomorphy**: `differentiableAt_hatIKernel_neg` and `differentiableOn_hatIKernel_neg`
   prove that $u \mapsto \theta(-u)$ is holomorphic on every open vertical strip of valid
   abscissae (`P.IsValidAbscissa σ`).
2. **Uniform exponential vertical Stirling decay**: `norm_hatIKernel_neg_le_exp_of_lt` proves that
   for any `θ₀ < π * P.delta / 2` and compact interval `[c₁, c₂]` of valid abscissae,
   `‖hatIKernel P (-(σ + t * I))‖ ≤ M * Real.exp (-θ₀ * |t|)` uniformly for `σ ∈ [c₁, c₂]`.
3. **Sectorial convergence, holomorphicity, and contour invariance (`(3)`, `(7)`)**:
   `analyticOnNhd_holomorphicHatIFunction`, `analyticOnNhd_holomorphicRathieIFunction`, and
   `holomorphicHatIFunction_eq_of_isValidAbscissa` prove convergence, complex analyticity, and
   contour-abscissa invariance across the full sector `|z.arg| < π * P.delta / 2`.
4. **Power bounds and reciprocal identity**:
   `norm_holomorphicHatIFunction_le_norm_cpow`, `norm_hatIFunction_le_rpow`, and
   `hatIFunction_inv`.
-/

@[expose] public section

open Complex Real Filter Set Topology MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2407_14554

section StripHolomorphy

private noncomputable def invGammaPow (B : ℝ) (w : ℂ) : ℂ :=
  if B = 1 then (Complex.Gamma w)⁻¹ else Complex.exp (-(B : ℂ) * TauCeti.logGamma w)

private lemma inv_gammaPow_eq_invGammaPow (B : ℝ) (w : ℂ) :
    (gammaPow B w)⁻¹ = invGammaPow B w := by
  rw [gammaPow_def, invGammaPow]
  split_ifs with hB
  · rfl
  · rw [← Complex.exp_neg, neg_mul]

private lemma differentiableAt_invGammaPow_one (w : ℂ) :
    DifferentiableAt ℂ (invGammaPow 1) w := by
  have heq : invGammaPow 1 = fun z : ℂ ↦ (Complex.Gamma z)⁻¹ := by
    ext z
    simp [invGammaPow]
  rw [heq]
  exact Complex.differentiable_one_div_Gamma w

private lemma differentiableOn_invGammaPow (B : ℝ) :
    DifferentiableOn ℂ (invGammaPow B) Complex.slitPlane := by
  intro w hw
  by_cases hB : B = 1
  · subst hB
    exact (differentiableAt_invGammaPow_one w).differentiableWithinAt
  · have heq : EqOn (invGammaPow B)
        (fun z : ℂ ↦ Complex.exp (-(B : ℂ) * TauCeti.logGamma z)) Complex.slitPlane := by
      intro z _
      simp [invGammaPow, hB]
    refine (((TauCeti.differentiableOn_logGamma w hw).const_mul (-(B : ℂ))).cexp).congr heq ?_
    exact heq hw

private lemma hatIKernel_neg_eq_prod {p q m n : ℕ} (P : RathieParams p q m n) (u : ℂ) :
    hatIKernel P (-u) =
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
          Complex.Gamma (P.b j + (P.f j : ℂ) * u)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
          Complex.Gamma (1 - P.a j - (P.e j : ℂ) * u))) *
      ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
          invGammaPow (P.B j) (1 - P.b j - (P.f j : ℂ) * u)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
          invGammaPow (P.A j) (P.a j + (P.e j : ℂ) * u))) := by
  rw [hatIKernel_neg, div_eq_mul_inv, mul_inv, ← Finset.prod_inv_distrib,
    ← Finset.prod_inv_distrib]
  simp only [inv_gammaPow_eq_invGammaPow]

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (u₀ : ℂ)
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) u₀) :
    DifferentiableAt ℂ (fun u ↦ ∏ i ∈ s, f i u) u₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have hfun : (fun u ↦ ∏ i ∈ insert a s, f i u) = fun u ↦ f a u * ∏ i ∈ s, f i u := by
      ext u; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Holomorphy of `u ↦ hatIKernel P (-u)` at every complex point `u₀` whose real part is a valid
abscissa (`P.IsValidAbscissa u₀.re`). -/
theorem differentiableAt_hatIKernel_neg {p q m n : ℕ} (P : RathieParams p q m n) {u₀ : ℂ}
    (hvalid : P.IsValidAbscissa u₀.re) :
    DifferentiableAt ℂ (fun u : ℂ ↦ hatIKernel P (-u)) u₀ := by
  have hu₀_eq : u₀ = (u₀.re : ℂ) + (u₀.im : ℂ) * Complex.I := (Complex.re_add_im u₀).symm
  have hfun : (fun u : ℂ ↦ hatIKernel P (-u)) =
      fun u : ℂ ↦
        ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
            Complex.Gamma (P.b j + (P.f j : ℂ) * u)) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
            Complex.Gamma (1 - P.a j - (P.e j : ℂ) * u))) *
        ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
            invGammaPow (P.B j) (1 - P.b j - (P.f j : ℂ) * u)) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
            invGammaPow (P.A j) (P.a j + (P.e j : ℂ) * u))) :=
    funext (hatIKernel_neg_eq_prod P)
  rw [hfun]
  refine DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) (DifferentiableAt.mul ?_ ?_)
  · refine differentiableAt_finset_prod _ _ u₀ fun j hj ↦ ?_
    have hre := P.re_b_add_mul_pos hvalid (Finset.mem_filter.mp hj).2 u₀.im
    rw [← hu₀_eq] at hre
    have hpole : ∀ k : ℕ, P.b j + (P.f j : ℂ) * u₀ ≠ -(k : ℂ) := by
      intro k hk
      have hre_eq := congrArg Complex.re hk
      simp only [neg_re, natCast_re] at hre_eq
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (Complex.differentiableAt_Gamma _ hpole).comp u₀ (by fun_prop)
  · refine differentiableAt_finset_prod _ _ u₀ fun j hj ↦ ?_
    have hre := P.re_one_sub_a_sub_mul_pos hvalid (Finset.mem_filter.mp hj).2 u₀.im
    rw [← hu₀_eq] at hre
    have hpole : ∀ k : ℕ, 1 - P.a j - (P.e j : ℂ) * u₀ ≠ -(k : ℂ) := by
      intro k hk
      have hre_eq := congrArg Complex.re hk
      simp only [neg_re, natCast_re] at hre_eq
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (Complex.differentiableAt_Gamma _ hpole).comp u₀ (by fun_prop)
  · refine differentiableAt_finset_prod _ _ u₀ fun j hj ↦ ?_
    by_cases hB : P.B j = 1
    · rw [hB]
      exact (differentiableAt_invGammaPow_one _).comp u₀ (by fun_prop)
    · have hslit := P.one_sub_b_sub_mul_mem_slitPlane hvalid (Finset.mem_filter.mp hj).2 hB u₀.im
      rw [← hu₀_eq] at hslit
      exact DifferentiableAt.comp (g := invGammaPow (P.B j))
        (f := fun u : ℂ ↦ 1 - P.b j - (P.f j : ℂ) * u) u₀
        ((differentiableOn_invGammaPow (P.B j)).differentiableAt
          (Complex.isOpen_slitPlane.mem_nhds hslit)) (by fun_prop)
  · refine differentiableAt_finset_prod _ _ u₀ fun j hj ↦ ?_
    by_cases hA : P.A j = 1
    · rw [hA]
      exact (differentiableAt_invGammaPow_one _).comp u₀ (by fun_prop)
    · have hslit := P.a_add_mul_mem_slitPlane hvalid (Finset.mem_filter.mp hj).2 hA u₀.im
      rw [← hu₀_eq] at hslit
      exact DifferentiableAt.comp (g := invGammaPow (P.A j))
        (f := fun u : ℂ ↦ P.a j + (P.e j : ℂ) * u) u₀
        ((differentiableOn_invGammaPow (P.A j)).differentiableAt
          (Complex.isOpen_slitPlane.mem_nhds hslit)) (by fun_prop)

/-- Holomorphy of `u ↦ hatIKernel P (-u)` on any open vertical strip `{u : ℂ | a < u.re ∧ u.re < b}`
where every abscissa `σ ∈ (a, b)` is valid (`P.IsValidAbscissa σ`). -/
theorem differentiableOn_hatIKernel_neg {p q m n : ℕ} (P : RathieParams p q m n) {a b : ℝ}
    (hc : ∀ σ ∈ Ioo a b, P.IsValidAbscissa σ) :
    DifferentiableOn ℂ (fun u : ℂ ↦ hatIKernel P (-u)) {u : ℂ | a < u.re ∧ u.re < b} :=
  fun _ hu ↦ (differentiableAt_hatIKernel_neg P (hc _ hu)).differentiableWithinAt

end StripHolomorphy

/-! ### Sectorial Argument & Vertical Stirling Bounds -/

section StirlingEstimates

private lemma abs_arg_le_three_pi_div_four_of_abs_re_le_abs_im {w : ℂ} (hw : w ≠ 0)
    (h : |w.re| ≤ |w.im|) :
    |w.arg| ≤ Real.pi - Real.pi / 4 := by
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hsq : 2 * w.re ^ 2 ≤ ‖w‖ ^ 2 := by
    have hre_im : w.re ^ 2 ≤ w.im ^ 2 := sq_le_sq.mpr h
    have hnsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    linarith
  have hre_le : |w.re| ≤ ‖w‖ / Real.sqrt 2 := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg w) ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two, sq_abs]
    linarith
  have hcos : Real.cos (3 * Real.pi / 4) ≤ Real.cos w.arg := by
    rw [Complex.cos_arg hw, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
    have hneg : -(‖w‖ / Real.sqrt 2) ≤ w.re := by linarith [neg_abs_le w.re]
    have hsqrt_inv : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [hne2]
      linarith
    rw [le_div_iff₀ hnorm_pos, hsqrt_inv]
    simpa [div_eq_mul_inv, mul_comm] using hneg
  have hpi34_mem : 3 * Real.pi / 4 ∈ Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have habs_mem : |w.arg| ∈ Icc (0 : ℝ) Real.pi :=
    ⟨abs_nonneg _, Complex.abs_arg_le_pi w⟩
  have hcos_abs : Real.cos (3 * Real.pi / 4) ≤ Real.cos |w.arg| := by
    rw [Real.cos_abs]
    exact hcos
  by_contra! hgt
  exact not_lt_of_ge hcos_abs (Real.strictAntiOn_cos hpi34_mem habs_mem (by linarith))

private lemma arcsin_le_two_mul_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.arcsin x ≤ 2 * x := by
  set y := Real.arcsin x
  have hy0 : 0 ≤ y := Real.arcsin_nonneg.mpr hx0
  have hypi : y ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two x
  set t := y / (Real.pi / 2)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr hypi
  rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
  · have hy_zero : y = 0 := by
      have := congrArg (· * (Real.pi / 2)) ht_zero.symm
      simpa [t, div_mul_cancel₀ _ (by positivity : Real.pi / 2 ≠ 0)] using this
    linarith
  rcases eq_or_lt_of_le ht1 with ht_one | ht_lt
  · have hy_pi : y = Real.pi / 2 := by
      have := congrArg (· * (Real.pi / 2)) ht_one
      simpa [t, div_mul_cancel₀ _ (by positivity : Real.pi / 2 ≠ 0)] using this
    have hx_one : x = 1 := by
      rw [← Real.sin_arcsin (by linarith) hx1]
      change Real.sin y = 1
      rw [hy_pi, Real.sin_pi_div_two]
    linarith [Real.pi_le_four]
  have hconc := (strictConcaveOn_sin_Icc.2
    (left_mem_Icc.mpr Real.pi_nonneg)
    ⟨by positivity, by linarith [Real.pi_pos]⟩
    (by positivity : (0 : ℝ) ≠ Real.pi / 2)
    (sub_pos.mpr ht_lt) ht_pos (sub_add_cancel 1 t)).le
  have harg : (1 - t) • (0 : ℝ) + t • (Real.pi / 2) = y := by
    rw [smul_eq_mul, smul_eq_mul]
    dsimp only [t]
    field_simp [Real.pi_ne_zero]
    ring
  rw [harg, Real.sin_zero, Real.sin_pi_div_two, smul_eq_mul, smul_eq_mul,
    mul_zero, zero_add, mul_one, Real.sin_arcsin (by linarith) hx1] at hconc
  have hy_le : y ≤ x * (Real.pi / 2) := (div_le_iff₀ (by positivity)).mp hconc
  calc y ≤ x * (Real.pi / 2) := hy_le
    _ ≤ 2 * x := by nlinarith [Real.pi_le_four]

private lemma abs_arcsin_le_two_mul {x : ℝ} : |Real.arcsin x| ≤ 2 * |x| := by
  rcases le_total 1 |x| with hx | hx
  · have habs : |Real.arcsin x| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_le_arcsin x], Real.arcsin_le_pi_div_two x⟩
    linarith [Real.pi_le_four]
  · rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg (Real.arcsin_nonneg.mpr hx0), abs_of_nonneg hx0]
      exact arcsin_le_two_mul_of_nonneg hx0 (abs_le.mp hx).2
    · rw [abs_of_nonpos (Real.arcsin_nonpos.mpr hx0), abs_of_nonpos hx0, ← Real.arcsin_neg]
      exact arcsin_le_two_mul_of_nonneg (neg_nonneg.mpr hx0) (by linarith [(abs_le.mp hx).1])

private lemma abs_im_mul_arg_sub_pi_div_two_le {w : ℂ} (hw : w.im ≠ 0) :
    abs (w.im * w.arg - (Real.pi / 2) * |w.im|) ≤ 2 * |w.re| := by
  have hw0 : w ≠ 0 := fun h ↦ hw (by simp [h])
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rcases lt_or_gt_of_ne hw with him_neg | him_pos
  · have harg : w.arg = -(Real.pi / 2 - Real.arcsin (w.re / ‖w‖)) := by
      have h1 := (Complex.arg_eq_nhds_of_im_neg him_neg).eq_of_nhds
      rw [h1, Real.arccos_eq_pi_div_two_sub_arcsin]
    rw [abs_of_neg him_neg, harg]
    have heq : w.im * -(Real.pi / 2 - Real.arcsin (w.re / ‖w‖)) - Real.pi / 2 * -w.im =
        w.im * Real.arcsin (w.re / ‖w‖) := by ring
    rw [heq, abs_mul, abs_of_neg him_neg]
    calc (-w.im) * |Real.arcsin (w.re / ‖w‖)|
        ≤ (-w.im) * (2 * |w.re / ‖w‖|) :=
          mul_le_mul_of_nonneg_left abs_arcsin_le_two_mul (by linarith)
      _ = 2 * |w.re| * ((-w.im) / ‖w‖) := by
          rw [abs_div, abs_of_pos hnorm_pos]; ring
      _ ≤ 2 * |w.re| * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one hnorm_pos]
          linarith [abs_of_neg him_neg, Complex.abs_im_le_norm w]
      _ = 2 * |w.re| := mul_one _
  · have harg : w.arg = Real.pi / 2 - Real.arcsin (w.re / ‖w‖) := by
      have h1 := (Complex.arg_eq_nhds_of_im_pos him_pos).eq_of_nhds
      rw [h1, Real.arccos_eq_pi_div_two_sub_arcsin]
    rw [abs_of_pos him_pos, harg]
    have heq : w.im * (Real.pi / 2 - Real.arcsin (w.re / ‖w‖)) - Real.pi / 2 * w.im =
        -(w.im * Real.arcsin (w.re / ‖w‖)) := by ring
    rw [heq, abs_neg, abs_mul, abs_of_pos him_pos]
    calc w.im * |Real.arcsin (w.re / ‖w‖)|
        ≤ w.im * (2 * |w.re / ‖w‖|) :=
          mul_le_mul_of_nonneg_left abs_arcsin_le_two_mul him_pos.le
      _ = 2 * |w.re| * (w.im / ‖w‖) := by
          rw [abs_div, abs_of_pos hnorm_pos]; ring
      _ ≤ 2 * |w.re| * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one hnorm_pos]
          linarith [abs_of_pos him_pos, Complex.abs_im_le_norm w]
      _ = 2 * |w.re| := mul_one _

/-- Uniform vertical Stirling log-norm bound for `Complex.Gamma (z₀ + β * (σ + t * I))`
for `σ ∈ [c₁, c₂]` and large `|t|`. -/
lemma log_norm_Gamma_affine_bound (z₀ : ℂ) {β c₁ c₂ : ℝ} (hβ : 0 < β) (_hc : c₁ ≤ c₂) :
    ∃ T₀ C_log C₀ : ℝ, 0 ≤ T₀ ∧ 0 ≤ C_log ∧ 0 ≤ C₀ ∧
      ∀ σ ∈ Icc c₁ c₂, ∀ t : ℝ, T₀ ≤ |t| →
        let w : ℂ := z₀ + (β : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)
        w ∈ Complex.slitPlane ∧
        abs (Real.log ‖Complex.Gamma w‖ + (Real.pi / 2) * β * |t|) ≤
          C_log * Real.log (2 + |t|) + C₀ := by
  let R : ℝ := |z₀.re| + β * max |c₁| |c₂|
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  let T₀ : ℝ := (|z₀.im| + R + 1) / β
  have hT₀ : 0 ≤ T₀ := by dsimp only [T₀]; positivity
  let K_stirl : ℝ := 2 / (1 - Real.cos (Real.pi / 4)) ^ 3
  have hK_stirl : 0 ≤ K_stirl :=
    div_nonneg zero_le_two (pow_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) 3)
  let M_norm : ℝ := R + |z₀.im| + β + 2
  have hM_norm : 1 ≤ M_norm := by dsimp only [M_norm]; linarith [hR, abs_nonneg z₀.im, hβ]
  let C_log : ℝ := R + 1 / 2
  have hC_log : 0 ≤ C_log := by dsimp only [C_log]; linarith
  let C₀ : ℝ := (R + 1 / 2) * Real.log M_norm + (Real.pi / 2) * |z₀.im| +
    3 * R + |Real.log (2 * Real.pi)| / 2 + K_stirl
  have hC₀ : 0 ≤ C₀ := by
    have hlogM : 0 ≤ Real.log M_norm := Real.log_nonneg hM_norm
    dsimp only [C₀]
    positivity
  refine ⟨T₀, C_log, C₀, hT₀, hC_log, hC₀, fun σ hσ t ht ↦ ?_⟩
  dsimp only
  set w : ℂ := z₀ + (β : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hw_re : w.re = z₀.re + β * σ := by
    simp [w, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
  have hw_im : w.im = z₀.im + β * t := by
    simp [w, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  have hσ_abs : |σ| ≤ max |c₁| |c₂| := abs_le.mpr
    ⟨by linarith [hσ.1, neg_abs_le c₁, le_max_left |c₁| |c₂|],
     by linarith [hσ.2, le_abs_self c₂, le_max_right |c₁| |c₂|]⟩
  have hw_re_bd : |w.re| ≤ R := by
    rw [hw_re]
    calc |z₀.re + β * σ| ≤ |z₀.re| + |β * σ| := abs_add_le _ _
      _ = |z₀.re| + β * |σ| := by rw [abs_mul, abs_of_pos hβ]
      _ ≤ R := by dsimp only [R]; gcongr
  have hβt_ge : |z₀.im| + R + 1 ≤ β * |t| := by
    have h1 := (div_le_iff₀ hβ).mp ht
    linarith
  have hw_im_ge : R + 1 ≤ |w.im| := by
    rw [hw_im]
    have htri := abs_sub_abs_le_abs_sub (β * t) (-z₀.im)
    rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, abs_of_pos hβ] at htri
    linarith
  have hw_im_ne : w.im ≠ 0 := fun h ↦ by rw [h, abs_zero] at hw_im_ge; linarith
  have hw0 : w ≠ 0 := fun h ↦ hw_im_ne (by simp [h])
  have hw_norm_ge : 1 ≤ ‖w‖ := by
    calc (1 : ℝ) ≤ R + 1 := by linarith
      _ ≤ |w.im| := hw_im_ge
      _ ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hw_norm_le : ‖w‖ ≤ M_norm * (2 + |t|) := by
    have habs_bt : |β * t| = β * |t| := by rw [abs_mul, abs_of_pos hβ]
    calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ R + (|z₀.im| + β * |t|) := by
          rw [hw_im]
          linarith [abs_add_le z₀.im (β * t)]
      _ ≤ (R + |z₀.im| + β + 2) * (2 + |t|) := by
          nlinarith [abs_nonneg t, hR, abs_nonneg z₀.im, hβ]
  have hw_arg : |w.arg| ≤ Real.pi - Real.pi / 4 :=
    abs_arg_le_three_pi_div_four_of_abs_re_le_abs_im hw0 (by linarith)
  have hw_slit : w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr hw_im_ne)
  refine ⟨hw_slit, ?_⟩
  have hstirl := TauCeti.abs_log_norm_Gamma_sub_stirling_le (by positivity)
    (by linarith [Real.pi_pos]) hw_arg hw0
  have hK_bound : 2 / ((1 - Real.cos (Real.pi / 4)) ^ 3 * ‖w‖) ≤ K_stirl := by
    rw [← div_div]
    exact div_le_self hK_stirl hw_norm_ge
  have him_arg := abs_im_mul_arg_sub_pi_div_two_le hw_im_ne
  have him_diff : abs (β * |t| - |w.im|) ≤ |z₀.im| := by
    rw [hw_im]
    have h1 := abs_sub_abs_le_abs_sub (β * t) (-z₀.im)
    have h2 := abs_sub_abs_le_abs_sub (z₀.im + β * t) z₀.im
    rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, abs_of_pos hβ] at h1
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hβ] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hre_half : |w.re - 1 / 2| ≤ R + 1 / 2 := by
    calc |w.re - 1 / 2| ≤ |w.re| + |1 / 2| := abs_sub _ _
      _ ≤ R + 1 / 2 := by norm_num; linarith
  have hlogw_nonneg : 0 ≤ Real.log ‖w‖ := Real.log_nonneg hw_norm_ge
  have hlogw_le : Real.log ‖w‖ ≤ Real.log M_norm + Real.log (2 + |t|) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) hw_norm_le
  have herr_id : Real.log ‖Complex.Gamma w‖ + (Real.pi / 2) * β * |t| =
      (Real.log ‖Complex.Gamma w‖ - ((w.re - 1 / 2) * Real.log ‖w‖ - w.im * w.arg - w.re +
        Real.log (2 * Real.pi) / 2)) +
      (w.re - 1 / 2) * Real.log ‖w‖ -
      (w.im * w.arg - (Real.pi / 2) * |w.im|) +
      (Real.pi / 2) * (β * |t| - |w.im|) -
      w.re + Real.log (2 * Real.pi) / 2 := by ring
  rw [herr_id]
  calc abs ((Real.log ‖Complex.Gamma w‖ - ((w.re - 1 / 2) * Real.log ‖w‖ - w.im * w.arg - w.re +
          Real.log (2 * Real.pi) / 2)) +
        (w.re - 1 / 2) * Real.log ‖w‖ -
        (w.im * w.arg - (Real.pi / 2) * |w.im|) +
        (Real.pi / 2) * (β * |t| - |w.im|) -
        w.re + Real.log (2 * Real.pi) / 2)
      ≤ |Real.log ‖Complex.Gamma w‖ - ((w.re - 1 / 2) * Real.log ‖w‖ - w.im * w.arg - w.re +
          Real.log (2 * Real.pi) / 2)| +
        |(w.re - 1 / 2) * Real.log ‖w‖| +
        abs (w.im * w.arg - (Real.pi / 2) * |w.im|) +
        |(Real.pi / 2) * (β * |t| - |w.im|)| +
        |w.re| + |Real.log (2 * Real.pi) / 2| := by
        have h1 := abs_add_le ((Real.log ‖Complex.Gamma w‖ - ((w.re - 1 / 2) * Real.log ‖w‖ -
          w.im * w.arg - w.re + Real.log (2 * Real.pi) / 2)) +
          (w.re - 1 / 2) * Real.log ‖w‖ -
          (w.im * w.arg - (Real.pi / 2) * |w.im|) +
          (Real.pi / 2) * (β * |t| - |w.im|) - w.re) (Real.log (2 * Real.pi) / 2)
        have h2 := abs_sub ((Real.log ‖Complex.Gamma w‖ - ((w.re - 1 / 2) * Real.log ‖w‖ -
          w.im * w.arg - w.re + Real.log (2 * Real.pi) / 2)) +
          (w.re - 1 / 2) * Real.log ‖w‖ -
          (w.im * w.arg - (Real.pi / 2) * |w.im|) +
          (Real.pi / 2) * (β * |t| - |w.im|)) w.re
        have h3 := abs_add_le ((Real.log ‖Complex.Gamma w‖ - ((w.re - 1 / 2) * Real.log ‖w‖ -
          w.im * w.arg - w.re + Real.log (2 * Real.pi) / 2)) +
          (w.re - 1 / 2) * Real.log ‖w‖ -
          (w.im * w.arg - (Real.pi / 2) * |w.im|)) ((Real.pi / 2) * (β * |t| - |w.im|))
        have h4 := abs_sub ((Real.log ‖Complex.Gamma w‖ - ((w.re - 1 / 2) * Real.log ‖w‖ -
          w.im * w.arg - w.re + Real.log (2 * Real.pi) / 2)) +
          (w.re - 1 / 2) * Real.log ‖w‖) (w.im * w.arg - (Real.pi / 2) * |w.im|)
        have h5 := abs_add_le (Real.log ‖Complex.Gamma w‖ - ((w.re - 1 / 2) * Real.log ‖w‖ -
          w.im * w.arg - w.re + Real.log (2 * Real.pi) / 2)) ((w.re - 1 / 2) * Real.log ‖w‖)
        linarith
    _ ≤ K_stirl + (R + 1 / 2) * (Real.log M_norm + Real.log (2 + |t|)) +
        2 * R + (Real.pi / 2) * |z₀.im| + R + |Real.log (2 * Real.pi)| / 2 := by
        rw [abs_mul, abs_of_nonneg hlogw_nonneg, abs_mul,
          abs_of_pos (by positivity : 0 < Real.pi / 2), abs_div,
          abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have hmul1 : |w.re - 1 / 2| * Real.log ‖w‖ ≤
            (R + 1 / 2) * (Real.log M_norm + Real.log (2 + |t|)) :=
          mul_le_mul hre_half hlogw_le hlogw_nonneg (by positivity)
        have hmul2 : Real.pi / 2 * abs (β * |t| - |w.im|) ≤ Real.pi / 2 * |z₀.im| :=
          mul_le_mul_of_nonneg_left him_diff (by positivity)
        linarith [hstirl.trans hK_bound]
    _ = C_log * Real.log (2 + |t|) + C₀ := by
        dsimp only [C_log, C₀]
        ring

/-- Uniform vertical Stirling log-norm bound for `Complex.Gamma (z₀ - β * (σ + t * I))`
for `σ ∈ [c₁, c₂]` and large `|t|`. -/
lemma log_norm_Gamma_neg_affine_bound (z₀ : ℂ) {β c₁ c₂ : ℝ} (hβ : 0 < β) (hc : c₁ ≤ c₂) :
    ∃ T₀ C_log C₀ : ℝ, 0 ≤ T₀ ∧ 0 ≤ C_log ∧ 0 ≤ C₀ ∧
      ∀ σ ∈ Icc c₁ c₂, ∀ t : ℝ, T₀ ≤ |t| →
        let w : ℂ := z₀ - (β : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)
        w ∈ Complex.slitPlane ∧
        abs (Real.log ‖Complex.Gamma w‖ + (Real.pi / 2) * β * |t|) ≤
          C_log * Real.log (2 + |t|) + C₀ := by
  obtain ⟨T₀, C_log, C₀, hT₀, hC_log, hC₀, hbd⟩ :=
    log_norm_Gamma_affine_bound z₀ hβ (neg_le_neg hc)
  refine ⟨T₀, C_log, C₀, hT₀, hC_log, hC₀, fun σ hσ t ht ↦ ?_⟩
  have hmem : -σ ∈ Icc (-c₂) (-c₁) := ⟨neg_le_neg hσ.2, neg_le_neg hσ.1⟩
  have h1 := hbd (-σ) hmem (-t) (by simpa [abs_neg] using ht)
  have heq : z₀ + (β : ℂ) * (((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
      z₀ - (β : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    push_cast
    ring
  simpa only [heq, abs_neg] using h1

private lemma log_mul_le_linear {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r → A * Real.log (2 + r) ≤ η * r + C := by
  let K : ℝ := A / η + 1
  have hK : 1 ≤ K := by dsimp only [K]; linarith [div_nonneg hA hη.le]
  have hK_pos : 0 < K := by linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  refine ⟨A * Real.log K + 2 * η, by positivity, fun r hr ↦ ?_⟩
  have hlog : Real.log (2 + r) ≤ Real.log K + (2 + r) / K := by
    have hdiv : 2 + r = K * ((2 + r) / K) := (mul_div_cancel₀ (2 + r) hK_pos.ne').symm
    have hsub := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 2 + r) hK_pos)
    have hlog_eq : Real.log (2 + r) = Real.log K + Real.log ((2 + r) / K) := by
      rw [← Real.log_mul hK_pos.ne' (by positivity), ← hdiv]
    linarith
  have hAK : A / K ≤ η := by
    rw [div_le_iff₀ hK_pos]
    dsimp only [K]
    calc A = η * (A / η) := by field_simp [hη.ne']
      _ ≤ η * (A / η + 1) := by linarith
  calc A * Real.log (2 + r) ≤ A * (Real.log K + (2 + r) / K) :=
        mul_le_mul_of_nonneg_left hlog hA
    _ = (A / K) * r + (A * Real.log K + 2 * (A / K)) := by ring
    _ ≤ η * r + (A * Real.log K + 2 * η) := by nlinarith

/-- **Uniform vertical Stirling bound for `hatIKernel` at arbitrary rate `θ₀ < π * P.delta / 2`**:
if `P.IsHatI`, `θ₀ < π * P.delta / 2`, and `P.IsValidAbscissa σ` holds for every `σ ∈ [c₁, c₂]`,
then there exists `M > 0` such that
`‖hatIKernel P (-(σ + t * I))‖ ≤ M * Real.exp (-θ₀ * |t|)` for all `σ ∈ [c₁, c₂]` and `t : ℝ`. -/
theorem norm_hatIKernel_neg_le_exp_of_lt {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) {c₁ c₂ θ₀ : ℝ} (hc₁₂ : c₁ ≤ c₂) (hθ₀ : θ₀ < Real.pi * P.delta / 2)
    (hc : ∀ σ ∈ Icc c₁ c₂, P.IsValidAbscissa σ) :
    ∃ M > 0, ∀ σ ∈ Icc c₁ c₂, ∀ t : ℝ,
      ‖hatIKernel P (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ M * Real.exp (-θ₀ * |t|) := by
  classical
  have hb_num : ∀ j : Fin q, ∃ T₀ C_log C₀ : ℝ, 0 ≤ T₀ ∧ 0 ≤ C_log ∧ 0 ≤ C₀ ∧
      ∀ σ ∈ Icc c₁ c₂, ∀ t : ℝ, T₀ ≤ |t| →
        let w : ℂ := P.b j + (P.f j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)
        w ∈ Complex.slitPlane ∧
        abs (Real.log ‖Complex.Gamma w‖ + (Real.pi / 2) * P.f j * |t|) ≤
          C_log * Real.log (2 + |t|) + C₀ :=
    fun j ↦ log_norm_Gamma_affine_bound (P.b j) (P.hf j) hc₁₂
  have ha_num : ∀ j : Fin p, ∃ T₀ C_log C₀ : ℝ, 0 ≤ T₀ ∧ 0 ≤ C_log ∧ 0 ≤ C₀ ∧
      ∀ σ ∈ Icc c₁ c₂, ∀ t : ℝ, T₀ ≤ |t| →
        let w : ℂ := (1 - P.a j) - (P.e j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)
        w ∈ Complex.slitPlane ∧
        abs (Real.log ‖Complex.Gamma w‖ + (Real.pi / 2) * P.e j * |t|) ≤
          C_log * Real.log (2 + |t|) + C₀ :=
    fun j ↦ log_norm_Gamma_neg_affine_bound (1 - P.a j) (P.he j) hc₁₂
  have hb_den : ∀ j : Fin q, ∃ T₀ C_log C₀ : ℝ, 0 ≤ T₀ ∧ 0 ≤ C_log ∧ 0 ≤ C₀ ∧
      ∀ σ ∈ Icc c₁ c₂, ∀ t : ℝ, T₀ ≤ |t| →
        let w : ℂ := (1 - P.b j) - (P.f j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)
        w ∈ Complex.slitPlane ∧
        abs (Real.log ‖Complex.Gamma w‖ + (Real.pi / 2) * P.f j * |t|) ≤
          C_log * Real.log (2 + |t|) + C₀ :=
    fun j ↦ log_norm_Gamma_neg_affine_bound (1 - P.b j) (P.hf j) hc₁₂
  have ha_den : ∀ j : Fin p, ∃ T₀ C_log C₀ : ℝ, 0 ≤ T₀ ∧ 0 ≤ C_log ∧ 0 ≤ C₀ ∧
      ∀ σ ∈ Icc c₁ c₂, ∀ t : ℝ, T₀ ≤ |t| →
        let w : ℂ := P.a j + (P.e j : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)
        w ∈ Complex.slitPlane ∧
        abs (Real.log ‖Complex.Gamma w‖ + (Real.pi / 2) * P.e j * |t|) ≤
          C_log * Real.log (2 + |t|) + C₀ :=
    fun j ↦ log_norm_Gamma_affine_bound (P.a j) (P.he j) hc₁₂
  choose Tb_n Cb_nl Cb_n0 hTb_n hCb_nl hCb_n0 hb_n using hb_num
  choose Ta_n Ca_nl Ca_n0 hTa_n hCa_nl hCa_n0 ha_n using ha_num
  choose Tb_d Cb_dl Cb_d0 hTb_d hCb_dl hCb_d0 hb_d using hb_den
  choose Ta_d Ca_dl Ca_d0 hTa_d hCa_dl hCa_d0 ha_d using ha_den
  let T_all : ℝ :=
    Finset.univ.sum (fun j : Fin q ↦ Tb_n j + Tb_d j) +
    Finset.univ.sum (fun j : Fin p ↦ Ta_n j + Ta_d j)
  have hT_all : 0 ≤ T_all := by
    dsimp only [T_all]
    exact add_nonneg
      (Finset.sum_nonneg fun j _ ↦ add_nonneg (hTb_n j) (hTb_d j))
      (Finset.sum_nonneg fun j _ ↦ add_nonneg (hTa_n j) (hTa_d j))
  let C_log_tot : ℝ :=
    (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m), Cb_nl j) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n), Ca_nl j) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val), P.B j * Cb_dl j) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val), P.A j * Ca_dl j)
  have hC_log_tot : 0 ≤ C_log_tot := by
    dsimp only [C_log_tot]
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact Finset.sum_nonneg fun j _ ↦ hCb_nl j
    · exact Finset.sum_nonneg fun j _ ↦ hCa_nl j
    · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.hB j).le (hCb_dl j)
    · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.hA j).le (hCa_dl j)
  let C_0_tot : ℝ :=
    (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m), Cb_n0 j) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n), Ca_n0 j) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val), P.B j * Cb_d0 j) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val), P.A j * Ca_d0 j)
  have hC_0_tot : 0 ≤ C_0_tot := by
    dsimp only [C_0_tot]
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · exact Finset.sum_nonneg fun j _ ↦ hCb_n0 j
    · exact Finset.sum_nonneg fun j _ ↦ hCa_n0 j
    · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.hB j).le (hCb_d0 j)
    · exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.hA j).le (hCa_d0 j)
  let η : ℝ := (Real.pi * P.delta / 2 - θ₀) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  obtain ⟨C_lin, hC_lin, hlog_lin⟩ := log_mul_le_linear hC_log_tot hη
  let f_box : ℝ × ℝ → ℝ := fun q_pt ↦
    ‖hatIKernel P (-((q_pt.1 : ℂ) + (q_pt.2 : ℂ) * Complex.I))‖ *
      Real.exp (θ₀ * |q_pt.2|)
  have hf_cont : ContinuousOn f_box (Icc c₁ c₂ ×ˢ Icc (-T_all) T_all) := by
    rintro ⟨σ, t⟩ ⟨hσ, _⟩
    have hs_re : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
    have hdiff : ContinuousAt
        (fun q_pt : ℝ × ℝ ↦ hatIKernel P (-((q_pt.1 : ℂ) + (q_pt.2 : ℂ) * Complex.I))) (σ, t) :=
      ContinuousAt.comp (g := fun u : ℂ ↦ hatIKernel P (-u))
        (f := fun q_pt : ℝ × ℝ ↦ (q_pt.1 : ℂ) + (q_pt.2 : ℂ) * Complex.I)
        (differentiableAt_hatIKernel_neg P (by rw [hs_re]; exact hc σ hσ)).continuousAt
        (by fun_prop)
    have hexp_cont : ContinuousAt (fun q_pt : ℝ × ℝ ↦ Real.exp (θ₀ * |q_pt.2|)) (σ, t) := by
      fun_prop
    exact (hdiff.norm.mul hexp_cont).continuousWithinAt
  have hbox_compact : IsCompact (Icc c₁ c₂ ×ˢ Icc (-T_all) T_all) :=
    isCompact_Icc.prod isCompact_Icc
  have hbox_ne : (Icc c₁ c₂ ×ˢ Icc (-T_all) T_all).Nonempty :=
    ⟨⟨c₁, 0⟩, ⟨left_mem_Icc.mpr hc₁₂, ⟨by linarith, hT_all⟩⟩⟩
  obtain ⟨q_max, _, hq_max⟩ := hbox_compact.exists_isMaxOn hbox_ne hf_cont
  let M_box : ℝ := max (f_box q_max) 1
  let M_tail : ℝ := Real.exp (C_lin + C_0_tot)
  refine ⟨max M_box M_tail, lt_max_of_lt_left (lt_max_of_lt_right zero_lt_one), fun σ hσ t ↦ ?_⟩
  by_cases ht_small : |t| ≤ T_all
  · have hmem : (σ, t) ∈ Icc c₁ c₂ ×ˢ Icc (-T_all) T_all :=
      ⟨hσ, abs_le.mp ht_small⟩
    have h1 : f_box (σ, t) ≤ M_box := (hq_max hmem).trans (le_max_left _ _)
    have h2 : f_box (σ, t) ≤ max M_box M_tail := h1.trans (le_max_left _ _)
    calc ‖hatIKernel P (-((σ : ℂ) + (t : ℂ) * Complex.I))‖
        = f_box (σ, t) * Real.exp (-θ₀ * |t|) := by
          dsimp only [f_box]
          rw [mul_assoc, ← Real.exp_add, show θ₀ * |t| + -θ₀ * |t| = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ max M_box M_tail * Real.exp (-θ₀ * |t|) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  · push Not at ht_small
    have hTb_n_le : ∀ j : Fin q, Tb_n j ≤ |t| := fun j ↦ by
      have hle : Tb_n j ≤ T_all := by
        dsimp only [T_all]
        have h1 : Tb_n j ≤ Tb_n j + Tb_d j := le_add_of_nonneg_right (hTb_d j)
        have h2 : Tb_n j + Tb_d j ≤ ∑ i : Fin q, (Tb_n i + Tb_d i) :=
          Finset.single_le_sum (fun i _ ↦ add_nonneg (hTb_n i) (hTb_d i)) (Finset.mem_univ j)
        linarith [Finset.sum_nonneg (s := Finset.univ)
          (f := fun i : Fin p ↦ Ta_n i + Ta_d i) (fun i _ ↦ add_nonneg (hTa_n i) (hTa_d i))]
      linarith
    have hTa_n_le : ∀ j : Fin p, Ta_n j ≤ |t| := fun j ↦ by
      have hle : Ta_n j ≤ T_all := by
        dsimp only [T_all]
        have h1 : Ta_n j ≤ Ta_n j + Ta_d j := le_add_of_nonneg_right (hTa_d j)
        have h2 : Ta_n j + Ta_d j ≤ ∑ i : Fin p, (Ta_n i + Ta_d i) :=
          Finset.single_le_sum (fun i _ ↦ add_nonneg (hTa_n i) (hTa_d i)) (Finset.mem_univ j)
        linarith [Finset.sum_nonneg (s := Finset.univ)
          (f := fun i : Fin q ↦ Tb_n i + Tb_d i) (fun i _ ↦ add_nonneg (hTb_n i) (hTb_d i))]
      linarith
    have hTb_d_le : ∀ j : Fin q, Tb_d j ≤ |t| := fun j ↦ by
      have hle : Tb_d j ≤ T_all := by
        dsimp only [T_all]
        have h1 : Tb_d j ≤ Tb_n j + Tb_d j := le_add_of_nonneg_left (hTb_n j)
        have h2 : Tb_n j + Tb_d j ≤ ∑ i : Fin q, (Tb_n i + Tb_d i) :=
          Finset.single_le_sum (fun i _ ↦ add_nonneg (hTb_n i) (hTb_d i)) (Finset.mem_univ j)
        linarith [Finset.sum_nonneg (s := Finset.univ)
          (f := fun i : Fin p ↦ Ta_n i + Ta_d i) (fun i _ ↦ add_nonneg (hTa_n i) (hTa_d i))]
      linarith
    have hTa_d_le : ∀ j : Fin p, Ta_d j ≤ |t| := fun j ↦ by
      have hle : Ta_d j ≤ T_all := by
        dsimp only [T_all]
        have h1 : Ta_d j ≤ Ta_n j + Ta_d j := le_add_of_nonneg_left (hTa_n j)
        have h2 : Ta_n j + Ta_d j ≤ ∑ i : Fin p, (Ta_n i + Ta_d i) :=
          Finset.single_le_sum (fun i _ ↦ add_nonneg (hTa_n i) (hTa_d i)) (Finset.mem_univ j)
        linarith [Finset.sum_nonneg (s := Finset.univ)
          (f := fun i : Fin q ↦ Tb_n i + Tb_d i) (fun i _ ↦ add_nonneg (hTb_n i) (hTb_d i))]
      linarith
    let u : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hbn_fac : ∀ j : Fin q,
        ‖Complex.Gamma (P.b j + (P.f j : ℂ) * u)‖ ≤
          Real.exp (-(Real.pi / 2) * P.f j * |t| + Cb_nl j * Real.log (2 + |t|) + Cb_n0 j) := by
      intro j
      obtain ⟨hslit, habs⟩ := hb_n j σ hσ t (hTb_n_le j)
      have hne : Complex.Gamma (P.b j + (P.f j : ℂ) * u) ≠ 0 := by
        rw [← TauCeti.exp_logGamma hslit]
        exact Complex.exp_ne_zero _
      rw [← Real.exp_log (norm_pos_iff.mpr hne)]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs).2])
    have han_fac : ∀ j : Fin p,
        ‖Complex.Gamma (1 - P.a j - (P.e j : ℂ) * u)‖ ≤
          Real.exp (-(Real.pi / 2) * P.e j * |t| + Ca_nl j * Real.log (2 + |t|) + Ca_n0 j) := by
      intro j
      obtain ⟨hslit, habs⟩ := ha_n j σ hσ t (hTa_n_le j)
      have hne : Complex.Gamma (1 - P.a j - (P.e j : ℂ) * u) ≠ 0 := by
        rw [← TauCeti.exp_logGamma hslit]
        exact Complex.exp_ne_zero _
      rw [← Real.exp_log (norm_pos_iff.mpr hne)]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs).2])
    have hbd_fac : ∀ j : Fin q,
        ‖(gammaPow (P.B j) (1 - P.b j - (P.f j : ℂ) * u))⁻¹‖ ≤
          Real.exp ((Real.pi / 2) * P.B j * P.f j * |t| +
            P.B j * Cb_dl j * Real.log (2 + |t|) + P.B j * Cb_d0 j) := by
      intro j
      obtain ⟨hslit, habs⟩ := hb_d j σ hσ t (hTb_d_le j)
      have hne : Complex.Gamma (1 - P.b j - (P.f j : ℂ) * u) ≠ 0 := by
        rw [← TauCeti.exp_logGamma hslit]
        exact Complex.exp_ne_zero _
      rw [norm_inv, norm_gammaPow hslit, Real.rpow_def_of_pos (norm_pos_iff.mpr hne),
        ← Real.exp_neg]
      refine Real.exp_le_exp.mpr ?_
      have hlow : -(Cb_dl j * Real.log (2 + |t|) + Cb_d0 j) - (Real.pi / 2) * P.f j * |t| ≤
          Real.log ‖Complex.Gamma (1 - P.b j - (P.f j : ℂ) * u)‖ := by
        linarith [(abs_le.mp habs).1]
      have hmul := mul_le_mul_of_nonneg_left hlow (P.hB j).le
      nlinarith
    have had_fac : ∀ j : Fin p,
        ‖(gammaPow (P.A j) (P.a j + (P.e j : ℂ) * u))⁻¹‖ ≤
          Real.exp ((Real.pi / 2) * P.A j * P.e j * |t| +
            P.A j * Ca_dl j * Real.log (2 + |t|) + P.A j * Ca_d0 j) := by
      intro j
      obtain ⟨hslit, habs⟩ := ha_d j σ hσ t (hTa_d_le j)
      have hne : Complex.Gamma (P.a j + (P.e j : ℂ) * u) ≠ 0 := by
        rw [← TauCeti.exp_logGamma hslit]
        exact Complex.exp_ne_zero _
      rw [norm_inv, norm_gammaPow hslit, Real.rpow_def_of_pos (norm_pos_iff.mpr hne),
        ← Real.exp_neg]
      refine Real.exp_le_exp.mpr ?_
      have hlow : -(Ca_dl j * Real.log (2 + |t|) + Ca_d0 j) - (Real.pi / 2) * P.e j * |t| ≤
          Real.log ‖Complex.Gamma (P.a j + (P.e j : ℂ) * u)‖ := by
        linarith [(abs_le.mp habs).1]
      have hmul := mul_le_mul_of_nonneg_left hlow (P.hA j).le
      nlinarith
    rw [hatIKernel_neg, norm_div, norm_mul, norm_mul, div_eq_mul_inv, mul_inv,
      norm_prod, norm_prod, norm_prod, norm_prod]
    calc ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
            ‖Complex.Gamma (P.b j + (P.f j : ℂ) * u)‖) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
            ‖Complex.Gamma (1 - P.a j - (P.e j : ℂ) * u)‖)) *
          ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
            ‖gammaPow (P.B j) (1 - P.b j - (P.f j : ℂ) * u)‖)⁻¹ *
          (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
            ‖gammaPow (P.A j) (P.a j + (P.e j : ℂ) * u)‖)⁻¹)
        ≤ ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ j.val < m),
            Real.exp (-(Real.pi / 2) * P.f j * |t| + Cb_nl j * Real.log (2 + |t|) + Cb_n0 j)) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
            Real.exp (-(Real.pi / 2) * P.e j * |t| + Ca_nl j * Real.log (2 + |t|) + Ca_n0 j))) *
          ((∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val),
            Real.exp ((Real.pi / 2) * P.B j * P.f j * |t| +
              P.B j * Cb_dl j * Real.log (2 + |t|) + P.B j * Cb_d0 j)) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val),
            Real.exp ((Real.pi / 2) * P.A j * P.e j * |t| +
              P.A j * Ca_dl j * Real.log (2 + |t|) + P.A j * Ca_d0 j))) := by
          refine mul_le_mul
            (mul_le_mul
              (by gcongr with j _; exact hbn_fac j)
              (by gcongr with j _; exact han_fac j)
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
            (mul_le_mul
              (by rw [← Finset.prod_inv_distrib]
                  gcongr with j _
                  simpa only [norm_inv] using hbd_fac j)
              (by rw [← Finset.prod_inv_distrib]
                  gcongr with j _
                  simpa only [norm_inv] using had_fac j)
              (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
              (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
            (mul_nonneg (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
              (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
            (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
              (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
      _ = Real.exp (-(Real.pi / 2) * P.delta * |t| + C_log_tot * Real.log (2 + |t|) + C_0_tot) := by
          rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_sum,
            ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [P.delta_eq_hatIDelta hP]
          dsimp only [C_log_tot, C_0_tot]
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
          simp only [mul_assoc, ← Finset.mul_sum]
          ring
      _ ≤ M_tail * Real.exp (-θ₀ * |t|) := by
          dsimp only [M_tail]
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hlin := hlog_lin |t| (abs_nonneg t)
          have hrate : -(Real.pi / 2) * P.delta + η ≤ -θ₀ := by
            dsimp only [η]
            linarith
          have hmul_t := mul_le_mul_of_nonneg_right hrate (abs_nonneg t)
          linarith
      _ ≤ max M_box M_tail * Real.exp (-θ₀ * |t|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- **Uniform vertical Stirling bound for `hatIKernel` at rate `π * P.delta / 4`**: if
`P.IsHatI`, `0 < P.delta`, and `P.IsValidAbscissa σ` holds for every `σ ∈ [c₁, c₂]`, then there
exists `M > 0` such that
`‖hatIKernel P (-(σ + t * I))‖ ≤ M * Real.exp (-(π * P.delta / 4) * |t|)` for all `σ ∈ [c₁, c₂]`
and `t : ℝ`. -/
theorem norm_hatIKernel_neg_le_exp {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (hdelta : 0 < P.delta) {c₁ c₂ : ℝ} (hc₁₂ : c₁ ≤ c₂)
    (hc : ∀ σ ∈ Icc c₁ c₂, P.IsValidAbscissa σ) :
    ∃ M > 0, ∀ σ ∈ Icc c₁ c₂, ∀ t : ℝ,
      ‖hatIKernel P (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        M * Real.exp (-(Real.pi * P.delta / 4) * |t|) :=
  norm_hatIKernel_neg_le_exp_of_lt hP hc₁₂
    (by have := mul_pos Real.pi_pos hdelta; linarith) hc

end StirlingEstimates

/-! ### Vertical Integrability & Contour-Abscissa Invariance -/

section ContourInvariance

private lemma integrable_exp_neg_mul_abs_local {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- Vertical integrability of `u ↦ hatIKernel P (-u)` along any valid abscissa `c` when
`P.IsHatI` and `0 < P.delta`. -/
theorem verticalIntegrable_hatIKernel_neg {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (hdelta : 0 < P.delta) {c : ℝ} (hc : P.IsValidAbscissa c) :
    Complex.VerticalIntegrable (fun u : ℂ ↦ hatIKernel P (-u)) c := by
  obtain ⟨M, _, hM⟩ := norm_hatIKernel_neg_le_exp hP hdelta le_rfl
    (fun σ hσ ↦ (Icc_self c ▸ hσ) ▸ hc)
  have hη : 0 < Real.pi * P.delta / 4 := by positivity
  refine ((integrable_exp_neg_mul_abs_local hη).const_mul M).mono' ?_
    (.of_forall fun t ↦ hM c (left_mem_Icc.mpr le_rfl) t)
  have hcont : Continuous (fun t : ℝ ↦ hatIKernel P (-((c : ℂ) + (t : ℂ) * Complex.I))) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (differentiableAt_hatIKernel_neg P (by simpa using hc)).continuousAt.comp (by fun_prop)
  exact hcont.aestronglyMeasurable

/-- Uniform horizontal decay of `hatIKernel P (-u)` on compact vertical strips `[σ₁, σ₂]`. -/
theorem tendsto_hatIKernel_neg_horizontal {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (hdelta : 0 < P.delta) {σ₁ σ₂ : ℝ} (hσ₁₂ : σ₁ ≤ σ₂)
    (hc : ∀ σ ∈ Icc σ₁ σ₂, P.IsValidAbscissa σ) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| →
      ∀ σ ∈ Icc σ₁ σ₂, ‖hatIKernel P (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ ε := by
  obtain ⟨M, hM_pos, hM⟩ := norm_hatIKernel_neg_le_exp hP hdelta hσ₁₂ hc
  have hη : 0 < Real.pi * P.delta / 4 := by positivity
  intro ε hε
  have hlim : Tendsto (fun r : ℝ ↦ M * Real.exp (-(Real.pi * P.delta / 4) * r)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))).const_mul M
    rwa [mul_zero] at h1
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨max T₀ 0, fun t ht σ hσ ↦ ?_⟩
  have hdist := hT₀ |t| ((le_max_left T₀ 0).trans ht)
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hdist
  exact (hM σ hσ t).trans hdist.le

/-- **Contour-abscissa invariance for the $\hat{I}$-function**: if `P.IsHatI`, `0 < P.delta`, and
`P.IsValidAbscissa σ` holds for every `σ ∈ [min c₁ c₂, max c₁ c₂]`, then
`hatIFunction P c₁ x = hatIFunction P c₂ x` for every `x > 0`. -/
theorem hatIFunction_eq_of_isValidAbscissa {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (hdelta : 0 < P.delta) {c₁ c₂ x : ℝ} (hx : 0 < x)
    (hc : ∀ σ ∈ Icc (min c₁ c₂) (max c₁ c₂), P.IsValidAbscissa σ) :
    hatIFunction P c₁ x = hatIFunction P c₂ x := by
  rcases eq_or_ne c₁ c₂ with rfl | hne
  · rfl
  let a : ℝ := min c₁ c₂ - 1
  let b : ℝ := max c₁ c₂ + 1
  -- Extend admissibility slightly past `[min c₁ c₂, max c₁ c₂]` using strict inequalities
  have hex : ∃ a' b' : ℝ, a' < min c₁ c₂ ∧ max c₁ c₂ < b' ∧
      ∀ σ ∈ Ioo a' b', P.IsValidAbscissa σ := by
    let lo_set : Finset ℝ :=
      (Finset.univ.filter (fun j : Fin q ↦ j.val < m)).image (fun j ↦ -(P.b j).re / P.f j) ∪
      (Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val ∧ P.A j ≠ 1)).image
        (fun j ↦ -(P.a j).re / P.e j)
    let hi_set : Finset ℝ :=
      (Finset.univ.filter (fun j : Fin p ↦ j.val < n)).image (fun j ↦ (1 - (P.a j).re) / P.e j) ∪
      (Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val ∧ P.B j ≠ 1)).image
        (fun j ↦ (1 - (P.b j).re) / P.f j)
    have hlo_lt : ∀ r ∈ lo_set, r < min c₁ c₂ := by
      intro r hr
      have hmin_valid := hc (min c₁ c₂) (left_mem_Icc.mpr (min_le_max))
      simp only [lo_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hr
      rcases hr with ⟨j, hj, rfl⟩ | ⟨j, ⟨hj, hA⟩, rfl⟩
      · exact hmin_valid.1 j hj
      · rcases hmin_valid.2.2.2 j hj with h1 | hre
        · exact absurd h1 hA
        · exact hre
    have hhi_gt : ∀ r ∈ hi_set, max c₁ c₂ < r := by
      intro r hr
      have hmax_valid := hc (max c₁ c₂) (right_mem_Icc.mpr (min_le_max))
      simp only [hi_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hr
      rcases hr with ⟨j, hj, rfl⟩ | ⟨j, ⟨hj, hB⟩, rfl⟩
      · exact hmax_valid.2.1 j hj
      · rcases hmax_valid.2.2.1 j hj with h1 | hre
        · exact absurd h1 hB
        · exact hre
    let a' : ℝ := if h : lo_set.Nonempty then (lo_set.max' h + min c₁ c₂) / 2 else min c₁ c₂ - 1
    let b' : ℝ := if h : hi_set.Nonempty then (max c₁ c₂ + hi_set.min' h) / 2 else max c₁ c₂ + 1
    have ha' : a' < min c₁ c₂ := by
      dsimp only [a']
      split_ifs with h
      · linarith [hlo_lt _ (lo_set.max'_mem h)]
      · linarith
    have hb' : max c₁ c₂ < b' := by
      dsimp only [b']
      split_ifs with h
      · linarith [hhi_gt _ (hi_set.min'_mem h)]
      · linarith
    refine ⟨a', b', ha', hb', fun σ hσ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · intro j hj
      have hmem : -(P.b j).re / P.f j ∈ lo_set := by
        simp only [lo_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inl ⟨j, hj, rfl⟩
      have hne : lo_set.Nonempty := ⟨_, hmem⟩
      have hle : -(P.b j).re / P.f j ≤ lo_set.max' hne := Finset.le_max' lo_set _ hmem
      have ha'_eq : a' = (lo_set.max' hne + min c₁ c₂) / 2 := by simp only [a', hne, ↓reduceDIte]
      linarith [hlo_lt _ (lo_set.max'_mem hne), hσ.1]
    · intro j hj
      have hmem : (1 - (P.a j).re) / P.e j ∈ hi_set := by
        simp only [hi_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inl ⟨j, hj, rfl⟩
      have hne : hi_set.Nonempty := ⟨_, hmem⟩
      have hge : hi_set.min' hne ≤ (1 - (P.a j).re) / P.e j := Finset.min'_le hi_set _ hmem
      have hb'_eq : b' = (max c₁ c₂ + hi_set.min' hne) / 2 := by simp only [b', hne, ↓reduceDIte]
      linarith [hhi_gt _ (hi_set.min'_mem hne), hσ.2]
    · intro j hj
      by_cases hB : P.B j = 1
      · exact Or.inl hB
      · right
        have hmem : (1 - (P.b j).re) / P.f j ∈ hi_set := by
          simp only [hi_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨j, ⟨hj, hB⟩, rfl⟩
        have hne : hi_set.Nonempty := ⟨_, hmem⟩
        have hge : hi_set.min' hne ≤ (1 - (P.b j).re) / P.f j := Finset.min'_le hi_set _ hmem
        have hb'_eq : b' = (max c₁ c₂ + hi_set.min' hne) / 2 := by simp only [b', hne, ↓reduceDIte]
        linarith [hhi_gt _ (hi_set.min'_mem hne), hσ.2]
    · intro j hj
      by_cases hA : P.A j = 1
      · exact Or.inl hA
      · right
        have hmem : -(P.a j).re / P.e j ∈ lo_set := by
          simp only [lo_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨j, ⟨hj, hA⟩, rfl⟩
        have hne : lo_set.Nonempty := ⟨_, hmem⟩
        have hle : -(P.a j).re / P.e j ≤ lo_set.max' hne := Finset.le_max' lo_set _ hmem
        have ha'_eq : a' = (lo_set.max' hne + min c₁ c₂) / 2 := by simp only [a', hne, ↓reduceDIte]
        linarith [hlo_lt _ (lo_set.max'_mem hne), hσ.1]
  obtain ⟨a', b', ha', hb', hvalid'⟩ := hex
  simp only [hatIFunction_apply]
  refine MeasureTheory.mellinInv_eq_of_differentiableOn_strip
    ⟨ha'.trans_le (min_le_left c₁ c₂), (le_max_left c₁ c₂).trans_lt hb'⟩
    ⟨ha'.trans_le (min_le_right c₁ c₂), (le_max_right c₁ c₂).trans_lt hb'⟩
    hx (differentiableOn_hatIKernel_neg P hvalid')
    (verticalIntegrable_hatIKernel_neg hP hdelta (hc c₁ ⟨min_le_left c₁ c₂, le_max_left c₁ c₂⟩))
    (verticalIntegrable_hatIKernel_neg hP hdelta (hc c₂ ⟨min_le_right c₁ c₂, le_max_right c₁ c₂⟩))
    (tendsto_hatIKernel_neg_horizontal hP hdelta min_le_max hc)

end ContourInvariance

/-! ### Sectorial Holomorphicity, Power Bounds, and Leading-Term Asymptotics -/

section SectorialAnalyticityAndAsymptotics

private lemma norm_exp_neg_vertical_mul_log {z : ℂ} (hz : z ≠ 0) (c t : ℝ) :
    ‖Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z)‖ =
      ‖z‖ ^ (-c) * Real.exp (t * z.arg) := by
  have hn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [Complex.norm_exp]
  have hre : (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z).re =
      -c * Real.log ‖z‖ + t * z.arg := by
    simp only [mul_re, neg_re, add_re, ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, log_re, neg_im, add_im, zero_add, log_im]
    ring
  rw [hre, Real.exp_add, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log ‖z‖) (-c)]

private lemma vertical_aestronglyMeasurable_hatIKernel_neg {p q m n : ℕ}
    (P : RathieParams p q m n) {c : ℝ} (hc : P.IsValidAbscissa c) :
    AEStronglyMeasurable (fun t : ℝ ↦ hatIKernel P (-((c : ℂ) + (t : ℂ) * Complex.I))) volume :=
  (continuous_iff_continuousAt.mpr fun t ↦
    (differentiableAt_hatIKernel_neg P (by simpa using hc)).continuousAt.comp (by fun_prop))
    |>.aestronglyMeasurable

/-- Bochner integrability of the `holomorphicHatIFunction` integrand across the full convergence
sector `z ≠ 0` and `|z.arg| < π * P.delta / 2` (eq. `(7)`). -/
theorem integrable_holomorphicHatIFunction_integrand {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) {c : ℝ} (hc : P.IsValidAbscissa c) {z : ℂ} (hz : z ≠ 0)
    (harg : |z.arg| < Real.pi * P.delta / 2) :
    Integrable (fun t : ℝ ↦
      Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) •
        hatIKernel P (-((c : ℂ) + (t : ℂ) * Complex.I))) volume := by
  let θ₀ : ℝ := (|z.arg| + Real.pi * P.delta / 2) / 2
  have harg_lt : |z.arg| < θ₀ := by dsimp only [θ₀]; linarith
  have hθ₀_lt : θ₀ < Real.pi * P.delta / 2 := by dsimp only [θ₀]; linarith
  obtain ⟨M, _, hM⟩ := norm_hatIKernel_neg_le_exp_of_lt hP le_rfl hθ₀_lt
    (fun σ hσ ↦ (Icc_self c ▸ hσ) ▸ hc)
  exact MeasureTheory.integrable_holomorphicMellinInv_integrand_of_exp_decay
    (φ := fun u : ℂ ↦ hatIKernel P (-u))
    (vertical_aestronglyMeasurable_hatIKernel_neg P hc)
    (fun t ↦ hM c (left_mem_Icc.mpr le_rfl) t) hz harg_lt

/-- **Sectorial holomorphicity of the $\hat{I}$-function (eqs. `(6)`–`(7)`)**: when `P.IsHatI` and
`P.IsValidAbscissa c`, `holomorphicHatIFunction P c` is complex-analytic on the full sector
`{z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < π * P.delta / 2}`. -/
theorem analyticOnNhd_holomorphicHatIFunction {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) {c : ℝ} (hc : P.IsValidAbscissa c) :
    AnalyticOnNhd ℂ (holomorphicHatIFunction P c)
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < Real.pi * P.delta / 2} := by
  rintro z₀ ⟨hz₀_slit, hz₀_arg⟩
  let θ₀ : ℝ := (|z₀.arg| + Real.pi * P.delta / 2) / 2
  have harg_lt : |z₀.arg| < θ₀ := by dsimp only [θ₀]; linarith
  have hθ₀_lt : θ₀ < Real.pi * P.delta / 2 := by dsimp only [θ₀]; linarith
  obtain ⟨M, _, hM⟩ := norm_hatIKernel_neg_le_exp_of_lt hP le_rfl hθ₀_lt
    (fun σ hσ ↦ (Icc_self c ▸ hσ) ▸ hc)
  have h_an := MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay
    (φ := fun u : ℂ ↦ hatIKernel P (-u))
    (c := c) (vertical_aestronglyMeasurable_hatIKernel_neg P hc)
    (fun t ↦ hM c (left_mem_Icc.mpr le_rfl) t)
  exact h_an z₀ ⟨hz₀_slit, harg_lt⟩

/-- When `P.delta ≤ 2`, the sector `{z : ℂ | z ≠ 0 ∧ |z.arg| < π * P.delta / 2}` avoids the
negative real branch cut, so `holomorphicHatIFunction P c` is complex-analytic on all of
`{z : ℂ | z ≠ 0 ∧ |z.arg| < π * P.delta / 2}`. -/
theorem analyticOnNhd_holomorphicHatIFunction_of_delta_le_two {p q m n : ℕ}
    {P : RathieParams p q m n} (hP : P.IsHatI) (hdelta : P.delta ≤ 2)
    {c : ℝ} (hc : P.IsValidAbscissa c) :
    AnalyticOnNhd ℂ (holomorphicHatIFunction P c)
      {z : ℂ | z ≠ 0 ∧ |z.arg| < Real.pi * P.delta / 2} := by
  have hsub : {z : ℂ | z ≠ 0 ∧ |z.arg| < Real.pi * P.delta / 2} ⊆
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < Real.pi * P.delta / 2} := by
    intro z ⟨hz0, harg⟩
    have hle : Real.pi * P.delta / 2 ≤ Real.pi := by nlinarith [Real.pi_pos]
    exact ⟨Complex.mem_slitPlane_iff_arg.mpr
      ⟨((le_abs_self z.arg).trans_lt (harg.trans_le hle)).ne, hz0⟩, harg⟩
  exact (analyticOnNhd_holomorphicHatIFunction hP hc).mono hsub

/-- **Sectorial holomorphicity of Rathie's $I$-function (eq. `(3)`)**: when `P.IsHatI` and
`P.IsValidAbscissa c`, `holomorphicRathieIFunction P c` is complex-analytic on
`{z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < π * P.delta / 2}`. -/
theorem analyticOnNhd_holomorphicRathieIFunction {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) {c : ℝ} (hc : P.IsValidAbscissa c) :
    AnalyticOnNhd ℂ (holomorphicRathieIFunction P c)
      {z : ℂ | z ∈ Complex.slitPlane ∧ |z.arg| < Real.pi * P.delta / 2} := by
  rw [← holomorphicHatIFunction_eq_holomorphicRathieIFunction hP c]
  exact analyticOnNhd_holomorphicHatIFunction hP hc

/-- **Sectorial contour-abscissa invariance**: if `P.IsHatI`, `P.IsValidAbscissa σ` holds for every
`σ ∈ [min c₁ c₂, max c₁ c₂]`, and `z ∈ Complex.slitPlane` satisfies `|z.arg| < π * P.delta / 2`,
then `holomorphicHatIFunction P c₁ z = holomorphicHatIFunction P c₂ z`. -/
theorem holomorphicHatIFunction_eq_of_isValidAbscissa {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) {c₁ c₂ : ℝ} (hc : ∀ σ ∈ Icc (min c₁ c₂) (max c₁ c₂), P.IsValidAbscissa σ)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) (harg : |z.arg| < Real.pi * P.delta / 2) :
    holomorphicHatIFunction P c₁ z = holomorphicHatIFunction P c₂ z := by
  rcases eq_or_ne c₁ c₂ with rfl | _
  · rfl
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  let θ₀ : ℝ := (|z.arg| + Real.pi * P.delta / 2) / 2
  have harg_lt : |z.arg| < θ₀ := by dsimp only [θ₀]; linarith
  have hθ₀_lt : θ₀ < Real.pi * P.delta / 2 := by dsimp only [θ₀]; linarith
  let η : ℝ := θ₀ - |z.arg|
  have hη : 0 < η := sub_pos.mpr harg_lt
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := norm_hatIKernel_neg_le_exp_of_lt hP min_le_max hθ₀_lt hc
  let lo_set : Finset ℝ :=
    (Finset.univ.filter (fun j : Fin q ↦ j.val < m)).image (fun j ↦ -(P.b j).re / P.f j) ∪
    (Finset.univ.filter (fun j : Fin p ↦ n ≤ j.val ∧ P.A j ≠ 1)).image
      (fun j ↦ -(P.a j).re / P.e j)
  let hi_set : Finset ℝ :=
    (Finset.univ.filter (fun j : Fin p ↦ j.val < n)).image (fun j ↦ (1 - (P.a j).re) / P.e j) ∪
    (Finset.univ.filter (fun j : Fin q ↦ m ≤ j.val ∧ P.B j ≠ 1)).image
      (fun j ↦ (1 - (P.b j).re) / P.f j)
  have hlo_lt : ∀ r ∈ lo_set, r < min c₁ c₂ := by
    intro r hr
    have hmin_valid := hc (min c₁ c₂) (left_mem_Icc.mpr min_le_max)
    simp only [lo_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hr
    rcases hr with ⟨j, hj, rfl⟩ | ⟨j, ⟨hj, hA⟩, rfl⟩
    · exact hmin_valid.1 j hj
    · exact (hmin_valid.2.2.2 j hj).resolve_left hA
  have hhi_gt : ∀ r ∈ hi_set, max c₁ c₂ < r := by
    intro r hr
    have hmax_valid := hc (max c₁ c₂) (right_mem_Icc.mpr min_le_max)
    simp only [hi_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hr
    rcases hr with ⟨j, hj, rfl⟩ | ⟨j, ⟨hj, hB⟩, rfl⟩
    · exact hmax_valid.2.1 j hj
    · exact (hmax_valid.2.2.1 j hj).resolve_left hB
  let a' : ℝ := if h : lo_set.Nonempty then (lo_set.max' h + min c₁ c₂) / 2 else min c₁ c₂ - 1
  let b' : ℝ := if h : hi_set.Nonempty then (max c₁ c₂ + hi_set.min' h) / 2 else max c₁ c₂ + 1
  have ha' : a' < min c₁ c₂ := by
    dsimp only [a']; split_ifs with h
    · linarith [hlo_lt _ (lo_set.max'_mem h)]
    · linarith
  have hb' : max c₁ c₂ < b' := by
    dsimp only [b']; split_ifs with h
    · linarith [hhi_gt _ (hi_set.min'_mem h)]
    · linarith
  have hvalid' : ∀ σ ∈ Ioo a' b', P.IsValidAbscissa σ := by
    intro σ hσ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj
      have hmem : -(P.b j).re / P.f j ∈ lo_set := by
        simp only [lo_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]; exact Or.inl ⟨j, hj, rfl⟩
      have hne : lo_set.Nonempty := ⟨_, hmem⟩
      have hle := Finset.le_max' lo_set _ hmem
      have ha'_eq : a' = (lo_set.max' hne + min c₁ c₂) / 2 := by simp only [a', hne, ↓reduceDIte]
      linarith [hlo_lt _ (lo_set.max'_mem hne), hσ.1]
    · intro j hj
      have hmem : (1 - (P.a j).re) / P.e j ∈ hi_set := by
        simp only [hi_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]; exact Or.inl ⟨j, hj, rfl⟩
      have hne : hi_set.Nonempty := ⟨_, hmem⟩
      have hge := Finset.min'_le hi_set _ hmem
      have hb'_eq : b' = (max c₁ c₂ + hi_set.min' hne) / 2 := by simp only [b', hne, ↓reduceDIte]
      linarith [hhi_gt _ (hi_set.min'_mem hne), hσ.2]
    · intro j hj
      by_cases hB : P.B j = 1
      · exact Or.inl hB
      · right
        have hmem : (1 - (P.b j).re) / P.f j ∈ hi_set := by
          simp only [hi_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]; exact Or.inr ⟨j, ⟨hj, hB⟩, rfl⟩
        have hne : hi_set.Nonempty := ⟨_, hmem⟩
        have hge := Finset.min'_le hi_set _ hmem
        have hb'_eq : b' = (max c₁ c₂ + hi_set.min' hne) / 2 := by simp only [b', hne, ↓reduceDIte]
        linarith [hhi_gt _ (hi_set.min'_mem hne), hσ.2]
    · intro j hj
      by_cases hA : P.A j = 1
      · exact Or.inl hA
      · right
        have hmem : -(P.a j).re / P.e j ∈ lo_set := by
          simp only [lo_set, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]; exact Or.inr ⟨j, ⟨hj, hA⟩, rfl⟩
        have hne : lo_set.Nonempty := ⟨_, hmem⟩
        have hle := Finset.le_max' lo_set _ hmem
        have ha'_eq : a' = (lo_set.max' hne + min c₁ c₂) / 2 := by simp only [a', hne, ↓reduceDIte]
        linarith [hlo_lt _ (lo_set.max'_mem hne), hσ.1]
  let F : ℂ → ℂ := fun u ↦ Complex.exp (-u * Complex.log z) * hatIKernel P (-u)
  have hF_diff : DifferentiableOn ℂ F {u : ℂ | a' < u.re ∧ u.re < b'} :=
    ((differentiable_id.neg.mul_const (Complex.log z)).cexp.differentiableOn).mul
      (differentiableOn_hatIKernel_neg P hvalid')
  have hrect_zero : ∀ R : ℝ,
      (∫ σ in c₁..c₂, F (σ + (-R : ℝ) * Complex.I)) -
        (∫ σ in c₁..c₂, F (σ + (R : ℝ) * Complex.I)) +
        Complex.I * (∫ t in (-R)..R, F (c₂ + t * Complex.I)) -
        Complex.I * (∫ t in (-R)..R, F (c₁ + t * Complex.I)) = 0 := by
    intro R
    let w₁ : ℂ := (c₁ : ℂ) + (-R : ℝ) * Complex.I
    let w₂ : ℂ := (c₂ : ℂ) + (R : ℝ) * Complex.I
    have hsub : (Set.uIcc w₁.re w₂.re ×ℂ Set.uIcc w₁.im w₂.im) ⊆
        {u : ℂ | a' < u.re ∧ u.re < b'} := by
      rintro u ⟨hure, _⟩
      have hw1 : w₁.re = c₁ := by simp [w₁]
      have hw2 : w₂.re = c₂ := by simp [w₂]
      rw [hw1, hw2] at hure
      simp only [Set.mem_preimage, Set.mem_uIcc] at hure
      rcases hure with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨ha'.trans_le (min_le_of_left_le h1), h2.trans_lt ((le_max_right c₁ c₂).trans_lt hb')⟩
      · exact ⟨ha'.trans_le (min_le_of_right_le h1), h2.trans_lt ((le_max_left c₁ c₂).trans_lt hb')⟩
    simpa [w₁, w₂, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn F w₁ w₂ (hF_diff.mono hsub)
  let M_norm : ℝ := max (‖z‖ ^ (-min c₁ c₂)) (‖z‖ ^ (-max c₁ c₂))
  have hM_norm_pos : 0 < M_norm := lt_max_of_lt_left (Real.rpow_pos_of_pos hz_pos _)
  have hF_bd : ∀ σ ∈ Icc (min c₁ c₂) (max c₁ c₂), ∀ t : ℝ,
      ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M_norm * M₀ * Real.exp (-η * |t|) := by
    intro σ hσ t
    dsimp only [F]
    rw [norm_mul, norm_exp_neg_vertical_mul_log hz_ne σ t]
    have hrpow_le : ‖z‖ ^ (-σ) ≤ M_norm := by
      rcases le_or_gt 1 ‖z‖ with hz1 | hz1
      · exact (Real.rpow_le_rpow_of_exponent_le hz1 (neg_le_neg hσ.1)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hz_pos hz1.le (neg_le_neg hσ.2)).trans
          (le_max_right _ _)
    have harg_le : Real.exp (t * z.arg) ≤ Real.exp (|z.arg| * |t|) := by
      refine Real.exp_le_exp.mpr ?_
      calc t * z.arg ≤ |t * z.arg| := le_abs_self _
        _ = |z.arg| * |t| := by rw [abs_mul, mul_comm]
    calc ‖z‖ ^ (-σ) * Real.exp (t * z.arg) *
          ‖hatIKernel P (-((σ : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ (M_norm * Real.exp (|z.arg| * |t|)) * (M₀ * Real.exp (-θ₀ * |t|)) :=
          mul_le_mul (mul_le_mul hrpow_le harg_le (Real.exp_pos _).le hM_norm_pos.le)
            (hM₀ σ hσ t) (norm_nonneg _) (by positivity)
      _ = M_norm * M₀ * (Real.exp (|z.arg| * |t|) * Real.exp (-θ₀ * |t|)) := by ring
      _ = M_norm * M₀ * Real.exp (-η * |t|) := by
          rw [← Real.exp_add]; congr 2; dsimp only [η]; ring
  have hhoriz : ∀ (s_fn : ℝ → ℝ), Tendsto (fun R : ℝ ↦ |s_fn R|) atTop atTop →
      Tendsto (fun R : ℝ ↦ ∫ σ in c₁..c₂, F (σ + (s_fn R : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro s_fn hs_top
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : ℝ := |c₂ - c₁| + 1
    have hK : 0 < K := by positivity
    have hlim : Tendsto (fun r : ℝ ↦ M_norm * M₀ * Real.exp (-η * r)) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))).const_mul (M_norm * M₀)
      rwa [mul_zero] at h1
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hlim) (ε / K) (div_pos hε hK)
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hs_top.eventually_ge_atTop (max T₀ 0))
    refine ⟨R₀, fun R hR ↦ ?_⟩
    rw [dist_zero_right]
    have hdist := hT₀ |s_fn R| ((le_max_left T₀ 0).trans (hR₀ R hR))
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hdist
    calc ‖∫ σ in c₁..c₂, F (σ + (s_fn R : ℂ) * Complex.I)‖
        ≤ (ε / K) * |c₂ - c₁| := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := c₁) (b := c₂) fun σ hσ ↦
            (hF_bd σ (Set.Ioc_subset_Icc_self hσ) (s_fn R)).trans hdist.le
      _ < ε := by
          have hlt : |c₂ - c₁| < K := lt_add_one _
          exact (mul_lt_mul_of_pos_left hlt (div_pos hε hK)).trans_eq (div_mul_cancel₀ ε hK.ne')
  have hbot := hhoriz (fun R ↦ -R)
    ((tendsto_abs_atTop_atTop.comp tendsto_id).congr fun R ↦ (abs_neg R).symm)
  have htop := hhoriz id tendsto_abs_atTop_atTop
  have hint₁ : Integrable (fun t : ℝ ↦ F ((c₁ : ℂ) + (t : ℂ) * Complex.I)) volume := by
    simpa only [F, smul_eq_mul] using
      integrable_holomorphicHatIFunction_integrand hP
        (hc c₁ ⟨min_le_left c₁ c₂, le_max_left c₁ c₂⟩) hz_ne harg
  have hint₂ : Integrable (fun t : ℝ ↦ F ((c₂ : ℂ) + (t : ℂ) * Complex.I)) volume := by
    simpa only [F, smul_eq_mul] using
      integrable_holomorphicHatIFunction_integrand hP
        (hc c₂ ⟨min_le_right c₁ c₂, le_max_right c₁ c₂⟩) hz_ne harg
  have hV₁ := MeasureTheory.intervalIntegral_tendsto_integral hint₁
    tendsto_neg_atTop_atBot tendsto_id
  have hV₂ := MeasureTheory.intervalIntegral_tendsto_integral hint₂
    tendsto_neg_atTop_atBot tendsto_id
  let rectSum : ℝ → ℂ := fun R ↦
    (∫ σ in c₁..c₂, F (σ + ((-R : ℝ) : ℂ) * Complex.I)) -
      (∫ σ in c₁..c₂, F (σ + (R : ℝ) * Complex.I)) +
      Complex.I * (∫ t in (-R)..R, F (c₂ + t * Complex.I)) -
      Complex.I * (∫ t in (-R)..R, F (c₁ + t * Complex.I))
  have hlim_sum : Tendsto rectSum atTop (𝓝 (0 - 0 +
      Complex.I * (∫ t : ℝ, F (c₂ + t * Complex.I)) -
      Complex.I * (∫ t : ℝ, F (c₁ + t * Complex.I)))) :=
    ((hbot.sub htop).add (hV₂.const_mul Complex.I)).sub (hV₁.const_mul Complex.I)
  have hlim_zero : Tendsto rectSum atTop (𝓝 (0 : ℂ)) :=
    (tendsto_const_nhds (x := (0 : ℂ))).congr fun R ↦ (hrect_zero R).symm
  have heq_I : Complex.I * (∫ t : ℝ, F (c₂ + t * Complex.I)) -
      Complex.I * (∫ t : ℝ, F (c₁ + t * Complex.I)) = 0 := by
    simpa only [sub_self, zero_add] using tendsto_nhds_unique hlim_sum hlim_zero
  have heq_int : (∫ t : ℝ, F (c₁ + t * Complex.I)) = ∫ t : ℝ, F (c₂ + t * Complex.I) :=
    (mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp heq_I)).symm
  simp only [holomorphicHatIFunction_apply, MeasureTheory.holomorphicMellinInv_apply, smul_eq_mul]
  exact congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) heq_int

/-- **Sectorial power bound (`main.tex:94–96`)**: for any valid abscissa `c` and closed subsector
`|z.arg| ≤ θ₀ < π * P.delta / 2`, there exists `C > 0` such that
`‖holomorphicHatIFunction P c z‖ ≤ C * ‖z‖ ^ (-c)` for all `z ≠ 0` in the subsector. -/
theorem norm_holomorphicHatIFunction_le_norm_cpow {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) {c θ₀ : ℝ} (hc : P.IsValidAbscissa c)
    (hθ₀ : θ₀ < Real.pi * P.delta / 2) :
    ∃ C > 0, ∀ z : ℂ, z ≠ 0 → |z.arg| ≤ θ₀ →
      ‖holomorphicHatIFunction P c z‖ ≤ C * ‖z‖ ^ (-c) := by
  let θ₁ : ℝ := (θ₀ + Real.pi * P.delta / 2) / 2
  have hθ₀₁ : θ₀ < θ₁ := by dsimp only [θ₁]; linarith
  have hθ₁_lt : θ₁ < Real.pi * P.delta / 2 := by dsimp only [θ₁]; linarith
  let η : ℝ := θ₁ - θ₀
  have hη : 0 < η := sub_pos.mpr hθ₀₁
  obtain ⟨M, hM_pos, hM⟩ := norm_hatIKernel_neg_le_exp_of_lt hP le_rfl hθ₁_lt
    (fun σ hσ ↦ (Icc_self c ▸ hσ) ▸ hc)
  let I_η : ℝ := ∫ t : ℝ, Real.exp (-η * |t|)
  have hI_pos : 0 < I_η := by
    rw [integral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
      (integrable_exp_neg_mul_abs_local hη)]
    have hsupp : Function.support (fun t : ℝ ↦ Real.exp (-η * |t|)) = univ := by
      ext t; simp [(Real.exp_pos _).ne']
    rw [hsupp]
    simp
  refine ⟨(2 * Real.pi)⁻¹ * M * I_η, by positivity, fun z hz harg ↦ ?_⟩
  simp only [holomorphicHatIFunction_apply, MeasureTheory.holomorphicMellinInv_apply,
    norm_smul, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hint_le :
      ‖∫ t : ℝ, Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) *
        hatIKernel P (-((c : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      M * ‖z‖ ^ (-c) * I_η := by
    calc ‖∫ t : ℝ, Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) *
            hatIKernel P (-((c : ℂ) + (t : ℂ) * Complex.I))‖
        ≤ ∫ t : ℝ, ‖Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) *
            hatIKernel P (-((c : ℂ) + (t : ℂ) * Complex.I))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (M * ‖z‖ ^ (-c)) * Real.exp (-η * |t|) := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            ((integrable_exp_neg_mul_abs_local hη).const_mul (M * ‖z‖ ^ (-c)))
            (.of_forall fun t ↦ ?_)
          dsimp only
          rw [norm_mul, norm_exp_neg_vertical_mul_log hz c t]
          have harg_t : t * z.arg ≤ θ₀ * |t| := by
            calc t * z.arg ≤ |t * z.arg| := le_abs_self _
              _ = |z.arg| * |t| := by rw [abs_mul, mul_comm]
              _ ≤ θ₀ * |t| := mul_le_mul_of_nonneg_right harg (abs_nonneg t)
          calc ‖z‖ ^ (-c) * Real.exp (t * z.arg) *
                ‖hatIKernel P (-((c : ℂ) + (t : ℂ) * Complex.I))‖
              ≤ (‖z‖ ^ (-c) * Real.exp (θ₀ * |t|)) * (M * Real.exp (-θ₁ * |t|)) :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg_t) (by positivity))
                  (hM c (left_mem_Icc.mpr le_rfl) t) (norm_nonneg _) (by positivity)
            _ = (M * ‖z‖ ^ (-c)) * (Real.exp (θ₀ * |t|) * Real.exp (-θ₁ * |t|)) := by ring
            _ = (M * ‖z‖ ^ (-c)) * Real.exp (-η * |t|) := by
                rw [← Real.exp_add]; congr 2; dsimp only [η]; ring
      _ = M * ‖z‖ ^ (-c) * I_η := MeasureTheory.integral_const_mul _ _
  calc (2 * Real.pi)⁻¹ *
        ‖∫ t : ℝ, Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * Complex.log z) *
          hatIKernel P (-((c : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ (2 * Real.pi)⁻¹ * (M * ‖z‖ ^ (-c) * I_η) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ((2 * Real.pi)⁻¹ * M * I_η) * ‖z‖ ^ (-c) := by ring

/-- Positive real-axis power bound `‖hatIFunction P c x‖ ≤ C * x ^ (-c)` for every valid abscissa
`c` (`main.tex:94–96`). -/
theorem norm_hatIFunction_le_rpow {p q m n : ℕ} {P : RathieParams p q m n}
    (hP : P.IsHatI) (hdelta : 0 < P.delta) {c : ℝ} (hc : P.IsValidAbscissa c) :
    ∃ C > 0, ∀ x : ℝ, 0 < x → ‖hatIFunction P c x‖ ≤ C * x ^ (-c) := by
  obtain ⟨C, hC_pos, hC⟩ := norm_holomorphicHatIFunction_le_norm_cpow hP hc (by positivity)
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  rw [← holomorphicHatIFunction_ofReal P c hx]
  have h1 := hC (x : ℂ) (Complex.ofReal_ne_zero.mpr hx.ne')
    (by rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero])
  rwa [Complex.norm_real, Real.norm_of_nonneg hx.le] at h1

/-- Reflection identity $\theta(u) = \theta_{\text{reflect}}(-u)$ for the Mellin--Barnes
Gamma-ratio kernel. -/
theorem hatIKernel_reflect {p q m n : ℕ} (P : RathieParams p q m n) (u : ℂ) :
    hatIKernel P u = hatIKernel P.reflect (-u) := by
  have hu : u = -(-u) := (neg_neg u).symm
  rw [hu, hatIKernel_neg, hatIKernel_neg, neg_neg]
  simp only [RathieParams.reflect_a, RathieParams.reflect_e, RathieParams.reflect_A,
    RathieParams.reflect_b, RathieParams.reflect_f, RathieParams.reflect_B]
  have h1 : ∀ j : Fin q,
      Complex.Gamma (P.b j + (P.f j : ℂ) * (-u)) =
      Complex.Gamma (1 - (1 - P.b j) - (P.f j : ℂ) * u) := fun j ↦ by congr 1; ring
  have h2 : ∀ j : Fin p,
      Complex.Gamma (1 - P.a j - (P.e j : ℂ) * (-u)) =
      Complex.Gamma ((1 - P.a j) + (P.e j : ℂ) * u) := fun j ↦ by congr 1; ring
  have h3 : ∀ j : Fin q,
      gammaPow (P.B j) (1 - P.b j - (P.f j : ℂ) * (-u)) =
      gammaPow (P.B j) ((1 - P.b j) + (P.f j : ℂ) * u) := fun j ↦ by congr 1; ring
  have h4 : ∀ j : Fin p,
      gammaPow (P.A j) (P.a j + (P.e j : ℂ) * (-u)) =
      gammaPow (P.A j) (1 - (1 - P.a j) - (P.e j : ℂ) * u) := fun j ↦ by congr 1; ring
  rw [Finset.prod_congr rfl fun j _ ↦ h1 j,
    Finset.prod_congr rfl fun j _ ↦ h2 j,
    Finset.prod_congr rfl fun j _ ↦ h3 j,
    Finset.prod_congr rfl fun j _ ↦ h4 j,
    mul_comm (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.1 < n), _),
    mul_comm (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ j.1), _)]

/-- Reflection symmetry of the $\hat{I}$-function under $w \mapsto w^{-1}$ ($w > 0$):
$$\hat{I}_{p,q}^{m,n}[w^{-1} \mid P] = \hat{I}_{q,p}^{n,m}[w \mid P.\text{reflect}].$$ -/
theorem hatIFunction_inv {p q m n : ℕ} (P : RathieParams p q m n) (c : ℝ)
    {w : ℝ} (hw : 0 < w) :
    hatIFunction P c w⁻¹ = hatIFunction P.reflect (-c) w := by
  simp only [hatIFunction_apply, mellinInv, real_smul, smul_eq_mul]
  congr 1
  have hfn : (fun t : ℝ ↦
      ((w⁻¹ : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
        hatIKernel P (-((c : ℂ) + (t : ℂ) * Complex.I))) =
      fun t : ℝ ↦
        (fun y : ℝ ↦
          (w : ℂ) ^ (-(((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
            hatIKernel P.reflect (-(((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I))) (-t) := by
    ext t
    dsimp only
    have hpow : ((w⁻¹ : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) =
        (w : ℂ) ^ (-(((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by
      rw [← Real.rpow_neg_one w, ← Complex.cpow_mul_ofReal_nonneg hw.le]
      congr 1
      push_cast
      ring
    have hker : hatIKernel P (-((c : ℂ) + (t : ℂ) * Complex.I)) =
        hatIKernel P.reflect (-(((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) := by
      have hu : -(((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
          (c : ℂ) + (t : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hu, hatIKernel_reflect, neg_neg]
    rw [hpow, hker]
  rw [hfn]
  exact MeasureTheory.integral_neg_eq_self
    (fun y : ℝ ↦ (w : ℂ) ^ (-(((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
      hatIKernel P.reflect (-(((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I))) volume

end SectorialAnalyticityAndAsymptotics

end Papers.arxiv_2407_14554
