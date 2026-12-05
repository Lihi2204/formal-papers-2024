module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18793.SolutionSpaces

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Section 3 Well-Posedness Obstructions and Errata Counterexamples (`arXiv:2406.18793`)

Formal refutations of four overdetermined or unguarded claims in Section 2.2 and Section 3
(`\label{eq47}`–`\label{eq50}`, `\label{305}`–`\label{eq55}`) under standard Lean axioms.

## Main declarations

* `isH4Interval_const_one`, `const_one_h4_no_threeBC_sol`: `u₀ ≡ 1` lies in `H⁴(0, 1)` yet fails
  the homogeneous boundary condition `u(0, 0) = 0`.
* `cubicCompat`, `isH4Interval_cubicCompat`, `isThreeBCCompatible_cubicCompat`,
  `cubic_compat_h4_no_threeBC_sol`: `x(1 - x)²` lies in `H⁴(0, 1)` and satisfies the three-BC
  initial compatibility conditions, yet has no classical 3-BC solution for `α ≡ 0, β ≡ 1`,
  arbitrary `γ : ℝ`, and `0 < χ` because `∂ₓ³ u₀(0) = 6 ≠ 0` violates boundary compatibility of
  `i u_t + γ u_{xx} + i χ u_{xxx} = |u|² u`.
* `eightBC_quarticBubble_impossible`: `quarticBubble` lies in `H⁴(0, 1)` and satisfies all eight
  boundary conditions at `0` and `1` up to order `3`, yet admits no classical 8-BC solution on
  `[0, 1] × [0, T]` for arbitrary `γ : ℝ` and `0 < χ` via an exponential Laplace multiplier proof.
* `eigenbasis_eightBC_ode_vanishes_of_hasDerivWithinAt`, `eigenbasis_eightBC_ode_vanishes`,
  `eigenbasis_eightBC_regularized_eigenvalue_vanishes`: Grönwall uniqueness on `Fin 4 → ℂ` shows
  every `C⁴` solution of a linear fourth-order ODE vanishing to order `3` at `x = 0` is
  identically zero on `[0, 1]`, ruling out a nontrivial 8-BC Hilbert basis.

## Source correspondence

* Section 2.2 (`\label{eq47}`–`\label{eq50}`): `const_one_h4_no_threeBC_sol`,
  `cubic_compat_h4_no_threeBC_sol`, `eightBC_quarticBubble_impossible`.
* Section 3 (`\label{305}`–`\label{eq55}`): `eigenbasis_eightBC_ode_vanishes`,
  `eigenbasis_eightBC_regularized_eigenvalue_vanishes` (refuting the 8-BC `H⁴` existence and
  fourth-order eigenbasis claims in `arXiv:2406.18793v1`; see `README.md#formalization-notes`).
-/

public section
namespace Papers.arxiv_2406_18793

open Filter MeasureTheory Set Topology intervalIntegral

section ThreeBCCompatibilityErrata

/-- Constant datum `1` belongs to `H⁴(0, 1; ℂ)`. -/
theorem isH4Interval_const_one : IsH4Interval (fun _ : ℝ ↦ (1 : ℂ)) :=
  isH4Interval_of_contDiff contDiff_const

/-- Unconditional `H⁴(0, 1)` existence fails for `u₀ ≡ 1` because homogeneous Dirichlet boundary
conditions require `u₀(0) = 0`. -/
theorem const_one_h4_no_threeBC_sol (α β : ℝ → ℝ) (γ χ T : ℝ) (hT : 0 < T) :
    ¬ ∃ u, IsClassicalCylThreeBCSol α β γ χ T (fun _ ↦ 1) u := by
  rintro ⟨u, hu⟩
  obtain ⟨_, _, hinit, hbc⟩ := isClassicalCylThreeBCSol_iff.1 hu
  have h00 : u 0 0 = 1 := hinit 0 (left_mem_Icc.2 zero_le_one)
  have hbc0 : u 0 0 = 0 := ((hasThreeBC_iff.1 hbc) 0 (left_mem_Icc.2 hT.le)).1
  exact one_ne_zero (h00.symm.trans hbc0)

/-- Smooth cubic datum `x ↦ x (1 - x)²` satisfying `IsThreeBCCompatible`. -/
def cubicCompat (x : ℝ) : ℂ := ((x * (1 - x) ^ 2 : ℝ) : ℂ)

theorem cubicCompat_def (x : ℝ) : cubicCompat x = ((x * (1 - x) ^ 2 : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem cubicCompat_apply (x : ℝ) :
    cubicCompat x = ((x * (1 - x) ^ 2 : ℝ) : ℂ) := by rfl

private lemma cubicCompat_eq_poly (x : ℝ) :
    cubicCompat x = (x : ℂ) - 2 * (x : ℂ) ^ 2 + (x : ℂ) ^ 3 := by
  rw [cubicCompat_apply]; push_cast; ring

private lemma cubicCompat_hasDerivAt_chain (x : ℝ) :
    HasDerivAt cubicCompat (1 - 4 * (x : ℂ) + 3 * (x : ℂ) ^ 2) x ∧
      HasDerivAt (fun y : ℝ ↦ 1 - 4 * (y : ℂ) + 3 * (y : ℂ) ^ 2) (-4 + 6 * (x : ℂ)) x ∧
      HasDerivAt (fun y : ℝ ↦ -4 + 6 * (y : ℂ)) 6 x := by
  have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x)).congr_deriv (by simp)
  have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) - 2 * (y : ℂ) ^ 2 + (y : ℂ) ^ 3)
      (1 - 4 * (x : ℂ) + 3 * (x : ℂ) ^ 2) x :=
    ((hx.sub ((hx.pow 2).const_mul (2 : ℂ))).add (hx.pow 3)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ ↦ 1 - 4 * (y : ℂ) + 3 * (y : ℂ) ^ 2) (-4 + 6 * (x : ℂ)) x :=
    (((hasDerivAt_const x (1 : ℂ)).sub (hx.const_mul 4)).add
      ((hx.pow 2).const_mul (3 : ℂ))).congr_deriv (by ring)
  have h3 : HasDerivAt (fun y : ℝ ↦ -4 + 6 * (y : ℂ)) 6 x :=
    ((hasDerivAt_const x (-4 : ℂ)).add (hx.const_mul 6)).congr_deriv (by ring)
  exact ⟨h1.congr_of_eventuallyEq (Filter.Eventually.of_forall cubicCompat_eq_poly), h2, h3⟩

theorem isH4Interval_cubicCompat : IsH4Interval cubicCompat :=
  isH4Interval_of_contDiff ((Complex.ofRealCLM.contDiff.comp
    (contDiff_id.mul ((contDiff_const.sub contDiff_id).pow 2))).of_le le_top)

theorem isThreeBCCompatible_cubicCompat : IsThreeBCCompatible cubicCompat := by
  refine isThreeBCCompatible_iff.2 ⟨by simp, by simp, ?_⟩
  rw [(cubicCompat_hasDerivAt_chain 1).1.deriv]; norm_num

/-- `cubicCompat` belongs to `H⁴(0, 1)` and satisfies `IsThreeBCCompatible`, yet admits no
classical 3-BC solution on `[0, 1] × [0, T]` for `α ≡ 0, β ≡ 1`, arbitrary `γ : ℝ`, and `0 < χ`
because `(i χ u_{xxx} + γ u_{xx})(0, 0) = -4 γ + 6 i χ` has nonzero imaginary part `6 χ`. -/
theorem cubic_compat_h4_no_threeBC_sol (γ χ T : ℝ) (hχ : 0 < χ) (hT : 0 < T) :
    ¬ ∃ u, IsClassicalCylThreeBCSol (fun _ ↦ 0) (fun _ ↦ 1) γ χ T cubicCompat u := by
  rintro ⟨u, hu⟩
  obtain ⟨hru, hpde, hinit, hbc⟩ := isClassicalCylThreeBCSol_iff.1 hu
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hpde00 : hnlsOp (fun _ ↦ 0) (fun _ ↦ 1) γ χ u 0 0 = 0 :=
    hru.hnlsOp_eq_zero_on_Icc hT continuousOn_const continuousOn_const
      (by simp only [deriv_const']; exact continuousOn_const)
      (by simp only [deriv_const']; exact continuousOn_const)
      (fun _ _ ↦ by norm_num) hpde h01 h0T
  have hdt00 : dt u 0 0 = 0 := (hru.dt_zero_and_one_eq_zero hbc hT h0T).1
  have hu00 : u 0 0 = 0 := by rw [hinit 0 h01]; simp
  have hev2_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1,
      (fun y ↦ dxx u y 0) =ᶠ[𝓝 x] fun y ↦ -4 + 6 * (y : ℂ) := fun x hx ↦ by
    have hev0 : (fun y ↦ u y 0) =ᶠ[𝓝 x] cubicCompat :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun y hy ↦ hinit y (Ioo_subset_Icc_self hy)
    have hev1 : (fun y ↦ dx u y 0) =ᶠ[𝓝 x] fun y ↦ 1 - 4 * (y : ℂ) + 3 * (y : ℂ) ^ 2 :=
      (eventually_eventually_nhds.2 hev0).mono fun y hy ↦ by
        have hy' : (fun z ↦ u z 0) =ᶠ[𝓝 y] cubicCompat := hy
        dsimp only; rw [dx_apply, hy'.deriv_eq, (cubicCompat_hasDerivAt_chain y).1.deriv]
    exact (eventually_eventually_nhds.2 hev1).mono fun y hy ↦ by
      have hy' : (fun z ↦ dx u z 0) =ᶠ[𝓝 y] fun z ↦ 1 - 4 * (z : ℂ) + 3 * (z : ℂ) ^ 2 := hy
      dsimp only; rw [dxx_eq_deriv_dx, hy'.deriv_eq, (cubicCompat_hasDerivAt_chain y).2.1.deriv]
  have hdxx_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, dxx u x 0 = -4 + 6 * (x : ℂ) :=
    fun x hx ↦ (hev2_Ioo x hx).eq_of_nhds
  have hdxxx_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, dxxx u x 0 = 6 := fun x hx ↦ by
    rw [dxxx_eq_deriv_dxx, (hev2_Ioo x hx).deriv_eq, (cubicCompat_hasDerivAt_chain x).2.2.deriv]
  have hdxx00 : dxx u 0 0 = -4 := by
    have hcont : ContinuousOn (fun x : ℝ ↦ (-4 : ℂ) + 6 * (x : ℂ)) (Icc 0 1) :=
      continuousOn_const.add (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
    have heq := EqOn.of_subset_closure hdxx_Ioo (hru.continuousOn_dxx_x h0T) hcont
      Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one]) h01
    simpa using heq
  have hdxxx00 : dxxx u 0 0 = 6 := EqOn.of_subset_closure hdxxx_Ioo
    (hru.continuousOn_dxxx_x h0T) continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one]) h01
  have hB0 : coeffB (fun _ ↦ 0) (fun _ ↦ 1) 0 = 1 := by simp [coeffB_apply, widthInv_apply]
  have hC0 : coeffC (fun _ ↦ 0) (fun _ ↦ 1) 0 = 1 := by simp [coeffC_apply, widthInv_apply]
  have hI0 : coeffI (fun _ ↦ 0) (fun _ ↦ 1) 0 0 = 0 := by simp [coeffI_apply, coeffL_apply]
  rw [hnlsOp_apply, hdt00, hu00, hdxx00, hdxxx00, hB0, hC0, hI0] at hpde00
  have him := congrArg Complex.im hpde00
  simp only [mul_zero, zero_mul, add_zero, zero_add, sub_zero, Complex.ofReal_one, mul_one,
    Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im] at him
  norm_num at him; linarith

end ThreeBCCompatibilityErrata

section EightBCImpossibleErratum

private lemma norm_le_of_iteratedDeriv_three_zero_right {f : ℝ → ℂ} {M : ℝ} (hM_nn : 0 ≤ M)
    (hf1 : ContinuousOn (deriv f) (Icc 0 1)) (hf2 : ContinuousOn (iteratedDeriv 2 f) (Icc 0 1))
    (hf3 : ContinuousOn (iteratedDeriv 3 f) (Icc 0 1))
    (hd : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt f (deriv f y) y ∧
      HasDerivAt (deriv f) (iteratedDeriv 2 f y) y ∧
      HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f y) y)
    (hb0 : f 1 = 0) (hb1 : deriv f 1 = 0) (hb2 : iteratedDeriv 2 f 1 = 0)
    (hM : ∀ y ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv 3 f y‖ ≤ M) :
    ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ M * (1 - x) ^ 3 := by
  have hsub : ∀ x ∈ Icc (0 : ℝ) 1, Icc x 1 ⊆ Icc 0 1 := fun x hx y hy ↦ ⟨hx.1.trans hy.1, hy.2⟩
  have h2 : ∀ x ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv 2 f x‖ ≤ M * (1 - x) := fun x hx ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := iteratedDeriv 2 f)
      (f' := iteratedDeriv 3 f) (a := x) (b := 1)
      (fun y hy ↦ (hd y (hsub x hx (uIcc_of_le hx.2 ▸ hy))).2.2)
      ((hf3.mono (hsub x hx)).intervalIntegrable_of_Icc hx.2)
    rw [hb2, zero_sub] at hftc
    rw [show ‖iteratedDeriv 2 f x‖ = ‖∫ y in x..1, iteratedDeriv 3 f y‖ by rw [hftc, norm_neg]]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun y hy ↦ ?_).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.2 hx.2)])
    rw [uIoc_of_le hx.2] at hy; exact hM y (hsub x hx (Ioc_subset_Icc_self hy))
  have h1 : ∀ x ∈ Icc (0 : ℝ) 1, ‖deriv f x‖ ≤ M * (1 - x) ^ 2 := fun x hx ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := deriv f)
      (f' := iteratedDeriv 2 f) (a := x) (b := 1)
      (fun y hy ↦ (hd y (hsub x hx (uIcc_of_le hx.2 ▸ hy))).2.1)
      ((hf2.mono (hsub x hx)).intervalIntegrable_of_Icc hx.2)
    rw [hb1, zero_sub] at hftc
    rw [show ‖deriv f x‖ = ‖∫ y in x..1, iteratedDeriv 2 f y‖ by rw [hftc, norm_neg]]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * (1 - x))
      fun y hy ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.2 hx.2)]; ring)
    rw [uIoc_of_le hx.2] at hy
    exact (h2 y (hsub x hx (Ioc_subset_Icc_self hy))).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hy.1.le 1) hM_nn)
  intro x hx
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := deriv f)
    (a := x) (b := 1) (fun y hy ↦ (hd y (hsub x hx (uIcc_of_le hx.2 ▸ hy))).1)
    ((hf1.mono (hsub x hx)).intervalIntegrable_of_Icc hx.2)
  rw [hb0, zero_sub] at hftc
  rw [show ‖f x‖ = ‖∫ y in x..1, deriv f y‖ by rw [hftc, norm_neg]]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * (1 - x) ^ 2)
    fun y hy ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.2 hx.2)]; ring)
  rw [uIoc_of_le hx.2] at hy
  exact (h1 y (hsub x hx (Ioc_subset_Icc_self hy))).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.2 hy.2) (sub_le_sub_left hy.1.le 1) 2) hM_nn)

private lemma integral_exp_neg_mul_le {a T : ℝ} (ha : 0 < a) :
    (∫ t in (0 : ℝ)..T, Real.exp (-a * t)) ≤ a⁻¹ := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ -(a⁻¹) * Real.exp (-a * s)) (Real.exp (-a * t)) t := fun t _ ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-a * s)) (-a * Real.exp (-a * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-a)).exp
    refine (hexp.const_mul (-(a⁻¹))).congr_deriv ?_; field_simp [ha.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
  simp only [mul_zero, Real.exp_zero, mul_one]; nlinarith [Real.exp_pos (-a * T), inv_pos.2 ha]

private lemma continuousOn_laplaceTest {g : ℝ → ℝ → ℂ} {μ T : ℝ} (hT : 0 ≤ T)
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 1 ×ˢ Icc 0 T)) :
    ContinuousOn (fun s ↦ ∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * g x s) (Icc 0 T) := by
  let cx : ℝ → Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
  let ct : ℝ → Icc (0 : ℝ) T := Set.projIcc 0 T hT
  have hgc : Continuous fun p : ↥(Icc (0 : ℝ) 1 ×ˢ Icc 0 T) ↦ Function.uncurry g p.1 :=
    continuousOn_iff_continuous_domRestrict.1 hg
  let pair : ℝ × ℝ → ↥(Icc (0 : ℝ) 1 ×ˢ Icc 0 T) :=
    fun p ↦ ⟨((cx p.1).1, (ct p.2).1), ⟨(cx p.1).2, (ct p.2).2⟩⟩
  have hpair : Continuous pair := Continuous.subtype_mk
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))) _
  have hc : Continuous (Function.uncurry fun s x ↦
      ((Real.exp (μ * (cx x : ℝ)) : ℝ) : ℂ) * Function.uncurry g (pair (x, s)).1) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst))))).mul
      (hgc.comp hpair)).comp (continuous_snd.prodMk continuous_fst)
  refine (continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 1).continuousOn.congr fun s hs ↦ ?_
  dsimp only; refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp [pair, cx, ct, Set.projIcc_of_mem zero_le_one hx, Set.projIcc_of_mem hT hs,
    Function.uncurry_apply_pair]

private lemma hasDerivAt_laplaceTest {u : ℝ → ℝ → ℂ} {μ T s : ℝ} (hru : IsClassicalReg u T)
    (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun τ ↦ ∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * u x τ)
      (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * dt u x s) s := by
  have hab : Icc (s / 2) ((s + T) / 2) ⊆ Icc 0 T := fun τ hτ ↦
    ⟨by linarith [hs.1, hτ.1], by linarith [hs.2, hτ.2]⟩
  have hnhds := Icc_mem_nhds (show s / 2 < s by linarith [hs.1])
    (show s < (s + T) / 2 by linarith [hs.2])
  set μv := volume.restrict (Ioc (0 : ℝ) 1)
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (s / 2) ((s + T) / 2)
  set F : ℝ → ℝ → ℂ := fun τ x ↦ ((Real.exp (μ * x) : ℝ) : ℂ) * u x τ
  set F' : ℝ → ℝ → ℂ := fun τ x ↦ ((Real.exp (μ * x) : ℝ) : ℂ) * dt u x τ
  have he : Continuous fun x : ℝ ↦ ((Real.exp (μ * x) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.2 p.1) K :=
    (he.comp continuous_fst).continuousOn.mul
      ((isClassicalReg_iff.1 hru).2.2.2.2.1.mono (prod_mono Subset.rfl hab))
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hG_cont.norm).bddAbove
  have hF_cont : ∀ τ ∈ Icc 0 T, ContinuousOn (F τ) (Icc 0 1) :=
    fun τ hτ ↦ he.continuousOn.mul (hru.continuousOn_u_x hτ)
  have hF'_cont : ContinuousOn (F' s) (Icc 0 1) :=
    he.continuousOn.mul (hru.continuousOn_dt_x (Ioo_subset_Icc_self hs))
  simpa only [intervalIntegral.integral_of_le zero_le_one, μv, F, F'] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
      (Filter.mem_of_superset hnhds fun τ hτ ↦ ((hF_cont τ (hab hτ)).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        ((hF_cont s (Ioo_subset_Icc_self hs)).intervalIntegrable_of_Icc zero_le_one))
      ((hF'_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx τ hτ ↦
        hM (mem_image_of_mem _ (show (x, τ) ∈ K from ⟨Ioc_subset_Icc_self hx, hτ⟩)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 intervalIntegrable_const)
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx τ hτ ↦
        ((isClassicalReg_iff.1 hru).2.2.2.2.2.2 x (Ioc_subset_Icc_self hx) τ
          (hab hτ)).const_mul _)).2

private lemma integral_exp_mul_dxxx_eq {u : ℝ → ℝ → ℂ} {μ T s : ℝ} (hru : IsClassicalReg u T)
    (hbc : HasEightBC u T) (hs : s ∈ Icc 0 T) :
    (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * dxxx u x s) =
      -((μ : ℂ) ^ 3) * (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * u x s) := by
  let G : ℝ → ℂ := fun x ↦ ((Real.exp (μ * x) : ℝ) : ℂ) *
    (dxx u x s - (μ : ℂ) * dx u x s + (μ : ℂ) ^ 2 * u x s)
  have hG : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt G
      (((Real.exp (μ * x) : ℝ) : ℂ) * (dxxx u x s + (μ : ℂ) ^ 3 * u x s)) x := fun x _ ↦ by
    have hr : HasDerivAt (fun y : ℝ ↦ Real.exp (μ * y)) (μ * Real.exp (μ * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul μ).exp
    have he : HasDerivAt (fun y : ℝ ↦ ((Real.exp (μ * y) : ℝ) : ℂ))
        ((μ : ℂ) * ((Real.exp (μ * x) : ℝ) : ℂ)) x :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr).congr_deriv (by simp)
    obtain ⟨hd0, hd1, hd2⟩ := (isClassicalReg_iff.1 hru).2.2.2.2.2.1 s hs x
    exact (he.mul ((hd2.sub (hd1.const_mul (μ : ℂ))).add
      (hd0.const_mul ((μ : ℂ) ^ 2)))).congr_deriv
      (by dsimp only [Pi.sub_apply, Pi.add_apply]; ring)
  have hec : ContinuousOn (fun x : ℝ ↦ ((Real.exp (μ * x) : ℝ) : ℂ)) (Icc 0 1) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hi3 : IntervalIntegrable (fun x ↦ ((Real.exp (μ * x) : ℝ) : ℂ) * dxxx u x s)
      volume 0 1 := (hec.mul (hru.continuousOn_dxxx_x hs)).intervalIntegrable_of_Icc zero_le_one
  have hi0 : IntervalIntegrable (fun x ↦ ((Real.exp (μ * x) : ℝ) : ℂ) * u x s)
      volume 0 1 := (hec.mul (hru.continuousOn_u_x hs)).intervalIntegrable_of_Icc zero_le_one
  have hi_sum : IntervalIntegrable (fun x ↦ ((Real.exp (μ * x) : ℝ) : ℂ) *
      (dxxx u x s + (μ : ℂ) ^ 3 * u x s)) volume 0 1 :=
    (hec.mul ((hru.continuousOn_dxxx_x hs).add (continuousOn_const.mul
      (hru.continuousOn_u_x hs)))).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hi_sum
  obtain ⟨h00, h01, h02, _, h10, h11, h12, _⟩ := (hasEightBC_iff.1 hbc) s hs
  have hG1 : G 1 = 0 := by dsimp [G]; rw [h10, h11, h12]; ring
  have hG0 : G 0 = 0 := by dsimp [G]; rw [h00, h01, h02]; ring
  rw [hG1, hG0, sub_zero] at hftc
  have hsplit : (∫ x in (0 : ℝ)..1,
      ((Real.exp (μ * x) : ℝ) : ℂ) * (dxxx u x s + (μ : ℂ) ^ 3 * u x s)) =
      (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * dxxx u x s) +
        (μ : ℂ) ^ 3 * (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * u x s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi3
      (hi0.const_mul ((μ : ℂ) ^ 3))]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hsplit] at hftc; linear_combination hftc

private lemma integral_exp_mul_dxx_eq {u : ℝ → ℝ → ℂ} {μ T s : ℝ} (hru : IsClassicalReg u T)
    (hbc : HasEightBC u T) (hs : s ∈ Icc 0 T) :
    (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * dxx u x s) =
      (μ : ℂ) ^ 2 * (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * u x s) := by
  let G : ℝ → ℂ := fun x ↦ ((Real.exp (μ * x) : ℝ) : ℂ) * (dx u x s - (μ : ℂ) * u x s)
  have hG : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt G
      (((Real.exp (μ * x) : ℝ) : ℂ) * (dxx u x s - (μ : ℂ) ^ 2 * u x s)) x := fun x _ ↦ by
    have hr : HasDerivAt (fun y : ℝ ↦ Real.exp (μ * y)) (μ * Real.exp (μ * x)) x := by
      simpa [mul_comm] using ((hasDerivAt_id' x).const_mul μ).exp
    have he : HasDerivAt (fun y : ℝ ↦ ((Real.exp (μ * y) : ℝ) : ℂ))
        ((μ : ℂ) * ((Real.exp (μ * x) : ℝ) : ℂ)) x :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr).congr_deriv (by simp)
    obtain ⟨hd0, hd1, _⟩ := (isClassicalReg_iff.1 hru).2.2.2.2.2.1 s hs x
    exact (he.mul (hd1.sub (hd0.const_mul (μ : ℂ)))).congr_deriv
      (by dsimp only [Pi.sub_apply]; ring)
  have hec : ContinuousOn (fun x : ℝ ↦ ((Real.exp (μ * x) : ℝ) : ℂ)) (Icc 0 1) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hi2 : IntervalIntegrable (fun x ↦ ((Real.exp (μ * x) : ℝ) : ℂ) * dxx u x s)
      volume 0 1 := (hec.mul (hru.continuousOn_dxx_x hs)).intervalIntegrable_of_Icc zero_le_one
  have hi0 : IntervalIntegrable (fun x ↦ ((Real.exp (μ * x) : ℝ) : ℂ) * u x s)
      volume 0 1 := (hec.mul (hru.continuousOn_u_x hs)).intervalIntegrable_of_Icc zero_le_one
  have hi_sub : IntervalIntegrable (fun x ↦ ((Real.exp (μ * x) : ℝ) : ℂ) *
      (dxx u x s - (μ : ℂ) ^ 2 * u x s)) volume 0 1 :=
    (hec.mul ((hru.continuousOn_dxx_x hs).sub (continuousOn_const.mul
      (hru.continuousOn_u_x hs)))).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hi_sub
  obtain ⟨h00, h01, _, _, h10, h11, _, _⟩ := (hasEightBC_iff.1 hbc) s hs
  have hG1 : G 1 = 0 := by dsimp [G]; rw [h10, h11]; ring
  have hG0 : G 0 = 0 := by dsimp [G]; rw [h00, h01]; ring
  rw [hG1, hG0, sub_zero] at hftc
  have hsplit : (∫ x in (0 : ℝ)..1,
      ((Real.exp (μ * x) : ℝ) : ℂ) * (dxx u x s - (μ : ℂ) ^ 2 * u x s)) =
      (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * dxx u x s) -
        (μ : ℂ) ^ 2 * (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * u x s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi2
      (hi0.const_mul ((μ : ℂ) ^ 2))]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hsplit] at hftc; linear_combination hftc

private lemma quarticBubble_laplace_lower_bound {μ : ℝ} (hμ : 2 ≤ μ) :
    Real.exp (-1) / 512 * Real.exp μ / μ ^ 5 ≤
      ‖∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * quarticBubble x‖ := by
  have heq : (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * quarticBubble x) =
      ((∫ x in (0 : ℝ)..1, Real.exp (μ * x) * (x ^ 4 * (1 - x) ^ 4) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      simp [quarticBubble_apply, Complex.ofReal_mul]
  rw [heq, Complex.norm_real, Real.norm_eq_abs]
  let f : ℝ → ℝ := fun x ↦ Real.exp (μ * x) * (x ^ 4 * (1 - x) ^ 4)
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_id.pow 4).mul ((continuous_const.sub continuous_id).pow 4))
  have hint : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v ↦ hf_cont.intervalIntegrable u v
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by dsimp [f]; positivity
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ hf_nn x)]
  let a : ℝ := 1 - 1 / μ; let b : ℝ := 1 - 1 / (2 * μ); have hμ_pos : 0 < μ := by linarith
  have ha0 : 0 ≤ a := sub_nonneg.2 (div_le_one_of_le₀ (by linarith) hμ_pos.le)
  have hab : a ≤ b := by dsimp [a, b]; gcongr; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith [show 0 ≤ 1 / (2 * μ) by positivity]
  have hsplit : (∫ x in (0 : ℝ)..1, f x) =
      (∫ x in (0 : ℝ)..a, f x) + (∫ x in a..b, f x) + (∫ x in b..1, f x) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint 0 b) (hint b 1)
    linarith
  have hi1 : 0 ≤ ∫ x in (0 : ℝ)..a, f x := intervalIntegral.integral_nonneg ha0 fun x _ ↦ hf_nn x
  have hi3 : 0 ≤ ∫ x in b..1, f x := intervalIntegral.integral_nonneg hb1 fun x _ ↦ hf_nn x
  let c : ℝ := Real.exp (-1) / 256 * Real.exp μ / μ ^ 4
  have hmid : (1 / (2 * μ)) * c ≤ ∫ x in a..b, f x := by
    rw [show (1 / (2 * μ)) * c = ∫ _ in a..b, c by
      rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1; dsimp [a, b]; ring]
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const (hint a b) fun x hx ↦ ?_
    have hx_half : 1 / 2 ≤ x := by linarith [hx.1, one_div_le_one_div_of_le zero_lt_two hμ]
    have hx_sub : 1 / (2 * μ) ≤ 1 - x := by dsimp [b] at hx; linarith [hx.2]
    have hexp : Real.exp (-1) * Real.exp μ ≤ Real.exp (μ * x) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hx.1 hμ_pos.le
      rw [mul_sub, mul_one, mul_one_div_cancel hμ_pos.ne'] at this; linarith
    have hx4 : (1 / 16 : ℝ) ≤ x ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hx_half 4; linarith
    have h1x4 : 1 / (16 * μ ^ 4) ≤ (1 - x) ^ 4 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (2 * μ)) hx_sub 4
      linarith [show (1 / (2 * μ)) ^ 4 = 1 / (16 * μ ^ 4) by ring]
    calc c = (Real.exp (-1) * Real.exp μ) * ((1 / 16) * (1 / (16 * μ ^ 4))) := by dsimp [c]; ring
      _ ≤ Real.exp (μ * x) * (x ^ 4 * (1 - x) ^ 4) :=
          mul_le_mul hexp (mul_le_mul hx4 h1x4 (by positivity) (by positivity))
            (by positivity) (Real.exp_pos _).le
  calc Real.exp (-1) / 512 * Real.exp μ / μ ^ 5
      = (1 / (2 * μ)) * c := by dsimp [c]; ring
    _ ≤ ∫ x in a..b, f x := hmid
    _ ≤ ∫ x in (0 : ℝ)..1, f x := by linarith

/-- Overdetermined eight-BC initial-boundary value problem fails for `quarticBubble` for
`α ≡ 0, β ≡ 1`, arbitrary `γ : ℝ`, and `0 < χ`, even though `quarticBubble ∈ H⁴(0, 1)` and
vanishes to order `3` at both endpoints (`Section 2.2`–`3`). -/
theorem eightBC_quarticBubble_impossible (γ χ T : ℝ) (hχ : 0 < χ) (hT : 0 < T) :
    ¬ ∃ u, IsClassicalCylEightBCSol (fun _ ↦ 0) (fun _ ↦ 1) γ χ T quarticBubble u := by
  rintro ⟨u, hu⟩
  obtain ⟨hru, hpde, hinit, hbc⟩ := isClassicalCylEightBCSol_iff.1 hu
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc 0 T).Nonempty :=
    ⟨(0, 0), ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 hT.le⟩⟩
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne
    (isClassicalReg_iff.1 hru).1.norm
  obtain ⟨p₃, _, hp₃⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne
    (isClassicalReg_iff.1 hru).2.2.2.1.norm
  let M₀ : ℝ := ‖u p₀.1 p₀.2‖; let M₃ : ℝ := ‖dxxx u p₃.1 p₃.2‖
  have hM₀ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T, ‖u x s‖ ≤ M₀ := fun x hx s hs ↦ by
    have hp := hp₀ (show (x, s) ∈ Icc 0 1 ×ˢ Icc 0 T from ⟨hx, hs⟩)
    dsimp only [Function.uncurry] at hp; exact hp
  have hM₃ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T, ‖dxxx u x s‖ ≤ M₃ := fun x hx s hs ↦ by
    have hp := hp₃ (show (x, s) ∈ Icc 0 1 ×ˢ Icc 0 T from ⟨hx, hs⟩)
    dsimp only [Function.uncurry] at hp; exact hp
  have hu_taylor : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T, ‖u x s‖ ≤ M₃ * (1 - x) ^ 3 :=
    fun x hx s hs ↦ by
      obtain ⟨_, _, _, _, h10, h11, h12, _⟩ := (hasEightBC_iff.1 hbc) s hs
      let f : ℝ → ℂ := fun y ↦ u y s
      have hdf : deriv f = fun y ↦ dx u y s := funext fun y ↦ (dx_apply u y s).symm
      have hd2f : iteratedDeriv 2 f = fun y ↦ dxx u y s :=
        funext fun y ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, hdf, ← dxx_eq_deriv_dx]
      have hd3f : iteratedDeriv 3 f = fun y ↦ dxxx u y s :=
        funext fun y ↦ by rw [iteratedDeriv_succ, hd2f, ← dxxx_eq_deriv_dxx]
      exact norm_le_of_iteratedDeriv_three_zero_right (norm_nonneg _)
        (by rw [hdf]; exact hru.continuousOn_dx_x hs)
        (by rw [hd2f]; exact hru.continuousOn_dxx_x hs)
        (by rw [hd3f]; exact hru.continuousOn_dxxx_x hs)
        (fun y _ ↦ by
          obtain ⟨d0, d1, d2⟩ := (isClassicalReg_iff.1 hru).2.2.2.2.2.1 s hs y
          rw [hdf, hd2f, hd3f]; exact ⟨d0, d1, d2⟩)
        h10 (by rw [hdf]; exact h11) (by rw [hd2f]; exact h12)
        (fun y hy ↦ by rw [hd3f]; exact hM₃ y hy s hs) x hx
  have hpde_Icc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 T,
      dt u x s + (χ : ℂ) * dxxx u x s - Complex.I * (γ : ℂ) * dxx u x s =
        -Complex.I * ((‖u x s‖ ^ 2 : ℝ) : ℂ) * u x s := fun x hx s hs ↦ by
    have h0 := hru.hnlsOp_eq_zero_on_Icc hT continuousOn_const continuousOn_const
      (by simp only [deriv_const']; exact continuousOn_const)
      (by simp only [deriv_const']; exact continuousOn_const)
      (fun _ _ ↦ by norm_num) hpde hx hs
    have hB : coeffB (fun _ ↦ 0) (fun _ ↦ 1) s = 1 := by simp [coeffB_apply, widthInv_apply]
    have hC : coeffC (fun _ ↦ 0) (fun _ ↦ 1) s = 1 := by simp [coeffC_apply, widthInv_apply]
    have hI : coeffI (fun _ ↦ 0) (fun _ ↦ 1) x s = 0 := by simp [coeffI_apply, coeffL_apply]
    rw [hnlsOp_apply, hB, hC, hI, Complex.ofReal_one] at h0
    linear_combination -Complex.I * h0 + (dt u x s + (χ : ℂ) * dxxx u x s) * Complex.I_sq
  let C_tot : ℝ := 2 * M₀ / (χ ^ 2 * T ^ 2) + M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / χ
  have h_key : ∀ μ : ℝ, 2 ≤ μ → Real.exp (-1) / 512 ≤ C_tot / μ := fun μ hμ ↦ by
    have hμ_pos : 0 < μ := by linarith
    let F : ℝ → ℂ := fun s ↦ ∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * u x s
    let N : ℝ → ℂ := fun s ↦ ∫ x in (0 : ℝ)..1,
      ((Real.exp (μ * x) : ℝ) : ℂ) * (-Complex.I * ((‖u x s‖ ^ 2 : ℝ) : ℂ) * u x s)
    have hFc : ContinuousOn F (Icc 0 T) :=
      continuousOn_laplaceTest hT.le (isClassicalReg_iff.1 hru).1
    have hNc : ContinuousOn N (Icc 0 T) := continuousOn_laplaceTest hT.le
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
        ((isClassicalReg_iff.1 hru).1.norm.pow 2))).mul (isClassicalReg_iff.1 hru).1)
    let cμ : ℂ := ((χ * μ ^ 3 : ℝ) : ℂ) + Complex.I * ((γ * μ ^ 2 : ℝ) : ℂ)
    have hFd : ∀ s ∈ Ioo 0 T, HasDerivAt F (cμ * F s + N s) s := fun s hs ↦ by
      have hs' := Ioo_subset_Icc_self hs
      have hec : ContinuousOn (fun x : ℝ ↦ ((Real.exp (μ * x) : ℝ) : ℂ)) (Icc 0 1) :=
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).continuousOn
      have hi_dt : IntervalIntegrable (fun x ↦ ((Real.exp (μ * x) : ℝ) : ℂ) * dt u x s)
          volume 0 1 :=
        (hec.mul (hru.continuousOn_dt_x hs')).intervalIntegrable_of_Icc zero_le_one
      have hi_dxxx : IntervalIntegrable
          (fun x ↦ ((Real.exp (μ * x) : ℝ) : ℂ) * ((χ : ℂ) * dxxx u x s)) volume 0 1 :=
        (hec.mul (continuousOn_const.mul (hru.continuousOn_dxxx_x hs'))).intervalIntegrable_of_Icc
          zero_le_one
      have hi_dxx : IntervalIntegrable
          (fun x ↦ ((Real.exp (μ * x) : ℝ) : ℂ) * (Complex.I * (γ : ℂ) * dxx u x s))
          volume 0 1 :=
        (hec.mul (continuousOn_const.mul (hru.continuousOn_dxx_x hs'))).intervalIntegrable_of_Icc
          zero_le_one
      have hsum : (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * dt u x s) +
          (χ : ℂ) * (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * dxxx u x s) -
          Complex.I * (γ : ℂ) * (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * dxx u x s) =
          N s := by
        have h1 : (χ : ℂ) * (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * dxxx u x s) =
            ∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * ((χ : ℂ) * dxxx u x s) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun x _ ↦ by ring
        have h2 : Complex.I * (γ : ℂ) *
              (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * dxx u x s) =
            ∫ x in (0 : ℝ)..1,
              ((Real.exp (μ * x) : ℝ) : ℂ) * (Complex.I * (γ : ℂ) * dxx u x s) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun x _ ↦ by ring
        rw [h1, h2, ← intervalIntegral.integral_add hi_dt hi_dxxx,
          ← intervalIntegral.integral_sub (hi_dt.add hi_dxxx) hi_dxx]
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le zero_le_one] at hx
        have hp := hpde_Icc x hx s hs'
        calc ((Real.exp (μ * x) : ℝ) : ℂ) * dt u x s +
              ((Real.exp (μ * x) : ℝ) : ℂ) * ((χ : ℂ) * dxxx u x s) -
              ((Real.exp (μ * x) : ℝ) : ℂ) * (Complex.I * (γ : ℂ) * dxx u x s)
            = ((Real.exp (μ * x) : ℝ) : ℂ) *
                (dt u x s + (χ : ℂ) * dxxx u x s - Complex.I * (γ : ℂ) * dxx u x s) := by ring
          _ = ((Real.exp (μ * x) : ℝ) : ℂ) * (-Complex.I * ((‖u x s‖ ^ 2 : ℝ) : ℂ) * u x s) := by
              rw [hp]
      have hd3 := integral_exp_mul_dxxx_eq (μ := μ) hru hbc hs'
      have hd2 := integral_exp_mul_dxx_eq (μ := μ) hru hbc hs'
      have hval : (∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * dt u x s) =
          cμ * F s + N s := by
        dsimp only [cμ]; simp only [Complex.ofReal_mul, Complex.ofReal_pow]
        linear_combination hsum - (χ : ℂ) * hd3 + Complex.I * (γ : ℂ) * hd2
      exact hval ▸ hasDerivAt_laplaceTest (μ := μ) hru hs
    let φ : ℝ → ℂ := fun s ↦ Complex.exp (-cμ * (s : ℂ))
    have hφ_cont : Continuous φ :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hφ_norm : ∀ s : ℝ, ‖φ s‖ = Real.exp (-(χ * μ ^ 3 * s)) := fun s ↦ by
      dsimp [φ, cμ]; rw [Complex.norm_exp]; congr 1
      simp only [neg_add, Complex.add_re, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    let G : ℝ → ℂ := fun s ↦ φ s * F s
    have hGc : ContinuousOn G (Icc 0 T) := hφ_cont.continuousOn.mul hFc
    have hGd : ∀ s ∈ Ioo 0 T, HasDerivAt G (φ s * N s) s := fun s hs ↦ by
      have hs_c : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 s :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id' s)).congr_deriv (by simp)
      have hexp : HasDerivAt φ (-cμ * φ s) s := by
        have hlin : HasDerivAt (fun τ : ℝ ↦ -cμ * (τ : ℂ)) (-cμ) s :=
          (hs_c.const_mul (-cμ)).congr_deriv (by ring)
        exact ((Complex.hasDerivAt_exp (-cμ * (s : ℂ))).comp s hlin).congr_deriv (by ring)
      exact (hexp.mul (hFd s hs)).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hGc hGd
      ((hφ_cont.continuousOn.mul hNc).intervalIntegrable_of_Icc hT.le)
    have hF0_eq : F 0 = ∫ x in (0 : ℝ)..1, ((Real.exp (μ * x) : ℝ) : ℂ) * quarticBubble x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx; rw [hinit x hx]
    have hF0_rel : F 0 = G T - ∫ s in (0 : ℝ)..T, φ s * N s := by
      have hG0 : G 0 = F 0 := by simp [G, φ]
      rw [hftc, hG0]; ring
    have hFT_bd : ‖F T‖ ≤ M₀ * Real.exp μ := by
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
      have hmono : (∫ x in (0 : ℝ)..1, ‖((Real.exp (μ * x) : ℝ) : ℂ) * u x T‖) ≤
          ∫ _ in (0 : ℝ)..1, M₀ * Real.exp μ := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).continuousOn.mul
              (hru.continuousOn_u_x (right_mem_Icc.2 hT.le))).norm.intervalIntegrable_of_Icc
                zero_le_one) intervalIntegrable_const fun x hx ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
        exact mul_le_mul (hM₀ x hx T (right_mem_Icc.2 hT.le))
          (Real.exp_le_exp.2 (by nlinarith [hx.2, hμ_pos])) (Real.exp_pos _).le (norm_nonneg _)
      simpa using hmono
    have hN_bd : ∀ s ∈ Icc 0 T,
        ‖N s‖ ≤ (M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / μ ^ 10) * Real.exp μ := fun s hs ↦ by
      have h1 : ‖N s‖ ≤ ∫ x in (0 : ℝ)..1, Real.exp (μ * x) * (M₃ ^ 3 * (1 - x) ^ 9) := by
        refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
        have hint1 : IntervalIntegrable (fun x ↦ ‖((Real.exp (μ * x) : ℝ) : ℂ) *
              (-Complex.I * ((‖u x s‖ ^ 2 : ℝ) : ℂ) * u x s)‖) volume 0 1 :=
          (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).continuousOn.mul
              (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
                ((hru.continuousOn_u_x hs).norm.pow 2)) |>.mul
                  (hru.continuousOn_u_x hs))).norm).intervalIntegrable_of_Icc zero_le_one
        have hint2 : IntervalIntegrable (fun x ↦ Real.exp (μ * x) * (M₃ ^ 3 * (1 - x) ^ 9))
            volume 0 1 := ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              (continuous_const.mul
                ((continuous_const.sub continuous_id).pow 9))).intervalIntegrable 0 1
        refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun x hx ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), show ‖u x s‖ ^ 2 * ‖u x s‖ = ‖u x s‖ ^ 3
            by ring]
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
          (hu_taylor x hx s hs) 3).trans_eq (by ring)) (Real.exp_pos _).le
      have h2 : (∫ x in (0 : ℝ)..1, Real.exp (μ * x) * (M₃ ^ 3 * (1 - x) ^ 9)) =
          M₃ ^ 3 * Real.exp μ * ∫ t in (0 : ℝ)..1, Real.exp (-μ * t) * t ^ 9 := by
        rw [← intervalIntegral.integral_const_mul]
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun t ↦ M₃ ^ 3 * Real.exp μ * (Real.exp (-μ * t) * t ^ 9)) (1 : ℝ) (a := 0) (b := 1)
        simp only [sub_zero, sub_self] at hcomp
        rw [← hcomp]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [show μ * x = μ + -μ * (1 - x) by ring, Real.exp_add]; ring
      have h3 : (∫ t in (0 : ℝ)..1, Real.exp (-μ * t) * t ^ 9) ≤
          (Nat.factorial 9 : ℝ) * 2 ^ 10 / μ ^ 10 := by
        have hint_lhs : IntervalIntegrable (fun t ↦ Real.exp (-μ * t) * t ^ 9) volume 0 1 :=
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (continuous_id.pow 9)).intervalIntegrable 0 1
        have hint_rhs : IntervalIntegrable
            (fun t ↦ ((Nat.factorial 9 : ℝ) * 2 ^ 9 / μ ^ 9) * Real.exp (-(μ / 2) * t))
            volume 0 1 := (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).intervalIntegrable 0 1
        have hmono : (∫ t in (0 : ℝ)..1, Real.exp (-μ * t) * t ^ 9) ≤
            ∫ t in (0 : ℝ)..1, ((Nat.factorial 9 : ℝ) * 2 ^ 9 / μ ^ 9) *
              Real.exp (-(μ / 2) * t) := by
          refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun t ht ↦ ?_
          have ht0 : 0 ≤ t := ht.1
          have hpow := Real.pow_div_factorial_le_exp (μ * t / 2) (by positivity) 9
          have h' : (μ * t / 2) ^ 9 ≤ (Nat.factorial 9 : ℝ) * Real.exp (μ * t / 2) :=
            ((div_le_iff₀ (by positivity)).1 hpow).trans_eq (mul_comm _ _)
          have ht9 : t ^ 9 ≤ ((Nat.factorial 9 : ℝ) * 2 ^ 9 / μ ^ 9) * Real.exp (μ * t / 2) := by
            rw [show (μ * t / 2) ^ 9 = (μ ^ 9 / 2 ^ 9) * t ^ 9 by ring] at h'
            calc t ^ 9 = (2 ^ 9 / μ ^ 9) * ((μ ^ 9 / 2 ^ 9) * t ^ 9) := by field_simp [hμ_pos.ne']
              _ ≤ (2 ^ 9 / μ ^ 9) * ((Nat.factorial 9 : ℝ) * Real.exp (μ * t / 2)) :=
                  mul_le_mul_of_nonneg_left h' (by positivity)
              _ = ((Nat.factorial 9 : ℝ) * 2 ^ 9 / μ ^ 9) * Real.exp (μ * t / 2) := by ring
          calc Real.exp (-μ * t) * t ^ 9
              ≤ Real.exp (-μ * t) * (((Nat.factorial 9 : ℝ) * 2 ^ 9 / μ ^ 9) *
                  Real.exp (μ * t / 2)) := mul_le_mul_of_nonneg_left ht9 (Real.exp_pos _).le
            _ = ((Nat.factorial 9 : ℝ) * 2 ^ 9 / μ ^ 9) * Real.exp (-(μ / 2) * t) := by
                rw [mul_left_comm, ← Real.exp_add, show -μ * t + μ * t / 2 = -(μ / 2) * t by ring]
        rw [intervalIntegral.integral_const_mul] at hmono
        calc (∫ t in (0 : ℝ)..1, Real.exp (-μ * t) * t ^ 9)
            ≤ ((Nat.factorial 9 : ℝ) * 2 ^ 9 / μ ^ 9) * (μ / 2)⁻¹ :=
              hmono.trans (mul_le_mul_of_nonneg_left (integral_exp_neg_mul_le (by linarith))
                (by positivity))
          _ = (Nat.factorial 9 : ℝ) * 2 ^ 10 / μ ^ 10 := by field_simp [hμ_pos.ne']
      calc ‖N s‖ ≤ M₃ ^ 3 * Real.exp μ * ∫ t in (0 : ℝ)..1, Real.exp (-μ * t) * t ^ 9 := h2 ▸ h1
        _ ≤ M₃ ^ 3 * Real.exp μ * ((Nat.factorial 9 : ℝ) * 2 ^ 10 / μ ^ 10) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / μ ^ 10) * Real.exp μ := by ring
    have hInt_bd : ‖∫ s in (0 : ℝ)..T, φ s * N s‖ ≤
        (M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / (χ * μ ^ 13)) * Real.exp μ := by
      refine (intervalIntegral.norm_integral_le_integral_norm hT.le).trans ?_
      have hint_lhs : IntervalIntegrable (fun s ↦ ‖φ s * N s‖) volume 0 T :=
        ((hφ_cont.continuousOn.mul hNc).norm).intervalIntegrable_of_Icc hT.le
      have hint_rhs : IntervalIntegrable (fun s ↦ Real.exp (-(χ * μ ^ 3 * s)) *
          ((M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / μ ^ 10) * Real.exp μ)) volume 0 T :=
        ((Real.continuous_exp.comp (continuous_neg.comp
          (continuous_const.mul continuous_id))).mul continuous_const).intervalIntegrable 0 T
      have hmono : (∫ s in (0 : ℝ)..T, ‖φ s * N s‖) ≤
          ∫ s in (0 : ℝ)..T, Real.exp (-(χ * μ ^ 3 * s)) *
            ((M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / μ ^ 10) * Real.exp μ) := by
        refine intervalIntegral.integral_mono_on hT.le hint_lhs hint_rhs fun s hs ↦ ?_
        rw [norm_mul, hφ_norm s]
        exact mul_le_mul_of_nonneg_left (hN_bd s hs) (Real.exp_pos _).le
      rw [intervalIntegral.integral_mul_const] at hmono
      have hle_exp : (∫ s in (0 : ℝ)..T, Real.exp (-(χ * μ ^ 3 * s))) ≤ (χ * μ ^ 3)⁻¹ := by
        simpa only [neg_mul] using
          integral_exp_neg_mul_le (a := χ * μ ^ 3) (T := T) (by positivity)
      calc (∫ s in (0 : ℝ)..T, ‖φ s * N s‖)
          ≤ (χ * μ ^ 3)⁻¹ *
              ((M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / μ ^ 10) * Real.exp μ) :=
            hmono.trans (mul_le_mul_of_nonneg_right hle_exp (by positivity))
        _ = (M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / (χ * μ ^ 13)) * Real.exp μ := by
            field_simp [hχ.ne', hμ_pos.ne']
    have hF0_up : ‖F 0‖ ≤ (M₀ * Real.exp (-(χ * μ ^ 3 * T)) +
        M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / (χ * μ ^ 13)) * Real.exp μ := by
      have htri : ‖F 0‖ ≤ ‖G T‖ + ‖∫ s in (0 : ℝ)..T, φ s * N s‖ := by
        rw [hF0_rel]; exact norm_sub_le _ _
      have hGT : ‖G T‖ ≤ M₀ * Real.exp (-(χ * μ ^ 3 * T)) * Real.exp μ := by
        dsimp [G]; rw [norm_mul, hφ_norm T]
        exact (mul_le_mul_of_nonneg_left hFT_bd (Real.exp_pos _).le).trans_eq (by ring)
      linarith
    have hF0_lo := quarticBubble_laplace_lower_bound hμ
    rw [← hF0_eq] at hF0_lo
    have hcancel : Real.exp (-1) / 512 / μ ^ 5 ≤ M₀ * Real.exp (-(χ * μ ^ 3 * T)) +
        M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / (χ * μ ^ 13) := by
      have hexp_pos : 0 < Real.exp μ := Real.exp_pos _
      nlinarith [hF0_lo.trans hF0_up, show Real.exp (-1) / 512 / μ ^ 5 * Real.exp μ =
        Real.exp (-1) / 512 * Real.exp μ / μ ^ 5 by ring]
    have hmul5 : Real.exp (-1) / 512 ≤ M₀ * μ ^ 5 * Real.exp (-(χ * μ ^ 3 * T)) +
        M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / (χ * μ ^ 8) := by
      calc Real.exp (-1) / 512 = (Real.exp (-1) / 512 / μ ^ 5) * μ ^ 5 := by field_simp [hμ_pos.ne']
        _ ≤ (M₀ * Real.exp (-(χ * μ ^ 3 * T)) +
              M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / (χ * μ ^ 13)) * μ ^ 5 :=
            mul_le_mul_of_nonneg_right hcancel (by positivity)
        _ = M₀ * μ ^ 5 * Real.exp (-(χ * μ ^ 3 * T)) +
              M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / (χ * μ ^ 8) := by
            field_simp [hχ.ne', hμ_pos.ne']
    have htail1 : M₀ * μ ^ 5 * Real.exp (-(χ * μ ^ 3 * T)) ≤ (2 * M₀ / (χ ^ 2 * T ^ 2)) / μ := by
      have hp2 := Real.pow_div_factorial_le_exp (χ * μ ^ 3 * T) (by positivity) 2
      have hexp_inv : Real.exp (-(χ * μ ^ 3 * T)) ≤ 2 / (χ ^ 2 * μ ^ 6 * T ^ 2) := by
        rw [Real.exp_neg]
        calc (Real.exp (χ * μ ^ 3 * T))⁻¹ ≤ ((χ * μ ^ 3 * T) ^ 2 / 2)⁻¹ :=
              inv_anti₀ (by positivity) hp2
          _ = 2 / (χ ^ 2 * μ ^ 6 * T ^ 2) := by ring
      calc M₀ * μ ^ 5 * Real.exp (-(χ * μ ^ 3 * T))
          ≤ M₀ * μ ^ 5 * (2 / (χ ^ 2 * μ ^ 6 * T ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_inv (by positivity)
        _ = (2 * M₀ / (χ ^ 2 * T ^ 2)) / μ := by field_simp [hχ.ne', hμ_pos.ne', hT.ne']
    have htail2 : M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / (χ * μ ^ 8) ≤
        (M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / χ) / μ := by
      have h1pow : (1 : ℝ) ≤ μ ^ 7 := one_le_pow₀ (show (1 : ℝ) ≤ μ by linarith)
      have hle : χ * μ ≤ χ * μ ^ 8 := by
        have : μ ≤ μ ^ 8 := calc μ = μ * 1 := by ring
          _ ≤ μ * μ ^ 7 := mul_le_mul_of_nonneg_left h1pow hμ_pos.le
          _ = μ ^ 8 := by ring
        exact mul_le_mul_of_nonneg_left this hχ.le
      calc M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / (χ * μ ^ 8)
          ≤ M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / (χ * μ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hle
        _ = (M₃ ^ 3 * (Nat.factorial 9 : ℝ) * 2 ^ 10 / χ) / μ := by ring
    exact hmul5.trans (add_le_add htail1 htail2 |>.trans_eq (by dsimp [C_tot]; ring))
  let μ₀ : ℝ := max 2 (512 * Real.exp 1 * (C_tot + 1))
  have h1 := h_key μ₀ (le_max_left _ _)
  have hμ_ge : 512 * Real.exp 1 * (C_tot + 1) ≤ μ₀ := le_max_right _ _
  have hμ_pos : 0 < μ₀ := by linarith [le_max_left 2 (512 * Real.exp 1 * (C_tot + 1))]
  have h2 : C_tot / μ₀ < Real.exp (-1) / 512 := by
    have hmul := mul_le_mul_of_nonneg_right hμ_ge (show 0 ≤ Real.exp (-1) / 512 by positivity)
    have heq : 512 * Real.exp 1 * (C_tot + 1) * (Real.exp (-1) / 512) = C_tot + 1 := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']
    exact (div_lt_iff₀ hμ_pos).2 (by linarith)
  linarith

end EightBCImpossibleErratum

section EigenbasisODEVanishesErratum

/-- Grönwall uniqueness on `[0, 1]` for any `C⁴`-trajectory solving a homogeneous linear
fourth-order ODE with zero Cauchy data at `x = 0`. -/
theorem eigenbasis_eightBC_ode_vanishes_of_hasDerivWithinAt
    {a₀ a₁ a₂ a₃ g₀ g₁ g₂ g₃ : ℝ → ℂ}
    (ha₀ : ContinuousOn a₀ (Icc 0 1)) (ha₁ : ContinuousOn a₁ (Icc 0 1))
    (ha₂ : ContinuousOn a₂ (Icc 0 1)) (ha₃ : ContinuousOn a₃ (Icc 0 1))
    (hg₀ : ContinuousOn g₀ (Icc 0 1)) (hg₁ : ContinuousOn g₁ (Icc 0 1))
    (hg₂ : ContinuousOn g₂ (Icc 0 1)) (hg₃ : ContinuousOn g₃ (Icc 0 1))
    (hd : ∀ x ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt g₀ (g₁ x) (Ici x) x ∧
      HasDerivWithinAt g₁ (g₂ x) (Ici x) x ∧
      HasDerivWithinAt g₂ (g₃ x) (Ici x) x ∧
      HasDerivWithinAt g₃ (-(a₃ x * g₃ x + a₂ x * g₂ x + a₁ x * g₁ x + a₀ x * g₀ x)) (Ici x) x)
    (h0 : g₀ 0 = 0) (h1 : g₁ 0 = 0) (h2 : g₂ 0 = 0) (h3 : g₃ 0 = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, g₀ x = 0 := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn hne ha₀.norm
  obtain ⟨x₁, _, hx₁⟩ := isCompact_Icc.exists_isMaxOn hne ha₁.norm
  obtain ⟨x₂, _, hx₂⟩ := isCompact_Icc.exists_isMaxOn hne ha₂.norm
  obtain ⟨x₃, _, hx₃⟩ := isCompact_Icc.exists_isMaxOn hne ha₃.norm
  let M₀ := ‖a₀ x₀‖; let M₁ := ‖a₁ x₁‖; let M₂ := ‖a₂ x₂‖; let M₃ := ‖a₃ x₃‖
  let K : ℝ := max 1 (M₀ + M₁ + M₂ + M₃)
  have hK1 : 1 ≤ K := le_max_left _ _; have hKM : M₀ + M₁ + M₂ + M₃ ≤ K := le_max_right _ _
  have hK_nn : 0 ≤ K := zero_le_one.trans hK1
  let W : ℝ → Fin 4 → ℂ := fun x i ↦ match i with
    | ⟨0, _⟩ => g₀ x | ⟨1, _⟩ => g₁ x | ⟨2, _⟩ => g₂ x | ⟨3, _⟩ => g₃ x
  let W' : ℝ → Fin 4 → ℂ := fun x i ↦ match i with
    | ⟨0, _⟩ => g₁ x | ⟨1, _⟩ => g₂ x | ⟨2, _⟩ => g₃ x
    | ⟨3, _⟩ => -(a₃ x * g₃ x + a₂ x * g₂ x + a₁ x * g₁ x + a₀ x * g₀ x)
  have hWc : ContinuousOn W (Icc 0 1) := continuousOn_pi.2 fun i ↦ by
    fin_cases i <;> dsimp only [W] <;> assumption
  have hWd : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt W (W' x) (Ici x) x := fun x hx ↦
    hasDerivWithinAt_pi.2 fun i ↦ by
      obtain ⟨d0, d1, d2, d3⟩ := hd x hx
      fin_cases i <;> dsimp only [W, W'] <;> assumption
  have hW0 : W 0 = 0 := by ext i; fin_cases i <;> simp [W, h0, h1, h2, h3]
  have hbd : ∀ x ∈ Ico (0 : ℝ) 1, ‖W' x‖ ≤ K * ‖W x‖ := fun x hx ↦ by
    have hx' := Ico_subset_Icc_self hx
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg _))).2 fun i ↦ ?_
    have h0w : ‖g₀ x‖ ≤ ‖W x‖ := norm_le_pi_norm (W x) 0
    have h1w : ‖g₁ x‖ ≤ ‖W x‖ := norm_le_pi_norm (W x) 1
    have h2w : ‖g₂ x‖ ≤ ‖W x‖ := norm_le_pi_norm (W x) 2
    have h3w : ‖g₃ x‖ ≤ ‖W x‖ := norm_le_pi_norm (W x) 3
    fin_cases i
    · exact h1w.trans (by simpa using mul_le_mul_of_nonneg_right hK1 (norm_nonneg _))
    · exact h2w.trans (by simpa using mul_le_mul_of_nonneg_right hK1 (norm_nonneg _))
    · exact h3w.trans (by simpa using mul_le_mul_of_nonneg_right hK1 (norm_nonneg _))
    · dsimp only [W']; rw [norm_neg]
      have htri : ‖a₃ x * g₃ x + a₂ x * g₂ x + a₁ x * g₁ x + a₀ x * g₀ x‖ ≤
          ‖a₃ x‖ * ‖g₃ x‖ + ‖a₂ x‖ * ‖g₂ x‖ + ‖a₁ x‖ * ‖g₁ x‖ + ‖a₀ x‖ * ‖g₀ x‖ := by
        have h1 := norm_add_le (a₃ x * g₃ x + a₂ x * g₂ x + a₁ x * g₁ x) (a₀ x * g₀ x)
        have h2 := norm_add_le (a₃ x * g₃ x + a₂ x * g₂ x) (a₁ x * g₁ x)
        have h3 := norm_add_le (a₃ x * g₃ x) (a₂ x * g₂ x)
        simp only [norm_mul] at h1 h2 h3
        linarith
      calc ‖a₃ x * g₃ x + a₂ x * g₂ x + a₁ x * g₁ x + a₀ x * g₀ x‖
          ≤ ‖a₃ x‖ * ‖g₃ x‖ + ‖a₂ x‖ * ‖g₂ x‖ + ‖a₁ x‖ * ‖g₁ x‖ + ‖a₀ x‖ * ‖g₀ x‖ := htri
        _ ≤ M₃ * ‖W x‖ + M₂ * ‖W x‖ + M₁ * ‖W x‖ + M₀ * ‖W x‖ :=
            add_le_add (add_le_add (add_le_add
              (mul_le_mul (hx₃ hx') h3w (norm_nonneg _) (norm_nonneg _))
              (mul_le_mul (hx₂ hx') h2w (norm_nonneg _) (norm_nonneg _)))
              (mul_le_mul (hx₁ hx') h1w (norm_nonneg _) (norm_nonneg _)))
              (mul_le_mul (hx₀ hx') h0w (norm_nonneg _) (norm_nonneg _))
        _ = (M₀ + M₁ + M₂ + M₃) * ‖W x‖ := by ring
        _ ≤ K * ‖W x‖ := mul_le_mul_of_nonneg_right hKM (norm_nonneg _)
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hWc hWd hW0 hbd
  intro x hx; exact congrFun (hzero x hx) 0

/-- Any `C⁴` solution of `g'''' + a₃ g''' + a₂ g'' + a₁ g' + a₀ g = 0` on `[0, 1]` satisfying the
four left eight-BC conditions at `x = 0` (`\label{305}`) vanishes identically on `[0, 1]`. -/
theorem eigenbasis_eightBC_ode_vanishes {a₀ a₁ a₂ a₃ g : ℝ → ℂ}
    (ha₀ : ContinuousOn a₀ (Icc 0 1)) (ha₁ : ContinuousOn a₁ (Icc 0 1))
    (ha₂ : ContinuousOn a₂ (Icc 0 1)) (ha₃ : ContinuousOn a₃ (Icc 0 1))
    (hg : ContDiff ℝ 4 g)
    (hode : ∀ x ∈ Icc (0 : ℝ) 1,
      iteratedDeriv 4 g x + a₃ x * iteratedDeriv 3 g x + a₂ x * iteratedDeriv 2 g x +
        a₁ x * deriv g x + a₀ x * g x = 0)
    (h0 : g 0 = 0) (h1 : deriv g 0 = 0) (h2 : iteratedDeriv 2 g 0 = 0)
    (h3 : iteratedDeriv 3 g 0 = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, g x = 0 := by
  have hg1 : ContDiff ℝ 3 (deriv g) := (hg : ContDiff ℝ (3 + 1) g).deriv'
  have hg2 : ContDiff ℝ 2 (iteratedDeriv 2 g) :=
    (show iteratedDeriv 2 g = deriv (deriv g) by ext; simp [iteratedDeriv_succ]) ▸
      (hg1 : ContDiff ℝ (2 + 1) (deriv g)).deriv'
  have hg3 : ContDiff ℝ 1 (iteratedDeriv 3 g) :=
    (show iteratedDeriv 3 g = deriv (iteratedDeriv 2 g) by ext; simp [iteratedDeriv_succ]) ▸
      (hg2 : ContDiff ℝ (1 + 1) (iteratedDeriv 2 g)).deriv'
  refine eigenbasis_eightBC_ode_vanishes_of_hasDerivWithinAt ha₀ ha₁ ha₂ ha₃
    hg.continuous.continuousOn hg1.continuous.continuousOn hg2.continuous.continuousOn
    hg3.continuous.continuousOn (fun x hx ↦ ?_) h0 h1 h2 h3
  have hd0 := (hg.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := x)
  have hd1 : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
    simpa [iteratedDeriv_succ] using (hg1.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g x) x := by
    simpa [iteratedDeriv_succ] using (hg2.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hd3 : HasDerivAt (iteratedDeriv 3 g) (iteratedDeriv 4 g x) x := by
    simpa [iteratedDeriv_succ] using (hg3.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have h4 := hode x (Ico_subset_Icc_self hx)
  have h4' : iteratedDeriv 4 g x =
      -(a₃ x * iteratedDeriv 3 g x + a₂ x * iteratedDeriv 2 g x + a₁ x * deriv g x + a₀ x * g x) :=
    by linear_combination h4
  exact ⟨hd0.hasDerivWithinAt, hd1.hasDerivWithinAt, hd2.hasDerivWithinAt,
    (h4' ▸ hd3).hasDerivWithinAt⟩

/-- The fourth-order regularized HNLS spatial eigenvalue problem (`\label{305}`–`\label{eq55}`)
has no nontrivial `C⁴` eigenfunctions satisfying the four left boundary conditions at `x = 0`. -/
theorem eigenbasis_eightBC_regularized_eigenvalue_vanishes {ε χ γ : ℝ} {lam : ℂ}
    {L : ℝ → ℝ} {g : ℝ → ℂ} (hε : ε ≠ 0) (hL : ContinuousOn L (Icc 0 1))
    (hg : ContDiff ℝ 4 g)
    (heig : ∀ x ∈ Icc (0 : ℝ) 1,
      Complex.I * (ε : ℂ) * iteratedDeriv 4 g x + Complex.I * (χ : ℂ) * iteratedDeriv 3 g x +
        (γ : ℂ) * iteratedDeriv 2 g x + Complex.I * (L x : ℂ) * deriv g x = lam * g x)
    (h0 : g 0 = 0) (h1 : deriv g 0 = 0) (h2 : iteratedDeriv 2 g 0 = 0)
    (h3 : iteratedDeriv 3 g 0 = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, g x = 0 := by
  let c : ℂ := Complex.I * (ε : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hε)
  refine eigenbasis_eightBC_ode_vanishes (a₀ := fun _ ↦ -lam / c)
    (a₁ := fun x ↦ Complex.I * (L x : ℂ) / c) (a₂ := fun _ ↦ (γ : ℂ) / c)
    (a₃ := fun _ ↦ Complex.I * (χ : ℂ) / c) continuousOn_const
    ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hL)).div_const c)
    continuousOn_const continuousOn_const hg (fun x hx ↦ ?_) h0 h1 h2 h3
  have h := heig x hx
  calc iteratedDeriv 4 g x + Complex.I * (χ : ℂ) / c * iteratedDeriv 3 g x +
        (γ : ℂ) / c * iteratedDeriv 2 g x + Complex.I * (L x : ℂ) / c * deriv g x +
        (-lam / c) * g x
      = (c * iteratedDeriv 4 g x + Complex.I * (χ : ℂ) * iteratedDeriv 3 g x +
          (γ : ℂ) * iteratedDeriv 2 g x + Complex.I * (L x : ℂ) * deriv g x - lam * g x) / c :=
        by field_simp [hc]; ring
    _ = 0 := by rw [sub_eq_zero.2 h, zero_div]

end EigenbasisODEVanishesErratum

end Papers.arxiv_2406_18793
