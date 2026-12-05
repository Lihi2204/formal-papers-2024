module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2409_11371.CesaroIntegrals
public import Papers.arxiv_2409_11371.CesaroOperator
public import Papers.arxiv_2409_11371.DiscHolomorphic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Aleman–Persson Resolvent Formula for Symbol-Generalized Cesàro Operators

This module formalizes Proposition 2.3 (`AlemanPersson`) of José Bonet's *Cesàro operators on the
space of analytic functions with logarithmic growth* (`arXiv:2409.11371`) under standard Lean
axioms: for a symbol $g \in H(\mathbb{D})$, $\lambda \neq 0$, and $h \in H(\mathbb{D})$
satisfying $m_0(h) > \mathrm{Re}\bigl(\frac{g'(0)}{\lambda}\bigr) - 1$, the analytic solution
$R(\lambda, \mathsf{C}_g) h \in H(\mathbb{D})$ to $(\lambda I - \mathsf{C}_g) f = h$ is
constructed on $\mathbb{D}$ and matched with its slit-disc integral formula on
$\mathbb{D} \setminus (-1, 0]$.

## Main declarations

* `alemanPerssonPhi`, `alemanPerssonU`, `alemanPerssonUPow`, `factorAtOrigin`:
  the Aleman–Persson auxiliary integral $\varphi_g$, weight $u_g(z) = z^{g'(0)}\exp(\varphi_g(z))$,
  fractional powers $u_g^\alpha$, and origin-factorization $h(z) = z^{m_0(h)} h_1(z)$.
* `cesaroSymbolResolvent`, `cesaroSymbolResolvent_eq`, `toFunC_cesaroSymbolResolvent_slit`:
  construction of $R(\lambda, \mathsf{C}_g) h \in H(\mathbb{D})$, proof of
  $(\lambda I - \mathsf{C}_g)(R(\lambda, \mathsf{C}_g) h) = h$, and slit-disc representation.

## Source correspondence

* `main.tex`, Section 2:
  lines 285–289 (`alemanPerssonPhi`, `alemanPerssonU`), Proposition `AlemanPersson`
  (`cesaroSymbolResolvent`, `cesaroSymbolResolvent_eq`, `toFunC_cesaroSymbolResolvent_slit`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11371

open Bornology Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped BigOperators ComplexOrder Interval NNReal Real

/-! ### Aleman–Persson resolvent formula for $\mathsf{C}_g$ -/

section AlemanPerssonResolvent

/-- The Aleman–Persson auxiliary integral
$\varphi_g(z) := \int_0^z \frac{g'(\zeta) - g'(0)}{\zeta}\,d\zeta$ on $\mathbb{D}$. -/
noncomputable def alemanPerssonPhi (g : HolomorphicOnDisc) (z : ℂ) : ℂ :=
  z * ∫ t in (0 : ℝ)..1, dslope (deriv (toFunC g)) 0 ((t : ℂ) * z)

/-- Value at the origin: $\varphi_g(0) = 0$. -/
@[simp, grind =]
theorem alemanPerssonPhi_zero (g : HolomorphicOnDisc) : alemanPerssonPhi g 0 = 0 := by
  simp [alemanPerssonPhi]

/-- Holomorphicity on $\mathbb{D}$ of the removable-singularity quotient
$\zeta \mapsto \mathrm{dslope}(g', 0)(\zeta)$. -/
theorem differentiableOn_dslope_deriv_toFunC (g : HolomorphicOnDisc) :
    DifferentiableOn ℂ (dslope (deriv (toFunC g)) 0) (ball (0 : ℂ) 1) :=
  ((((differentiableOn_toFunC g).deriv isOpen_ball).analyticOnNhd isOpen_ball).dslope
    0).differentiableOn

/-- Complex derivative of `alemanPerssonPhi g` on $\mathbb{D}$. -/
theorem hasDerivAt_alemanPerssonPhi (g : HolomorphicOnDisc) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (alemanPerssonPhi g) (dslope (deriv (toFunC g)) 0 z) z :=
  hasDerivAt_mul_radialIntegral (differentiableOn_dslope_deriv_toFunC g) hz

/-- Holomorphicity of `alemanPerssonPhi g` on $\mathbb{D}$. -/
theorem differentiableOn_alemanPerssonPhi (g : HolomorphicOnDisc) :
    DifferentiableOn ℂ (alemanPerssonPhi g) (ball (0 : ℂ) 1) :=
  fun _ hz ↦
    (hasDerivAt_alemanPerssonPhi g
      (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt

/-- Complex derivative of `alemanPerssonPhi g` away from the origin:
$\varphi_g'(z) = \frac{g'(z) - g'(0)}{z}$. -/
theorem hasDerivAt_alemanPerssonPhi_of_ne_zero (g : HolomorphicOnDisc) {z : ℂ} (hz : ‖z‖ < 1)
    (hz0 : z ≠ 0) :
    HasDerivAt (alemanPerssonPhi g) ((deriv (toFunC g) z - deriv (toFunC g) 0) / z) z := by
  have h := hasDerivAt_alemanPerssonPhi g hz
  rw [dslope_of_ne _ hz0, slope_def_field, sub_zero] at h
  exact h

/-- The Aleman–Persson function $u_g(z) := z^{g'(0)} \exp(\varphi_g(z))$ on $\mathbb{D}$. -/
noncomputable def alemanPerssonU (g : HolomorphicOnDisc) (z : ℂ) : ℂ :=
  z ^ deriv (toFunC g) 0 * Complex.exp (alemanPerssonPhi g z)

/-- The fractional power $u_g(z)^\alpha := z^{\alpha g'(0)} \exp(\alpha \varphi_g(z))$. -/
noncomputable def alemanPerssonUPow (g : HolomorphicOnDisc) (α z : ℂ) : ℂ :=
  z ^ (α * deriv (toFunC g) 0) * Complex.exp (α * alemanPerssonPhi g z)

/-- Specialization of `alemanPerssonUPow` at $\alpha = 1$. -/
@[simp, grind =]
theorem alemanPerssonUPow_one (g : HolomorphicOnDisc) (z : ℂ) :
    alemanPerssonUPow g 1 z = alemanPerssonU g z := by
  simp [alemanPerssonUPow, alemanPerssonU]

/-- Characterization of the slit disc $\mathbb{D} \setminus (-1, 0]$ via `Complex.slitPlane`. -/
theorem mem_ball_inter_slitPlane_iff {z : ℂ} :
    z ∈ ball (0 : ℂ) 1 ∩ Complex.slitPlane ↔
      z ∈ ball (0 : ℂ) 1 ∧ z ∉ ((↑) '' Set.Ioc (-1 : ℝ) 0 : Set ℂ) := by
  constructor
  · rintro ⟨hzb, hzs⟩
    refine ⟨hzb, ?_⟩
    rintro ⟨x, hx, rfl⟩
    rcases Complex.mem_slitPlane_iff.mp hzs with hre | him
    · exact not_le_of_gt hre (by simpa using hx.2)
    · exact him (by simp)
  · rintro ⟨hzb, hznot⟩
    refine ⟨hzb, Complex.mem_slitPlane_iff.mpr ?_⟩
    by_contra hnot
    push Not at hnot
    have hre_abs : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hzb)
    have hx_mem : z.re ∈ Set.Ioc (-1 : ℝ) 0 := ⟨(abs_lt.mp hre_abs).1, hnot.1⟩
    exact hznot ⟨z.re, hx_mem, Complex.ext rfl hnot.2.symm⟩

/-- Specialization of `alemanPerssonPhi` to the Cesàro symbol $g(z) = -\log(1 - z)$:
$\varphi_g(z) = -\log(1 - z)$ for all $z \in \mathbb{D}$. -/
theorem alemanPerssonPhi_logOneSubHolomorphic {z : ℂ} (hz : ‖z‖ < 1) :
    alemanPerssonPhi logOneSubHolomorphic z = -Complex.log (1 - z) := by
  let D : ℂ → ℂ := fun w ↦ alemanPerssonPhi logOneSubHolomorphic w - toFunC logOneSubHolomorphic w
  have hD_diff : DifferentiableOn ℂ D (ball (0 : ℂ) 1) :=
    (differentiableOn_alemanPerssonPhi logOneSubHolomorphic).sub
      (differentiableOn_toFunC logOneSubHolomorphic)
  have hD_deriv : ∀ w ∈ ball (0 : ℂ) 1, deriv D w = 0 := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hdslope : dslope (deriv (toFunC logOneSubHolomorphic)) 0 w = (1 - w)⁻¹ := by
      rcases eq_or_ne w 0 with rfl | hw0
      · rw [dslope_same]
        have heq : deriv (toFunC logOneSubHolomorphic) =ᶠ[𝓝 (0 : ℂ)] fun u : ℂ ↦ (1 - u)⁻¹ := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with u hu
          exact deriv_toFunC_logOneSubHolomorphic (mem_ball_zero_iff.mp hu)
        have hd_inv : HasDerivAt (fun u : ℂ ↦ (1 - u)⁻¹) 1 (0 : ℂ) := by
          have h1 : HasDerivAt (fun u : ℂ ↦ (1 : ℂ) - u) (-1) (0 : ℂ) := by
            simpa using (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
          simpa [Pi.inv_def] using h1.inv (by norm_num)
        rw [heq.deriv_eq, hd_inv.deriv, sub_zero, inv_one]
      · rw [dslope_of_ne _ hw0, slope_def_field, sub_zero,
          deriv_toFunC_logOneSubHolomorphic hw1, deriv_toFunC_logOneSubHolomorphic (by simp),
          sub_zero, inv_one]
        field_simp [one_sub_ne_zero_of_norm_lt_one hw1, hw0]
        ring
    have h1 := hasDerivAt_alemanPerssonPhi logOneSubHolomorphic hw1
    rw [hdslope] at h1
    exact (h1.sub (hasDerivAt_logOneSubHolomorphic hw1)).deriv.trans (sub_self _)
  have hD0 : D 0 = 0 := by
    dsimp [D]
    rw [alemanPerssonPhi_zero, toFunC_logOneSubHolomorphic (by simp), sub_zero, Complex.log_one]
    simp
  have hDz := eq_zero_of_deriv_eq_zero_on_ball hD_diff hD_deriv hD0 hz
  rw [sub_eq_zero.mp hDz, toFunC_logOneSubHolomorphic hz]

/-- Specialization of `alemanPerssonU` to the classical Cesàro operator:
$u(z) = \frac{z}{1 - z}$ for all $z \in \mathbb{D}$. -/
theorem alemanPerssonU_logOneSubHolomorphic {z : ℂ} (hz : ‖z‖ < 1) :
    alemanPerssonU logOneSubHolomorphic z = z / (1 - z) := by
  rw [alemanPerssonU, deriv_toFunC_logOneSubHolomorphic (by simp), sub_zero, inv_one,
    Complex.cpow_one, alemanPerssonPhi_logOneSubHolomorphic hz, Complex.exp_neg,
    Complex.exp_log (one_sub_ne_zero_of_norm_lt_one hz), div_eq_mul_inv]

/-- Specialization of `alemanPerssonUPow` to the classical Cesàro operator:
$u_{\mathsf{C}}^\alpha(z) = z^\alpha (1 - z)^{-\alpha}$ on $\mathbb{D}$. -/
theorem alemanPerssonUPow_logOneSubHolomorphic (α : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    alemanPerssonUPow logOneSubHolomorphic α z = z ^ α * (1 - z) ^ (-α) := by
  rw [alemanPerssonUPow, deriv_toFunC_logOneSubHolomorphic (by simp), sub_zero, inv_one, mul_one,
    alemanPerssonPhi_logOneSubHolomorphic hz,
    Complex.cpow_def_of_ne_zero (one_sub_ne_zero_of_norm_lt_one hz)]
  congr 2; ring

/-- Branch compatibility on the slit disc $\mathbb{D} \setminus (-1, 0]$:
$\bigl(\frac{z}{1 - z}\bigr)^\alpha = z^\alpha (1 - z)^{-\alpha}$. -/
theorem cpow_div_one_sub (α : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 ∩ Complex.slitPlane) :
    (z / (1 - z)) ^ α = z ^ α * (1 - z) ^ (-α) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz.2
  have h1z0 : 1 - z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz1
  have h1z_re : 0 < (1 - z).re := by
    have := Complex.re_le_norm z; rw [Complex.sub_re, Complex.one_re]; linarith
  have him_div : (z / (1 - z)).im = z.im / ‖1 - z‖ ^ 2 := by
    rw [div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have harg1z : |Complex.arg (1 - z)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1z_re)
  have hlog_eq : Complex.log (z / (1 - z)) = Complex.log z - Complex.log (1 - z) := by
    have hexp_eq : Complex.exp (Complex.log z - Complex.log (1 - z)) =
        Complex.exp (Complex.log (z / (1 - z))) := by
      rw [Complex.exp_sub, Complex.exp_log hz0, Complex.exp_log h1z0,
        Complex.exp_log (div_ne_zero hz0 h1z0)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have him_eq : Complex.arg z - Complex.arg (1 - z) =
        Complex.arg (z / (1 - z)) + (k : ℝ) * (2 * Real.pi) := by
      simpa [Complex.log_im] using congrArg Complex.im hk
    have hk_zero : k = 0 := by
      have hk_bd : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
        rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
        · have h1 := Complex.neg_pi_lt_arg z
          have h2 := Complex.arg_neg_iff.mpr hneg
          have h3 := Complex.neg_pi_lt_arg (z / (1 - z))
          have h4 : (z / (1 - z)).arg < 0 := Complex.arg_neg_iff.mpr (by
            rw [him_div]; exact div_neg_of_neg_of_pos hneg (sq_pos_of_pos (norm_pos_iff.mpr h1z0)))
          have h5 : 0 ≤ (1 - z).arg := Complex.arg_nonneg_iff.mpr (by simp [hneg.le])
          have h6 : (1 - z).arg < Real.pi / 2 := (abs_lt.mp harg1z).2
          rw [show (k : ℝ) * (2 * Real.pi) = z.arg - (1 - z).arg - (z / (1 - z)).arg by linarith]
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
        · have hz_pos : 0 < z.re := by
            rcases Complex.mem_slitPlane_iff.mp hz.2 with hre | him
            · exact hre
            · exact absurd hzero him
          have h1z_re' : 0 < 1 - z.re := by
            simpa [Complex.sub_re, Complex.one_re] using h1z_re
          have hz_c : z = (z.re : ℂ) := Complex.ext rfl hzero
          have h1z_c : 1 - z = ((1 - z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [hzero])
          have hdiv_c : z / (1 - z) = ((z.re / (1 - z.re) : ℝ) : ℂ) := by
            rw [Complex.ofReal_div, ← h1z_c, ← hz_c]
          rw [hdiv_c, Complex.arg_ofReal_of_nonneg (div_nonneg hz_pos.le h1z_re'.le)] at him_eq
          rw [h1z_c, Complex.arg_ofReal_of_nonneg h1z_re'.le] at him_eq
          rw [hz_c, Complex.arg_ofReal_of_nonneg hz_pos.le] at him_eq
          have : (k : ℝ) * (2 * Real.pi) = 0 := by linarith
          rw [this, abs_zero]; exact Real.two_pi_pos
        · have h1 : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hpos.le
          have h2 : z.arg < Real.pi := (Complex.arg_le_pi z).lt_of_ne fun heq ↦ by
            have := (Complex.arg_eq_pi_iff.mp heq).2; linarith
          have h3 : 0 ≤ (z / (1 - z)).arg := Complex.arg_nonneg_iff.mpr (by
            rw [him_div]; exact div_nonneg hpos.le (sq_nonneg _))
          have h4 : (z / (1 - z)).arg < Real.pi := (Complex.arg_le_pi _).lt_of_ne fun heq ↦ by
            have hle := (Complex.arg_eq_pi_iff.mp heq).2
            rw [him_div] at hle
            have hpos' : 0 < z.im / ‖1 - z‖ ^ 2 :=
              div_pos hpos (sq_pos_of_pos (norm_pos_iff.mpr h1z0))
            linarith
          have h5 : -(Real.pi / 2) < (1 - z).arg := (abs_lt.mp harg1z).1
          have h6 : (1 - z).arg < 0 := Complex.arg_neg_iff.mpr (by simp [hpos])
          rw [show (k : ℝ) * (2 * Real.pi) = z.arg - (1 - z).arg - (z / (1 - z)).arg by linarith]
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at hk_bd
      have hkr : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
      rw [abs_lt] at hkr
      have hk1 : -1 < k := by exact_mod_cast hkr.1
      have hk2 : k < 1 := by exact_mod_cast hkr.2
      omega
    rw [hk_zero] at hk
    simpa using hk.symm
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero hz0 h1z0), hlog_eq,
    Complex.cpow_def_of_ne_zero hz0, Complex.cpow_def_of_ne_zero h1z0, ← Complex.exp_add]
  congr 1; ring

/-- Canonical factorization quotient $h_1$ satisfying $h(z) = z^{m_0(h)} h_1(z)$ on $\mathbb{D}$,
extended by $0$ when $h = 0$. -/
noncomputable def factorAtOrigin (h : HolomorphicOnDisc) : HolomorphicOnDisc := by
  classical
  exact if hh : h = 0 then 0 else (exists_factor_zeroMultiplicityAtOrigin h hh).choose

/-- Specialization of `factorAtOrigin` at $h = 0$. -/
@[simp, grind =]
theorem factorAtOrigin_zero : factorAtOrigin 0 = 0 := by
  classical
  simp [factorAtOrigin]

/-- Factorization identity $h(z) = z^{m_0(h)} (\mathrm{factorAtOrigin}\;h)(z)$ on $\mathbb{D}$. -/
theorem factorAtOrigin_spec (h : HolomorphicOnDisc) {z : ℂ} (hz : ‖z‖ < 1) :
    toFunC h z = z ^ zeroMultiplicityAtOrigin h * toFunC (factorAtOrigin h) z := by
  dsimp [factorAtOrigin]
  split_ifs with hh
  · subst hh; simp
  · exact (exists_factor_zeroMultiplicityAtOrigin h hh).choose_spec.2 z hz

/-- Pointwise function underlying `cesaroSymbolResolvent g h lam`. -/
noncomputable def cesaroSymbolResolventFun (g h : HolomorphicOnDisc) (lam : ℂ) : ℂ → ℂ :=
  let m := zeroMultiplicityAtOrigin h
  let h₁ := factorAtOrigin h
  let s : ℂ := (m : ℂ) - deriv (toFunC g) 0 / lam
  fun z ↦ toFunC h z / lam +
    (z ^ m * Complex.exp (alemanPerssonPhi g z / lam) / lam ^ 2) *
      ∫ t in (0 : ℝ)..1, (t : ℂ) ^ s * Complex.exp (-alemanPerssonPhi g ((t : ℂ) * z) / lam) *
        deriv (toFunC g) ((t : ℂ) * z) * toFunC h₁ ((t : ℂ) * z)

/-- Holomorphicity on $\mathbb{D}$ of `cesaroSymbolResolventFun g h lam`. -/
theorem differentiableOn_cesaroSymbolResolventFun (g h : HolomorphicOnDisc) (lam : ℂ)
    (hm : ((zeroMultiplicityAtOrigin h : ℕ) : ℝ) > (deriv (toFunC g) 0 / lam).re - 1) :
    DifferentiableOn ℂ (cesaroSymbolResolventFun g h lam) (ball (0 : ℂ) 1) := by
  let m := zeroMultiplicityAtOrigin h
  let h₁ := factorAtOrigin h
  let s : ℂ := (m : ℂ) - deriv (toFunC g) 0 / lam
  have hs : -1 < s.re := by simp only [s, Complex.sub_re, Complex.natCast_re]; linarith
  let Ψ : ℂ → ℂ := fun w ↦
    Complex.exp (-alemanPerssonPhi g w / lam) * deriv (toFunC g) w * toFunC h₁ w
  have hΨ : DifferentiableOn ℂ Ψ (ball (0 : ℂ) 1) :=
    (((((differentiableOn_alemanPerssonPhi g).neg.div_const lam).cexp).mul
      ((differentiableOn_toFunC g).deriv isOpen_ball)).mul (differentiableOn_toFunC h₁))
  have hI' : DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, (t : ℂ) ^ s *
        Complex.exp (-alemanPerssonPhi g ((t : ℂ) * z) / lam) *
        deriv (toFunC g) ((t : ℂ) * z) * toFunC h₁ ((t : ℂ) * z)) (ball (0 : ℂ) 1) := by
    refine (differentiableOn_cpow_radialIntegral hs hΨ).congr fun z _ ↦
      intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [Ψ]; ring
  have hA : DifferentiableOn ℂ
      (fun z : ℂ ↦ z ^ m * Complex.exp (alemanPerssonPhi g z / lam) / lam ^ 2)
      (ball (0 : ℂ) 1) :=
    (((differentiable_id.pow m).differentiableOn.mul
      (((differentiableOn_alemanPerssonPhi g).div_const lam).cexp)).div_const (lam ^ 2))
  exact ((differentiableOn_toFunC h).div_const lam).add (hA.mul hI')

/-- The Aleman–Persson resolvent operator $R(\lambda, \mathsf{C}_g) h \in H(\mathbb{D})$
solving $(\lambda I - \mathsf{C}_g) f = h$ when
$m_0(h) > \mathrm{Re}\,\bigl(\frac{g'(0)}{\lambda}\bigr) - 1$. -/
noncomputable def cesaroSymbolResolvent (g h : HolomorphicOnDisc) (lam : ℂ) (_ : lam ≠ 0)
    (hm : ((zeroMultiplicityAtOrigin h : ℕ) : ℝ) > (deriv (toFunC g) 0 / lam).re - 1) :
    HolomorphicOnDisc :=
  ofHolomorphicOn (cesaroSymbolResolventFun g h lam)
    (differentiableOn_cesaroSymbolResolventFun g h lam hm)

/-- Value of `cesaroSymbolResolvent` at $h = 0$. -/
@[simp, grind =]
theorem cesaroSymbolResolvent_zero (g : HolomorphicOnDisc) (lam : ℂ) (hlam : lam ≠ 0)
    (hm : ((zeroMultiplicityAtOrigin (0 : HolomorphicOnDisc) : ℕ) : ℝ) >
      (deriv (toFunC g) 0 / lam).re - 1) :
    cesaroSymbolResolvent g 0 lam hlam hm = 0 := by
  ext z hz
  rw [cesaroSymbolResolvent, toFunC_ofHolomorphicOn _ _ hz, toFunC_zero]
  simp [cesaroSymbolResolventFun, factorAtOrigin_zero]

/-- Fundamental resolvent identity $(\lambda I - \mathsf{C}_g)(R(\lambda, \mathsf{C}_g) h) = h$
in $H(\mathbb{D})$ whenever $\lambda \neq 0$ and
$m_0(h) > \mathrm{Re}\,\bigl(\frac{g'(0)}{\lambda}\bigr) - 1$. -/
theorem cesaroSymbolResolvent_eq (g h : HolomorphicOnDisc) (lam : ℂ) (hlam : lam ≠ 0)
    (hm : ((zeroMultiplicityAtOrigin h : ℕ) : ℝ) > (deriv (toFunC g) 0 / lam).re - 1) :
    lam • cesaroSymbolResolvent g h lam hlam hm -
        cesaroSymbolOp g (cesaroSymbolResolvent g h lam hlam hm) = h := by
  let f := cesaroSymbolResolvent g h lam hlam hm
  let m := zeroMultiplicityAtOrigin h
  let h₁ := factorAtOrigin h
  let a : ℂ := deriv (toFunC g) 0 / lam
  let s : ℂ := (m : ℂ) - a
  have hs : -1 < s.re := by simp only [s, a, Complex.sub_re, Complex.natCast_re]; linarith
  let A : ℂ → ℂ := fun w ↦ Complex.exp (alemanPerssonPhi g w / lam)
  let K : ℂ → ℂ := fun w ↦ (A w)⁻¹ * deriv (toFunC g) w * toFunC h₁ w
  let J : ℝ → ℂ := fun x ↦ ∫ u in (0 : ℝ)..x, (u : ℂ) ^ s * K (u : ℂ)
  let L : ℝ → ℂ := fun x ↦
    lam * ((x : ℂ) * toFunC f (x : ℂ)) - (x : ℂ) * toFunC (cesaroSymbolOp g f) (x : ℂ) -
      (x : ℂ) * toFunC h (x : ℂ)
  have hK_cont : ContinuousOn K (ball (0 : ℂ) 1) :=
    ((((differentiableOn_alemanPerssonPhi g).div_const lam).cexp.continuousOn.inv₀ fun w _ ↦
        Complex.exp_ne_zero _).mul
      ((differentiableOn_toFunC g).deriv isOpen_ball).continuousOn).mul
      (differentiableOn_toFunC h₁).continuousOn
  have hLJ : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      lam * ((x : ℂ) * toFunC f (x : ℂ)) - (x : ℂ) * toFunC h (x : ℂ) =
        ((x : ℂ) ^ a * A (x : ℂ) / lam) * J x := fun x hx ↦ by
    have hx0 : 0 < x := hx.1
    have hx1 : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx.2
    have hxc0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hf_eval : toFunC f (x : ℂ) = toFunC h (x : ℂ) / lam +
        ((x : ℂ) ^ m * A (x : ℂ) / lam ^ 2) *
          ∫ t in (0 : ℝ)..1, (t : ℂ) ^ s * K ((t : ℂ) * (x : ℂ)) := by
      change toFunC (cesaroSymbolResolvent g h lam hlam hm) (x : ℂ) = _
      rw [cesaroSymbolResolvent, toFunC_ofHolomorphicOn _ _ hx1]
      dsimp [cesaroSymbolResolventFun, A, K, m, h₁, s, a]
      simp only [neg_div, Complex.exp_neg]
      simp_rw [mul_assoc]
    have hint_eq : (x : ℂ) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ s * K ((t : ℂ) * (x : ℂ)) =
        (x : ℂ) ^ (-s) * J x := by
      have hcongr : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ s * K ((t : ℂ) * (x : ℂ)) =
          (x : ℂ) ^ (-s) * ∫ t in (0 : ℝ)..1,
            ((t : ℂ) * (x : ℂ)) ^ s * K ((t : ℂ) * (x : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
        rw [uIoc_of_le zero_le_one] at ht
        rw [← Complex.ofReal_mul, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg ht.1.le hx0.le]
        have hpow : (x : ℂ) ^ (-s) * ((t : ℂ) ^ s * (x : ℂ) ^ s) = (t : ℂ) ^ s := by
          rw [mul_left_comm, ← Complex.cpow_add _ _ hxc0, neg_add_cancel, Complex.cpow_zero,
            mul_one]
        calc (t : ℂ) ^ s * K ((t : ℂ) * (x : ℂ))
            = ((x : ℂ) ^ (-s) * ((t : ℂ) ^ s * (x : ℂ) ^ s)) * K ((t : ℂ) * (x : ℂ)) := by
              rw [hpow]
          _ = (x : ℂ) ^ (-s) * ((t : ℂ) ^ s * (x : ℂ) ^ s * K ((t : ℂ) * (x : ℂ))) := by ring
      rw [hcongr, mul_left_comm, mul_radialIntegral_ofReal (fun u : ℂ ↦ u ^ s * K u) x]
    have hmul_pow : (x : ℂ) ^ m * (x : ℂ) ^ (-s) = (x : ℂ) ^ a := by
      rw [← Complex.cpow_natCast (x : ℂ) m, ← Complex.cpow_add _ _ hxc0]
      congr 1; dsimp [s]; ring
    rw [hf_eval, mul_add, mul_add]
    have h1 : lam * ((x : ℂ) * (toFunC h (x : ℂ) / lam)) - (x : ℂ) * toFunC h (x : ℂ) = 0 := by
      field_simp [hlam]; ring
    have h2 : lam * ((x : ℂ) * (((x : ℂ) ^ m * A (x : ℂ) / lam ^ 2) *
          ∫ t in (0 : ℝ)..1, (t : ℂ) ^ s * K ((t : ℂ) * (x : ℂ)))) =
        ((x : ℂ) ^ m * A (x : ℂ) / lam) *
          ((x : ℂ) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ s * K ((t : ℂ) * (x : ℂ))) := by
      field_simp [hlam]
    calc lam * ((x : ℂ) * (toFunC h (x : ℂ) / lam)) +
            lam * ((x : ℂ) * (((x : ℂ) ^ m * A (x : ℂ) / lam ^ 2) *
              ∫ t in (0 : ℝ)..1, (t : ℂ) ^ s * K ((t : ℂ) * (x : ℂ)))) -
            (x : ℂ) * toFunC h (x : ℂ)
        = (lam * ((x : ℂ) * (toFunC h (x : ℂ) / lam)) - (x : ℂ) * toFunC h (x : ℂ)) +
            ((x : ℂ) ^ m * A (x : ℂ) / lam) *
              ((x : ℂ) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ s * K ((t : ℂ) * (x : ℂ))) := by
          rw [h2]; ring
      _ = ((x : ℂ) ^ m * A (x : ℂ) / lam) * ((x : ℂ) ^ (-s) * J x) := by
          rw [h1, zero_add, hint_eq]
      _ = ((x : ℂ) ^ a * A (x : ℂ) / lam) * J x := by
          rw [← mul_assoc]
          have : (x : ℂ) ^ m * A (x : ℂ) / lam * (x : ℂ) ^ (-s) =
              (x : ℂ) ^ a * A (x : ℂ) / lam := by
            calc (x : ℂ) ^ m * A (x : ℂ) / lam * (x : ℂ) ^ (-s)
                = ((x : ℂ) ^ m * (x : ℂ) ^ (-s)) * A (x : ℂ) / lam := by ring
              _ = (x : ℂ) ^ a * A (x : ℂ) / lam := by rw [hmul_pow]
          rw [this]
  have hL_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt L 0 x := fun x hx ↦ by
    have hx0 : 0 < x := hx.1
    have hx1 : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]; exact hx.2
    have hxc0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hC_deriv : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * toFunC (cesaroSymbolOp g f) (u : ℂ))
        (toFunC f (x : ℂ) * deriv (toFunC g) (x : ℂ)) x :=
      (hasDerivAt_mul_toFunC_cesaroSymbolOp g f hx1).comp_ofReal
    have hPow_deriv : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ a) ((a / (x : ℂ)) * (x : ℂ) ^ a) x := by
      have hlog : HasDerivAt (fun u : ℝ ↦ Complex.exp ((Real.log u : ℂ) * a))
          (Complex.exp ((Real.log x : ℂ) * a) * ((x : ℂ)⁻¹ * a)) x := by
        have hl : HasDerivAt (fun u : ℝ ↦ (Real.log u : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
          (Real.hasDerivAt_log hx0.ne').ofReal_comp
        simpa [Complex.ofReal_inv] using (hl.mul_const a).cexp
      have hev : (fun u : ℝ ↦ Complex.exp ((Real.log u : ℂ) * a)) =ᶠ[𝓝 x]
          fun u : ℝ ↦ (u : ℂ) ^ a := by
        filter_upwards [isOpen_Ioi.mem_nhds hx0] with u (hu : 0 < u)
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'),
          Complex.ofReal_log hu.le]
      refine (hlog.congr_of_eventuallyEq hev.symm).congr_deriv ?_
      rw [Complex.cpow_def_of_ne_zero hxc0, Complex.ofReal_log hx0.le]
      ring
    have hPhi_deriv : HasDerivAt (fun u : ℝ ↦ alemanPerssonPhi g (u : ℂ))
        ((deriv (toFunC g) (x : ℂ) - deriv (toFunC g) 0) / (x : ℂ)) x :=
      (hasDerivAt_alemanPerssonPhi_of_ne_zero g hx1 hxc0).comp_ofReal
    have hA_deriv : HasDerivAt (fun u : ℝ ↦ A (u : ℂ))
        (((deriv (toFunC g) (x : ℂ) - deriv (toFunC g) 0) / (lam * (x : ℂ))) * A (x : ℂ)) x := by
      convert (hPhi_deriv.div_const lam).cexp using 1
      change _ = A (x : ℂ) * (((deriv (toFunC g) (x : ℂ) - deriv (toFunC g) 0) / (x : ℂ)) / lam)
      ring
    have hB_deriv : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ a * A (u : ℂ) / lam)
        ((deriv (toFunC g) (x : ℂ) / (lam * (x : ℂ))) * ((x : ℂ) ^ a * A (x : ℂ) / lam)) x := by
      have hmul := (hPow_deriv.mul hA_deriv).div_const lam
      convert hmul using 1
      have ha_def : a = deriv (toFunC g) 0 / lam := rfl
      calc (deriv (toFunC g) (x : ℂ) / (lam * (x : ℂ))) * ((x : ℂ) ^ a * A (x : ℂ) / lam)
          = (((deriv (toFunC g) 0 / lam / (x : ℂ)) * (x : ℂ) ^ a) * A (x : ℂ) +
              (x : ℂ) ^ a * (((deriv (toFunC g) (x : ℂ) - deriv (toFunC g) 0) /
                (lam * (x : ℂ))) * A (x : ℂ))) / lam := by field_simp [hlam, hxc0]; ring
        _ = (((a / (x : ℂ)) * (x : ℂ) ^ a) * A (x : ℂ) +
              (x : ℂ) ^ a * (((deriv (toFunC g) (x : ℂ) - deriv (toFunC g) 0) /
                (lam * (x : ℂ))) * A (x : ℂ))) / lam := by rw [← ha_def]
    have hJ_int : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ s * K (u : ℂ)) volume 0 x := by
      refine (intervalIntegral.intervalIntegrable_cpow' hs).mul_continuousOn ?_
      refine hK_cont.comp Complex.continuous_ofReal.continuousOn fun u hu ↦ ?_
      rw [uIcc_of_le hx0.le] at hu
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hu.1]
      exact hu.2.trans_lt hx.2
    have hJ_contOn : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ s * K (t : ℂ)) u := fun u hu ↦ by
      have hu1 : ‖(u : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hu.1.le]; exact hu.2
      exact (Complex.continuousAt_ofReal_cpow_const u s (Or.inr hu.1.ne')).mul
        ((hK_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu1))).comp
          Complex.continuous_ofReal.continuousAt)
    have hJ_deriv : HasDerivAt J ((x : ℂ) ^ s * K (x : ℂ)) x :=
      intervalIntegral.integral_hasDerivAt_right hJ_int
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hJ_contOn x hx) (hJ_contOn x hx)
    have hBJ_deriv := (hB_deriv.mul hJ_deriv).sub hC_deriv
    have h_ev : L =ᶠ[𝓝 x] fun u : ℝ ↦
        ((u : ℂ) ^ a * A (u : ℂ) / lam) * J u - (u : ℂ) * toFunC (cesaroSymbolOp g f) (u : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
      dsimp [L]
      rw [sub_right_comm, hLJ u hu]
    refine (hBJ_deriv.congr_of_eventuallyEq h_ev).congr_deriv ?_
    have hAx_ne : A (x : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hpow_m : (x : ℂ) ^ a * (x : ℂ) ^ s = (x : ℂ) ^ m := by
      rw [← Complex.cpow_add _ _ hxc0, show a + s = (m : ℂ) by dsimp [s]; ring,
        Complex.cpow_natCast]
    have hterm1 : (deriv (toFunC g) (x : ℂ) / (lam * (x : ℂ))) *
        (((x : ℂ) ^ a * A (x : ℂ) / lam) * J x) =
        toFunC f (x : ℂ) * deriv (toFunC g) (x : ℂ) -
          (deriv (toFunC g) (x : ℂ) / lam) * toFunC h (x : ℂ) := by
      rw [← hLJ x hx]
      field_simp [hlam, hxc0]
    have hterm2 : ((x : ℂ) ^ a * A (x : ℂ) / lam) * ((x : ℂ) ^ s * K (x : ℂ)) =
        (deriv (toFunC g) (x : ℂ) / lam) * toFunC h (x : ℂ) := by
      rw [factorAtOrigin_spec h hx1]
      dsimp [K, h₁, m]
      calc ((x : ℂ) ^ a * A (x : ℂ) / lam) *
            ((x : ℂ) ^ s * ((A (x : ℂ))⁻¹ * deriv (toFunC g) (x : ℂ) *
              toFunC (factorAtOrigin h) (x : ℂ)))
          = (((x : ℂ) ^ a * (x : ℂ) ^ s) * (A (x : ℂ) * (A (x : ℂ))⁻¹) *
              deriv (toFunC g) (x : ℂ) * toFunC (factorAtOrigin h) (x : ℂ)) / lam := by ring
        _ = (deriv (toFunC g) (x : ℂ) / lam) *
              ((x : ℂ) ^ zeroMultiplicityAtOrigin h * toFunC (factorAtOrigin h) (x : ℂ)) := by
            rw [hpow_m, mul_inv_cancel₀ hAx_ne, mul_one]; ring
    rw [mul_assoc _ _ (J x), hterm1, hterm2]; ring
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx ↦ (hL_deriv x hx).differentiableAt.differentiableWithinAt)
    fun x hx ↦ (hL_deriv x hx).deriv
  have hL_cont : ContinuousOn L (Set.Ico (0 : ℝ) 1) := by
    have h_ofReal : ∀ u ∈ Set.Ico (0 : ℝ) 1, (u : ℂ) ∈ ball (0 : ℂ) 1 := fun u hu ↦ by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hu.1]; exact hu.2
    have hcf : ContinuousOn (fun u : ℝ ↦ (u : ℂ) * toFunC f (u : ℂ)) (Set.Ico (0 : ℝ) 1) :=
      Complex.continuous_ofReal.continuousOn.mul
        ((differentiableOn_toFunC f).continuousOn.comp
          Complex.continuous_ofReal.continuousOn h_ofReal)
    have hcC : ContinuousOn (fun u : ℝ ↦ (u : ℂ) * toFunC (cesaroSymbolOp g f) (u : ℂ))
        (Set.Ico (0 : ℝ) 1) :=
      Complex.continuous_ofReal.continuousOn.mul
        ((differentiableOn_toFunC (cesaroSymbolOp g f)).continuousOn.comp
          Complex.continuous_ofReal.continuousOn h_ofReal)
    have hch : ContinuousOn (fun u : ℝ ↦ (u : ℂ) * toFunC h (u : ℂ)) (Set.Ico (0 : ℝ) 1) :=
      Complex.continuous_ofReal.continuousOn.mul
        ((differentiableOn_toFunC h).continuousOn.comp
          Complex.continuous_ofReal.continuousOn h_ofReal)
    exact ((continuousOn_const.mul hcf).sub hcC).sub hch
  have hc0 : c = 0 := by
    have h_nhds : Tendsto L (𝓝[Set.Ioo 0 1] (0 : ℝ)) (𝓝 (L 0)) :=
      (hL_cont.continuousWithinAt (Set.left_mem_Ico.mpr one_pos)).mono_left
        (nhdsWithin_mono (0 : ℝ) Set.Ioo_subset_Ico_self)
    have h_const : Tendsto L (𝓝[Set.Ioo 0 1] (0 : ℝ)) (𝓝 c) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hc x hx).symm)
    have hL0 : L 0 = 0 := by dsimp [L]; simp
    rw [hL0] at h_nhds
    have : (𝓝[Set.Ioo (0 : ℝ) 1] 0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo one_pos.ne]
      exact Set.left_mem_Icc.mpr zero_le_one
    exact tendsto_nhds_unique h_const h_nhds
  have h_real_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      toFunC (lam • f - cesaroSymbolOp g f) (x : ℂ) = toFunC h (x : ℂ) := fun x hx ↦ by
    have hLx : L x = 0 := by rw [hc x hx, hc0]
    have hmul : (x : ℂ) * (toFunC (lam • f - cesaroSymbolOp g f) (x : ℂ) - toFunC h (x : ℂ)) =
        0 := by
      rw [toFunC_sub, toFunC_smul]
      dsimp [L] at hLx
      linear_combination hLx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr hx.1.ne'))
  ext z hz
  exact (analyticOnNhd_toFunC (lam • f - cesaroSymbolOp g f)).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_toFunC h) (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_zero_iff.mpr (by norm_num)) (frequently_real_Ioo_nhdsNE h_real_eq)
    (mem_ball_zero_iff.mpr hz)

/-- Aleman–Persson integral representation of $R(\lambda, \mathsf{C}_g) h$ on the slit disc
$\mathbb{D} \setminus (-1, 0]$:
$(R(\lambda, \mathsf{C}_g) h)(z) = \frac{h(z)}{\lambda} + \frac{u_g(z)^{1/\lambda}}{\lambda^2}
\int_0^1 u_g(tz)^{-1/\lambda}\,g'(tz)\,h(tz)\,dt$. -/
theorem toFunC_cesaroSymbolResolvent_slit (g h : HolomorphicOnDisc) (lam : ℂ) (hlam : lam ≠ 0)
    (hm : ((zeroMultiplicityAtOrigin h : ℕ) : ℝ) > (deriv (toFunC g) 0 / lam).re - 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 ∩ Complex.slitPlane) :
    toFunC (cesaroSymbolResolvent g h lam hlam hm) z =
      toFunC h z / lam +
        (alemanPerssonUPow g (1 / lam) z / lam ^ 2) *
          ∫ t in (0 : ℝ)..1,
            (alemanPerssonUPow g (1 / lam) ((t : ℂ) * z))⁻¹ *
              deriv (toFunC g) ((t : ℂ) * z) * toFunC h ((t : ℂ) * z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz.2
  let m := zeroMultiplicityAtOrigin h
  let a : ℂ := deriv (toFunC g) 0 / lam
  let s : ℂ := (m : ℂ) - a
  change toFunC (cesaroSymbolResolvent g h lam hlam hm) z = _
  rw [cesaroSymbolResolvent, toFunC_ofHolomorphicOn _ _ hz1]
  dsimp [cesaroSymbolResolventFun]
  have hupow : alemanPerssonUPow g (1 / lam) z =
      z ^ a * Complex.exp (alemanPerssonPhi g z / lam) := by
    simp [alemanPerssonUPow, a, div_eq_inv_mul]
  rw [hupow]
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
  rw [uIoc_of_le zero_le_one] at ht
  have ht0 : 0 < t := ht.1
  have htz1 : ‖(t : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz1
  have htz_pow : ∀ c : ℂ, ((t : ℂ) * z) ^ c = (t : ℂ) ^ c * z ^ c := fun c ↦ by
    have htz0 : (t : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne') hz0
    rw [Complex.cpow_def_of_ne_zero htz0, Complex.log_ofReal_mul ht0 hz0,
      add_mul, Complex.exp_add, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
      Complex.cpow_def_of_ne_zero hz0, Complex.ofReal_log ht0.le]
  have hinv_u : (alemanPerssonUPow g (1 / lam) ((t : ℂ) * z))⁻¹ =
      (t : ℂ) ^ (-a) * z ^ (-a) * Complex.exp (-alemanPerssonPhi g ((t : ℂ) * z) / lam) := by
    rw [alemanPerssonUPow, show (1 / lam) * deriv (toFunC g) 0 = a by dsimp [a]; ring,
      htz_pow a, mul_inv, mul_inv, ← Complex.cpow_neg, ← Complex.cpow_neg, ← Complex.exp_neg]
    simp [div_eq_inv_mul]
  have hh_tz : toFunC h ((t : ℂ) * z) =
      (t : ℂ) ^ m * z ^ m * toFunC (factorAtOrigin h) ((t : ℂ) * z) := by
    rw [factorAtOrigin_spec h htz1, mul_pow]
  rw [hinv_u, hh_tz]
  have hz_a : z ^ a * z ^ (-a) = 1 := by
    rw [← Complex.cpow_add _ _ hz0, add_neg_cancel, Complex.cpow_zero]
  have ht_pow : (t : ℂ) ^ (-a) * (t : ℂ) ^ m = (t : ℂ) ^ s := by
    rw [← Complex.cpow_natCast (t : ℂ) m, ← Complex.cpow_add _ _
      (Complex.ofReal_ne_zero.mpr ht0.ne')]
    congr 1; dsimp [s]; ring
  calc (z ^ m * Complex.exp (alemanPerssonPhi g z / lam) / lam ^ 2) *
        ((t : ℂ) ^ s * Complex.exp (-alemanPerssonPhi g ((t : ℂ) * z) / lam) *
          deriv (toFunC g) ((t : ℂ) * z) * toFunC (factorAtOrigin h) ((t : ℂ) * z))
      = ((z ^ a * z ^ (-a)) * z ^ m * Complex.exp (alemanPerssonPhi g z / lam) / lam ^ 2) *
          (((t : ℂ) ^ (-a) * (t : ℂ) ^ m) *
            Complex.exp (-alemanPerssonPhi g ((t : ℂ) * z) / lam) *
            deriv (toFunC g) ((t : ℂ) * z) * toFunC (factorAtOrigin h) ((t : ℂ) * z)) := by
        rw [hz_a, ht_pow, one_mul]
    _ = (z ^ a * Complex.exp (alemanPerssonPhi g z / lam) / lam ^ 2) *
          ((t : ℂ) ^ (-a) * z ^ (-a) *
            Complex.exp (-alemanPerssonPhi g ((t : ℂ) * z) / lam) *
            deriv (toFunC g) ((t : ℂ) * z) *
            ((t : ℂ) ^ m * z ^ m * toFunC (factorAtOrigin h) ((t : ℂ) * z))) := by ring

end AlemanPerssonResolvent

end Papers.arxiv_2409_11371
