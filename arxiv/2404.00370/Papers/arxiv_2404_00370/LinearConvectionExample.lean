module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Miroslav
   Krstic, Mohamed Maghenem, Emmanuel Witrant, "Inverse Optimal Cardano-Lyapunov Feedback for
   PDEs with Convection", arXiv:2404.00370 (v1), https://arxiv.org/abs/2404.00370. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InverseOptimality.Basic
public import PaperLib.Optimization.Control.InverseOptimality.Quadratic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2404_00370.MainResults
public import Papers.arxiv_2404_00370.SpatialCarrier
public import Papers.arxiv_2404_00370.SwitchingControl

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Linear Convective PDE, Exponentially Weighted CLF, and Source Erratum (Example 3)

This module formalizes Example 3 (`\label{ex3}`, Section 1.3, lines 375--406) of Belhadjoudja,
Krstić, Maghenem, and Witrant, *"Inverse Optimal Cardano-Lyapunov Feedback for PDEs with
Convection"* (`arXiv:2404.00370v1`), on the Banach space `C1RightZero` of $C^1([0, 1], \mathbb{R})$
spatial profiles vanishing at $x = 1$:

- **Unweighted $L^2$ non-CLF identity**: along classical solutions of
  $u_t = \epsilon u_{xx} - u_x + \mathcal{R}(u)$ with $u(0) = v$ and $u(1) = 0$, the unweighted
  $L^2$ derivative has a $+v^2$ boundary term that is bounded below by $\phi_0 - \beta_0^2 / 4$
  for all $v \in \mathbb{R}$.
- **Exponentially weighted $L^2$ CLF (`example_three_linear_convection_clf`)**:
  $V(u) = \int_0^1 e^{-\frac{2}{\epsilon}x} u(x)^2\,dx$ is norm-equivalent to the $L^2$ norm,
  satisfies $\dot{V} = \phi(u) + \beta(u) v - v^2$, and achieves quadratic inverse optimality
  under Theorem 2's weight $R_q^{-1} = m(|\phi| + \alpha(V))$.
- **Explicit classical PDE trajectory and source erratum disproof
  (`example_three_explicit_pde_solution_and_erratum`)**:
  constructs an explicit closed-loop solution on `C1RightZero` attaining
  $\mathcal{J}_q(u, v) = \mathrm{ENNReal.ofReal}(4 c_V) = 2m V(u(0))$, while proving that the
  printed formula $R_{q,\mathrm{print}}^{-1} = m^2(|\phi| + \alpha(V))$ in eq. (403)--(404)
  fails to attain $2m V(u(0))$ under both cost readings.

## Main declarations

- `Papers.«arxiv-2404.00370».weightedConvectionLyapunov`
- `Papers.«arxiv-2404.00370».weightedConvectionPhi`
- `Papers.«arxiv-2404.00370».weightedConvectionBeta`
- `Papers.«arxiv-2404.00370».example_three_linear_convection_clf`
- `Papers.«arxiv-2404.00370».example_three_explicit_pde_solution_and_erratum`

## Source correspondence

- `inverse_opt_V2.tex` (`arXiv:2404.00370v1`),
  Section 1.3 Example 4 (`\label{ex3}`, eqs. (378)--(405), lines 375--406).
  See `README.md#formalization-notes` and `example_three_explicit_pde_solution_and_erratum`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2404_00370

private lemma lintegral_Ioi_ofReal_mul_exp {C k : ℝ} (hC : 0 < C) (hk : 0 < k) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C * Real.exp (-k * t)) =
      ENNReal.ofReal (C / k) := by
  let h : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (C * Real.exp (-k * t))
  let f : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator h
  let g : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Ioc (0 : ℝ) (n : ℝ)).indicator h
  have hh_meas : Measurable h :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
  have hg_meas : ∀ n : ℕ, Measurable (g n) := fun n ↦ hh_meas.indicator measurableSet_Ioc
  have hg_mono : Monotone g := by
    intro m n hmn t
    dsimp only [g]
    by_cases ht : t ∈ Ioc (0 : ℝ) (m : ℝ)
    · have ht' : t ∈ Ioc (0 : ℝ) (n : ℝ) := Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn) ht
      simp [ht, ht']
    · simp [ht]
  have hg_tendsto : ∀ᵐ t ∂volume, Tendsto (fun n ↦ g n t) atTop (𝓝 (f t)) := by
    refine Eventually.of_forall fun t ↦ ?_
    rcases le_or_gt t 0 with ht | ht
    · have h1 : t ∉ Ioi (0 : ℝ) := notMem_Ioi.mpr ht
      have h2 : ∀ n : ℕ, t ∉ Ioc (0 : ℝ) (n : ℝ) := fun n hmem ↦ absurd hmem.1 ht.not_gt
      simp [f, g, h1, h2]
    · obtain ⟨N, hN⟩ := exists_nat_gt t
      have hev : (fun n : ℕ ↦ g n t) =ᶠ[atTop] fun _ ↦ f t := by
        filter_upwards [eventually_ge_atTop N] with n hn
        have htn : t ≤ (n : ℝ) := hN.le.trans (Nat.cast_le.mpr hn)
        simp [f, g, ht, htn]
      exact tendsto_const_nhds.congr' hev.symm
  have hlim_lint := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hg_meas n).aemeasurable) (Eventually.of_forall fun t _ _ hmn ↦ hg_mono hmn t)
    hg_tendsto
  have hg_eval : ∀ n : ℕ, ∫⁻ t, g n t =
      ENNReal.ofReal ((C / k) * (1 - Real.exp (-k * (n : ℝ)))) := by
    intro n
    rw [lintegral_indicator measurableSet_Ioc]
    have hint_on : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-k * t)) (Ioc (0 : ℝ) (n : ℝ)) :=
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) (n : ℝ))] fun t : ℝ ↦ C * Real.exp (-k * t) :=
      Eventually.of_forall fun t ↦ mul_nonneg hC.le (Real.exp_pos _).le
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on hnn,
      ← intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    have hd : ∀ t ∈ uIcc (0 : ℝ) (n : ℝ),
        HasDerivAt (fun s : ℝ ↦ -(C / k) * Real.exp (-k * s)) (C * Real.exp (-k * t)) t := by
      intro t _
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-k * s)) (-k * Real.exp (-k * t)) t := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_exp (-k * t)).comp t ((hasDerivAt_id t).const_mul (-k))
      convert hexp.const_mul (-(C / k)) using 1
      field_simp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 n)
    rw [hftc]
    congr 1
    simp only [mul_zero, Real.exp_zero]
    ring
  have hlim_val : Tendsto (fun n : ℕ ↦ ∫⁻ t, g n t) atTop (𝓝 (ENNReal.ofReal (C / k))) := by
    simp_rw [hg_eval]
    have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-k * (n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ -k * x) atTop atBot :=
        tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos hk) tendsto_id
      exact Real.tendsto_exp_atBot.comp (h1.comp tendsto_natCast_atTop_atTop)
    have hr_lim : Tendsto (fun n : ℕ ↦ (C / k) * (1 - Real.exp (-k * (n : ℝ))))
        atTop (𝓝 (C / k)) := by
      simpa using (tendsto_const_nhds (x := C / k)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim)
    exact ENNReal.tendsto_ofReal hr_lim
  rw [← lintegral_indicator measurableSet_Ioi]
  exact tendsto_nhds_unique hlim_lint hlim_val

section LinearConvectionExample

/-- Exponentially weighted $L^2$ CLF $V(u) = \int_0^1 e^{-\frac{2}{\epsilon}x} u(x)^2 \, dx$
for the Dirichlet-actuated linear convective PDE on $[0, 1]$. -/
noncomputable def weightedConvectionLyapunov (ε : ℝ) (w : C1RightZero) : ℝ :=
  ∫ x in (0 : ℝ)..1, Real.exp (-(2 / ε) * x) * c1Extend w x ^ 2

/-- Definitional unfolding of `weightedConvectionLyapunov`. -/
theorem weightedConvectionLyapunov_def (ε : ℝ) (w : C1RightZero) :
    weightedConvectionLyapunov ε w =
      ∫ x in (0 : ℝ)..1, Real.exp (-(2 / ε) * x) * c1Extend w x ^ 2 :=
  rfl

/-- Unforced CLF drift functional
$\phi(u) = \frac{2}{\epsilon} V(u) + 2 \int_0^1 e^{-\frac{2}{\epsilon}x} u(x)\mathcal{R}(u)(x)\,dx
- 2\epsilon \int_0^1 e^{-\frac{2}{\epsilon}x} u_x(x)^2\,dx$ for the linear convective PDE. -/
noncomputable def weightedConvectionPhi (ε : ℝ) (R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ))
    (w : C1RightZero) : ℝ :=
  (2 / ε) * weightedConvectionLyapunov ε w +
    2 * (∫ x in (0 : ℝ)..1,
      Real.exp (-(2 / ε) * x) * c1Extend w x * R w (projIcc 0 1 zero_le_one x)) -
    2 * ε * ∫ x in (0 : ℝ)..1, Real.exp (-(2 / ε) * x) * c1DerivExtend w x ^ 2

/-- Definitional unfolding of `weightedConvectionPhi`. -/
theorem weightedConvectionPhi_def (ε : ℝ) (R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ))
    (w : C1RightZero) :
    weightedConvectionPhi ε R w =
      (2 / ε) * weightedConvectionLyapunov ε w +
        2 * (∫ x in (0 : ℝ)..1,
          Real.exp (-(2 / ε) * x) * c1Extend w x * R w (projIcc 0 1 zero_le_one x)) -
        2 * ε * ∫ x in (0 : ℝ)..1, Real.exp (-(2 / ε) * x) * c1DerivExtend w x ^ 2 :=
  rfl

/-- Input-coupling functional $\beta(u) = -2\epsilon u_x(0)$ for the linear convective PDE. -/
noncomputable def weightedConvectionBeta (ε : ℝ) (w : C1RightZero) : ℝ :=
  -2 * ε * c1DerivExtend w 0

/-- Definitional unfolding of `weightedConvectionBeta`. -/
theorem weightedConvectionBeta_def (ε : ℝ) (w : C1RightZero) :
    weightedConvectionBeta ε w = -2 * ε * c1DerivExtend w 0 :=
  rfl

private lemma weightedConvection_regularity {ε : ℝ} {R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ)}
    (hR_cont : Continuous R) (hR0 : R 0 = 0) :
    weightedConvectionLyapunov ε 0 = 0 ∧
      (∀ w ≠ 0, 0 < weightedConvectionLyapunov ε w) ∧
      Continuous (weightedConvectionLyapunov ε) ∧
      Continuous (weightedConvectionPhi ε R) ∧
      Continuous (weightedConvectionBeta ε) ∧
      weightedConvectionPhi ε R 0 = 0 ∧
      weightedConvectionBeta ε 0 = 0 := by
  have hV0 : weightedConvectionLyapunov ε 0 = 0 := by simp [weightedConvectionLyapunov_def]
  have hV_pos : ∀ w ≠ 0, 0 < weightedConvectionLyapunov ε w :=
    fun w hw ↦ weightedL2_pos_of_ne_zero (-(2 / ε)) hw
  have hV_cont : Continuous (weightedConvectionLyapunov ε) :=
    continuous_weightedL2 (-(2 / ε))
  have hφ_cont : Continuous (weightedConvectionPhi ε R) := by
    have h1 : Continuous (fun w : C1RightZero ↦ (2 / ε) * weightedConvectionLyapunov ε w) :=
      continuous_const.mul hV_cont
    have h2 : Continuous (fun w : C1RightZero ↦ 2 * ∫ x in (0 : ℝ)..1,
        Real.exp (-(2 / ε) * x) * c1Extend w x * R w (projIcc 0 1 zero_le_one x)) :=
      continuous_const.mul (continuous_weightedReaction (-(2 / ε)) hR_cont)
    have h3 : Continuous (fun w : C1RightZero ↦ 2 * ε *
        ∫ x in (0 : ℝ)..1, Real.exp (-(2 / ε) * x) * c1DerivExtend w x ^ 2) :=
      continuous_const.mul (continuous_weightedDerivL2 (-(2 / ε)))
    exact (h1.add h2).sub h3
  have hβ_cont : Continuous (weightedConvectionBeta ε) :=
    continuous_const.mul continuous_deriv_zero_c1RightZero
  have hφ0 : weightedConvectionPhi ε R 0 = 0 := by
    simp [weightedConvectionPhi_def, weightedConvectionLyapunov_def, hR0]
  have hβ0 : weightedConvectionBeta ε 0 = 0 := by simp [weightedConvectionBeta_def]
  exact ⟨hV0, hV_pos, hV_cont, hφ_cont, hβ_cont, hφ0, hβ0⟩

private lemma unweightedL2_linearConvection_hasDerivAt {ε : ℝ}
    (R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ))
    {u : ℝ → C1RightZero} {uxx ut : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0))
    (hbc0 : ∀ t ∈ Ioi (0 : ℝ), c1Extend (u t) 0 = v t)
    (huxx : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (c1DerivExtend (u t)) (uxx t x) x)
    (huxx_cont : ∀ t ∈ Ioi (0 : ℝ), ContinuousOn (uxx t) (uIcc 0 1))
    (hut : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ c1Extend (u s) x) (ut t x) t)
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ut p.1 p.2) (Ioi 0 ×ˢ uIcc 0 1))
    (hpde : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
      ut t x = ε * uxx t x - c1DerivExtend (u t) x +
        R (u t) (projIcc 0 1 zero_le_one x))
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, c1Extend (u s) x ^ 2)
      (2 * ((∫ x in (0 : ℝ)..1, c1Extend (u t) x * R (u t) (projIcc 0 1 zero_le_one x)) -
          ε * ∫ x in (0 : ℝ)..1, c1DerivExtend (u t) x ^ 2) -
        2 * ε * c1DerivExtend (u t) 0 * v t + v t ^ 2) t := by
  have hd_raw := hasDerivAt_weightedL2 0 hu_cont hut hut_cont ht
  have hd : HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, c1Extend (u s) x ^ 2)
      (2 * ∫ x in (0 : ℝ)..1, c1Extend (u t) x * ut t x) t := by
    have hcongr : (fun s ↦ ∫ x in (0 : ℝ)..1, c1Extend (u s) x ^ 2) =
        fun s ↦ ∫ x in (0 : ℝ)..1, Real.exp (0 * x) * c1Extend (u s) x ^ 2 := by
      ext s
      simp
    rw [hcongr]
    convert hd_raw using 1
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp
  have hibp_xx := integral_exp_mul_val_mul_uxx 0 (u t) (huxx t ht) (huxx_cont t ht)
  simp only [zero_mul, Real.exp_zero, one_mul, sub_zero] at hibp_xx
  have hibp_ux := integral_exp_mul_val_mul_ux 0 (u t)
  simp only [zero_mul, Real.exp_zero, one_mul, zero_div, sub_zero] at hibp_ux
  have i1 : IntervalIntegrable (fun x ↦ ε * (c1Extend (u t) x * uxx t x)) volume 0 1 :=
    (continuousOn_const.mul ((continuous_c1Extend (u t)).continuousOn.mul
      (huxx_cont t ht))).intervalIntegrable
  have i2 : IntervalIntegrable (fun x ↦ c1Extend (u t) x * c1DerivExtend (u t) x) volume 0 1 :=
    ((continuous_c1Extend (u t)).mul (continuous_c1DerivExtend (u t))).intervalIntegrable 0 1
  have i3 : IntervalIntegrable
      (fun x ↦ c1Extend (u t) x * R (u t) (projIcc 0 1 zero_le_one x)) volume 0 1 :=
    ((continuous_c1Extend (u t)).mul
      ((R (u t)).continuous.comp continuous_projIcc)).intervalIntegrable 0 1
  have hcongr : ∫ x in (0 : ℝ)..1, c1Extend (u t) x * ut t x =
      ∫ x in (0 : ℝ)..1,
        (ε * (c1Extend (u t) x * uxx t x) -
          c1Extend (u t) x * c1DerivExtend (u t) x) +
          c1Extend (u t) x * R (u t) (projIcc 0 1 zero_le_one x) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [(MeasureTheory.Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)).symm] with x hx_eq hx
    have hx' : x ∈ Ioo (0 : ℝ) 1 := hx_eq.mp hx
    rw [hpde t ht x hx']
    ring
  rw [hcongr, intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul] at hd
  convert hd using 1
  rw [hibp_xx, hibp_ux, hbc0 t ht]
  ring

private lemma weightedConvection_hasDerivAt_clf {ε : ℝ} (hε : ε ≠ 0)
    (R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ))
    {u : ℝ → C1RightZero} {uxx ut : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0))
    (hbc0 : ∀ t ∈ Ioi (0 : ℝ), c1Extend (u t) 0 = v t)
    (huxx : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (c1DerivExtend (u t)) (uxx t x) x)
    (huxx_cont : ∀ t ∈ Ioi (0 : ℝ), ContinuousOn (uxx t) (uIcc 0 1))
    (hut : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ c1Extend (u s) x) (ut t x) t)
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ut p.1 p.2) (Ioi 0 ×ˢ uIcc 0 1))
    (hpde : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
      ut t x = ε * uxx t x - c1DerivExtend (u t) x +
        R (u t) (projIcc 0 1 zero_le_one x))
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun s ↦ weightedConvectionLyapunov ε (u s))
      (weightedConvectionPhi ε R (u t) + weightedConvectionBeta ε (u t) * v t - v t ^ 2) t := by
  let σ : ℝ := -(2 / ε)
  have hd := hasDerivAt_weightedL2 σ hu_cont hut hut_cont ht
  have hibp_xx := integral_exp_mul_val_mul_uxx σ (u t) (huxx t ht) (huxx_cont t ht)
  have hibp_ux := integral_exp_mul_val_mul_ux σ (u t)
  have hexp_cont : Continuous (fun x : ℝ ↦ Real.exp (σ * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have i1 : IntervalIntegrable
      (fun x ↦ ε * (Real.exp (σ * x) * c1Extend (u t) x * uxx t x)) volume 0 1 :=
    (continuousOn_const.mul ((hexp_cont.continuousOn.mul
      (continuous_c1Extend (u t)).continuousOn).mul (huxx_cont t ht))).intervalIntegrable
  have i2 : IntervalIntegrable
      (fun x ↦ Real.exp (σ * x) * c1Extend (u t) x * c1DerivExtend (u t) x) volume 0 1 :=
    ((hexp_cont.mul (continuous_c1Extend (u t))).mul
      (continuous_c1DerivExtend (u t))).intervalIntegrable 0 1
  have i3 : IntervalIntegrable
      (fun x ↦ Real.exp (σ * x) * c1Extend (u t) x * R (u t) (projIcc 0 1 zero_le_one x))
      volume 0 1 :=
    ((hexp_cont.mul (continuous_c1Extend (u t))).mul
      ((R (u t)).continuous.comp continuous_projIcc)).intervalIntegrable 0 1
  have hcongr : ∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1Extend (u t) x * ut t x =
      ∫ x in (0 : ℝ)..1,
        (ε * (Real.exp (σ * x) * c1Extend (u t) x * uxx t x) -
          Real.exp (σ * x) * c1Extend (u t) x * c1DerivExtend (u t) x) +
          Real.exp (σ * x) * c1Extend (u t) x * R (u t) (projIcc 0 1 zero_le_one x) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [(MeasureTheory.Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)).symm] with x hx_eq hx
    have hx' : x ∈ Ioo (0 : ℝ) 1 := hx_eq.mp hx
    rw [hpde t ht x hx']
    ring
  rw [hcongr, intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul] at hd
  change HasDerivAt (fun s ↦ weightedConvectionLyapunov ε (u s))
    (2 * (ε * (∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1Extend (u t) x * uxx t x) -
      (∫ x in (0 : ℝ)..1, Real.exp (σ * x) * c1Extend (u t) x * c1DerivExtend (u t) x) +
      ∫ x in (0 : ℝ)..1,
        Real.exp (σ * x) * c1Extend (u t) x * R (u t) (projIcc 0 1 zero_le_one x))) t at hd
  convert hd using 1
  rw [hibp_xx, hibp_ux, hbc0 t ht, weightedConvectionPhi_def, weightedConvectionBeta_def,
    weightedConvectionLyapunov_def]
  dsimp only [σ]
  field_simp
  ring

private lemma weightedConvection_norm_equiv {ε : ℝ} (hε : 0 < ε) (w : C1RightZero) :
    Real.exp (-(2 / ε)) * (∫ x in (0 : ℝ)..1, c1Extend w x ^ 2) ≤
        weightedConvectionLyapunov ε w ∧
      weightedConvectionLyapunov ε w ≤ ∫ x in (0 : ℝ)..1, c1Extend w x ^ 2 := by
  have hi_unw : IntervalIntegrable (fun x ↦ c1Extend w x ^ 2) volume 0 1 :=
    ((continuous_c1Extend w).pow 2).intervalIntegrable 0 1
  have hi_w : IntervalIntegrable
      (fun x ↦ Real.exp (-(2 / ε) * x) * c1Extend w x ^ 2) volume 0 1 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_c1Extend w).pow 2)).intervalIntegrable 0 1
  refine ⟨?_, ?_⟩
  · rw [weightedConvectionLyapunov_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one (hi_unw.const_mul _) hi_w fun x hx ↦ ?_
    have hexp : Real.exp (-(2 / ε)) ≤ Real.exp (-(2 / ε) * x) := by
      refine Real.exp_le_exp.mpr ?_
      have hpos : 0 < 2 / ε := div_pos zero_lt_two hε
      nlinarith [hx.1, hx.2]
    exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  · rw [weightedConvectionLyapunov_def]
    refine intervalIntegral.integral_mono_on zero_le_one hi_w hi_unw fun x hx ↦ ?_
    have hexp : Real.exp (-(2 / ε) * x) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hx.1)
    simpa using mul_le_mul_of_nonneg_right hexp (sq_nonneg _)

/-- **Example 3 (`\label{ex3}`, lines 375--406)**:
For the linear convective PDE $u_t = \epsilon u_{xx} - u_x + \mathcal{R}(u)$ on $[0, 1]$ with
$\epsilon > 0$, $u(0) = v$, $u(1) = 0$, and continuous $\mathcal{R}$ satisfying
$\mathcal{R}(0) = 0$:
1. along every classical solution $(u, v)$, the unweighted $L^2$ functional satisfies
   $\frac{d}{dt}\int_0^1 u^2\,dx = 2(\int_0^1 u\mathcal{R}(u)\,dx - \epsilon \int_0^1 u_x^2\,dx)
   - 2\epsilon u_x(0) v + v^2$ (bounded below by $\phi_0 - \beta_0^2 / 4$ for all $v$, failing
   the CLF property);
2. the exponentially weighted $L^2$ functional $V(w) = \int_0^1 e^{-\frac{2}{\epsilon}x} w^2\,dx$
   is positive definite, continuous, equivalent to the $L^2$ norm via
   $e^{-2/\epsilon} \int_0^1 w^2\,dx \le V(w) \le \int_0^1 w^2\,dx$, and has continuous
   $\phi, \beta$ vanishing at $0$;
3. along every classical solution $(u, v)$, $\frac{d}{dt} V(u(t)) = \phi(u(t)) + \beta(u(t)) v(t)
   - v(t)^2$, forming a valid quadratic CLF trajectory minimized by both $\kappa_q^*$ and
   $\beta - \kappa_q^*$ with repaired Theorem 2 weight
   $R_q(w)^{-1} = m(|\phi(w)| + \alpha(V(w)))$ and minimum cost $2m V(u(0))$;
4. both $\kappa_q^*$ and $\beta - \kappa_q^*$ are continuous, vanish at $0$, enforce
   $\dot{V} \le -\alpha(V)$, and drive $V(u(t)) \to 0$, and $\kappa_s^*$ reduces control effort
   while preserving dissipation and minimum cost. -/
theorem example_three_linear_convection_clf
    (ε : ℝ) (hε : 0 < ε) (R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ))
    (hR_cont : Continuous R) (hR0 : R 0 = 0)
    (m : ℝ) (hm : 2 ≤ m) (α : ℝ → ℝ) (hα : ODE.IsClassKInf α) :
    (∀ φ₀ β₀ z : ℝ, φ₀ - β₀ ^ 2 / 4 ≤ φ₀ + β₀ * z + z ^ 2) ∧
    (weightedConvectionLyapunov ε 0 = 0 ∧
      (∀ w ≠ 0, 0 < weightedConvectionLyapunov ε w) ∧
      (∀ w : C1RightZero,
        Real.exp (-(2 / ε)) * (∫ x in (0 : ℝ)..1, c1Extend w x ^ 2) ≤
          weightedConvectionLyapunov ε w ∧
        weightedConvectionLyapunov ε w ≤ ∫ x in (0 : ℝ)..1, c1Extend w x ^ 2) ∧
      Continuous (weightedConvectionLyapunov ε) ∧
      Continuous (weightedConvectionPhi ε R) ∧
      Continuous (weightedConvectionBeta ε) ∧
      weightedConvectionPhi ε R 0 = 0 ∧
      weightedConvectionBeta ε 0 = 0) ∧
    (∀ {u : ℝ → C1RightZero} {uxx ut : ℝ → ℝ → ℝ} {v : ℝ → ℝ},
      Continuous u → Continuous v →
      (∀ t ∈ Ioi (0 : ℝ), c1Extend (u t) 0 = v t) →
      (∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (c1DerivExtend (u t)) (uxx t x) x) →
      (∀ t ∈ Ioi (0 : ℝ), ContinuousOn (uxx t) (uIcc 0 1)) →
      (∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ c1Extend (u s) x) (ut t x) t) →
      ContinuousOn (fun p : ℝ × ℝ ↦ ut p.1 p.2) (Ioi 0 ×ˢ uIcc 0 1) →
      (∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
        ut t x = ε * uxx t x - c1DerivExtend (u t) x +
          R (u t) (projIcc 0 1 zero_le_one x)) →
      (∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, c1Extend (u s) x ^ 2)
        (2 * ((∫ x in (0 : ℝ)..1, c1Extend (u t) x * R (u t) (projIcc 0 1 zero_le_one x)) -
            ε * ∫ x in (0 : ℝ)..1, c1DerivExtend (u t) x ^ 2) -
          2 * ε * c1DerivExtend (u t) 0 * v t + v t ^ 2) t) ∧
      (∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ weightedConvectionLyapunov ε (u s))
        (weightedConvectionPhi ε R (u t) + weightedConvectionBeta ε (u t) * v t - v t ^ 2) t) ∧
      Dynamics.IsCLFTrajectory (weightedConvectionLyapunov ε) (weightedConvectionPhi ε R)
        (fun w z ↦ weightedConvectionBeta ε w * z - z ^ 2) u v ∧
      (Tendsto (fun t ↦ weightedConvectionLyapunov ε (u t)) atTop (𝓝 0) →
        ENNReal.ofReal (2 * m * weightedConvectionLyapunov ε (u 0)) ≤
          Dynamics.quadCost m (weightedConvectionLyapunov ε)
            (weightedConvectionPhi ε R) (weightedConvectionBeta ε) α u v ∧
        (Dynamics.quadCost m (weightedConvectionLyapunov ε)
            (weightedConvectionPhi ε R) (weightedConvectionBeta ε) α u v =
            ENNReal.ofReal (2 * m * weightedConvectionLyapunov ε (u 0)) ↔
          ∀ᵐ t ∂(volume.restrict (Ioi 0)),
            v t = Dynamics.quadLyapunovOptKappa m
              (weightedConvectionPhi ε R (u t)) (weightedConvectionBeta ε (u t))
              (weightedConvectionLyapunov ε (u t)) α ∨
            v t = Dynamics.quadLyapunovDualKappa m
              (weightedConvectionPhi ε R (u t)) (weightedConvectionBeta ε (u t))
              (weightedConvectionLyapunov ε (u t)) α))) ∧
    (∀ w : C1RightZero,
      Dynamics.quadInvWeight m (weightedConvectionPhi ε R w) (weightedConvectionLyapunov ε w) α =
        m * (|weightedConvectionPhi ε R w| + α (weightedConvectionLyapunov ε w))) ∧
    (Continuous (fun w : C1RightZero ↦
        Dynamics.quadLyapunovOptKappa m
          (weightedConvectionPhi ε R w) (weightedConvectionBeta ε w)
          (weightedConvectionLyapunov ε w) α) ∧
      Continuous (fun w : C1RightZero ↦
        Dynamics.quadLyapunovDualKappa m
          (weightedConvectionPhi ε R w) (weightedConvectionBeta ε w)
          (weightedConvectionLyapunov ε w) α) ∧
      (∀ w : C1RightZero,
        |Dynamics.quadLyapunovSwitchKappa m
            (weightedConvectionPhi ε R w) (weightedConvectionBeta ε w)
            (weightedConvectionLyapunov ε w) α| ≤
          |Dynamics.quadLyapunovOptKappa m
            (weightedConvectionPhi ε R w) (weightedConvectionBeta ε w)
            (weightedConvectionLyapunov ε w) α|)) := by
  obtain ⟨hV0, hV_pos, hV_cont, hφ_cont, hβ_cont, hφ0, hβ0⟩ :=
    weightedConvection_regularity (ε := ε) hR_cont hR0
  have hthm := theorem_two_quadratic_inverse_optimal m hm (weightedConvectionLyapunov ε)
    (weightedConvectionPhi ε R) (weightedConvectionBeta ε) α
    hV0 hV_pos hφ_cont hβ_cont hφ0 hβ0 hα hV_cont
  have hV_nn : ∀ w : C1RightZero, 0 ≤ weightedConvectionLyapunov ε w := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · exact le_of_eq hV0.symm
    · exact (hV_pos w hw).le
  have hα_cont : Continuous (α ∘ weightedConvectionLyapunov ε) := by
    rw [continuous_iff_continuousAt]
    intro w
    exact (hα.isClassK.continuousOn _ (hV_nn w)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hV_cont.continuousAt.tendsto (Eventually.of_forall hV_nn))
  have hsw := (switching_dissipation_and_inverse_optimality m hm (weightedConvectionLyapunov ε)
    (weightedConvectionPhi ε R) (weightedConvectionBeta ε) α hV_nn hα).1
  refine ⟨fun φ₀ β₀ z ↦ by nlinarith [sq_nonneg (z + β₀ / 2)],
    ⟨hV0, hV_pos, fun w ↦ weightedConvection_norm_equiv hε w,
      hV_cont, hφ_cont, hβ_cont, hφ0, hβ0⟩, ?_,
    fun w ↦ by rw [Dynamics.quadInvWeight_def, Dynamics.quadLyapunovTheta_def],
    ⟨hthm.2.2.1, hthm.2.2.2.1, fun w ↦ (hsw w).2.2.2.1⟩⟩
  intro u uxx ut v hu_cont hv_cont hbc0 huxx huxx_cont hut hut_cont hpde
  have hunw : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..1, c1Extend (u s) x ^ 2)
      (2 * ((∫ x in (0 : ℝ)..1, c1Extend (u t) x * R (u t) (projIcc 0 1 zero_le_one x)) -
          ε * ∫ x in (0 : ℝ)..1, c1DerivExtend (u t) x ^ 2) -
        2 * ε * c1DerivExtend (u t) 0 * v t + v t ^ 2) t :=
    fun t ht ↦ unweightedL2_linearConvection_hasDerivAt R hu_cont.continuousOn hbc0
      huxx huxx_cont hut hut_cont hpde ht
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ weightedConvectionLyapunov ε (u s))
      (weightedConvectionPhi ε R (u t) + weightedConvectionBeta ε (u t) * v t - v t ^ 2) t :=
    fun t ht ↦ weightedConvection_hasDerivAt_clf hε.ne' R hu_cont.continuousOn hbc0
      huxx huxx_cont hut hut_cont hpde ht
  have hp_cont :
      Continuous (fun p : C1RightZero × ℝ ↦ weightedConvectionBeta ε p.1 * p.2 - p.2 ^ 2) :=
    ((hβ_cont.comp continuous_fst).mul continuous_snd).sub (continuous_snd.pow 2)
  have htraj : Dynamics.IsCLFTrajectory (weightedConvectionLyapunov ε) (weightedConvectionPhi ε R)
      (fun w z ↦ weightedConvectionBeta ε w * z - z ^ 2) u v :=
    isCLFTrajectory_on_c1RightZero (weightedConvectionLyapunov ε) (weightedConvectionPhi ε R)
      (fun w z ↦ weightedConvectionBeta ε w * z - z ^ 2) hV_cont hφ_cont hp_cont hu_cont hv_cont
      fun t ht ↦ by simpa only [add_sub_assoc] using hderiv t ht
  refine ⟨hunw, hderiv, htraj, fun hlim ↦ hthm.2.2.2.2.2.2.2.2 htraj hlim
    (hφ_cont.comp hu_cont).measurable (hβ_cont.comp hu_cont).measurable
    hv_cont.measurable (hα_cont.comp hu_cont).measurable⟩

/-- **Explicit classical PDE solution and source erratum disproof for Example 3 (`\label{ex3}`,
eq. (401)--(404))**:
With $\epsilon = 1$, $m = 2$, $c_V = \int_0^1 e^{-2x} (1 - x^2)^2\,dx > 0$,
$\alpha(r) = \frac{1}{8 c_V} r \in \mathcal{K}_\infty$, and continuous linear operator
$\mathcal{R}(w)(x) = w(0)\bigl(-\frac{9}{16 c_V}(1 - x^2) + 2(1 - x)\bigr)$, the profile
$u(t)(x) = \exp(-\frac{9}{16 c_V} \max t 0)(1 - x^2) \in \mathrm{C1RightZero}$ solves
$u_t = u_{xx} - u_x + \mathcal{R}(u)$ identically on $(0, \infty) \times (0, 1)$ with boundary
control $v(t) = u(t)(0) = \kappa_q^*(u(t))$, $V(u(0)) = c_V > 0$, and $V(u(t)) \to 0$.
Under Theorem 2 ($R_q^{-1} = m\theta$), $\mathcal{J}_q(u, v) = \mathrm{ENNReal.ofReal}(4 c_V) =
2m V(u(0))$, whereas substituting the printed formula $R_{q,\mathrm{print}}^{-1} :=
m^2(|\phi| + \alpha(V))$ from eq. (403)--(404) yields $\mathrm{ENNReal.ofReal}(\frac{28}{9} c_V)
\neq \mathrm{ENNReal.ofReal}(4 c_V)$ when keeping Theorem 2's $L_q$ (Reading A) and
$\mathrm{ENNReal.ofReal}(\frac{44}{9} c_V) \neq \mathrm{ENNReal.ofReal}(4 c_V)$ when also
substituting $R_{q,\mathrm{print}}^{-1}$ into $L_q$ in eq. (401)--(402) (Reading B). -/
theorem example_three_explicit_pde_solution_and_erratum :
    let cV : ℝ := ∫ x in (0 : ℝ)..1, Real.exp (-2 * x) * (1 - x ^ 2) ^ 2
    let kernel : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ -(9 / (16 * cV)) * (1 - (x : ℝ) ^ 2) + 2 * (1 - (x : ℝ)), by fun_prop⟩
    let R_lin : C1RightZero → C(Icc (0 : ℝ) 1, ℝ) :=
      fun w ↦ c1Extend w 0 • kernel
    let α : ℝ → ℝ := fun r ↦ (1 / (8 * cV)) * r
    let a : ℝ → ℝ := fun t ↦ Real.exp (-(9 / (16 * cV)) * max t 0)
    let u : ℝ → C1RightZero := fun t ↦
      mkC1RightZero (fun x ↦ a t * (1 - x ^ 2)) (fun x ↦ -2 * a t * x)
        (by fun_prop) (by fun_prop)
        (fun x _ ↦ by
          convert ((hasDerivAt_pow 2 x).const_sub 1).const_mul (a t) using 1
          ring)
        (by norm_num)
    let uxx : ℝ → ℝ → ℝ := fun t _ ↦ -2 * a t
    let ut : ℝ → ℝ → ℝ := fun t x ↦ -(9 / (16 * cV)) * a t * (1 - x ^ 2)
    let v : ℝ → ℝ := fun t ↦ c1Extend (u t) 0
    let Rinv_printed : C1RightZero → ℝ :=
      fun w ↦ 2 ^ 2 * (|weightedConvectionPhi 1 R_lin w| + α (weightedConvectionLyapunov 1 w))
    let costA : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (Dynamics.quadStateCost 2
          (weightedConvectionPhi 1 R_lin (u t)) (weightedConvectionLyapunov 1 (u t)) α) +
        Dynamics.invNonneg (Rinv_printed (u t)) *
          ENNReal.ofReal ((weightedConvectionBeta 1 (u t) - v t) ^ 2 * v t ^ 2)
    let costB : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (-2 * 2 * (weightedConvectionPhi 1 R_lin (u t) - Rinv_printed (u t)) +
          2 * (2 - 2) * Rinv_printed (u t)) +
        Dynamics.invNonneg (Rinv_printed (u t)) *
          ENNReal.ofReal ((weightedConvectionBeta 1 (u t) - v t) ^ 2 * v t ^ 2)
    0 < cV ∧ Continuous R_lin ∧ R_lin 0 = 0 ∧ ODE.IsClassKInf α ∧
      (∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s ↦ c1Extend (u s) x) (ut t x) t ∧
        HasDerivAt (c1DerivExtend (u t)) (uxx t x) x ∧
        ut t x = 1 * uxx t x - c1DerivExtend (u t) x +
          R_lin (u t) (projIcc 0 1 zero_le_one x)) ∧
      (∀ t : ℝ, c1Extend (u t) 1 = 0) ∧
      (∀ t ≥ 0, v t = a t ∧
        Dynamics.quadLyapunovOptKappa 2
          (weightedConvectionPhi 1 R_lin (u t)) (weightedConvectionBeta 1 (u t))
          (weightedConvectionLyapunov 1 (u t)) α = a t) ∧
      Dynamics.IsCLFTrajectory (weightedConvectionLyapunov 1) (weightedConvectionPhi 1 R_lin)
        (fun w z ↦ weightedConvectionBeta 1 w * z - z ^ 2) u v ∧
      Tendsto (fun t ↦ weightedConvectionLyapunov 1 (u t)) atTop (𝓝 0) ∧
      weightedConvectionLyapunov 1 (u 0) = cV ∧
      Dynamics.quadCost 2 (weightedConvectionLyapunov 1)
          (weightedConvectionPhi 1 R_lin) (weightedConvectionBeta 1) α u v =
        ENNReal.ofReal (4 * cV) ∧
      costA = ENNReal.ofReal (28 / 9 * cV) ∧ costA ≠ ENNReal.ofReal (4 * cV) ∧
      costB = ENNReal.ofReal (44 / 9 * cV) ∧ costB ≠ ENNReal.ofReal (4 * cV) := by
  intro cV kernel R_lin α a u uxx ut v Rinv_printed costA costB
  have hcV_pos : 0 < cV := by
    have hcont : Continuous (fun x : ℝ ↦ Real.exp (-2 * x) * (1 - x ^ 2) ^ 2) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (by fun_prop)
    refine intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
      (fun x _ ↦ by positivity) ⟨0, left_mem_Icc.mpr zero_le_one, by norm_num⟩
  have hd_quad : ∀ c x : ℝ, HasDerivAt (fun y : ℝ ↦ c * (1 - y ^ 2)) (-2 * c * x) x := by
    intro c x
    convert ((hasDerivAt_pow 2 x).const_sub 1).const_mul c using 1
    ring
  have hu_val : ∀ t : ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
      c1Extend (u t) x = a t * (1 - x ^ 2) := fun t x hx ↦
    mkC1RightZero_c1Extend hx
  have hu_deriv_x : ∀ t : ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
      c1DerivExtend (u t) x = -2 * a t * x := fun t x hx ↦
    mkC1RightZero_c1DerivExtend hx
  have hval0_cont : Continuous (fun w : C1RightZero ↦ c1Extend w 0) := by
    have heq : (fun w : C1RightZero ↦ c1Extend w 0) =
        fun w : C1RightZero ↦ w.1.1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
      ext w
      simp [c1Extend_def]
    rw [heq]
    exact continuous_eval.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)
  have hR_cont : Continuous R_lin := hval0_cont.smul continuous_const
  have hR0 : R_lin 0 = 0 := by simp [R_lin]
  have hα : ODE.IsClassKInf α := by
    have hk : 0 < 1 / (8 * cV) := by positivity
    refine ⟨⟨(continuous_const.mul continuous_id).continuousOn, by simp [α],
      fun x _ y _ hxy ↦ mul_lt_mul_of_pos_left hxy hk⟩,
      Tendsto.const_mul_atTop hk tendsto_id⟩
  have ha_pos : ∀ t : ℝ, 0 < a t := fun t ↦ Real.exp_pos _
  have ha_cont : Continuous a :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))
  have hu_cont : Continuous u := by
    have heq : u = fun t ↦ mkC1RightZero (fun x ↦ a t * (1 - x ^ 2))
        (fun x ↦ a t * (-2 * x))
        (continuousOn_const.mul (by fun_prop))
        (continuousOn_const.mul (by fun_prop))
        (fun x _ ↦ by
          convert hd_quad (a t) x using 1
          ring)
        (by simp) := by
      ext1 t
      ext1
      refine Prod.ext ?_ ?_ <;> ext ⟨x, _⟩ <;> simp [u]; ring
    rw [heq]
    exact continuous_mkC1RightZero_smul ha_cont (fun x ↦ 1 - x ^ 2) (fun x ↦ -2 * x)
      (by fun_prop) (by fun_prop)
      (fun x _ ↦ by simpa using hd_quad 1 x)
      (by norm_num)
  have ha_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt a (-(9 / (16 * cV)) * a t) t := by
    intro t (ht : 0 < t)
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(9 / (16 * cV)) * s))
        (-(9 / (16 * cV)) * Real.exp (-(9 / (16 * cV)) * t)) t := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (-(9 / (16 * cV)) * t)).comp t
          ((hasDerivAt_id t).const_mul (-(9 / (16 * cV))))
    have hev : (fun s : ℝ ↦ Real.exp (-(9 / (16 * cV)) * s)) =ᶠ[𝓝 t] a := by
      filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
      dsimp only [a]
      rw [max_eq_left hs.le]
    have hd2 := hd1.congr_of_eventuallyEq hev.symm
    dsimp only [a]
    rwa [max_eq_left ht.le]
  have hdt_all : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ c1Extend (u s) x) (ut t x) t := by
    intro t ht x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hcongr_t : (fun s ↦ c1Extend (u s) x) = fun s ↦ a s * (1 - x ^ 2) := by
      ext s
      exact hu_val s x hx
    rw [hcongr_t]
    convert (ha_deriv t ht).mul_const (1 - x ^ 2) using 1
  have hpde_all : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ c1Extend (u s) x) (ut t x) t ∧
      HasDerivAt (c1DerivExtend (u t)) (uxx t x) x ∧
      ut t x = 1 * uxx t x - c1DerivExtend (u t) x +
        R_lin (u t) (projIcc 0 1 zero_le_one x) := by
    intro t ht x hx
    have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hx_uicc : x ∈ uIcc (0 : ℝ) 1 := (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ hx_icc
    refine ⟨hdt_all t ht x hx_uicc, ?_, ?_⟩
    · have hev : c1DerivExtend (u t) =ᶠ[𝓝 x] fun y ↦ -2 * a t * y := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact hu_deriv_x t y (Ioo_subset_Icc_self hy)
      have hdx : HasDerivAt (fun y : ℝ ↦ -2 * a t * y) (-2 * a t) x := by
        simpa using (hasDerivAt_id x).const_mul (-2 * a t)
      exact hdx.congr_of_eventuallyEq hev
    · rw [hu_deriv_x t x hx_icc, projIcc_of_mem zero_le_one hx_icc]
      dsimp only [R_lin, kernel]
      rw [ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul,
        hu_val t 0 (left_mem_Icc.mpr zero_le_one)]
      dsimp only [ut, uxx]
      ring
  have hV_eq : ∀ t : ℝ, weightedConvectionLyapunov 1 (u t) = cV * a t ^ 2 := by
    intro t
    have hcongr : ∫ x in (0 : ℝ)..1, Real.exp (-(2 / 1) * x) * c1Extend (u t) x ^ 2 =
        ∫ x in (0 : ℝ)..1, a t ^ 2 * (Real.exp (-2 * x) * (1 - x ^ 2) ^ 2) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      rw [hu_val t x hx, show -(2 / 1 : ℝ) = -2 by norm_num]
      ring
    rw [weightedConvectionLyapunov_def, hcongr, intervalIntegral.integral_const_mul]
    exact mul_comm _ _
  have hV0_val : weightedConvectionLyapunov 1 (u 0) = cV := by
    rw [hV_eq 0]
    have ha0 : a 0 = 1 := by simp [a]
    rw [ha0, one_pow, mul_one]
  have hβ_eq : ∀ t : ℝ, weightedConvectionBeta 1 (u t) = 0 := by
    intro t
    rw [weightedConvectionBeta_def, hu_deriv_x t 0 (left_mem_Icc.mpr zero_le_one)]
    ring
  have hv_eq : ∀ t : ℝ, v t = a t := by
    intro t
    dsimp only [v]
    rw [hu_val t 0 (left_mem_Icc.mpr zero_le_one)]
    ring
  have hv_cont : Continuous v := by
    have heq : v = a := funext hv_eq
    rw [heq]
    exact ha_cont
  have hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ut p.1 p.2) (Ioi 0 ×ˢ uIcc 0 1) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ -(9 / (16 * cV)) * a p.1 * (1 - p.2 ^ 2)) :=
      (continuous_const.mul (ha_cont.comp continuous_fst)).mul
        (continuous_const.sub (continuous_snd.pow 2))
    exact h1.continuousOn
  have hclf_ex := example_three_linear_convection_clf 1 zero_lt_one R_lin hR_cont hR0 2 le_rfl α hα
  have htraj_res := hclf_ex.2.2.1 hu_cont hv_cont (fun t _ ↦ rfl)
    (fun t ht x hx ↦ (hpde_all t ht x hx).2.1) (fun t _ ↦ continuousOn_const)
    hdt_all hut_cont (fun t ht x hx ↦ (hpde_all t ht x hx).2.2)
  have hderiv_pde := htraj_res.2.1
  have htraj := htraj_res.2.2.1
  have hφ_pos : ∀ t ∈ Ioi (0 : ℝ),
      weightedConvectionPhi 1 R_lin (u t) = -(1 / 8 : ℝ) * a t ^ 2 := by
    intro t ht
    have hderiv_dir : HasDerivAt (fun s ↦ weightedConvectionLyapunov 1 (u s))
        (-(9 / 8 : ℝ) * a t ^ 2) t := by
      rw [show (fun s ↦ weightedConvectionLyapunov 1 (u s)) = fun s ↦ cV * a s ^ 2
        from funext hV_eq]
      convert ((ha_deriv t ht).pow 2).const_mul cV using 1
      field_simp
      ring
    have heq := (hderiv_pde t ht).unique hderiv_dir
    rw [hβ_eq t, hv_eq t] at heq
    linarith
  have hφ_ge : ∀ t ≥ 0, weightedConvectionPhi 1 R_lin (u t) = -(1 / 8 : ℝ) * a t ^ 2 := by
    have hc1 : Continuous (fun t ↦ weightedConvectionPhi 1 R_lin (u t)) :=
      hclf_ex.2.1.2.2.2.2.1.comp hu_cont
    have hc2 : Continuous (fun t ↦ -(1 / 8 : ℝ) * a t ^ 2) :=
      continuous_const.mul (ha_cont.pow 2)
    intro t ht
    have hev : (fun s ↦ weightedConvectionPhi 1 R_lin (u s)) =ᶠ[𝓝[>] t]
        fun s ↦ -(1 / 8 : ℝ) * a s ^ 2 := by
      filter_upwards [eventually_mem_nhdsWithin] with s (hs : t < s)
      exact hφ_pos s (lt_of_le_of_lt ht hs)
    exact tendsto_nhds_unique (hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  have hθ_ge : ∀ t ≥ 0,
      Dynamics.quadLyapunovTheta (weightedConvectionPhi 1 R_lin (u t))
        (weightedConvectionLyapunov 1 (u t)) α = (1 / 4 : ℝ) * a t ^ 2 := by
    intro t ht
    have hasq : 0 < a t ^ 2 := sq_pos_of_pos (ha_pos t)
    have hφ_neg : weightedConvectionPhi 1 R_lin (u t) < 0 := by
      rw [hφ_ge t ht]
      linarith
    rw [Dynamics.quadLyapunovTheta_def, abs_of_neg hφ_neg, hφ_ge t ht, hV_eq t]
    dsimp only [α]
    field_simp
    ring
  have hkappa_ge : ∀ t ≥ 0,
      Dynamics.quadLyapunovOptKappa 2
        (weightedConvectionPhi 1 R_lin (u t)) (weightedConvectionBeta 1 (u t))
        (weightedConvectionLyapunov 1 (u t)) α = a t := by
    intro t ht
    rw [Dynamics.quadLyapunovOptKappa_eq (by norm_num), hβ_eq t, hθ_ge t ht]
    have hrad : (0 : ℝ) ^ 2 + 4 * 2 ^ 2 * ((1 / 4 : ℝ) * a t ^ 2) = (2 * a t) ^ 2 := by ring
    rw [hrad, Real.sqrt_sq (by positivity)]
    ring
  have hlim : Tendsto (fun t ↦ weightedConvectionLyapunov 1 (u t)) atTop (𝓝 0) := by
    have ha_lim : Tendsto a atTop (𝓝 0) := by
      have hev : a =ᶠ[atTop] fun t : ℝ ↦ Real.exp (-(9 / (16 * cV)) * t) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simp [a, max_eq_left ht]
      refine Tendsto.congr' hev.symm ?_
      have h1 : Tendsto (fun t : ℝ ↦ -(9 / (16 * cV)) * t) atTop atBot :=
        tendsto_const_nhds.neg_mul_atTop (neg_neg_of_pos (by positivity)) tendsto_id
      exact Real.tendsto_exp_atBot.comp h1
    rw [show (fun t ↦ weightedConvectionLyapunov 1 (u t)) = fun t ↦ cV * a t ^ 2
      from funext hV_eq]
    simpa using tendsto_const_nhds.mul (ha_lim.pow 2)
  have hcost_opt : Dynamics.quadCost 2 (weightedConvectionLyapunov 1)
      (weightedConvectionPhi 1 R_lin) (weightedConvectionBeta 1) α u v =
      ENNReal.ofReal (4 * cV) := by
    have hm_eq := (htraj_res.2.2.2 hlim).2.mpr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        Or.inl ((hv_eq t).trans (hkappa_ge t ht.le).symm))
    have h4cV : 2 * (2 : ℝ) * weightedConvectionLyapunov 1 (u 0) = 4 * cV := by
      rw [hV0_val]
      ring
    exact hm_eq.trans (by rw [h4cV])
  have ha_sq_exp : ∀ t ≥ 0, a t ^ 2 = Real.exp (-(9 / (8 * cV)) * t) := by
    intro t ht
    dsimp only [a]
    rw [max_eq_left ht, ← Real.exp_nat_mul]
    congr 1
    ring
  have hcostA : costA = ENNReal.ofReal (28 / 9 * cV) := by
    have hcongr : EqOn
        (fun t ↦ ENNReal.ofReal (Dynamics.quadStateCost 2
            (weightedConvectionPhi 1 R_lin (u t)) (weightedConvectionLyapunov 1 (u t)) α) +
          Dynamics.invNonneg (Rinv_printed (u t)) *
            ENNReal.ofReal ((weightedConvectionBeta 1 (u t) - v t) ^ 2 * v t ^ 2))
        (fun t ↦ ENNReal.ofReal ((7 / 2 : ℝ) * Real.exp (-(9 / (8 * cV)) * t)))
        (Ioi (0 : ℝ)) := by
      intro t (ht : 0 < t)
      have hat : 0 < a t := ha_pos t
      have hasq : 0 < a t ^ 2 := sq_pos_of_pos hat
      have hLq : Dynamics.quadStateCost 2
          (weightedConvectionPhi 1 R_lin (u t)) (weightedConvectionLyapunov 1 (u t)) α =
          (5 / 2 : ℝ) * a t ^ 2 := by
        rw [Dynamics.quadStateCost_def, Dynamics.quadInvWeight_def, hθ_ge t ht.le, hφ_ge t ht.le]
        ring
      have hRinv : Rinv_printed (u t) = a t ^ 2 := by
        dsimp only [Rinv_printed]
        have h1 := hθ_ge t ht.le
        rw [Dynamics.quadLyapunovTheta_def] at h1
        rw [h1]
        ring
      have hpen : Dynamics.invNonneg (Rinv_printed (u t)) *
          ENNReal.ofReal ((weightedConvectionBeta 1 (u t) - v t) ^ 2 * v t ^ 2) =
          ENNReal.ofReal (a t ^ 2) := by
        rw [hRinv, hβ_eq t, hv_eq t,
          show (0 - a t) ^ 2 * a t ^ 2 = a t ^ 2 * a t ^ 2 by ring,
          ENNReal.ofReal_mul hasq.le, ← mul_assoc, Dynamics.invNonneg_mul_ofReal hasq, one_mul]
      dsimp only
      rw [hLq, hpen, ← ENNReal.ofReal_add (by positivity) hasq.le,
        show (5 / 2 : ℝ) * a t ^ 2 + a t ^ 2 = (7 / 2 : ℝ) * a t ^ 2 by ring,
        ha_sq_exp t ht.le]
    dsimp only [costA]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_Ioi_ofReal_mul_exp (by norm_num) (by positivity)]
    congr 1
    field_simp
    ring
  have hcostB : costB = ENNReal.ofReal (44 / 9 * cV) := by
    have hcongr : EqOn
        (fun t ↦ ENNReal.ofReal (-2 * 2 * (weightedConvectionPhi 1 R_lin (u t) -
            Rinv_printed (u t)) + 2 * (2 - 2) * Rinv_printed (u t)) +
          Dynamics.invNonneg (Rinv_printed (u t)) *
            ENNReal.ofReal ((weightedConvectionBeta 1 (u t) - v t) ^ 2 * v t ^ 2))
        (fun t ↦ ENNReal.ofReal ((11 / 2 : ℝ) * Real.exp (-(9 / (8 * cV)) * t)))
        (Ioi (0 : ℝ)) := by
      intro t (ht : 0 < t)
      have hat : 0 < a t := ha_pos t
      have hasq : 0 < a t ^ 2 := sq_pos_of_pos hat
      have hRinv : Rinv_printed (u t) = a t ^ 2 := by
        dsimp only [Rinv_printed]
        have h1 := hθ_ge t ht.le
        rw [Dynamics.quadLyapunovTheta_def] at h1
        rw [h1]
        ring
      have hLqB : -2 * 2 * (weightedConvectionPhi 1 R_lin (u t) - Rinv_printed (u t)) +
          2 * (2 - 2) * Rinv_printed (u t) = (9 / 2 : ℝ) * a t ^ 2 := by
        rw [hφ_ge t ht.le, hRinv]
        ring
      have hpen : Dynamics.invNonneg (Rinv_printed (u t)) *
          ENNReal.ofReal ((weightedConvectionBeta 1 (u t) - v t) ^ 2 * v t ^ 2) =
          ENNReal.ofReal (a t ^ 2) := by
        rw [hRinv, hβ_eq t, hv_eq t,
          show (0 - a t) ^ 2 * a t ^ 2 = a t ^ 2 * a t ^ 2 by ring,
          ENNReal.ofReal_mul hasq.le, ← mul_assoc, Dynamics.invNonneg_mul_ofReal hasq, one_mul]
      dsimp only
      rw [hLqB, hpen, ← ENNReal.ofReal_add (by positivity) hasq.le,
        show (9 / 2 : ℝ) * a t ^ 2 + a t ^ 2 = (11 / 2 : ℝ) * a t ^ 2 by ring,
        ha_sq_exp t ht.le]
    dsimp only [costB]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_Ioi_ofReal_mul_exp (by norm_num) (by positivity)]
    congr 1
    field_simp
    ring
  have hneA : costA ≠ ENNReal.ofReal (4 * cV) := by
    rw [hcostA]
    exact ne_of_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  have hneB : costB ≠ ENNReal.ofReal (4 * cV) := by
    rw [hcostB]
    exact ne_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  refine ⟨hcV_pos, hR_cont, hR0, hα, hpde_all, fun t ↦ c1Extend_one (u t),
    fun t ht ↦ ⟨hv_eq t, hkappa_ge t ht⟩, htraj, hlim, hV0_val, hcost_opt,
    hcostA, hneA, hcostB, hneB⟩

end LinearConvectionExample

end Papers.arxiv_2404_00370
