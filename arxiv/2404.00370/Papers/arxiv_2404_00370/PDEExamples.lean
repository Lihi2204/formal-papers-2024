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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary-Actuated Burgers and Counter-Convective PDE Examples (Examples 1 & 2)

This module formalizes Examples 1 and 2 of Belhadjoudja, Krstić, Maghenem, and Witrant,
*"Inverse Optimal Cardano-Lyapunov Feedback for PDEs with Convection"* (`arXiv:2404.00370v1`), on
the Banach space `C1RightZero` of $C^1([0, 1], \mathbb{R})$ spatial profiles vanishing at $x = 1$:

- **Example 1 (`example_one_burgers_clf`,
  `example_one_burgers_explicit_solution`)**:
  Generalized Burgers' equation $u_t = \epsilon u_{xx} - (u^2)_x + \mathcal{R}(u)$ with
  $u(0) = v$, $u(1) = 0$ and CLF $V(u) = \frac{3}{4}\int_0^1 u^2\,dx$, verifying the depressed
  cubic derivative $\dot{V} = \phi(u) + \beta(u) v + v^3$, Section 1.3 inverse control weight
  $R_c^{-1} = m^2(|\phi| + \frac{\sqrt{2}\epsilon^{3/2}}{2}|u_x(0)/m^2|^{3/2} + \alpha(V))$,
  Cardano--Lyapunov inverse optimality, and an explicit closed-loop Burgers PDE trajectory with
  $\mathcal{J}_c(u, v) = \mathrm{ENNReal.ofReal}(9/10) = 2m V(u(0))$.
- **Example 2 (`example_two_counter_convection_clf`)**:
  Counter-convective PDE $u_t = \epsilon u_{xx} + u_x + \mathcal{R}(u)$ with $u(0) = v$, $u(1) = 0$
  and $V(u) = \int_0^1 u^2\,dx$, verifying $\dot{V} = \phi(u) + \beta(u) v - v^2$, Theorem 2
  inverse optimality for $\kappa_q^*$ and $\beta - \kappa_q^*$, and Section 3 switching.

(Example 3 and its explicit classical PDE trajectory witness are formalized in
`Papers.«arxiv-2404.00370».LinearConvectionExample`.)

## Main declarations

- `Papers.«arxiv-2404.00370».burgersLyapunov`, `Papers.«arxiv-2404.00370».burgersPhi`,
  `Papers.«arxiv-2404.00370».burgersBeta`,
  `Papers.«arxiv-2404.00370».example_one_burgers_clf`,
  `Papers.«arxiv-2404.00370».example_one_burgers_explicit_solution`.
- `Papers.«arxiv-2404.00370».counterConvectionLyapunov`,
  `Papers.«arxiv-2404.00370».counterConvectionPhi`,
  `Papers.«arxiv-2404.00370».counterConvectionBeta`,
  `Papers.«arxiv-2404.00370».example_two_counter_convection_clf`.

## Source correspondence

- `inverse_opt_V2.tex` (`arXiv:2404.00370v1`):
  - Example 1 (`\label{ex1}`, lines 173--186) and Section 1.3 Example 1 (lines 356--364)
  - Example 2 (`\label{ex2}`, lines 219--228)
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2404_00370

private lemma integral_pow_unit (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ n = 1 / ((n : ℝ) + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ y ^ (n + 1) / ((n : ℝ) + 1)) (x ^ n) x := by
    intro x _
    convert (hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp
  have hc : Continuous (fun x : ℝ ↦ x ^ n) := continuous_pow n
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, zero_div, sub_zero] at hftc
  exact hftc

/-! ### 1. Example 1: Generalized Burgers' Equation (`\label{ex1}`) -/

section BurgersExample

/-- CLF $V(u) = \frac{3}{4} \int_0^1 u(x)^2 \, dx$ for the Dirichlet-actuated generalized
Burgers' equation on $[0, 1]$. -/
noncomputable def burgersLyapunov (w : C1RightZero) : ℝ :=
  (3 / 4 : ℝ) * ∫ x in (0 : ℝ)..1, c1Extend w x ^ 2

/-- Definitional unfolding of `burgersLyapunov`. -/
theorem burgersLyapunov_def (w : C1RightZero) :
    burgersLyapunov w = (3 / 4 : ℝ) * ∫ x in (0 : ℝ)..1, c1Extend w x ^ 2 :=
  rfl

/-- Unforced CLF drift functional
$\phi(u) = \frac{3}{2}(\int_0^1 u(x)\mathcal{R}(u)(x)\,dx - \epsilon \int_0^1 u_x(x)^2\,dx)$
for the generalized Burgers' equation. -/
noncomputable def burgersPhi (ε : ℝ) (R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ))
    (w : C1RightZero) : ℝ :=
  (3 / 2 : ℝ) *
    ((∫ x in (0 : ℝ)..1, c1Extend w x * R w (projIcc 0 1 zero_le_one x)) -
      ε * ∫ x in (0 : ℝ)..1, c1DerivExtend w x ^ 2)

/-- Definitional unfolding of `burgersPhi`. -/
theorem burgersPhi_def (ε : ℝ) (R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ)) (w : C1RightZero) :
    burgersPhi ε R w =
      (3 / 2 : ℝ) *
        ((∫ x in (0 : ℝ)..1, c1Extend w x * R w (projIcc 0 1 zero_le_one x)) -
          ε * ∫ x in (0 : ℝ)..1, c1DerivExtend w x ^ 2) :=
  rfl

/-- Input-coupling functional $\beta(u) = -\frac{3\epsilon}{2} u_x(0)$ for the generalized
Burgers' equation. -/
noncomputable def burgersBeta (ε : ℝ) (w : C1RightZero) : ℝ :=
  -(3 * ε / 2) * c1DerivExtend w 0

/-- Definitional unfolding of `burgersBeta`. -/
theorem burgersBeta_def (ε : ℝ) (w : C1RightZero) :
    burgersBeta ε w = -(3 * ε / 2) * c1DerivExtend w 0 :=
  rfl

private lemma burgers_regularity {ε : ℝ} {R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ)}
    (hR_cont : Continuous R) (hR0 : R 0 = 0) :
    burgersLyapunov 0 = 0 ∧
      (∀ w ≠ 0, 0 < burgersLyapunov w) ∧
      Continuous burgersLyapunov ∧
      Continuous (burgersPhi ε R) ∧
      Continuous (burgersBeta ε) ∧
      burgersPhi ε R 0 = 0 ∧
      burgersBeta ε 0 = 0 := by
  have hV0 : burgersLyapunov 0 = 0 := by simp [burgersLyapunov_def]
  have hV_pos : ∀ w ≠ 0, 0 < burgersLyapunov w := fun w hw ↦ by
    have h0 := weightedL2_pos_of_ne_zero 0 hw
    simp only [zero_mul, Real.exp_zero, one_mul] at h0
    rw [burgersLyapunov_def]
    exact mul_pos (by norm_num) h0
  have hV_cont : Continuous burgersLyapunov := by
    have heq : burgersLyapunov =
        fun w ↦ (3 / 4 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (0 * x) * c1Extend w x ^ 2 := by
      ext w
      simp [burgersLyapunov_def]
    rw [heq]
    exact continuous_const.mul (continuous_weightedL2 0)
  have hφ_cont : Continuous (burgersPhi ε R) := by
    have h1 : Continuous (fun w : C1RightZero ↦
        ∫ x in (0 : ℝ)..1, c1Extend w x * R w (projIcc 0 1 zero_le_one x)) := by
      simpa using continuous_weightedReaction 0 hR_cont
    have h2 : Continuous (fun w : C1RightZero ↦
        ∫ x in (0 : ℝ)..1, c1DerivExtend w x ^ 2) := by
      simpa using continuous_weightedDerivL2 0
    exact continuous_const.mul (h1.sub (continuous_const.mul h2))
  have hβ_cont : Continuous (burgersBeta ε) :=
    continuous_const.mul continuous_deriv_zero_c1RightZero
  have hφ0 : burgersPhi ε R 0 = 0 := by simp [burgersPhi_def, hR0]
  have hβ0 : burgersBeta ε 0 = 0 := by simp [burgersBeta_def]
  exact ⟨hV0, hV_pos, hV_cont, hφ_cont, hβ_cont, hφ0, hβ0⟩

private lemma burgers_hasDerivAt_clf (ε : ℝ) (R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ))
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
      ut t x = ε * uxx t x - 2 * c1Extend (u t) x * c1DerivExtend (u t) x +
        R (u t) (projIcc 0 1 zero_le_one x))
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun s ↦ burgersLyapunov (u s))
      (burgersPhi ε R (u t) + burgersBeta ε (u t) * v t + v t ^ 3) t := by
  have hd_raw := hasDerivAt_weightedL2 0 hu_cont hut hut_cont ht
  have hd : HasDerivAt (fun s ↦ burgersLyapunov (u s))
      ((3 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, c1Extend (u t) x * ut t x) t := by
    have hcongr : (fun s ↦ burgersLyapunov (u s)) =
        fun s ↦ (3 / 4 : ℝ) * ∫ x in (0 : ℝ)..1, Real.exp (0 * x) * c1Extend (u s) x ^ 2 := by
      ext s
      simp [burgersLyapunov_def]
    rw [hcongr]
    convert hd_raw.const_mul (3 / 4 : ℝ) using 1
    have hi : ∫ x in (0 : ℝ)..1, Real.exp (0 * x) * c1Extend (u t) x * ut t x =
        ∫ x in (0 : ℝ)..1, c1Extend (u t) x * ut t x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp
    rw [hi]
    ring
  have hibp_xx := integral_exp_mul_val_mul_uxx 0 (u t) (huxx t ht) (huxx_cont t ht)
  simp only [zero_mul, Real.exp_zero, one_mul, sub_zero] at hibp_xx
  have hibp_conv := integral_val_sq_mul_ux (u t)
  have i1 : IntervalIntegrable (fun x ↦ ε * (c1Extend (u t) x * uxx t x)) volume 0 1 :=
    (continuousOn_const.mul ((continuous_c1Extend (u t)).continuousOn.mul
      (huxx_cont t ht))).intervalIntegrable
  have i2 : IntervalIntegrable
      (fun x ↦ 2 * (c1Extend (u t) x ^ 2 * c1DerivExtend (u t) x)) volume 0 1 :=
    (continuous_const.mul (((continuous_c1Extend (u t)).pow 2).mul
      (continuous_c1DerivExtend (u t)))).intervalIntegrable 0 1
  have i3 : IntervalIntegrable
      (fun x ↦ c1Extend (u t) x * R (u t) (projIcc 0 1 zero_le_one x)) volume 0 1 :=
    ((continuous_c1Extend (u t)).mul
      ((R (u t)).continuous.comp continuous_projIcc)).intervalIntegrable 0 1
  have hcongr : ∫ x in (0 : ℝ)..1, c1Extend (u t) x * ut t x =
      ∫ x in (0 : ℝ)..1,
        (ε * (c1Extend (u t) x * uxx t x) -
          2 * (c1Extend (u t) x ^ 2 * c1DerivExtend (u t) x)) +
          c1Extend (u t) x * R (u t) (projIcc 0 1 zero_le_one x) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [(MeasureTheory.Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)).symm] with x hx_eq hx
    have hx' : x ∈ Ioo (0 : ℝ) 1 := hx_eq.mp hx
    rw [hpde t ht x hx']
    ring
  rw [hcongr, intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hd
  convert hd using 1
  rw [hibp_xx, hibp_conv, hbc0 t ht, burgersPhi_def, burgersBeta_def]
  ring

private lemma burgers_invWeight_formula {ε : ℝ} (hε : 0 < ε) (m : ℝ)
    (R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ)) (w : C1RightZero) (α : ℝ → ℝ) :
    Dynamics.cardanoInvWeight m (burgersPhi ε R w) (burgersBeta ε w) (burgersLyapunov w) α =
      m ^ 2 *
        (|(3 / 2 : ℝ) *
            ((∫ x in (0 : ℝ)..1, c1Extend w x * R w (projIcc 0 1 zero_le_one x)) -
              ε * ∫ x in (0 : ℝ)..1, c1DerivExtend w x ^ 2)| +
          (√2 * ε ^ ((3 : ℝ) / 2) / 2) * |c1DerivExtend w 0 / m ^ 2| ^ ((3 : ℝ) / 2) +
          α (burgersLyapunov w)) := by
  rw [Dynamics.cardanoInvWeight_def, Dynamics.cardanoLyapunovQ_def, burgersPhi_def, burgersBeta_def]
  have habs : |-(3 * ε / 2) * c1DerivExtend w 0 / m ^ 2| =
      (3 * ε / 2) * |c1DerivExtend w 0 / m ^ 2| := by
    rw [mul_div_assoc, abs_mul, abs_neg, abs_of_pos (by positivity)]
  rw [habs, Real.mul_rpow (by positivity) (abs_nonneg _),
    show (3 * ε / 2 : ℝ) = 3 / 2 * ε by ring, Real.mul_rpow (by norm_num) hε.le]
  have hc1 : ((3 : ℝ) / 2) ^ ((3 : ℝ) / 2) = 3 / 2 * (√3 / √2) := by
    calc
      ((3 : ℝ) / 2) ^ ((3 : ℝ) / 2)
          = ((3 : ℝ) / 2) ^ (1 + (1 : ℝ) / 2) := by norm_num
      _ = (3 / 2) * ((3 : ℝ) / 2) ^ ((1 : ℝ) / 2) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_one]
      _ = 3 / 2 * (√3 / √2) := by
            rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
  have hc2 : (2 * √3 / 9) * (((3 : ℝ) / 2) ^ ((3 : ℝ) / 2)) = √2 / 2 := by
    rw [hc1]
    have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hs2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    nlinarith
  calc
    m ^ 2 *
        (|(3 / 2 : ℝ) *
            ((∫ x in (0 : ℝ)..1, c1Extend w x * R w (projIcc 0 1 zero_le_one x)) -
              ε * ∫ x in (0 : ℝ)..1, c1DerivExtend w x ^ 2)| +
          2 * √3 / 9 *
            ((3 / 2) ^ ((3 : ℝ) / 2) * ε ^ ((3 : ℝ) / 2) *
              |c1DerivExtend w 0 / m ^ 2| ^ ((3 : ℝ) / 2)) +
          α (burgersLyapunov w))
        = m ^ 2 *
            (|(3 / 2 : ℝ) *
                ((∫ x in (0 : ℝ)..1, c1Extend w x * R w (projIcc 0 1 zero_le_one x)) -
                  ε * ∫ x in (0 : ℝ)..1, c1DerivExtend w x ^ 2)| +
              (2 * √3 / 9 * ((3 : ℝ) / 2) ^ ((3 : ℝ) / 2)) * ε ^ ((3 : ℝ) / 2) *
                |c1DerivExtend w 0 / m ^ 2| ^ ((3 : ℝ) / 2) +
              α (burgersLyapunov w)) := by ring
    _ = m ^ 2 *
          (|(3 / 2 : ℝ) *
              ((∫ x in (0 : ℝ)..1, c1Extend w x * R w (projIcc 0 1 zero_le_one x)) -
                ε * ∫ x in (0 : ℝ)..1, c1DerivExtend w x ^ 2)| +
            (√2 * ε ^ ((3 : ℝ) / 2) / 2) * |c1DerivExtend w 0 / m ^ 2| ^ ((3 : ℝ) / 2) +
            α (burgersLyapunov w)) := by rw [hc2]; ring

/-- **Example 1 (`\label{ex1}`, lines 173--186 & lines 356--364)**:
For the generalized Burgers' equation $u_t = \epsilon u_{xx} - (u^2)_x + \mathcal{R}(u)$ on
$[0, 1]$ with $\epsilon > 0$, $u(0) = v$, $u(1) = 0$, and continuous $\mathcal{R}$ satisfying
$\mathcal{R}(0) = 0$:
1. $V(w) = \frac{3}{4}\int_0^1 w^2\,dx$, $\phi$, and $\beta$ are continuous on `C1RightZero` and
   vanish at $0$, with $V(w) > 0$ for $w \neq 0$;
2. along every classical solution $(u, v)$, $\frac{d}{dt} V(u(t)) = \phi(u(t)) + \beta(u(t)) v(t)
   + v(t)^3$, forming a valid `Dynamics.IsCLFTrajectory` minimized uniquely (when $V(u(t)) \to 0$)
   by $v = \kappa_c^*(u)$ with minimum cost $2m V(u(0))$;
3. the inverse control penalty weight satisfies
   $R_c(w)^{-1} = m^2(|\phi(w)| + \frac{\sqrt{2}\epsilon^{3/2}}{2}|w_x(0)/m^2|^{3/2} +
   \alpha(V(w)))$;
4. in closed loop, $\kappa_c^*$ is continuous, vanishes at $0$, enforces $\dot{V} \le -\alpha(V)$,
   and drives $V(u(t)) \to 0$. -/
theorem example_one_burgers_clf
    (ε : ℝ) (hε : 0 < ε) (R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ))
    (hR_cont : Continuous R) (hR0 : R 0 = 0)
    (m : ℝ) (hm : 2 ≤ m) (α : ℝ → ℝ) (hα : ODE.IsClassKInf α) :
    (burgersLyapunov 0 = 0 ∧ (∀ w ≠ 0, 0 < burgersLyapunov w) ∧
      Continuous burgersLyapunov ∧ Continuous (burgersPhi ε R) ∧
      Continuous (burgersBeta ε) ∧ burgersPhi ε R 0 = 0 ∧ burgersBeta ε 0 = 0) ∧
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
        ut t x = ε * uxx t x - 2 * c1Extend (u t) x * c1DerivExtend (u t) x +
          R (u t) (projIcc 0 1 zero_le_one x)) →
      (∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ burgersLyapunov (u s))
        (burgersPhi ε R (u t) + burgersBeta ε (u t) * v t + v t ^ 3) t) ∧
      Dynamics.IsCLFTrajectory burgersLyapunov (burgersPhi ε R)
        (fun w z ↦ burgersBeta ε w * z + z ^ 3) u v ∧
      (Tendsto (fun t ↦ burgersLyapunov (u t)) atTop (𝓝 0) →
        ENNReal.ofReal (2 * m * burgersLyapunov (u 0)) ≤
          Dynamics.cardanoCost m burgersLyapunov (burgersPhi ε R) (burgersBeta ε) α u v ∧
        (Dynamics.cardanoCost m burgersLyapunov (burgersPhi ε R) (burgersBeta ε) α u v =
            ENNReal.ofReal (2 * m * burgersLyapunov (u 0)) ↔
          ∀ᵐ t ∂(volume.restrict (Ioi 0)),
            v t = Dynamics.cardanoLyapunovOptKappa m
              (burgersPhi ε R (u t)) (burgersBeta ε (u t)) (burgersLyapunov (u t)) α))) ∧
    (∀ w : C1RightZero,
      Dynamics.cardanoInvWeight m (burgersPhi ε R w) (burgersBeta ε w) (burgersLyapunov w) α =
        m ^ 2 *
          (|(3 / 2 : ℝ) *
              ((∫ x in (0 : ℝ)..1, c1Extend w x * R w (projIcc 0 1 zero_le_one x)) -
                ε * ∫ x in (0 : ℝ)..1, c1DerivExtend w x ^ 2)| +
            (√2 * ε ^ ((3 : ℝ) / 2) / 2) * |c1DerivExtend w 0 / m ^ 2| ^ ((3 : ℝ) / 2) +
            α (burgersLyapunov w))) ∧
    ((∀ w : C1RightZero,
        burgersPhi ε R w + burgersBeta ε w *
          Dynamics.cardanoLyapunovOptKappa m
            (burgersPhi ε R w) (burgersBeta ε w) (burgersLyapunov w) α +
          Dynamics.cardanoLyapunovOptKappa m
            (burgersPhi ε R w) (burgersBeta ε w) (burgersLyapunov w) α ^ 3 ≤
          -α (burgersLyapunov w)) ∧
      Continuous (fun w : C1RightZero ↦
        Dynamics.cardanoLyapunovOptKappa m
          (burgersPhi ε R w) (burgersBeta ε w) (burgersLyapunov w) α) ∧
      Dynamics.cardanoLyapunovOptKappa m
        (burgersPhi ε R 0) (burgersBeta ε 0) (burgersLyapunov 0) α = 0 ∧
      (∀ {u : ℝ → C1RightZero},
        Dynamics.IsCLFTrajectory burgersLyapunov (burgersPhi ε R)
          (fun w z ↦ burgersBeta ε w * z + z ^ 3) u
          (fun t ↦ Dynamics.cardanoLyapunovOptKappa m
            (burgersPhi ε R (u t)) (burgersBeta ε (u t)) (burgersLyapunov (u t)) α) →
        Tendsto (fun t ↦ burgersLyapunov (u t)) atTop (𝓝 0))) := by
  obtain ⟨hV0, hV_pos, hV_cont, hφ_cont, hβ_cont, hφ0, hβ0⟩ :=
    burgers_regularity (ε := ε) hR_cont hR0
  have hthm := theorem_one_cardano_inverse_optimal m hm burgersLyapunov
    (burgersPhi ε R) (burgersBeta ε) α hV0 hV_pos hφ_cont hβ_cont hφ0 hβ0 hα hV_cont
  have hV_nn : ∀ w : C1RightZero, 0 ≤ burgersLyapunov w := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · exact le_of_eq hV0.symm
    · exact (hV_pos w hw).le
  have hα_cont : Continuous (α ∘ burgersLyapunov) := by
    rw [continuous_iff_continuousAt]
    intro w
    exact (hα.isClassK.continuousOn _ (hV_nn w)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hV_cont.continuousAt.tendsto (Eventually.of_forall hV_nn))
  refine ⟨⟨hV0, hV_pos, hV_cont, hφ_cont, hβ_cont, hφ0, hβ0⟩, ?_,
    fun w ↦ burgers_invWeight_formula hε m R w α,
    ⟨hthm.1, hthm.2.1, hthm.2.2.1, hthm.2.2.2.1⟩⟩
  intro u uxx ut v hu_cont hv_cont hbc0 huxx huxx_cont hut hut_cont hpde
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ burgersLyapunov (u s))
      (burgersPhi ε R (u t) + burgersBeta ε (u t) * v t + v t ^ 3) t :=
    fun t ht ↦ burgers_hasDerivAt_clf ε R hu_cont.continuousOn hbc0
      huxx huxx_cont hut hut_cont hpde ht
  have hp_cont : Continuous (fun p : C1RightZero × ℝ ↦ burgersBeta ε p.1 * p.2 + p.2 ^ 3) :=
    ((hβ_cont.comp continuous_fst).mul continuous_snd).add (continuous_snd.pow 3)
  have htraj : Dynamics.IsCLFTrajectory burgersLyapunov (burgersPhi ε R)
      (fun w z ↦ burgersBeta ε w * z + z ^ 3) u v :=
    isCLFTrajectory_on_c1RightZero burgersLyapunov (burgersPhi ε R)
      (fun w z ↦ burgersBeta ε w * z + z ^ 3) hV_cont hφ_cont hp_cont hu_cont hv_cont
      fun t ht ↦ by simpa only [add_assoc] using hderiv t ht
  refine ⟨hderiv, htraj, fun hlim ↦ hthm.2.2.2.2.2 htraj hlim (hφ_cont.comp hu_cont).measurable
    (hβ_cont.comp hu_cont).measurable hv_cont.measurable (hα_cont.comp hu_cont).measurable⟩

/-- **Explicit classical Burgers PDE trajectory witness on `C1RightZero`**:
With $\epsilon = 1$, $m = 2$, $\alpha(r) = \frac{7\sqrt{10}}{96} r \sqrt{r} \in
\mathcal{K}_\infty$, and continuous nonlinear operator
$\mathcal{R}(w)(x) = 3 \int_0^1 w(y)\,dy + 3(1 - x^2)(1 - 3x)\left(\int_0^1 w(y)\,dy\right)^2$,
the profile $u(t)(x) = -\frac{3}{4(\max t 0 + 1)}(1 - x^2) \in \mathrm{C1RightZero}$ solves
$u_t = u_{xx} - (u^2)_x + \mathcal{R}(u)$ identically on $(0, \infty) \times (0, 1)$ with
boundary control $v(t) = u(t)(0) = \kappa_c^*(u(t)) = -\frac{3}{4(\max t 0 + 1)}$,
$V(u(t)) \to 0$, and $\mathcal{J}_c(u, v) = \mathrm{ENNReal.ofReal}(9/10) = 2m V(u(0))$. -/
theorem example_one_burgers_explicit_solution :
    let a : ℝ → ℝ := fun t ↦ -(3 : ℝ) / (4 * (max t 0 + 1))
    let meanInt : C1RightZero → ℝ := fun w ↦ ∫ y in (0 : ℝ)..1, c1Extend w y
    let poly : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ 3 * (1 - (x : ℝ) ^ 2) * (1 - 3 * (x : ℝ)), by fun_prop⟩
    let R_burgers : C1RightZero → C(Icc (0 : ℝ) 1, ℝ) :=
      fun w ↦ (3 * meanInt w) • ContinuousMap.const (Icc (0 : ℝ) 1) 1 +
        (meanInt w ^ 2) • poly
    let α : ℝ → ℝ := fun r ↦ (7 * √10 / 96) * r * √r
    let u : ℝ → C1RightZero := fun t ↦
      mkC1RightZero (fun x ↦ a t * (1 - x ^ 2)) (fun x ↦ -2 * a t * x)
        (by fun_prop) (by fun_prop)
        (fun x _ ↦ by
          convert ((hasDerivAt_pow 2 x).const_sub 1).const_mul (a t) using 1
          ring)
        (by norm_num)
    let uxx : ℝ → ℝ → ℝ := fun t _ ↦ -2 * a t
    let ut : ℝ → ℝ → ℝ := fun t x ↦ (4 / 3 : ℝ) * a t ^ 2 * (1 - x ^ 2)
    let v : ℝ → ℝ := fun t ↦ c1Extend (u t) 0
    Continuous R_burgers ∧ R_burgers 0 = 0 ∧ ODE.IsClassKInf α ∧
      (∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s ↦ c1Extend (u s) x) (ut t x) t ∧
        HasDerivAt (c1DerivExtend (u t)) (uxx t x) x ∧
        ut t x = 1 * uxx t x - 2 * c1Extend (u t) x * c1DerivExtend (u t) x +
          R_burgers (u t) (projIcc 0 1 zero_le_one x)) ∧
      (∀ t : ℝ, c1Extend (u t) 1 = 0) ∧
      (∀ t ≥ 0, v t = a t ∧
        Dynamics.cardanoLyapunovOptKappa 2
          (burgersPhi 1 R_burgers (u t)) (burgersBeta 1 (u t)) (burgersLyapunov (u t)) α = a t) ∧
      Dynamics.IsCLFTrajectory burgersLyapunov (burgersPhi 1 R_burgers)
        (fun w z ↦ burgersBeta 1 w * z + z ^ 3) u v ∧
      Tendsto (fun t ↦ burgersLyapunov (u t)) atTop (𝓝 0) ∧
      burgersLyapunov (u 0) = 9 / 40 ∧
      Dynamics.cardanoCost 2 burgersLyapunov (burgersPhi 1 R_burgers) (burgersBeta 1) α u v =
        ENNReal.ofReal (9 / 10) := by
  intro a meanInt poly R_burgers α u uxx ut v
  have hd_quad : ∀ c x : ℝ, HasDerivAt (fun y : ℝ ↦ c * (1 - y ^ 2)) (-2 * c * x) x := by
    intro c x
    convert ((hasDerivAt_pow 2 x).const_sub 1).const_mul c using 1
    ring
  have hmean_cont : Continuous meanInt := continuous_integral_val
  have hR_cont : Continuous R_burgers :=
    ((continuous_const.mul hmean_cont).smul continuous_const).add
      ((hmean_cont.pow 2).smul continuous_const)
  have hR0 : R_burgers 0 = 0 := by
    have hm0 : meanInt 0 = 0 := by simp [meanInt]
    simp [R_burgers, hm0]
  have hα : ODE.IsClassKInf α := by
    have hc_pos : 0 < 7 * √10 / 96 := by positivity
    refine ⟨⟨((continuous_const.mul continuous_id).mul Real.continuous_sqrt).continuousOn,
      by simp [α], fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy ↦ ?_⟩, ?_⟩
    · have hy_pos : 0 < y := lt_of_le_of_lt hx hxy
      have hsq_lt : √x < √y := Real.sqrt_lt_sqrt hx hxy
      have h1 : x * √x ≤ y * √x := mul_le_mul_of_nonneg_right hxy.le (Real.sqrt_nonneg x)
      have h2 : y * √x < y * √y := mul_lt_mul_of_pos_left hsq_lt hy_pos
      dsimp only [α]
      nlinarith [lt_of_le_of_lt h1 h2]
    · refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hc_pos tendsto_id)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hsr : 1 ≤ √r := Real.one_le_sqrt.mpr hr
      have hcr : 0 ≤ (7 * √10 / 96) * r := by positivity
      dsimp only [α, id_eq]
      exact le_mul_of_one_le_right hcr hsr
  have ha_neg : ∀ t : ℝ, a t < 0 := fun t ↦ by
    have hden : 0 < 4 * (max t 0 + 1) := by positivity [le_max_right t 0]
    exact div_neg_of_neg_of_pos (by norm_num) hden
  have ha_cont : Continuous a :=
    continuous_const.div
      (continuous_const.mul ((continuous_id.max continuous_const).add continuous_const))
      fun t ↦ by positivity [le_max_right t 0]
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
  have ha_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt a ((4 / 3 : ℝ) * a t ^ 2) t := by
    intro t (ht : 0 < t)
    have h1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const (1 : ℝ)
    have hinv : HasDerivAt (fun s : ℝ ↦ -(3 : ℝ) / 4 * (s + 1)⁻¹)
        (-(3 : ℝ) / 4 * (-1 / (t + 1) ^ 2)) t := by
      simpa using (h1.inv (by linarith)).const_mul (-(3 : ℝ) / 4)
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(3 : ℝ) / (4 * (s + 1)))
        ((4 / 3 : ℝ) * (-(3 : ℝ) / (4 * (t + 1))) ^ 2) t := by
      refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · dsimp only
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
        ring
      · have ht1 : t + 1 ≠ 0 := by linarith
        field_simp
    have hev : (fun s : ℝ ↦ -(3 : ℝ) / (4 * (s + 1))) =ᶠ[𝓝 t] a := by
      filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
      dsimp only [a]
      rw [max_eq_left hs.le]
    have hd2 := hd1.congr_of_eventuallyEq hev.symm
    dsimp only [a]
    rwa [max_eq_left ht.le]
  have hmean : ∀ t : ℝ, meanInt (u t) = (2 / 3 : ℝ) * a t := by
    intro t
    have hcongr : ∫ y in (0 : ℝ)..1, c1Extend (u t) y =
        ∫ y in (0 : ℝ)..1, (a t * (1 : ℝ) - a t * y ^ 2) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le zero_le_one] at hy
      rw [mkC1RightZero_c1Extend hy]
      ring
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ a t * (1 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun y : ℝ ↦ a t * y ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
    dsimp only [meanInt]
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hp0 := integral_pow_unit 0
    have hp2 := integral_pow_unit 2
    simp only [pow_zero, Nat.cast_zero, zero_add, div_one, Nat.cast_ofNat] at hp0 hp2
    rw [hp0, hp2]
    ring
  have hdt_all : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ c1Extend (u s) x) (ut t x) t := by
    intro t ht x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hcongr_t : (fun s ↦ c1Extend (u s) x) = fun s ↦ a s * (1 - x ^ 2) := by
      ext s
      exact mkC1RightZero_c1Extend hx
    rw [hcongr_t]
    convert (ha_deriv t ht).mul_const (1 - x ^ 2) using 1
  have hpde_all : ∀ t ∈ Ioi (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ c1Extend (u s) x) (ut t x) t ∧
      HasDerivAt (c1DerivExtend (u t)) (uxx t x) x ∧
      ut t x = 1 * uxx t x - 2 * c1Extend (u t) x * c1DerivExtend (u t) x +
        R_burgers (u t) (projIcc 0 1 zero_le_one x) := by
    intro t ht x hx
    have hx_icc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hx_uicc : x ∈ uIcc (0 : ℝ) 1 := (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ hx_icc
    refine ⟨hdt_all t ht x hx_uicc, ?_, ?_⟩
    · have hev : c1DerivExtend (u t) =ᶠ[𝓝 x] fun y ↦ -2 * a t * y := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact mkC1RightZero_c1DerivExtend (Ioo_subset_Icc_self hy)
      have hdx : HasDerivAt (fun y : ℝ ↦ -2 * a t * y) (-2 * a t) x := by
        simpa using (hasDerivAt_id x).const_mul (-2 * a t)
      exact hdx.congr_of_eventuallyEq hev
    · rw [mkC1RightZero_c1Extend hx_icc, mkC1RightZero_c1DerivExtend hx_icc,
        projIcc_of_mem zero_le_one hx_icc]
      dsimp only [R_burgers, poly]
      rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply,
        ContinuousMap.const_apply, ContinuousMap.coe_mk, smul_eq_mul, smul_eq_mul, hmean t]
      dsimp only [ut, uxx]
      ring
  have hV_eq : ∀ t : ℝ, burgersLyapunov (u t) = (2 / 5 : ℝ) * a t ^ 2 := by
    intro t
    have hcongr : ∫ x in (0 : ℝ)..1, c1Extend (u t) x ^ 2 =
        ∫ x in (0 : ℝ)..1, ((a t ^ 2 * (1 : ℝ) - 2 * a t ^ 2 * x ^ 2) + a t ^ 2 * x ^ 4) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le zero_le_one] at hx
      rw [mkC1RightZero_c1Extend hx]
      ring
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ a t ^ 2 * (1 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ 2 * a t ^ 2 * x ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun x : ℝ ↦ a t ^ 2 * x ^ 4) volume 0 1 :=
      (continuous_const.mul (continuous_pow 4)).intervalIntegrable 0 1
    rw [burgersLyapunov_def, hcongr, intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hp0 := integral_pow_unit 0
    have hp2 := integral_pow_unit 2
    have hp4 := integral_pow_unit 4
    simp only [pow_zero, Nat.cast_zero, zero_add, div_one, Nat.cast_ofNat] at hp0 hp2 hp4
    rw [hp0, hp2, hp4]
    ring
  have hV0_val : burgersLyapunov (u 0) = 9 / 40 := by
    rw [hV_eq 0]
    have ha0 : a 0 = -(3 : ℝ) / 4 := by norm_num [a]
    rw [ha0]
    norm_num
  have hβ_eq : ∀ t : ℝ, burgersBeta 1 (u t) = 0 := by
    intro t
    rw [burgersBeta_def, mkC1RightZero_c1DerivExtend (left_mem_Icc.mpr zero_le_one)]
    ring
  have hv_eq : ∀ t : ℝ, v t = a t := by
    intro t
    dsimp only [v]
    rw [mkC1RightZero_c1Extend (left_mem_Icc.mpr zero_le_one)]
    ring
  have hv_cont : Continuous v := by
    have heq : (fun t ↦ c1Extend (u t) 0) = a := funext hv_eq
    change Continuous (fun t ↦ c1Extend (u t) 0)
    rw [heq]
    exact ha_cont
  have hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ut p.1 p.2) (Ioi 0 ×ˢ uIcc 0 1) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ (4 / 3 : ℝ) * a p.1 ^ 2 * (1 - p.2 ^ 2)) :=
      (continuous_const.mul ((ha_cont.comp continuous_fst).pow 2)).mul
        (continuous_const.sub (continuous_snd.pow 2))
    exact h1.continuousOn
  have hclf_ex := example_one_burgers_clf 1 zero_lt_one R_burgers hR_cont hR0 2 le_rfl α hα
  have htraj_res := hclf_ex.2.1 hu_cont hv_cont (fun t _ ↦ rfl)
    (fun t ht x hx ↦ (hpde_all t ht x hx).2.1) (fun t _ ↦ continuousOn_const)
    hdt_all hut_cont (fun t ht x hx ↦ (hpde_all t ht x hx).2.2)
  have hderiv_pde := htraj_res.1
  have htraj := htraj_res.2.1
  have hφ_pos : ∀ t ∈ Ioi (0 : ℝ), burgersPhi 1 R_burgers (u t) = (1 / 15 : ℝ) * a t ^ 3 := by
    intro t ht
    have hderiv_dir : HasDerivAt (fun s ↦ burgersLyapunov (u s)) ((16 / 15 : ℝ) * a t ^ 3) t := by
      rw [show (fun s ↦ burgersLyapunov (u s)) = fun s ↦ (2 / 5 : ℝ) * a s ^ 2 from funext hV_eq]
      convert ((ha_deriv t ht).pow 2).const_mul (2 / 5 : ℝ) using 1
      ring
    have heq := (hderiv_pde t ht).unique hderiv_dir
    rw [hβ_eq t, hv_eq t] at heq
    linarith
  have hφ_ge : ∀ t ≥ 0, burgersPhi 1 R_burgers (u t) = (1 / 15 : ℝ) * a t ^ 3 := by
    have hc1 : Continuous (fun t ↦ burgersPhi 1 R_burgers (u t)) := hclf_ex.1.2.2.2.1.comp hu_cont
    have hc2 : Continuous (fun t ↦ (1 / 15 : ℝ) * a t ^ 3) := continuous_const.mul (ha_cont.pow 3)
    intro t ht
    have hev : (fun s ↦ burgersPhi 1 R_burgers (u s)) =ᶠ[𝓝[>] t]
        fun s ↦ (1 / 15 : ℝ) * a s ^ 3 := by
      filter_upwards [eventually_mem_nhdsWithin] with s (hs : t < s)
      exact hφ_pos s (lt_of_le_of_lt ht hs)
    exact tendsto_nhds_unique (hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  have hkappa_ge : ∀ t ≥ 0,
      Dynamics.cardanoLyapunovOptKappa 2
        (burgersPhi 1 R_burgers (u t)) (burgersBeta 1 (u t)) (burgersLyapunov (u t)) α = a t := by
    intro t ht
    have hat : a t < 0 := ha_neg t
    have hneg_a : 0 < -a t := neg_pos.mpr hat
    have hφt : burgersPhi 1 R_burgers (u t) = (1 / 15 : ℝ) * a t ^ 3 := hφ_ge t ht
    have hφ_neg : burgersPhi 1 R_burgers (u t) < 0 := by nlinarith [sq_pos_of_neg hat]
    have hVt : burgersLyapunov (u t) = (2 / 5 : ℝ) * a t ^ 2 := hV_eq t
    have hsqrt_V : √(burgersLyapunov (u t)) = √(2 / 5) * (-a t) := by
      rw [hVt, show (2 / 5 : ℝ) * a t ^ 2 = (√(2 / 5) * (-a t)) ^ 2 by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring]
      exact Real.sqrt_sq (by positivity)
    have hα_val : α (burgersLyapunov (u t)) = -(7 / 120 : ℝ) * a t ^ 3 := by
      dsimp only [α]
      rw [hsqrt_V, hVt]
      have hs : √10 * √(2 / 5) = 2 := by
        rw [← Real.sqrt_mul (by norm_num), show (10 : ℝ) * (2 / 5) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      calc
        7 * √10 / 96 * ((2 / 5 : ℝ) * a t ^ 2) * (√(2 / 5) * -a t)
            = -(7 / 240 : ℝ) * (√10 * √(2 / 5)) * a t ^ 3 := by ring
        _ = -(7 / 120 : ℝ) * a t ^ 3 := by rw [hs]; ring
    have hq_val : Dynamics.cardanoLyapunovQ
        (burgersPhi 1 R_burgers (u t)) (burgersBeta 1 (u t) / 2 ^ 2)
        (burgersLyapunov (u t)) α = (-a t / 2) ^ 3 := by
      rw [Dynamics.cardanoLyapunovQ_def, hβ_eq t, zero_div, abs_zero,
        show (0 : ℝ) ^ ((3 : ℝ) / 2) = 0 by norm_num, mul_zero, add_zero,
        abs_of_neg hφ_neg, hφt, hα_val]
      ring
    rw [Dynamics.cardanoLyapunovOptKappa_def, Dynamics.cardanoLyapunovKappa_def, hq_val,
      hβ_eq t, zero_div, Real.cardanoRoot_def, Real.depressedCubicRadicand_def,
      zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero]
    rw [show (((-a t / 2) ^ 3) ^ 2 / 4 : ℝ) = ((-a t / 2) ^ 3 / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    have h1 : -((-a t / 2) ^ 3) / 2 + (-a t / 2) ^ 3 / 2 = 0 := by ring
    have h2 : -((-a t / 2) ^ 3) / 2 - (-a t / 2) ^ 3 / 2 = (a t / 2) ^ 3 := by ring
    rw [h1, h2, Real.signedCbrt_zero, Real.signedCbrt_cube, zero_add]
    ring
  have hlim : Tendsto (fun t ↦ burgersLyapunov (u t)) atTop (𝓝 0) := by
    have ha_lim : Tendsto a atTop (𝓝 0) := by
      have hev : a =ᶠ[atTop] fun t : ℝ ↦ -(3 : ℝ) / (4 * (t + 1)) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simp [a, max_eq_left ht]
      refine Tendsto.congr' hev.symm ?_
      refine tendsto_const_nhds.div_atTop ?_
      exact Tendsto.const_mul_atTop (by norm_num) (tendsto_id.atTop_add tendsto_const_nhds)
    rw [show (fun t ↦ burgersLyapunov (u t)) = fun t ↦ (2 / 5 : ℝ) * a t ^ 2 from funext hV_eq]
    simpa using tendsto_const_nhds.mul (ha_lim.pow 2)
  have hcost : Dynamics.cardanoCost 2 burgersLyapunov (burgersPhi 1 R_burgers)
      (burgersBeta 1) α u v = ENNReal.ofReal (9 / 10) := by
    have hm_eq := (htraj_res.2.2 hlim).2.mpr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        (hv_eq t).trans (hkappa_ge t ht.le).symm)
    have h910 : 2 * (2 : ℝ) * burgersLyapunov (u 0) = 9 / 10 := by
      rw [hV0_val]
      norm_num
    exact hm_eq.trans (by rw [h910])
  refine ⟨hR_cont, hR0, hα, hpde_all, fun t ↦ c1Extend_one (u t),
    fun t ht ↦ ⟨hv_eq t, hkappa_ge t ht⟩, htraj, hlim, hV0_val, hcost⟩

end BurgersExample

/-! ### 2. Example 2: PDEs with Counter-Convection (`\label{ex2}`) -/

section CounterConvectionExample

/-- CLF $V(u) = \int_0^1 u(x)^2 \, dx$ for the Dirichlet-actuated counter-convective PDE on
$[0, 1]$. -/
noncomputable def counterConvectionLyapunov (w : C1RightZero) : ℝ :=
  ∫ x in (0 : ℝ)..1, c1Extend w x ^ 2

/-- Definitional unfolding of `counterConvectionLyapunov`. -/
theorem counterConvectionLyapunov_def (w : C1RightZero) :
    counterConvectionLyapunov w = ∫ x in (0 : ℝ)..1, c1Extend w x ^ 2 :=
  rfl

/-- Unforced CLF drift functional
$\phi(u) = 2\left(\int_0^1 u(x)\mathcal{R}(u)(x)\,dx - \epsilon \int_0^1 u_x(x)^2\,dx\right)$
for the counter-convective PDE. -/
noncomputable def counterConvectionPhi (ε : ℝ) (R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ))
    (w : C1RightZero) : ℝ :=
  2 * ((∫ x in (0 : ℝ)..1, c1Extend w x * R w (projIcc 0 1 zero_le_one x)) -
    ε * ∫ x in (0 : ℝ)..1, c1DerivExtend w x ^ 2)

/-- Definitional unfolding of `counterConvectionPhi`. -/
theorem counterConvectionPhi_def (ε : ℝ) (R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ))
    (w : C1RightZero) :
    counterConvectionPhi ε R w =
      2 * ((∫ x in (0 : ℝ)..1, c1Extend w x * R w (projIcc 0 1 zero_le_one x)) -
        ε * ∫ x in (0 : ℝ)..1, c1DerivExtend w x ^ 2) :=
  rfl

/-- Input-coupling functional $\beta(u) = -2\epsilon u_x(0)$ for the counter-convective PDE. -/
noncomputable def counterConvectionBeta (ε : ℝ) (w : C1RightZero) : ℝ :=
  -2 * ε * c1DerivExtend w 0

/-- Definitional unfolding of `counterConvectionBeta`. -/
theorem counterConvectionBeta_def (ε : ℝ) (w : C1RightZero) :
    counterConvectionBeta ε w = -2 * ε * c1DerivExtend w 0 :=
  rfl

private lemma counterConvection_regularity {ε : ℝ} {R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ)}
    (hR_cont : Continuous R) (hR0 : R 0 = 0) :
    counterConvectionLyapunov 0 = 0 ∧
      (∀ w ≠ 0, 0 < counterConvectionLyapunov w) ∧
      Continuous counterConvectionLyapunov ∧
      Continuous (counterConvectionPhi ε R) ∧
      Continuous (counterConvectionBeta ε) ∧
      counterConvectionPhi ε R 0 = 0 ∧
      counterConvectionBeta ε 0 = 0 := by
  have hV0 : counterConvectionLyapunov 0 = 0 := by simp [counterConvectionLyapunov_def]
  have hV_pos : ∀ w ≠ 0, 0 < counterConvectionLyapunov w := fun w hw ↦ by
    have h0 := weightedL2_pos_of_ne_zero 0 hw
    simpa [counterConvectionLyapunov_def] using h0
  have hV_cont : Continuous counterConvectionLyapunov := by
    have heq : counterConvectionLyapunov =
        fun w ↦ ∫ x in (0 : ℝ)..1, Real.exp (0 * x) * c1Extend w x ^ 2 := by
      ext w
      simp [counterConvectionLyapunov_def]
    rw [heq]
    exact continuous_weightedL2 0
  have hφ_cont : Continuous (counterConvectionPhi ε R) := by
    have h1 : Continuous (fun w : C1RightZero ↦
        ∫ x in (0 : ℝ)..1, c1Extend w x * R w (projIcc 0 1 zero_le_one x)) := by
      simpa using continuous_weightedReaction 0 hR_cont
    have h2 : Continuous (fun w : C1RightZero ↦
        ∫ x in (0 : ℝ)..1, c1DerivExtend w x ^ 2) := by
      simpa using continuous_weightedDerivL2 0
    exact continuous_const.mul (h1.sub (continuous_const.mul h2))
  have hβ_cont : Continuous (counterConvectionBeta ε) :=
    continuous_const.mul continuous_deriv_zero_c1RightZero
  have hφ0 : counterConvectionPhi ε R 0 = 0 := by simp [counterConvectionPhi_def, hR0]
  have hβ0 : counterConvectionBeta ε 0 = 0 := by simp [counterConvectionBeta_def]
  exact ⟨hV0, hV_pos, hV_cont, hφ_cont, hβ_cont, hφ0, hβ0⟩

private lemma counterConvection_hasDerivAt_clf (ε : ℝ) (R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ))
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
      ut t x = ε * uxx t x + c1DerivExtend (u t) x +
        R (u t) (projIcc 0 1 zero_le_one x))
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun s ↦ counterConvectionLyapunov (u s))
      (counterConvectionPhi ε R (u t) + counterConvectionBeta ε (u t) * v t - v t ^ 2) t := by
  have hd_raw := hasDerivAt_weightedL2 0 hu_cont hut hut_cont ht
  have hd : HasDerivAt (fun s ↦ counterConvectionLyapunov (u s))
      (2 * ∫ x in (0 : ℝ)..1, c1Extend (u t) x * ut t x) t := by
    have hcongr : (fun s ↦ counterConvectionLyapunov (u s)) =
        fun s ↦ ∫ x in (0 : ℝ)..1, Real.exp (0 * x) * c1Extend (u s) x ^ 2 := by
      ext s
      simp [counterConvectionLyapunov_def]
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
        (ε * (c1Extend (u t) x * uxx t x) +
          c1Extend (u t) x * c1DerivExtend (u t) x) +
          c1Extend (u t) x * R (u t) (projIcc 0 1 zero_le_one x) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [(MeasureTheory.Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)).symm] with x hx_eq hx
    have hx' : x ∈ Ioo (0 : ℝ) 1 := hx_eq.mp hx
    rw [hpde t ht x hx']
    ring
  rw [hcongr, intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul] at hd
  convert hd using 1
  rw [hibp_xx, hibp_ux, hbc0 t ht, counterConvectionPhi_def, counterConvectionBeta_def]
  ring

/-- **Example 2 (`\label{ex2}`, lines 219--228)**:
For the counter-convective PDE $u_t = \epsilon u_{xx} + u_x + \mathcal{R}(u)$ on $[0, 1]$ with
$u(0) = v$, $u(1) = 0$, and continuous $\mathcal{R}$ satisfying $\mathcal{R}(0) = 0$:
1. $V(w) = \int_0^1 w^2\,dx$, $\phi$, and $\beta$ are continuous on `C1RightZero` and vanish at
   $0$, with $V(w) > 0$ for $w \neq 0$;
2. along every classical solution $(u, v)$, $\frac{d}{dt} V(u(t)) = \phi(u(t)) + \beta(u(t)) v(t)
   - v(t)^2$, forming a valid quadratic CLF trajectory minimized by both $\kappa_q^*$ and
   $\beta - \kappa_q^*$ with common minimum cost $2m V(u(0))$;
3. both $\kappa_q^*$ and $\beta - \kappa_q^*$ are continuous, vanish at $0$, enforce
   $\dot{V} \le -\alpha(V)$, and drive $V(u(t)) \to 0$;
4. the Section 3 switching controller $\kappa_s^*$ reduces input modulus relative to both
   branches while preserving identical dissipation and minimum cost $2m V(u(0))$. -/
theorem example_two_counter_convection_clf
    (ε : ℝ) (R : C1RightZero → C(Icc (0 : ℝ) 1, ℝ))
    (hR_cont : Continuous R) (hR0 : R 0 = 0)
    (m : ℝ) (hm : 2 ≤ m) (α : ℝ → ℝ) (hα : ODE.IsClassKInf α) :
    (counterConvectionLyapunov 0 = 0 ∧ (∀ w ≠ 0, 0 < counterConvectionLyapunov w) ∧
      Continuous counterConvectionLyapunov ∧ Continuous (counterConvectionPhi ε R) ∧
      Continuous (counterConvectionBeta ε) ∧ counterConvectionPhi ε R 0 = 0 ∧
      counterConvectionBeta ε 0 = 0) ∧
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
        ut t x = ε * uxx t x + c1DerivExtend (u t) x +
          R (u t) (projIcc 0 1 zero_le_one x)) →
      (∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ counterConvectionLyapunov (u s))
        (counterConvectionPhi ε R (u t) + counterConvectionBeta ε (u t) * v t - v t ^ 2) t) ∧
      Dynamics.IsCLFTrajectory counterConvectionLyapunov (counterConvectionPhi ε R)
        (fun w z ↦ counterConvectionBeta ε w * z - z ^ 2) u v ∧
      (Tendsto (fun t ↦ counterConvectionLyapunov (u t)) atTop (𝓝 0) →
        ENNReal.ofReal (2 * m * counterConvectionLyapunov (u 0)) ≤
          Dynamics.quadCost m counterConvectionLyapunov
            (counterConvectionPhi ε R) (counterConvectionBeta ε) α u v ∧
        (Dynamics.quadCost m counterConvectionLyapunov
            (counterConvectionPhi ε R) (counterConvectionBeta ε) α u v =
            ENNReal.ofReal (2 * m * counterConvectionLyapunov (u 0)) ↔
          ∀ᵐ t ∂(volume.restrict (Ioi 0)),
            v t = Dynamics.quadLyapunovOptKappa m
              (counterConvectionPhi ε R (u t)) (counterConvectionBeta ε (u t))
              (counterConvectionLyapunov (u t)) α ∨
            v t = Dynamics.quadLyapunovDualKappa m
              (counterConvectionPhi ε R (u t)) (counterConvectionBeta ε (u t))
              (counterConvectionLyapunov (u t)) α))) ∧
    (Continuous (fun w : C1RightZero ↦
        Dynamics.quadLyapunovOptKappa m
          (counterConvectionPhi ε R w) (counterConvectionBeta ε w)
          (counterConvectionLyapunov w) α) ∧
      Continuous (fun w : C1RightZero ↦
        Dynamics.quadLyapunovDualKappa m
          (counterConvectionPhi ε R w) (counterConvectionBeta ε w)
          (counterConvectionLyapunov w) α) ∧
      (∀ w : C1RightZero,
        |Dynamics.quadLyapunovSwitchKappa m
            (counterConvectionPhi ε R w) (counterConvectionBeta ε w)
            (counterConvectionLyapunov w) α| ≤
          |Dynamics.quadLyapunovOptKappa m
            (counterConvectionPhi ε R w) (counterConvectionBeta ε w)
            (counterConvectionLyapunov w) α| ∧
        |Dynamics.quadLyapunovSwitchKappa m
            (counterConvectionPhi ε R w) (counterConvectionBeta ε w)
            (counterConvectionLyapunov w) α| ≤
          |Dynamics.quadLyapunovDualKappa m
            (counterConvectionPhi ε R w) (counterConvectionBeta ε w)
            (counterConvectionLyapunov w) α|)) := by
  obtain ⟨hV0, hV_pos, hV_cont, hφ_cont, hβ_cont, hφ0, hβ0⟩ :=
    counterConvection_regularity (ε := ε) hR_cont hR0
  have hthm := theorem_two_quadratic_inverse_optimal m hm counterConvectionLyapunov
    (counterConvectionPhi ε R) (counterConvectionBeta ε) α
    hV0 hV_pos hφ_cont hβ_cont hφ0 hβ0 hα hV_cont
  have hV_nn : ∀ w : C1RightZero, 0 ≤ counterConvectionLyapunov w := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · exact le_of_eq hV0.symm
    · exact (hV_pos w hw).le
  have hα_cont : Continuous (α ∘ counterConvectionLyapunov) := by
    rw [continuous_iff_continuousAt]
    intro w
    exact (hα.isClassK.continuousOn _ (hV_nn w)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hV_cont.continuousAt.tendsto (Eventually.of_forall hV_nn))
  have hsw := (switching_dissipation_and_inverse_optimality m hm counterConvectionLyapunov
    (counterConvectionPhi ε R) (counterConvectionBeta ε) α hV_nn hα).1
  refine ⟨⟨hV0, hV_pos, hV_cont, hφ_cont, hβ_cont, hφ0, hβ0⟩, ?_,
    ⟨hthm.2.2.1, hthm.2.2.2.1, fun w ↦ ⟨(hsw w).2.2.2.1, (hsw w).2.2.2.2⟩⟩⟩
  intro u uxx ut v hu_cont hv_cont hbc0 huxx huxx_cont hut hut_cont hpde
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ counterConvectionLyapunov (u s))
      (counterConvectionPhi ε R (u t) + counterConvectionBeta ε (u t) * v t - v t ^ 2) t :=
    fun t ht ↦ counterConvection_hasDerivAt_clf ε R hu_cont.continuousOn hbc0
      huxx huxx_cont hut hut_cont hpde ht
  have hp_cont :
      Continuous (fun p : C1RightZero × ℝ ↦ counterConvectionBeta ε p.1 * p.2 - p.2 ^ 2) :=
    ((hβ_cont.comp continuous_fst).mul continuous_snd).sub (continuous_snd.pow 2)
  have htraj : Dynamics.IsCLFTrajectory counterConvectionLyapunov (counterConvectionPhi ε R)
      (fun w z ↦ counterConvectionBeta ε w * z - z ^ 2) u v :=
    isCLFTrajectory_on_c1RightZero counterConvectionLyapunov (counterConvectionPhi ε R)
      (fun w z ↦ counterConvectionBeta ε w * z - z ^ 2) hV_cont hφ_cont hp_cont hu_cont hv_cont
      fun t ht ↦ by simpa only [add_sub_assoc] using hderiv t ht
  refine ⟨hderiv, htraj, fun hlim ↦
    hthm.2.2.2.2.2.2.2.2 htraj hlim (hφ_cont.comp hu_cont).measurable
      (hβ_cont.comp hu_cont).measurable hv_cont.measurable (hα_cont.comp hu_cont).measurable⟩

end CounterConvectionExample

end Papers.arxiv_2404_00370
