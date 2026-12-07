module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-kun Shao, Nan-jing Huang, Donal
   O'Regan, "Blowup time and blowup rate for a pseudo-parabolic equation with singular
   potential", arXiv:2405.11707, https://arxiv.org/abs/2405.11707. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2405_11707.BlowupConstants

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Finite-Time Blowup, Upper Bounds, and Exponential Growth (Theorem 3.1)

This module formalizes Theorem 3.1 of Shao, Huang, and O'Regan
(`arXiv:2405.11707`): for any maximal weak solution $u$ on $[0, T)$ with $J(u_0) < d$ and
$I(u_0) < 0$,
1. $T$ is finite and satisfies $T \le \text{blowupTimeUpperBound}\ s\ p\ u_0$ (Eq. (3.2)),
2. $\lim_{t \to T^-} \left(\int_\Omega |x|^{-s} u^2\,dx + \|\nabla u\|_2^2\right) = \infty$
   (Eq. (3.1)),
3. the blowup rate upper bound holds on $[0, T)$ (Eq. (3.3), without the erroneous leading
   factor $1/2$; see `README.md#formalization-notes`),
4. the exponential lower growth estimate with exponent $C_2$ (Eq. (3.5)) holds on $[0, T)$.

## Main declarations

* `Papers.«arxiv-2405.11707».halfEnergyNorm_deriv_sq_le`: Cauchy–Schwarz bound
  $(\mathcal{H}'(t))^2 \le 2\mathcal{H}(t)\left(\|\nabla u_t\|_2^2 +
  \int_\Omega |x|^{-s} u_t^2\,dx\right)$.
* `Papers.«arxiv-2405.11707».time_le_blowupTimeUpperBound_of_isWeakSolution`: upper bound
  $T \le \text{blowupTimeUpperBound}\ s\ p\ u_0$ for any weak solution on $[0, T)$ (showing
  nonexistence beyond the finite blowup time).
* `Papers.«arxiv-2405.11707».blowup_upper_bounds_and_growth`: Theorem 3.1.

## Source correspondence

* `main.tex`: Section 3, Theorem 3.1,
  Part 1 and Part 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11707

open MeasureTheory Set TopologicalSpace Filter intervalIntegral
open scoped Distributions ENNReal NNReal InnerProductSpace Topology

section UpperBoundsAndGrowth

variable {n : ℕ} {Ω : Opens (Space n)}

private lemma sq_cauchy_schwarz_pair {a b c d x y : ℝ} (hx : |x| ≤ a * c) (hy : |y| ≤ b * d) :
    (x + y) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  have hxy : |x + y| ≤ a * c + b * d := (abs_add_le x y).trans (add_le_add hx hy)
  have hsq1 : (x + y) ^ 2 ≤ (a * c + b * d) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (x + y)]
  have hsq2 : (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    nlinarith [sq_nonneg (a * d - b * c)]
  exact hsq1.trans hsq2

private lemma integrableOn_weightedL2_pair (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (φ ψ : H10 Ω) :
    IntegrableOn
      (fun x : Space n ↦ (‖x‖ ^ s)⁻¹ *
        TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x *
        TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x) Ω volume := by
  have hint_φ := integrableOn_weightedL2 hn hΩ_bdd hs0 hs2 φ
  have hint_ψ := integrableOn_weightedL2 hn hΩ_bdd hs0 hs2 ψ
  have hsum : IntegrableOn
      (fun x : Space n ↦ (1 / 2 : ℝ) *
        ((‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2 +
         (‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x) ^ 2)) Ω volume :=
    (hint_φ.add hint_ψ).const_mul (1 / 2 : ℝ)
  have haes_w : AEStronglyMeasurable (fun x : Space n ↦ (‖x‖ ^ s)⁻¹) (volume.restrict Ω) :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hs0).measurable.inv).aestronglyMeasurable
  have haes_φ : AEStronglyMeasurable
      (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) : Space n → ℝ) (volume.restrict Ω) :=
    Lp.aestronglyMeasurable _
  have haes_ψ : AEStronglyMeasurable
      (TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) : Space n → ℝ) (volume.restrict Ω) :=
    Lp.aestronglyMeasurable _
  refine Integrable.mono' hsum ((haes_w.mul haes_φ).mul haes_ψ) (Eventually.of_forall fun x ↦ ?_)
  set a := TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x
  set b := TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x
  have hw : 0 ≤ (‖x‖ ^ s)⁻¹ := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw]
  have h1 : |a| * |b| ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  calc (‖x‖ ^ s)⁻¹ * |a| * |b|
      = (‖x‖ ^ s)⁻¹ * (|a| * |b|) := by ring
    _ ≤ (‖x‖ ^ s)⁻¹ * ((1 / 2 : ℝ) * (a ^ 2 + b ^ 2)) := mul_le_mul_of_nonneg_left h1 hw
    _ = (1 / 2 : ℝ) * ((‖x‖ ^ s)⁻¹ * a ^ 2 + (‖x‖ ^ s)⁻¹ * b ^ 2) := by ring

private lemma weightedL2Pairing_cauchy_schwarz (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (φ ψ : H10 Ω) :
    |weightedL2Pairing s φ ψ| ≤
      Real.sqrt (weightedL2Integral s φ) * Real.sqrt (weightedL2Integral s ψ) := by
  have hint_φ := integrableOn_weightedL2 hn hΩ_bdd hs0 hs2 φ
  have hint_ψ := integrableOn_weightedL2 hn hΩ_bdd hs0 hs2 ψ
  have hint_pair := integrableOn_weightedL2_pair hn hΩ_bdd hs0 hs2 φ ψ
  let f : Space n → ℝ := fun x ↦
    Real.sqrt ((‖x‖ ^ s)⁻¹) * |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x|
  let g : Space n → ℝ := fun x ↦
    Real.sqrt ((‖x‖ ^ s)⁻¹) * |TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x|
  have hf_sq : ∀ x, f x ^ 2 =
      (‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x) ^ 2 := fun x ↦ by
    dsimp [f]; rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
  have hg_sq : ∀ x, g x ^ 2 =
      (‖x‖ ^ s)⁻¹ * (TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x) ^ 2 := fun x ↦ by
    dsimp [g]; rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
  have hfg_eq : ∀ x, f x * g x =
      |(‖x‖ ^ s)⁻¹ * TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x *
        TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x| := fun x ↦ by
    dsimp [f, g]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (‖x‖ ^ s)⁻¹)]
    calc Real.sqrt ((‖x‖ ^ s)⁻¹) * |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| *
          (Real.sqrt ((‖x‖ ^ s)⁻¹) * |TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x|)
        = (Real.sqrt ((‖x‖ ^ s)⁻¹) * Real.sqrt ((‖x‖ ^ s)⁻¹)) *
            |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| *
            |TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x| := by ring
      _ = (‖x‖ ^ s)⁻¹ * |TauCeti.W1p.value (φ : TauCeti.W1p volume Ω 2) x| *
            |TauCeti.W1p.value (ψ : TauCeti.W1p volume Ω 2) x| := by
          rw [Real.mul_self_sqrt (by positivity)]
  have hfg_int : IntegrableOn (fun x ↦ f x * g x) Ω volume :=
    IntegrableOn.congr_fun hint_pair.norm
      (fun x _ ↦ by rw [Real.norm_eq_abs, hfg_eq]) Ω.isOpen.measurableSet
  have hf2_int : IntegrableOn (fun x ↦ f x ^ 2) Ω volume :=
    hint_φ.congr_fun (fun x _ ↦ (hf_sq x).symm) Ω.isOpen.measurableSet
  have hg2_int : IntegrableOn (fun x ↦ g x ^ 2) Ω volume :=
    hint_ψ.congr_fun (fun x _ ↦ (hg_sq x).symm) Ω.isOpen.measurableSet
  have h_abs_int : |weightedL2Pairing s φ ψ| ≤ ∫ x in Ω, f x * g x := by
    rw [← Real.norm_eq_abs, weightedL2Pairing]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_ae Ω.isOpen.measurableSet (Eventually.of_forall fun x _ ↦ ?_)
    rw [Real.norm_eq_abs, hfg_eq]
  have hint_f2_eq : ∫ x in Ω, f x ^ 2 = weightedL2Integral s φ := by
    rw [weightedL2Integral]
    exact setIntegral_congr_ae Ω.isOpen.measurableSet (Eventually.of_forall fun x _ ↦ hf_sq x)
  have hint_g2_eq : ∫ x in Ω, g x ^ 2 = weightedL2Integral s ψ := by
    rw [weightedL2Integral]
    exact setIntegral_congr_ae Ω.isOpen.measurableSet (Eventually.of_forall fun x _ ↦ hg_sq x)
  have hquad_exp : ∀ r : ℝ,
      0 ≤ (∫ x in Ω, f x ^ 2) - 2 * r * (∫ x in Ω, f x * g x) + r ^ 2 * (∫ x in Ω, g x ^ 2) := by
    intro r
    have hq : 0 ≤ ∫ x in Ω, (f x - r * g x) ^ 2 :=
      setIntegral_nonneg Ω.isOpen.measurableSet fun x _ ↦ sq_nonneg _
    have hcongr : ∫ x in Ω, (f x - r * g x) ^ 2 =
        ∫ x in Ω, (f x ^ 2 - 2 * r * (f x * g x) + r ^ 2 * g x ^ 2) :=
      setIntegral_congr_ae Ω.isOpen.measurableSet (Eventually.of_forall fun x _ ↦ by ring)
    have hadd : (∫ x in Ω, (f x ^ 2 - 2 * r * (f x * g x) + r ^ 2 * g x ^ 2)) =
        (∫ x in Ω, (f x ^ 2 - 2 * r * (f x * g x))) + (∫ x in Ω, r ^ 2 * g x ^ 2) :=
      integral_add (hf2_int.sub (hfg_int.const_mul (2 * r))) (hg2_int.const_mul (r ^ 2))
    have hsub : (∫ x in Ω, (f x ^ 2 - 2 * r * (f x * g x))) =
        (∫ x in Ω, f x ^ 2) - (∫ x in Ω, 2 * r * (f x * g x)) :=
      integral_sub hf2_int (hfg_int.const_mul (2 * r))
    have hc1 : (∫ x in Ω, 2 * r * (f x * g x)) = 2 * r * ∫ x in Ω, f x * g x :=
      integral_const_mul (2 * r) (fun x ↦ f x * g x)
    have hc2 : (∫ x in Ω, r ^ 2 * g x ^ 2) = r ^ 2 * ∫ x in Ω, g x ^ 2 :=
      integral_const_mul (r ^ 2) (fun x ↦ g x ^ 2)
    linarith
  have hsq_bound : (∫ x in Ω, f x * g x) ^ 2 ≤ (∫ x in Ω, f x ^ 2) * (∫ x in Ω, g x ^ 2) := by
    rcases eq_or_lt_of_le (setIntegral_nonneg Ω.isOpen.measurableSet
        fun x _ ↦ sq_nonneg (g x)) with hg0 | hg_pos
    · have hfg_nn : 0 ≤ ∫ x in Ω, f x * g x :=
        setIntegral_nonneg Ω.isOpen.measurableSet fun x _ ↦
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
            (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      have hfg0 : ∫ x in Ω, f x * g x = 0 := by
        by_contra hfg_ne
        have hfg_pos : 0 < ∫ x in Ω, f x * g x := lt_of_le_of_ne hfg_nn (Ne.symm hfg_ne)
        have h1 := hquad_exp (((∫ x in Ω, f x ^ 2) + 1) / (2 * ∫ x in Ω, f x * g x))
        rw [← hg0, mul_zero, add_zero] at h1
        have h2 : 2 * (((∫ x in Ω, f x ^ 2) + 1) / (2 * ∫ x in Ω, f x * g x)) *
            (∫ x in Ω, f x * g x) = (∫ x in Ω, f x ^ 2) + 1 := by
          field_simp [hfg_pos.ne']
        linarith
      rw [← hg0, hfg0]
      simp
    · have hq := hquad_exp ((∫ x in Ω, f x * g x) / (∫ x in Ω, g x ^ 2))
      have hg_ne : (∫ x in Ω, g x ^ 2) ≠ 0 := hg_pos.ne'
      have hmul := mul_nonneg hq hg_pos.le
      have hsimp : ((∫ x in Ω, f x ^ 2) -
          2 * ((∫ x in Ω, f x * g x) / (∫ x in Ω, g x ^ 2)) * (∫ x in Ω, f x * g x) +
          ((∫ x in Ω, f x * g x) / (∫ x in Ω, g x ^ 2)) ^ 2 * (∫ x in Ω, g x ^ 2)) *
          (∫ x in Ω, g x ^ 2) =
          (∫ x in Ω, f x ^ 2) * (∫ x in Ω, g x ^ 2) - (∫ x in Ω, f x * g x) ^ 2 := by
        field_simp [hg_ne]
        ring
      linarith
  rw [hint_f2_eq, hint_g2_eq] at hsq_bound
  have hfg_nonneg : 0 ≤ ∫ x in Ω, f x * g x :=
    setIntegral_nonneg Ω.isOpen.measurableSet fun x _ ↦
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  calc |weightedL2Pairing s φ ψ|
      ≤ ∫ x in Ω, f x * g x := h_abs_int
    _ = Real.sqrt ((∫ x in Ω, f x * g x) ^ 2) := (Real.sqrt_sq hfg_nonneg).symm
    _ ≤ Real.sqrt (weightedL2Integral s φ * weightedL2Integral s ψ) :=
        Real.sqrt_le_sqrt hsq_bound
    _ = Real.sqrt (weightedL2Integral s φ) * Real.sqrt (weightedL2Integral s ψ) :=
        Real.sqrt_mul (weightedL2Integral_nonneg s φ) _

/-- Cauchy–Schwarz inequality for the time derivative of $\mathcal{H}(t)$:
$$\left(\int_\Omega \frac{\varphi\psi}{|x|^s}\,dx + \langle\nabla\varphi, \nabla\psi\rangle\right)^2
\le 2\mathcal{H}(\varphi)\left(\int_\Omega \frac{\psi^2}{|x|^s}\,dx +
\|\nabla\psi\|_2^2\right).$$ -/
theorem halfEnergyNorm_deriv_sq_le (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2) (φ ψ : H10 Ω) :
    (weightedL2Pairing s φ ψ + gradPairing φ ψ) ^ 2 ≤
      2 * halfEnergyNorm s φ * (weightedL2Integral s ψ + gradNorm ψ ^ 2) := by
  have hw_cs := weightedL2Pairing_cauchy_schwarz hn hΩ_bdd hs0 hs2 φ ψ
  have hg_cs : |gradPairing φ ψ| ≤ gradNorm φ * gradNorm ψ := by
    rw [gradPairing, gradNorm, gradNorm]
    exact abs_real_inner_le_norm _ _
  have hmain := sq_cauchy_schwarz_pair hw_cs hg_cs
  rw [Real.sq_sqrt (weightedL2Integral_nonneg s φ),
    Real.sq_sqrt (weightedL2Integral_nonneg s ψ)] at hmain
  have hH_eq : weightedL2Integral s φ + gradNorm φ ^ 2 = 2 * halfEnergyNorm s φ := by
    dsimp [halfEnergyNorm]; ring
  rwa [hH_eq] at hmain

private lemma continuous_gradNorm_local : Continuous (gradNorm : H10 Ω → ℝ) := by
  refine (continuous_norm.comp
    (TauCeti.W1p.gradientL.continuous.comp continuous_subtype_val)).congr fun φ ↦ ?_
  simp [gradNorm, TauCeti.W1p.gradientL_apply]

private lemma C1_and_virial_lower
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hΩ_ne : (Ω : Set (Space n)).Nonempty)
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hw : IsWeakSolution s p T u₀ u u_t)
    (hJ₀_lt : energyJ p u₀ < mountainPassLevel Ω p)
    (hI₀ : nehariI p u₀ < 0) :
    2 < blowupExponentC1 p u₀ ∧
      ∀ t ∈ Ico 0 T, blowupExponentC1 p u₀ * energyGap p u₀ (u t) ≤ - nehariI p (u t) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  set C_star := sobolevConst Ω p
  have hC_pos : 0 < C_star := sobolevConst_pos hn hΩ_ne hΩ_bdd hp_gt hp_lt
  have hd_eq : mountainPassLevel Ω p = ((p - 2) / (2 * p)) * C_star ^ (-(2 * p / (p - 2))) :=
    mountainPassLevel_eq hn hΩ_ne hΩ_bdd hp_gt hp_lt
  by_cases hJ_neg : energyJ p u₀ < 0
  · have hC1_eq : blowupExponentC1 p u₀ = p := by simp [blowupExponentC1, hJ_neg]
    refine ⟨by linarith, fun t ht ↦ ?_⟩
    rw [hC1_eq]
    have hGt : energyGap p u₀ (u t) = - energyJ p (u t) := by simp [energyGap, hJ_neg]
    have hlp_ge : p * energyGap p u₀ (u t) ≤ lpNorm p (u t) ^ p := by
      rw [hGt]; dsimp [energyJ]
      have h1 : p * (-((1 / 2 : ℝ) * gradNorm (u t) ^ 2 - (1 / p) * lpNorm p (u t) ^ p)) =
          lpNorm p (u t) ^ p - (p / 2) * gradNorm (u t) ^ 2 := by
        field_simp [hp0.ne']; ring
      rw [h1]
      nlinarith [sq_nonneg (gradNorm (u t))]
    have hI_eq : - nehariI p (u t) =
        ((p - 2) / p) * lpNorm p (u t) ^ p + 2 * energyGap p u₀ (u t) := by
      rw [hGt]; dsimp [nehariI, energyJ]; field_simp [hp0.ne']; ring
    rw [hI_eq]
    have h1 : ((p - 2) / p) * (p * energyGap p u₀ (u t)) ≤
        ((p - 2) / p) * lpNorm p (u t) ^ p :=
      mul_le_mul_of_nonneg_left hlp_ge (by positivity)
    have h2 : ((p - 2) / p) * (p * energyGap p u₀ (u t)) = (p - 2) * energyGap p u₀ (u t) := by
      field_simp [hp0.ne']
    linarith
  · push Not at hJ_neg
    have hnot_lt : ¬ energyJ p u₀ < 0 := not_lt.2 hJ_neg
    obtain ⟨θ₂, _, hbound_t, hθ₀_le, hθ₀_gt1⟩ :=
      exists_thetaTwo_invariant_bounds hn hΩ_bdd hΩ_ne hs0 hs2 hp_gt hp_lt
        hw hI₀ hJ_neg hJ₀_lt
    set θ₀ := thetaZero p u₀
    set θ₁ := thetaOne Ω p
    have hθ₁_pos : 0 < θ₁ := Real.rpow_pos_of_pos hC_pos _
    have hθ₀_pos : 0 < θ₀ := by linarith
    have hθ₀_p_gt1 : 1 < θ₀ ^ p := Real.one_lt_rpow hθ₀_gt1 hp0
    have hC1_eq : blowupExponentC1 p u₀ = ((θ₀ ^ p - 1) * (p - 2)) / (θ₀ ^ p) + 2 := by
      simp [blowupExponentC1, hnot_lt, θ₀]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [hC1_eq]
      have hpos : 0 < ((θ₀ ^ p - 1) * (p - 2)) / (θ₀ ^ p) := by positivity
      linarith
    · have hGt : energyGap p u₀ (u t) = mountainPassLevel Ω p - energyJ p (u t) := by
        simp [energyGap, hnot_lt]
      have hlp_ge_θ₂ : θ₂ ≤ lpNorm p (u t) := (hbound_t t ht).1
      have hθ₁_p : θ₁ ^ p = C_star ^ (-(2 * p / (p - 2))) := by
        dsimp [θ₁, thetaOne, C_star]
        rw [← Real.rpow_mul hC_pos.le]
        congr 1; ring
      have hθ₀_θ₁_le : θ₀ * θ₁ ≤ lpNorm p (u t) := by
        calc θ₀ * θ₁ ≤ (θ₂ / θ₁) * θ₁ := mul_le_mul_of_nonneg_right hθ₀_le hθ₁_pos.le
          _ = θ₂ := div_mul_cancel₀ θ₂ hθ₁_pos.ne'
          _ ≤ lpNorm p (u t) := hlp_ge_θ₂
      have hd_le_lp : 2 * mountainPassLevel Ω p ≤
          ((p - 2) / (p * θ₀ ^ p)) * lpNorm p (u t) ^ p := by
        have hpow : (θ₀ * θ₁) ^ p ≤ lpNorm p (u t) ^ p :=
          Real.rpow_le_rpow (by positivity) hθ₀_θ₁_le hp0.le
        rw [Real.mul_rpow hθ₀_pos.le hθ₁_pos.le, hθ₁_p] at hpow
        have h1 : 2 * mountainPassLevel Ω p =
            ((p - 2) / (p * θ₀ ^ p)) * (θ₀ ^ p * C_star ^ (-(2 * p / (p - 2)))) := by
          rw [hd_eq]
          have hne1 : p ≠ 0 := hp0.ne'
          have hne2 : θ₀ ^ p ≠ 0 := (Real.rpow_pos_of_pos hθ₀_pos _).ne'
          field_simp [hne1, hne2]
        rw [h1]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
      have hlp_ge_pG : p * energyGap p u₀ (u t) ≤ lpNorm p (u t) ^ p := by
        have hsob := lpNorm_le_sobolevConst_mul_gradNorm hn hΩ_bdd hp_gt hp_lt (u t)
        have hsq : lpNorm p (u t) ^ 2 ≤ C_star ^ 2 * gradNorm (u t) ^ 2 := by
          nlinarith [lpNorm_nonneg p (u t), gradNorm_nonneg (u t)]
        have hθ₁_sq : θ₁ ^ 2 ≤ lpNorm p (u t) ^ 2 := by
          have h := le_trans (mul_le_mul_of_nonneg_right hθ₀_gt1.le hθ₁_pos.le)
            (by simpa using hθ₀_θ₁_le : θ₀ * θ₁ ≤ lpNorm p (u t))
          nlinarith [hθ₁_pos, lpNorm_nonneg p (u t)]
        have hθ₁_sq_eq : θ₁ ^ 2 / (2 * C_star ^ 2) =
            (1 / 2) * C_star ^ (-(2 * p / (p - 2))) := by
          have h1 : θ₁ ^ 2 = C_star ^ (-(4 / (p - 2))) := by
            dsimp [θ₁, thetaOne, C_star]
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hC_pos.le]
            congr 1; ring
          have hC2 : (2 * C_star ^ 2)⁻¹ = (1 / 2 : ℝ) * C_star ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hC_pos.le, Real.rpow_two]; field_simp
          rw [h1, div_eq_mul_inv, hC2]
          calc C_star ^ (-(4 / (p - 2))) * ((1 / 2 : ℝ) * C_star ^ (-2 : ℝ))
              = (1 / 2 : ℝ) * (C_star ^ (-2 : ℝ) * C_star ^ (-(4 / (p - 2)))) := by ring
            _ = (1 / 2 : ℝ) * C_star ^ (-2 + -(4 / (p - 2))) := by rw [← Real.rpow_add hC_pos]
            _ = (1 / 2 : ℝ) * C_star ^ (-(2 * p / (p - 2))) := by
                congr 2; field_simp [hp2.ne']; ring
        have hgrad_ge : (1 / 2) * C_star ^ (-(2 * p / (p - 2))) ≤ (1 / 2) * gradNorm (u t) ^ 2 := by
          rw [← hθ₁_sq_eq, div_le_iff₀ (by positivity)]
          linarith
        have hd_sub : mountainPassLevel Ω p ≤ (1 / 2) * C_star ^ (-(2 * p / (p - 2))) := by
          rw [hd_eq]
          have hposC : 0 ≤ C_star ^ (-(2 * p / (p - 2))) :=
            (Real.rpow_pos_of_pos hC_pos _).le
          have hcoef : (p - 2) / (2 * p) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          exact mul_le_mul_of_nonneg_right hcoef hposC
        have hG_le : energyGap p u₀ (u t) ≤ (1 / p) * lpNorm p (u t) ^ p := by
          rw [hGt]; dsimp [energyJ]; linarith
        have hm := mul_le_mul_of_nonneg_left hG_le hp0.le
        have h1 : p * ((1 / p) * lpNorm p (u t) ^ p) = lpNorm p (u t) ^ p := by
          field_simp [hp0.ne']
        linarith
      have hI_eq : - nehariI p (u t) =
          ((p - 2) / p) * lpNorm p (u t) ^ p + 2 * energyGap p u₀ (u t) -
            2 * mountainPassLevel Ω p := by
        rw [hGt]; dsimp [nehariI, energyJ]; field_simp [hp0.ne']; ring
      have hcoef_eq : (p - 2) / p - (p - 2) / (p * θ₀ ^ p) =
          ((θ₀ ^ p - 1) * (p - 2)) / (p * θ₀ ^ p) := by
        have hne1 : p ≠ 0 := hp0.ne'
        have hne2 : θ₀ ^ p ≠ 0 := (Real.rpow_pos_of_pos hθ₀_pos _).ne'
        field_simp [hne1, hne2]
      have hsplit : ((p - 2) / p) * lpNorm p (u t) ^ p -
          ((p - 2) / (p * θ₀ ^ p)) * lpNorm p (u t) ^ p =
          (((θ₀ ^ p - 1) * (p - 2)) / (p * θ₀ ^ p)) * lpNorm p (u t) ^ p := by
        rw [← sub_mul, hcoef_eq]
      have h1 : (((θ₀ ^ p - 1) * (p - 2)) / (p * θ₀ ^ p)) * (p * energyGap p u₀ (u t)) ≤
          (((θ₀ ^ p - 1) * (p - 2)) / (p * θ₀ ^ p)) * lpNorm p (u t) ^ p :=
        mul_le_mul_of_nonneg_left hlp_ge_pG (by positivity)
      have h2 : (((θ₀ ^ p - 1) * (p - 2)) / (p * θ₀ ^ p)) * (p * energyGap p u₀ (u t)) =
          (((θ₀ ^ p - 1) * (p - 2)) / (θ₀ ^ p)) * energyGap p u₀ (u t) := by
        have hne1 : p ≠ 0 := hp0.ne'
        have hne2 : θ₀ ^ p ≠ 0 := (Real.rpow_pos_of_pos hθ₀_pos _).ne'
        field_simp [hne1, hne2]
      rw [hI_eq, hC1_eq]
      linarith

private lemma C2_virial_lower
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hΩ_ne : (Ω : Set (Space n)).Nonempty)
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hw : IsWeakSolution s p T u₀ u u_t)
    (hJ₀_lt : energyJ p u₀ < mountainPassLevel Ω p)
    (hI₀ : nehariI p u₀ < 0)
    {C_ss : ℝ} (hC_ss_pos : 0 < C_ss)
    (hC_ss : ∀ φ : H10 Ω, weightedL2Integral s φ ≤ C_ss * gradNorm φ ^ 2) :
    ∀ t ∈ Ico 0 T, blowupGrowthC2 p C_ss u₀ * halfEnergyNorm s (u t) ≤ - nehariI p (u t) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  set C_star := sobolevConst Ω p
  have hC_pos : 0 < C_star := sobolevConst_pos hn hΩ_ne hΩ_bdd hp_gt hp_lt
  have hd_eq : mountainPassLevel Ω p = ((p - 2) / (2 * p)) * C_star ^ (-(2 * p / (p - 2))) :=
    mountainPassLevel_eq hn hΩ_ne hΩ_bdd hp_gt hp_lt
  have hH_le_grad : ∀ φ : H10 Ω, halfEnergyNorm s φ ≤ ((C_ss + 1) / 2) * gradNorm φ ^ 2 := by
    intro φ
    dsimp [halfEnergyNorm]
    linarith [hC_ss φ]
  intro t ht
  have hJ_le : energyJ p (u t) ≤ energyJ p u₀ :=
    hw.energyJ_le_initial hn hΩ_bdd hs0 hs2 hp_gt hp_lt ht
  have hI_base : ((p - 2) / 2) * gradNorm (u t) ^ 2 - p * energyJ p u₀ ≤ - nehariI p (u t) := by
    have h1 : ((p - 2) / 2) * gradNorm (u t) ^ 2 - p * energyJ p (u t) = - nehariI p (u t) := by
      dsimp [nehariI, energyJ]; field_simp [hp0.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hJ_le hp0.le]
  by_cases hJ_neg : energyJ p u₀ < 0
  · have hC2_eq : blowupGrowthC2 p C_ss u₀ = (p - 2) / (C_ss + 1) := by
      simp [blowupGrowthC2, hJ_neg]
    have h1 : ((p - 2) / (C_ss + 1)) * halfEnergyNorm s (u t) ≤
        ((p - 2) / (C_ss + 1)) * (((C_ss + 1) / 2) * gradNorm (u t) ^ 2) :=
      mul_le_mul_of_nonneg_left (hH_le_grad (u t)) (by positivity)
    have h2 : ((p - 2) / (C_ss + 1)) * (((C_ss + 1) / 2) * gradNorm (u t) ^ 2) =
        ((p - 2) / 2) * gradNorm (u t) ^ 2 := by
      field_simp [(by linarith : C_ss + 1 ≠ 0)]
    have hpJ_neg : p * energyJ p u₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le hJ_neg.le
    rw [hC2_eq]
    linarith
  · push Not at hJ_neg
    have hnot_lt : ¬ energyJ p u₀ < 0 := not_lt.2 hJ_neg
    obtain ⟨θ₂, hθ₁_lt_θ₂, hbound_t, hθ₀_le, hθ₀_gt1⟩ :=
      exists_thetaTwo_invariant_bounds hn hΩ_bdd hΩ_ne hs0 hs2 hp_gt hp_lt
        hw hI₀ hJ_neg hJ₀_lt
    set θ₀ := thetaZero p u₀
    set θ₁ := thetaOne Ω p
    have hθ₁_pos : 0 < θ₁ := Real.rpow_pos_of_pos hC_pos _
    have hθ₂_pos : 0 < θ₂ := lt_trans hθ₁_pos hθ₁_lt_θ₂
    have hθ₀_pos : 0 < θ₀ := by linarith
    have hC2_eq : blowupGrowthC2 p C_ss u₀ =
        ((p - 2) * (θ₀ ^ 2 - 1)) / (θ₀ ^ 2 * (C_ss + 1)) := by
      simp [blowupGrowthC2, hnot_lt, θ₀]
    have hgrad_ge : θ₂ / C_star ≤ gradNorm (u t) := (hbound_t t ht).2
    have hθ₁_sq_div : (θ₁ / C_star) ^ 2 = C_star ^ (-(2 * p / (p - 2))) := by
      have h1 : θ₁ ^ 2 = C_star ^ (-(4 / (p - 2))) := by
        dsimp [θ₁, thetaOne, C_star]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hC_pos.le]
        congr 1; ring
      rw [div_pow, h1, div_eq_mul_inv, show (C_star ^ 2)⁻¹ = C_star ^ (-2 : ℝ) by
        rw [Real.rpow_neg hC_pos.le, Real.rpow_two]]
      rw [← Real.rpow_add hC_pos]
      congr 1; field_simp [hp2.ne']; ring
    have hpJ_lt : p * energyJ p u₀ ≤ ((p - 2) / 2) * (θ₁ / C_star) ^ 2 := by
      rw [hθ₁_sq_div]
      have h1 := (mul_lt_mul_of_pos_left hJ₀_lt hp0).le
      rw [hd_eq] at h1
      have hr : p * ((p - 2) / (2 * p) * C_star ^ (-(2 * p / (p - 2)))) =
          ((p - 2) / 2) * C_star ^ (-(2 * p / (p - 2))) := by
        field_simp [hp0.ne']
      linarith
    have hratio_sq : (θ₁ / C_star) ^ 2 ≤ (θ₁ / θ₂) ^ 2 * gradNorm (u t) ^ 2 := by
      have h1 : (θ₂ / C_star) ^ 2 ≤ gradNorm (u t) ^ 2 := by
        nlinarith [div_pos hθ₂_pos hC_pos, gradNorm_nonneg (u t)]
      have hm := mul_le_mul_of_nonneg_left h1 (sq_nonneg (θ₁ / θ₂))
      have heq : (θ₁ / θ₂) ^ 2 * (θ₂ / C_star) ^ 2 = (θ₁ / C_star) ^ 2 := by
        field_simp [hθ₂_pos.ne', hC_pos.ne']
      linarith
    have hθ₀_sq : (θ₀ ^ 2 - 1) / θ₀ ^ 2 ≤ 1 - (θ₁ / θ₂) ^ 2 := by
      have hθ₁_div_le : θ₁ / θ₂ ≤ 1 / θ₀ := by
        have hmul : θ₀ * θ₁ ≤ θ₂ := by
          have := mul_le_mul_of_nonneg_right hθ₀_le hθ₁_pos.le
          rwa [div_mul_cancel₀ θ₂ hθ₁_pos.ne'] at this
        rw [div_le_div_iff₀ hθ₂_pos hθ₀_pos]
        linarith
      have hsq : (θ₁ / θ₂) ^ 2 ≤ (1 / θ₀) ^ 2 := by
        have h0 : 0 ≤ θ₁ / θ₂ := (div_pos hθ₁_pos hθ₂_pos).le
        nlinarith
      have h1 : (θ₀ ^ 2 - 1) / θ₀ ^ 2 = 1 - (1 / θ₀) ^ 2 := by
        field_simp [hθ₀_pos.ne']
      linarith
    have hgrad_diff : ((θ₀ ^ 2 - 1) / θ₀ ^ 2) * gradNorm (u t) ^ 2 ≤
        gradNorm (u t) ^ 2 - (θ₁ / C_star) ^ 2 := by
      have h1 : ((θ₀ ^ 2 - 1) / θ₀ ^ 2) * gradNorm (u t) ^ 2 ≤
          (1 - (θ₁ / θ₂) ^ 2) * gradNorm (u t) ^ 2 :=
        mul_le_mul_of_nonneg_right hθ₀_sq (sq_nonneg _)
      linarith
    have hI_grad : ((p - 2) * (θ₀ ^ 2 - 1)) / (2 * θ₀ ^ 2) * gradNorm (u t) ^ 2 ≤
        -nehariI p (u t) := by
      have hm := mul_le_mul_of_nonneg_left hgrad_diff (by positivity : 0 ≤ (p - 2) / 2)
      have heq : ((p - 2) / 2) * ((θ₀ ^ 2 - 1) / θ₀ ^ 2 * gradNorm (u t) ^ 2) =
          ((p - 2) * (θ₀ ^ 2 - 1)) / (2 * θ₀ ^ 2) * gradNorm (u t) ^ 2 := by ring
      linarith
    have hC2_H : ((p - 2) * (θ₀ ^ 2 - 1)) / (θ₀ ^ 2 * (C_ss + 1)) * halfEnergyNorm s (u t) ≤
        ((p - 2) * (θ₀ ^ 2 - 1)) / (2 * θ₀ ^ 2) * gradNorm (u t) ^ 2 := by
      have hcoef_nonneg : 0 ≤ ((p - 2) * (θ₀ ^ 2 - 1)) / (θ₀ ^ 2 * (C_ss + 1)) := by
        have : 0 ≤ θ₀ ^ 2 - 1 := by nlinarith
        positivity
      have h1 := mul_le_mul_of_nonneg_left (hH_le_grad (u t)) hcoef_nonneg
      have heq : ((p - 2) * (θ₀ ^ 2 - 1)) / (θ₀ ^ 2 * (C_ss + 1)) *
          (((C_ss + 1) / 2) * gradNorm (u t) ^ 2) =
          ((p - 2) * (θ₀ ^ 2 - 1)) / (2 * θ₀ ^ 2) * gradNorm (u t) ^ 2 := by
        field_simp [(by linarith : C_ss + 1 ≠ 0), hθ₀_pos.ne']
      linarith
    rw [hC2_eq]
    linarith

private lemma halfEnergyNorm_pos_of_initial_neg
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s p : ℝ} (hp0 : 0 < p) {u₀ : H10 Ω} (hI₀ : nehariI p u₀ < 0) :
    0 < halfEnergyNorm s u₀ := by
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    subst h0
    simp [nehariI, gradNorm_zero, lpNorm_zero, Real.zero_rpow hp0.ne'] at hI₀
  have hg0 : gradNorm u₀ ≠ 0 := fun h ↦ hu₀_ne (eq_zero_of_gradNorm_eq_zero (by omega) hΩ_bdd h)
  dsimp [halfEnergyNorm]
  linarith [weightedL2Integral_nonneg s u₀, sq_pos_of_ne_zero hg0]

private lemma initialEnergyGap_pos {p : ℝ} {u₀ : H10 Ω}
    (hJ₀_lt : energyJ p u₀ < mountainPassLevel Ω p) :
    0 < initialEnergyGap p u₀ := by
  dsimp [initialEnergyGap, energyGap]
  split_ifs with hneg <;> linarith

private lemma energyGap_monotone (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hw : IsWeakSolution s p T u₀ u u_t) :
    ∀ t ∈ Ico 0 T, initialEnergyGap p u₀ ≤ energyGap p u₀ (u t) := fun t ht ↦ by
  have hle := hw.energyJ_le_initial hn hΩ_bdd hs0 hs2 hp_gt hp_lt ht
  dsimp [initialEnergyGap, energyGap]
  split_ifs <;> linarith

private lemma halfEnergyNorm_monotone_of_virial
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hw : IsWeakSolution s p T u₀ u u_t)
    (hI_neg : ∀ t ∈ Ico 0 T, 0 ≤ -nehariI p (u t)) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < T →
      halfEnergyNorm s (u a) ≤ halfEnergyNorm s (u b) := by
  intro a b ha hab hbT
  let b' : ℝ := (b + T) / 2
  have hb' : b' ∈ Ioo 0 T := ⟨by dsimp [b']; linarith, by dsimp [b']; linarith⟩
  have hcont : ContinuousOn (fun τ ↦ halfEnergyNorm s (u τ)) (Icc 0 b') :=
    (continuous_halfEnergyNorm hn hΩ_bdd hs0 hs2).comp_continuousOn (hw.continuousOn_Icc hb')
  have hmono : MonotoneOn (fun τ ↦ halfEnergyNorm s (u τ)) (Icc 0 b') :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 b') hcont
      (fun τ hτ ↦ by
        rw [interior_Icc] at hτ
        exact (hw.hasDerivAt_halfEnergyNorm hn hΩ_bdd hs0 hs2 hp_gt hp_lt
          ⟨hτ.1, lt_trans hτ.2 hb'.2⟩).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ by
        rw [interior_Icc] at hτ
        have hτ_ioo : τ ∈ Ioo 0 T := ⟨hτ.1, lt_trans hτ.2 hb'.2⟩
        rw [(hw.hasDerivAt_halfEnergyNorm hn hΩ_bdd hs0 hs2 hp_gt hp_lt hτ_ioo).deriv]
        exact hI_neg τ ⟨hτ_ioo.1.le, hτ_ioo.2⟩)
  exact hmono ⟨ha, le_trans hab (by dsimp [b']; linarith)⟩
    ⟨le_trans ha hab, by dsimp [b']; linarith⟩ hab

private lemma inv_rpow_halfEnergyNorm_ac (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hw : IsWeakSolution s p T u₀ u u_t)
    (hH_pos : ∀ τ ∈ Ico 0 T, halfEnergyNorm s u₀ ≤ halfEnergyNorm s (u τ))
    (hH0_pos : 0 < halfEnergyNorm s u₀)
    {C₁ : ℝ} (hC1_pos : 0 < C₁) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    AbsolutelyContinuousOnInterval (fun τ ↦ (halfEnergyNorm s (u τ)) ^ (-(C₁ / 2))) 0 t := by
  let b : ℝ := (t + T) / 2
  have hb : b ∈ Ioo 0 T :=
    ⟨by dsimp [b]; linarith [ht.1, ht.2], by dsimp [b]; linarith [ht.1, ht.2]⟩
  have hI_cont : Continuous (fun φ : H10 Ω ↦ -nehariI p φ) := by
    unfold nehariI
    exact ((continuous_gradNorm_local.pow 2).sub
      ((continuous_lpNorm hn hΩ_bdd hp_gt hp_lt).rpow_const
        fun _ ↦ Or.inr (by linarith : 0 ≤ p))).neg
  have hcomp_cont : ContinuousOn (fun τ ↦ -nehariI p (u τ)) (Icc 0 t) :=
    (hI_cont.comp_continuousOn (hw.continuousOn_Icc hb)).mono
      (Icc_subset_Icc_right (by dsimp [b]; linarith [ht.2]))
  have hint_t : IntervalIntegrable (fun τ ↦ -nehariI p (u τ)) volume 0 t :=
    hcomp_cont.intervalIntegrable_of_Icc ht.1.le
  have hH_ac : AbsolutelyContinuousOnInterval (fun τ ↦ halfEnergyNorm s (u τ)) 0 t := by
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ halfEnergyNorm s u₀) 0 t :=
      LipschitzOnWith.absolutelyContinuousOnInterval (K := 0) (fun x _ y _ ↦ by simp)
    have h1 : AbsolutelyContinuousOnInterval
        ((fun _ : ℝ ↦ halfEnergyNorm s u₀) +
          fun τ ↦ ∫ σ in (0 : ℝ)..τ, (-nehariI p (u σ))) 0 t :=
      hc.add (hint_t.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp [ht.1.le]))
    refine h1.congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.1.le] at hτ
    have h := hw.halfEnergyNorm_integral hn hΩ_bdd hs0 hs2 hp_gt hp_lt
      ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
    dsimp [Pi.add_apply]
    linarith
  let K : ℝ := (C₁ / 2) * (halfEnergyNorm s u₀) ^ (-(C₁ / 2) - 1)
  have hK_nonneg : 0 ≤ K := by positivity
  have hlip : LipschitzOnWith ⟨K, hK_nonneg⟩
      (fun y : ℝ ↦ y ^ (-(C₁ / 2))) (Ici (halfEnergyNorm s u₀)) := by
    refine (convex_Ici (halfEnergyNorm s u₀)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun y ↦ -(C₁ / 2) * y ^ (-(C₁ / 2) - 1))
      (fun y hy ↦
        (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hH0_pos hy).ne')).hasDerivWithinAt)
      (fun y hy ↦ ?_)
    have hy_pos : 0 < y := lt_of_lt_of_le hH0_pos hy
    have hbound : ‖-(C₁ / 2) * y ^ (-(C₁ / 2) - 1)‖ ≤ K := by
      rw [Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < C₁ / 2), abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
      have hpow_le : y ^ (-(C₁ / 2) - 1) ≤ (halfEnergyNorm s u₀) ^ (-(C₁ / 2) - 1) :=
        Real.rpow_le_rpow_of_nonpos hH0_pos hy (by linarith)
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    exact NNReal.coe_le_coe.1 hbound
  have hmaps : MapsTo (fun τ ↦ halfEnergyNorm s (u τ)) (uIcc 0 t) (Ici (halfEnergyNorm s u₀)) :=
    fun τ hτ ↦ by
      rw [uIcc_of_le ht.1.le] at hτ
      exact hH_pos τ ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
  exact hlip.comp_absolutelyContinuousOnInterval hmaps hH_ac

private lemma phi_deriv_nonneg_of_weak (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s p : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {C₁ Gτ Hτ gτ : ℝ} (hC1_pos : 0 < C₁) (hGτ_pos : 0 < Gτ) (hHτ_pos : 0 < Hτ)
    {uτ utτ : H10 Ω}
    (hHτ_eq : halfEnergyNorm s uτ = Hτ)
    (hgτ_eq : gradNorm utτ ^ 2 + weightedL2Integral s utτ = gτ)
    (hweak_τ : weightedL2Pairing s utτ uτ + gradPairing uτ uτ + gradPairing utτ uτ =
      nonlinearPairing p uτ uτ)
    (hI_ge : C₁ * Gτ ≤ -nehariI p uτ) :
    0 ≤ gτ * Hτ ^ (-(C₁ / 2)) +
      Gτ * (-(C₁ / 2) * Hτ ^ (-(C₁ / 2) - 1) * (-nehariI p uτ)) := by
  have hpair_eq : weightedL2Pairing s uτ utτ + gradPairing uτ utτ = -nehariI p uτ := by
    rw [weightedL2Pairing_symm s utτ uτ, gradPairing_symm utτ uτ,
      gradPairing_self, nonlinearPairing_self hn hΩ_bdd hp_gt hp_lt] at hweak_τ
    rw [nehariI]
    linarith
  have hcs := halfEnergyNorm_deriv_sq_le hn hΩ_bdd hs0 hs2 uτ utτ
  rw [add_comm (weightedL2Integral s utτ) (gradNorm utτ ^ 2), hpair_eq, hHτ_eq, hgτ_eq] at hcs
  have hI_pos : 0 < -nehariI p uτ := lt_of_lt_of_le (mul_pos hC1_pos hGτ_pos) hI_ge
  have hcs2 : C₁ * Gτ * (-nehariI p uτ) ≤ 2 * Hτ * gτ := by
    have h1 : C₁ * Gτ * (-nehariI p uτ) ≤ (-nehariI p uτ) ^ 2 := by nlinarith
    exact h1.trans hcs
  have hsplit : Hτ ^ (-(C₁ / 2)) = Hτ * Hτ ^ (-(C₁ / 2) - 1) := by
    conv_lhs => rw [show -(C₁ / 2) = 1 + (-(C₁ / 2) - 1) by ring,
      Real.rpow_add hHτ_pos, Real.rpow_one]
  have hfac : gτ * Hτ ^ (-(C₁ / 2)) +
      Gτ * (-(C₁ / 2) * Hτ ^ (-(C₁ / 2) - 1) * (-nehariI p uτ)) =
      (1 / 2 : ℝ) * Hτ ^ (-(C₁ / 2) - 1) * (2 * Hτ * gτ - C₁ * Gτ * (-nehariI p uτ)) := by
    rw [hsplit]; ring
  rw [hfac]
  exact mul_nonneg (by positivity) (sub_nonneg.2 hcs2)

private lemma halfEnergyNorm_pow_lower_step (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hw : IsWeakSolution s p T u₀ u u_t)
    (hJ₀_lt : energyJ p u₀ < mountainPassLevel Ω p)
    (hH0_pos : 0 < halfEnergyNorm s u₀)
    (hC1_pos : 0 < blowupExponentC1 p u₀)
    (hvirial : ∀ t ∈ Ico 0 T, blowupExponentC1 p u₀ * energyGap p u₀ (u t) ≤ -nehariI p (u t))
    (hH_pos : ∀ t ∈ Ico 0 T, halfEnergyNorm s u₀ ≤ halfEnergyNorm s (u t)) :
    ∀ t ∈ Ico 0 T,
      (blowupExponentC1 p u₀ * initialEnergyGap p u₀ /
          (halfEnergyNorm s u₀) ^ (blowupExponentC1 p u₀ / 2)) *
        (halfEnergyNorm s (u t)) ^ (blowupExponentC1 p u₀ / 2) ≤ -nehariI p (u t) := by
  let H : ℝ → ℝ := fun τ ↦ halfEnergyNorm s (u τ)
  let G : ℝ → ℝ := fun τ ↦ energyGap p u₀ (u τ)
  let C₁ : ℝ := blowupExponentC1 p u₀
  have hH0_eq : H 0 = halfEnergyNorm s u₀ := by dsimp [H]; rw [hw.2.1]
  have hG0_eq : G 0 = initialEnergyGap p u₀ := by dsimp [G, initialEnergyGap]; rw [hw.2.1]
  have hG0_pos : 0 < initialEnergyGap p u₀ := initialEnergyGap_pos hJ₀_lt
  have hG_mono := energyGap_monotone hn hΩ_bdd hs0 hs2 hp_gt hp_lt hw
  let g_diss : ℝ → ℝ := fun τ ↦ gradNorm (u_t τ) ^ 2 + weightedL2Integral s (u_t τ)
  have hg_diss_int : ∀ t ∈ Ico 0 T, IntervalIntegrable g_diss volume 0 t := fun t ht ↦
    (hw.intervalIntegrable_gradNorm_sq_deriv ht).add
      (hw.intervalIntegrable_weightedL2_deriv hn hΩ_bdd hs0 hs2 ht)
  have hG_prim : ∀ t ∈ Ico 0 T, G t = initialEnergyGap p u₀ + ∫ τ in (0 : ℝ)..t, g_diss τ := by
    intro t ht
    have hid := hw.energy_identity hn hΩ_bdd hs0 hs2 hp_gt hp_lt ht
    rw [intervalIntegral.integral_add (hw.intervalIntegrable_gradNorm_sq_deriv ht)
      (hw.intervalIntegrable_weightedL2_deriv hn hΩ_bdd hs0 hs2 ht)]
    dsimp [G, initialEnergyGap, energyGap, g_diss]
    split_ifs <;> linarith
  intro t ht
  have hGt_pos : 0 < G t := lt_of_lt_of_le hG0_pos (hG_mono t ht)
  have hHt_pos : 0 < H t := lt_of_lt_of_le hH0_pos (hH_pos t ht)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hpow_ne : (halfEnergyNorm s u₀) ^ (C₁ / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hH0_pos _).ne'
    change (C₁ * initialEnergyGap p u₀ / (halfEnergyNorm s u₀) ^ (C₁ / 2)) *
        (halfEnergyNorm s (u 0)) ^ (C₁ / 2) ≤ -nehariI p (u 0)
    rw [hw.2.1, div_mul_cancel₀ _ hpow_ne]
    have hv0 := hvirial 0 ht
    rw [hw.2.1] at hv0
    exact hv0
  · let Φ : ℝ → ℝ := fun τ ↦ G τ * (H τ) ^ (-(C₁ / 2))
    have hG_ac : AbsolutelyContinuousOnInterval G 0 t := by
      have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ initialEnergyGap p u₀) 0 t :=
        LipschitzOnWith.absolutelyContinuousOnInterval (K := 0) (fun x _ y _ ↦ by simp)
      have h1 : AbsolutelyContinuousOnInterval
          ((fun _ : ℝ ↦ initialEnergyGap p u₀) +
            fun τ ↦ ∫ σ in (0 : ℝ)..τ, g_diss σ) 0 t :=
        hc.add ((hg_diss_int t ht).absolutelyContinuousOnInterval_intervalIntegral
          (c := 0) (by simp [ht.1]))
      refine h1.congr fun τ hτ ↦ ?_
      rw [uIcc_of_le ht.1] at hτ
      dsimp [Pi.add_apply]
      exact (hG_prim τ ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩).symm
    have hH_ac := inv_rpow_halfEnergyNorm_ac hn hΩ_bdd hs0 hs2 hp_gt hp_lt hw
      hH_pos hH0_pos hC1_pos ⟨ht_pos, ht.2⟩
    have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 t := hG_ac.mul hH_ac
    have hae_Φ : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t → 0 ≤ deriv Φ τ := by
      have hG_ae := IntervalIntegrable.ae_hasDerivAt_integral (hg_diss_int t ht)
      have hioo_ae : Ioo 0 t =ᵐ[volume] uIoc 0 t := by
        rw [uIoc_of_le ht.1]; exact Ioo_ae_eq_Ioc
      have hae_mem : ∀ᵐ τ ∂volume, τ ∈ uIoc 0 t → τ ∈ Ioo 0 t := by
        filter_upwards [hioo_ae] with τ hτ hmem; exact hτ.mpr hmem
      have hweak := ae_restrict_iff' measurableSet_Ioo |>.1 hw.2.2.2.2
      filter_upwards [hG_ae, hae_mem, hweak] with τ hG_d hmem_ioo hweak_τ hmem
      obtain ⟨hτ0, hτt⟩ := hmem_ioo hmem
      have hτ_uIcc : τ ∈ uIcc 0 t := by rw [uIcc_of_le ht.1]; exact ⟨hτ0.le, hτt.le⟩
      have hτ_ico : τ ∈ Ico 0 T := ⟨hτ0.le, lt_of_le_of_lt hτt.le ht.2⟩
      have hτ_ioo : τ ∈ Ioo 0 T := ⟨hτ0, lt_of_le_of_lt hτt.le ht.2⟩
      have hG_deriv_τ : HasDerivAt G (g_diss τ) τ := by
        have h1 := ((hG_d hτ_uIcc 0 left_mem_uIcc).const_add (initialEnergyGap p u₀))
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [Icc_mem_nhds hτ0 hτt] with σ hσ
        exact hG_prim σ ⟨hσ.1, lt_of_le_of_lt hσ.2 ht.2⟩
      have hHτ_pos : 0 < H τ := lt_of_lt_of_le hH0_pos (hH_pos τ hτ_ico)
      have hGτ_pos : 0 < G τ := lt_of_lt_of_le hG0_pos (hG_mono τ hτ_ico)
      have hH_deriv_τ := hw.hasDerivAt_halfEnergyNorm hn hΩ_bdd hs0 hs2 hp_gt hp_lt hτ_ioo
      have hHpow_deriv_τ : HasDerivAt (fun σ ↦ (H σ) ^ (-(C₁ / 2)))
          (-(C₁ / 2) * (H τ) ^ (-(C₁ / 2) - 1) * (-nehariI p (u τ))) τ := by
        refine ((hH_deriv_τ.rpow_const (p := -(C₁ / 2))
          (Or.inl hHτ_pos.ne')).congr_deriv ?_)
        ring
      have hΦ_deriv_τ : HasDerivAt Φ
          (g_diss τ * (H τ) ^ (-(C₁ / 2)) +
            G τ * (-(C₁ / 2) * (H τ) ^ (-(C₁ / 2) - 1) * (-nehariI p (u τ)))) τ :=
        hG_deriv_τ.mul hHpow_deriv_τ
      rw [hΦ_deriv_τ.deriv]
      exact phi_deriv_nonneg_of_weak hn hΩ_bdd hs0 hs2 hp_gt hp_lt hC1_pos hGτ_pos hHτ_pos
        rfl rfl (hweak_τ hτ_ioo (u τ)) (hvirial τ hτ_ico)
    have hint_nonneg : 0 ≤ ∫ τ in (0 : ℝ)..t, deriv Φ τ := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
      change ∀ᵐ τ ∂volume.restrict (Icc 0 t), 0 ≤ deriv Φ τ
      rw [ae_restrict_iff' measurableSet_Icc]
      have hioo_ae : Icc 0 t =ᵐ[volume] uIoc 0 t := by
        rw [uIoc_of_le ht.1]
        exact Ioo_ae_eq_Icc.symm.trans Ioo_ae_eq_Ioc
      filter_upwards [hae_Φ, hioo_ae] with τ hderiv hEq hmem
      exact hderiv (hEq.mp hmem)
    have hint_eq := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hΦ_ac
    have hΦ_le : Φ 0 ≤ Φ t := by linarith
    dsimp [Φ] at hΦ_le
    rw [hH0_eq, hG0_eq] at hΦ_le
    have hHt_pow_pos : 0 < (H t) ^ (C₁ / 2) := Real.rpow_pos_of_pos hHt_pos _
    have hH0_neg : (halfEnergyNorm s u₀) ^ (-(C₁ / 2)) =
        ((halfEnergyNorm s u₀) ^ (C₁ / 2))⁻¹ :=
      Real.rpow_neg hH0_pos.le _
    have hHt_cancel : (H t) ^ (-(C₁ / 2)) * (H t) ^ (C₁ / 2) = 1 := by
      rw [← Real.rpow_add hHt_pos]
      simp
    have hmul := mul_le_mul_of_nonneg_right hΦ_le (mul_pos hC1_pos hHt_pow_pos).le
    have hlhs : initialEnergyGap p u₀ * (halfEnergyNorm s u₀) ^ (-(C₁ / 2)) *
          (C₁ * (H t) ^ (C₁ / 2)) =
        (C₁ * initialEnergyGap p u₀ / (halfEnergyNorm s u₀) ^ (C₁ / 2)) * (H t) ^ (C₁ / 2) := by
      rw [hH0_neg, div_eq_mul_inv]
      ring
    have hrhs : G t * (H t) ^ (-(C₁ / 2)) * (C₁ * (H t) ^ (C₁ / 2)) = C₁ * G t := by
      calc G t * (H t) ^ (-(C₁ / 2)) * (C₁ * (H t) ^ (C₁ / 2))
          = C₁ * G t * ((H t) ^ (-(C₁ / 2)) * (H t) ^ (C₁ / 2)) := by ring
        _ = C₁ * G t := by rw [hHt_cancel, mul_one]
    rw [hlhs, hrhs] at hmul
    exact hmul.trans (hvirial t ht)

private lemma blowup_ode_comparison (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hΩ_ne : (Ω : Set (Space n)).Nonempty)
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hw : IsWeakSolution s p T u₀ u u_t)
    (hJ₀_lt : energyJ p u₀ < mountainPassLevel Ω p)
    (hI₀ : nehariI p u₀ < 0) :
    2 < blowupExponentC1 p u₀ ∧
    0 < halfEnergyNorm s u₀ ∧
    0 < initialEnergyGap p u₀ ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b < T → halfEnergyNorm s (u a) ≤ halfEnergyNorm s (u b)) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → b < T →
      (halfEnergyNorm s (u b)) ^ (1 - blowupExponentC1 p u₀ / 2) +
        (blowupExponentC1 p u₀ / 2 - 1) *
          (blowupExponentC1 p u₀ * initialEnergyGap p u₀ /
            (halfEnergyNorm s u₀) ^ (blowupExponentC1 p u₀ / 2)) * (b - a) ≤
        (halfEnergyNorm s (u a)) ^ (1 - blowupExponentC1 p u₀ / 2)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hC1_gt2, hvirial⟩ :=
    C1_and_virial_lower hn hΩ_bdd hΩ_ne hs0 hs2 hp_gt hp_lt hw hJ₀_lt hI₀
  have hC1_pos : 0 < blowupExponentC1 p u₀ := by linarith
  have hH0_pos : 0 < halfEnergyNorm s u₀ :=
    halfEnergyNorm_pos_of_initial_neg hn hΩ_bdd hp0 hI₀
  have hG0_pos : 0 < initialEnergyGap p u₀ := initialEnergyGap_pos hJ₀_lt
  have hG_mono := energyGap_monotone hn hΩ_bdd hs0 hs2 hp_gt hp_lt hw
  have hI_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ -nehariI p (u t) := fun t ht ↦ by
    have hGt_pos : 0 < energyGap p u₀ (u t) := lt_of_lt_of_le hG0_pos (hG_mono t ht)
    linarith [hvirial t ht, mul_pos hC1_pos hGt_pos]
  have hH_mono := halfEnergyNorm_monotone_of_virial hn hΩ_bdd hs0 hs2 hp_gt hp_lt hw hI_nonneg
  have hH_ge_0 : ∀ t ∈ Ico 0 T, halfEnergyNorm s u₀ ≤ halfEnergyNorm s (u t) := fun t ht ↦ by
    rw [← hw.2.1]
    exact hH_mono 0 t le_rfl ht.1 ht.2
  have hpow_lower := halfEnergyNorm_pow_lower_step hn hΩ_bdd hs0 hs2 hp_gt hp_lt hw hJ₀_lt
    hH0_pos hC1_pos hvirial hH_ge_0
  have hI_cont : Continuous (fun φ : H10 Ω ↦ -nehariI p φ) := by
    unfold nehariI
    exact ((continuous_gradNorm_local.pow 2).sub
      ((continuous_lpNorm hn hΩ_bdd hp_gt hp_lt).rpow_const
        fun _ ↦ Or.inr (by linarith : 0 ≤ p))).neg
  refine ⟨hC1_gt2, hH0_pos, hG0_pos, hH_mono, fun a b ha hab hbT ↦ ?_⟩
  let b' : ℝ := (b + T) / 2
  have hb' : b' ∈ Ioo 0 T := ⟨by dsimp [b']; linarith, by dsimp [b']; linarith⟩
  have hsub : Icc a b ⊆ Icc 0 b' := fun τ hτ ↦
    ⟨le_trans ha hτ.1, le_trans hτ.2 (by dsimp [b']; linarith)⟩
  have hH_cont : ContinuousOn (fun τ ↦ halfEnergyNorm s (u τ)) (Icc 0 b') :=
    (continuous_halfEnergyNorm hn hΩ_bdd hs0 hs2).comp_continuousOn (hw.continuousOn_Icc hb')
  have hH'_cont : ContinuousOn (fun τ ↦ -nehariI p (u τ)) (Icc 0 b') :=
    hI_cont.comp_continuousOn (hw.continuousOn_Icc hb')
  exact ode_rpow_lower_bound hab (by linarith : 1 < blowupExponentC1 p u₀ / 2)
    (hH_cont.mono hsub)
    (fun τ hτ ↦ lt_of_lt_of_le hH0_pos (hH_ge_0 τ ⟨(hsub hτ).1, lt_of_le_of_lt (hsub hτ).2 hb'.2⟩))
    (fun τ hτ ↦ hw.hasDerivAt_halfEnergyNorm hn hΩ_bdd hs0 hs2 hp_gt hp_lt
      ⟨lt_of_le_of_lt ha hτ.1, lt_trans hτ.2 hbT⟩)
    (hH'_cont.mono hsub)
    (fun τ hτ ↦ hpow_lower τ ⟨le_trans ha hτ.1.le, lt_trans hτ.2 hbT⟩)

private lemma blowupTimeUpperBound_eq_ode_ratio {C₁ G₀ H₀ : ℝ}
    (hC1_gt2 : 2 < C₁) (hH0_pos : 0 < H₀) (hG0_pos : 0 < G₀) :
    H₀ ^ (1 - C₁ / 2) / ((C₁ / 2 - 1) * (C₁ * G₀ / H₀ ^ (C₁ / 2))) =
      (2 * H₀) / (C₁ * (C₁ - 2) * G₀) := by
  have hH0_split : H₀ ^ (1 - C₁ / 2) * H₀ ^ (C₁ / 2) = H₀ := by
    rw [← Real.rpow_add hH0_pos]
    simp
  have hH0_ne : H₀ ^ (C₁ / 2) ≠ 0 := (Real.rpow_pos_of_pos hH0_pos _).ne'
  have hden_ne : (C₁ / 2 - 1) * C₁ * G₀ ≠ 0 := by
    have h1 : C₁ / 2 - 1 ≠ 0 := by linarith
    have h2 : C₁ ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero h1 h2) hG0_pos.ne'
  calc H₀ ^ (1 - C₁ / 2) / ((C₁ / 2 - 1) * (C₁ * G₀ / H₀ ^ (C₁ / 2)))
      = (H₀ ^ (1 - C₁ / 2) * H₀ ^ (C₁ / 2)) / ((C₁ / 2 - 1) * C₁ * G₀) := by
        field_simp [hH0_ne]
    _ = H₀ / ((C₁ / 2 - 1) * C₁ * G₀) := by rw [hH0_split]
    _ = (2 * H₀) / (C₁ * (C₁ - 2) * G₀) := by field_simp [hden_ne]

/-- Any weak solution on $[0, T)$ with $J(u_0) < d$ and $I(u_0) < 0$ satisfies the blowup time
upper bound $T \le \mathrm{blowupTimeUpperBound}\ s\ p\ u_0$ (Eq. (3.2)). In particular, no
weak solution exists beyond this finite time. -/
theorem time_le_blowupTimeUpperBound_of_isWeakSolution
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hΩ_ne : (Ω : Set (Space n)).Nonempty)
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hw : IsWeakSolution s p T u₀ u u_t)
    (hJ₀_lt : energyJ p u₀ < mountainPassLevel Ω p)
    (hI₀ : nehariI p u₀ < 0) :
    T ≤ blowupTimeUpperBound s p u₀ := by
  obtain ⟨hC1_gt2, hH0_pos, hG0_pos, hH_mono, h_ode_cmp⟩ :=
    blowup_ode_comparison hn hΩ_bdd hΩ_ne hs0 hs2 hp_gt hp_lt hw hJ₀_lt hI₀
  set C₁ : ℝ := blowupExponentC1 p u₀
  set G₀ : ℝ := initialEnergyGap p u₀
  set H₀ : ℝ := halfEnergyNorm s u₀
  set α : ℝ := C₁ / 2
  set K₀ : ℝ := C₁ * G₀ / H₀ ^ α
  have hK₀_pos : 0 < K₀ := by
    have : 0 < H₀ ^ α := Real.rpow_pos_of_pos hH0_pos _
    dsimp [K₀]; positivity
  have hT_ub_eq : H₀ ^ (1 - α) / ((α - 1) * K₀) = blowupTimeUpperBound s p u₀ := by
    have h2H0 : weightedL2Integral s u₀ + gradNorm u₀ ^ 2 = 2 * H₀ := by
      dsimp [H₀, halfEnergyNorm]; ring
    dsimp [blowupTimeUpperBound]
    rw [h2H0]
    exact blowupTimeUpperBound_eq_ode_ratio hC1_gt2 hH0_pos hG0_pos
  have ht_le : ∀ t ∈ Ico 0 T, t ≤ blowupTimeUpperBound s p u₀ := by
    intro t ht
    have hcmp := h_ode_cmp 0 t le_rfl ht.1 ht.2
    rw [hw.2.1] at hcmp
    have hHt_pos : 0 < halfEnergyNorm s (u t) :=
      lt_of_lt_of_le hH0_pos (by simpa [hw.2.1] using hH_mono 0 t le_rfl ht.1 ht.2)
    have hpow_pos : 0 < (halfEnergyNorm s (u t)) ^ (1 - α) := Real.rpow_pos_of_pos hHt_pos _
    have h1 : (α - 1) * K₀ * t ≤ H₀ ^ (1 - α) := by linarith
    have hpos_coef : 0 < (α - 1) * K₀ := mul_pos (by dsimp [α]; linarith) hK₀_pos
    rw [← hT_ub_eq, le_div_iff₀ hpos_coef]
    linarith
  by_contra hlt
  push Not at hlt
  let m : ℝ := (blowupTimeUpperBound s p u₀ + T) / 2
  have hT_ub_pos : 0 < blowupTimeUpperBound s p u₀ := by
    rw [← hT_ub_eq]
    have hnum : 0 < H₀ ^ (1 - α) := Real.rpow_pos_of_pos hH0_pos _
    have hden : 0 < (α - 1) * K₀ := mul_pos (by dsimp [α]; linarith) hK₀_pos
    positivity
  have hm_mem : m ∈ Ico 0 T := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  linarith [ht_le m hm_mem, show blowupTimeUpperBound s p u₀ < m by dsimp [m]; linarith]

private lemma tendsto_energyNorm_atTop_of_maximal
    {s T : ℝ} {u : ℝ → H10 Ω}
    (hmax : ¬ BddAbove ((fun t ↦ weightedL2Integral s (u t) + gradNorm (u t) ^ 2) '' Ico 0 T))
    (hH_mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < T → halfEnergyNorm s (u a) ≤ halfEnergyNorm s (u b)) :
    Tendsto (fun t ↦ weightedL2Integral s (u t) + gradNorm (u t) ^ 2) (𝓝[<] T) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hex : ∃ x ∈ (fun t ↦ weightedL2Integral s (u t) + gradNorm (u t) ^ 2) '' Ico 0 T,
      M < x := by
    by_contra h
    push Not at h
    exact hmax ⟨M, h⟩
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hMt₀⟩ := hex
  filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
  have hle : halfEnergyNorm s (u t₀) ≤ halfEnergyNorm s (u t) :=
    hH_mono t₀ t ht₀.1 ht.1.le ht.2
  have h2H0 : weightedL2Integral s (u t₀) + gradNorm (u t₀) ^ 2 = 2 * halfEnergyNorm s (u t₀) := by
    dsimp [halfEnergyNorm]; ring
  have h2Ht : weightedL2Integral s (u t) + gradNorm (u t) ^ 2 = 2 * halfEnergyNorm s (u t) := by
    dsimp [halfEnergyNorm]; ring
  linarith

private lemma blowup_rate_upper_of_ode
    {s p T : ℝ} {u₀ : H10 Ω} {u : ℝ → H10 Ω}
    (hC1_gt2 : 2 < blowupExponentC1 p u₀)
    (hH0_pos : 0 < halfEnergyNorm s u₀)
    (hG0_pos : 0 < initialEnergyGap p u₀)
    (hH0_eq : halfEnergyNorm s (u 0) = halfEnergyNorm s u₀)
    (hH_mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < T → halfEnergyNorm s (u a) ≤ halfEnergyNorm s (u b))
    (hH_tendsto : Tendsto (fun t ↦ halfEnergyNorm s (u t)) (𝓝[<] T) atTop)
    (h_ode_cmp : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < T →
      (halfEnergyNorm s (u b)) ^ (1 - blowupExponentC1 p u₀ / 2) +
        (blowupExponentC1 p u₀ / 2 - 1) *
          (blowupExponentC1 p u₀ * initialEnergyGap p u₀ /
            (halfEnergyNorm s u₀) ^ (blowupExponentC1 p u₀ / 2)) * (b - a) ≤
        (halfEnergyNorm s (u a)) ^ (1 - blowupExponentC1 p u₀ / 2)) :
    ∀ t ∈ Ico 0 T,
      weightedL2Integral s (u t) + gradNorm (u t) ^ 2 ≤ blowupRateUpperBound s p T t u₀ := by
  let C₁ : ℝ := blowupExponentC1 p u₀
  let G₀ : ℝ := initialEnergyGap p u₀
  let H₀ : ℝ := halfEnergyNorm s u₀
  let α : ℝ := C₁ / 2
  let K₀ : ℝ := C₁ * G₀ / H₀ ^ α
  have hC1_pos : 0 < C₁ := by dsimp [C₁]; linarith
  have hK₀_pos : 0 < K₀ := by
    have : 0 < H₀ ^ α := Real.rpow_pos_of_pos hH0_pos _
    dsimp [K₀]; positivity
  intro t ht
  have hev : ∀ᶠ b in 𝓝[<] T,
      (halfEnergyNorm s (u b)) ^ (1 - α) + (α - 1) * K₀ * (b - t) ≤
        (halfEnergyNorm s (u t)) ^ (1 - α) := by
    filter_upwards [Ioo_mem_nhdsLT ht.2] with b hb
    exact h_ode_cmp t b ht.1 hb.1.le hb.2
  have hpow_lim : Tendsto (fun b ↦ (halfEnergyNorm s (u b)) ^ (1 - α)) (𝓝[<] T) (𝓝 0) := by
    have h1 : (fun b ↦ (halfEnergyNorm s (u b)) ^ (1 - α)) =
        fun b ↦ (halfEnergyNorm s (u b)) ^ (-(α - 1)) := by
      ext b; congr 1; ring
    rw [h1]
    exact (tendsto_rpow_neg_atTop (by dsimp [α, C₁]; linarith : 0 < α - 1)).comp hH_tendsto
  have hid_lim : Tendsto (fun b : ℝ ↦ b) (𝓝[<] T) (𝓝 T) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlhs_lim : Tendsto
      (fun b ↦ (halfEnergyNorm s (u b)) ^ (1 - α) + (α - 1) * K₀ * (b - t))
      (𝓝[<] T) (𝓝 (0 + (α - 1) * K₀ * (T - t))) :=
    hpow_lim.add ((tendsto_const_nhds).mul (hid_lim.sub tendsto_const_nhds))
  have hlim_le : (α - 1) * K₀ * (T - t) ≤ (halfEnergyNorm s (u t)) ^ (1 - α) := by
    simpa using le_of_tendsto hlhs_lim hev
  have hHt_pos : 0 < halfEnergyNorm s (u t) :=
    lt_of_lt_of_le hH0_pos (by simpa [hH0_eq] using hH_mono 0 t le_rfl ht.1 ht.2)
  have hTt_pos : 0 < T - t := by linarith [ht.2]
  have hbase_pos : 0 < (α - 1) * K₀ * (T - t) :=
    mul_pos (mul_pos (by dsimp [α, C₁]; linarith) hK₀_pos) hTt_pos
  have hexp_neg : 2 / (2 - C₁) ≤ 0 := by
    have : 2 - C₁ < 0 := by dsimp [C₁]; linarith
    exact div_nonpos_of_nonneg_of_nonpos (by norm_num) this.le
  have hrpow_le := Real.rpow_le_rpow_of_nonpos hbase_pos hlim_le hexp_neg
  have hlhs_rpow : ((halfEnergyNorm s (u t)) ^ (1 - α)) ^ (2 / (2 - C₁)) =
      halfEnergyNorm s (u t) := by
    rw [← Real.rpow_mul hHt_pos.le]
    have he : (1 - α) * (2 / (2 - C₁)) = 1 := by
      have hne : 2 - C₁ ≠ 0 := by dsimp [C₁]; linarith
      dsimp [α]; field_simp [hne]
    rw [he, Real.rpow_one]
  rw [hlhs_rpow,
    Real.mul_rpow (mul_pos (by dsimp [α, C₁]; linarith) hK₀_pos).le hTt_pos.le] at hrpow_le
  have h2H : weightedL2Integral s (u t) + gradNorm (u t) ^ 2 = 2 * halfEnergyNorm s (u t) := by
    dsimp [halfEnergyNorm]; ring
  have h2H0 : weightedL2Integral s u₀ + gradNorm u₀ ^ 2 = 2 * H₀ := by
    dsimp [H₀, halfEnergyNorm]; ring
  have hconst_eq : 2 * ((α - 1) * K₀) ^ (2 / (2 - C₁)) =
      ((C₁ * (C₁ - 2) * G₀) /
        ((weightedL2Integral s u₀ + gradNorm u₀ ^ 2) ^ (C₁ / 2))) ^ (2 / (2 - C₁)) := by
    let B : ℝ := (C₁ * (C₁ - 2) * G₀) / ((2 * H₀) ^ (C₁ / 2))
    have hB_pos : 0 < B := by
      have : 0 < (2 * H₀) ^ (C₁ / 2) := Real.rpow_pos_of_pos (by linarith) _
      have hC12 : 0 < C₁ - 2 := by dsimp [C₁]; linarith
      dsimp [B]; positivity
    have hsplit_2H0 : (2 * H₀) ^ (C₁ / 2) = 2 ^ (C₁ / 2) * H₀ ^ (C₁ / 2) :=
      Real.mul_rpow (by norm_num) hH0_pos.le
    have hK_eq : (α - 1) * K₀ = B * (2 : ℝ) ^ (-((2 - C₁) / 2)) := by
      have h2p : (2 : ℝ) ^ (C₁ / 2) = 2 * (2 : ℝ) ^ (-((2 - C₁) / 2)) := by
        conv_lhs => rw [show C₁ / 2 = 1 + (-((2 - C₁) / 2)) by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      dsimp [α, K₀, B]
      rw [hsplit_2H0, h2p]
      have hne1 : H₀ ^ (C₁ / 2) ≠ 0 := (Real.rpow_pos_of_pos hH0_pos _).ne'
      have hne2 : (2 : ℝ) ^ (-((2 - C₁) / 2)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      field_simp [hne1, hne2]
    rw [h2H0, hK_eq, Real.mul_rpow hB_pos.le (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp2 : -((2 - C₁) / 2) * (2 / (2 - C₁)) = (-1 : ℝ) := by
      have hne : 2 - C₁ ≠ 0 := by dsimp [C₁]; linarith
      field_simp [hne]
    rw [hexp2, Real.rpow_neg_one]
    dsimp [B]
    ring
  have hexp_t : (T - t) ^ (2 / (2 - C₁)) = (T - t) ^ (-(2 / (C₁ - 2))) := by
    congr 1
    have hne1 : C₁ - 2 ≠ 0 := by dsimp [C₁]; linarith
    have hne2 : 2 - C₁ ≠ 0 := by dsimp [C₁]; linarith
    field_simp [hne1, hne2]
    ring
  have hrate_eq : blowupRateUpperBound s p T t u₀ =
      2 * ((α - 1) * K₀) ^ (2 / (2 - C₁)) * (T - t) ^ (2 / (2 - C₁)) := by
    dsimp [blowupRateUpperBound]
    rw [← hconst_eq, ← hexp_t]
  rw [hrate_eq, h2H]
  nlinarith [mul_le_mul_of_nonneg_left hrpow_le (by norm_num : (0 : ℝ) ≤ 2)]

private lemma blowup_exp_growth_step (hn : 2 < n)
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hΩ_ne : (Ω : Set (Space n)).Nonempty)
    {s p T : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hw : IsWeakSolution s p T u₀ u u_t)
    (hJ₀_lt : energyJ p u₀ < mountainPassLevel Ω p)
    (hI₀ : nehariI p u₀ < 0)
    {C_ss : ℝ} (hC_ss_pos : 0 < C_ss)
    (hC_ss : ∀ φ : H10 Ω, weightedL2Integral s φ ≤ C_ss * gradNorm φ ^ 2) :
    ∀ t ∈ Ico 0 T,
      (weightedL2Integral s u₀ + gradNorm u₀ ^ 2) * Real.exp (blowupGrowthC2 p C_ss u₀ * t) ≤
        weightedL2Integral s (u t) + gradNorm (u t) ^ 2 := by
  let C₂ : ℝ := blowupGrowthC2 p C_ss u₀
  have hvirial := C2_virial_lower hn hΩ_bdd hΩ_ne hs0 hs2 hp_gt hp_lt
    hw hJ₀_lt hI₀ hC_ss_pos hC_ss
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hw.2.1]
  · let b : ℝ := (t + T) / 2
    have hb : b ∈ Ioo 0 T :=
      ⟨by dsimp [b]; linarith [ht.1, ht.2], by dsimp [b]; linarith [ht.1, ht.2]⟩
    have hH_cont : ContinuousOn (fun τ ↦ halfEnergyNorm s (u τ)) (Icc 0 b) :=
      (continuous_halfEnergyNorm hn hΩ_bdd hs0 hs2).comp_continuousOn (hw.continuousOn_Icc hb)
    let Ψ₂ : ℝ → ℝ := fun τ ↦ halfEnergyNorm s (u τ) * Real.exp (-C₂ * τ)
    have hΨ₂_cont : ContinuousOn Ψ₂ (Icc 0 b) :=
      hH_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hΨ₂_mono : MonotoneOn Ψ₂ (Icc 0 b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hΨ₂_cont
        (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
      · rw [interior_Icc] at hτ
        have hτ_ioo : τ ∈ Ioo 0 T := ⟨hτ.1, lt_trans hτ.2 hb.2⟩
        have hd_exp : HasDerivAt (fun σ : ℝ ↦ Real.exp (-C₂ * σ))
            (-C₂ * Real.exp (-C₂ * τ)) τ := by
          have hlin : HasDerivAt (fun σ : ℝ ↦ -C₂ * σ) (-C₂) τ := by
            simpa using (hasDerivAt_id τ).const_mul (-C₂)
          simpa [mul_comm] using hlin.exp
        exact ((hw.hasDerivAt_halfEnergyNorm hn hΩ_bdd hs0 hs2 hp_gt hp_lt hτ_ioo).mul
          hd_exp).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hτ
        have hτ_ioo : τ ∈ Ioo 0 T := ⟨hτ.1, lt_trans hτ.2 hb.2⟩
        have hd_exp : HasDerivAt (fun σ : ℝ ↦ Real.exp (-C₂ * σ))
            (-C₂ * Real.exp (-C₂ * τ)) τ := by
          have hlin : HasDerivAt (fun σ : ℝ ↦ -C₂ * σ) (-C₂) τ := by
            simpa using (hasDerivAt_id τ).const_mul (-C₂)
          simpa [mul_comm] using hlin.exp
        have hd_Ψ₂ : HasDerivAt Ψ₂
            ((-nehariI p (u τ)) * Real.exp (-C₂ * τ) +
              halfEnergyNorm s (u τ) * (-C₂ * Real.exp (-C₂ * τ))) τ :=
          (hw.hasDerivAt_halfEnergyNorm hn hΩ_bdd hs0 hs2 hp_gt hp_lt hτ_ioo).mul hd_exp
        rw [hd_Ψ₂.deriv]
        have hfactor : (-nehariI p (u τ)) * Real.exp (-C₂ * τ) +
            halfEnergyNorm s (u τ) * (-C₂ * Real.exp (-C₂ * τ)) =
            (-nehariI p (u τ) - C₂ * halfEnergyNorm s (u τ)) * Real.exp (-C₂ * τ) := by ring
        rw [hfactor]
        have hv := hvirial τ ⟨hτ_ioo.1.le, hτ_ioo.2⟩
        exact mul_nonneg (sub_nonneg.2 hv) (Real.exp_pos _).le
    have hΨ₂_le : Ψ₂ 0 ≤ Ψ₂ t :=
      hΨ₂_mono ⟨le_rfl, hb.1.le⟩ ⟨ht.1, by dsimp [b]; linarith [ht.2]⟩ ht.1
    dsimp [Ψ₂] at hΨ₂_le
    simp only [mul_zero, Real.exp_zero, mul_one] at hΨ₂_le
    have hmul := mul_le_mul_of_nonneg_left hΨ₂_le
      (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.exp_pos (C₂ * t))).le
    have hexp_cancel : Real.exp (-C₂ * t) * Real.exp (C₂ * t) = 1 := by
      rw [← Real.exp_add]
      simp
    have hlhs_eq : (2 * Real.exp (C₂ * t)) * halfEnergyNorm s (u 0) =
        (weightedL2Integral s u₀ + gradNorm u₀ ^ 2) * Real.exp (C₂ * t) := by
      rw [hw.2.1]; dsimp [halfEnergyNorm]; ring
    have hrhs_eq : (2 * Real.exp (C₂ * t)) * (halfEnergyNorm s (u t) * Real.exp (-C₂ * t)) =
        weightedL2Integral s (u t) + gradNorm (u t) ^ 2 := by
      calc (2 * Real.exp (C₂ * t)) * (halfEnergyNorm s (u t) * Real.exp (-C₂ * t))
          = 2 * halfEnergyNorm s (u t) * (Real.exp (-C₂ * t) * Real.exp (C₂ * t)) := by ring
        _ = 2 * halfEnergyNorm s (u t) := by rw [hexp_cancel, mul_one]
        _ = weightedL2Integral s (u t) + gradNorm (u t) ^ 2 := by dsimp [halfEnergyNorm]; ring
    linarith

/-- Finite-time blowup, blowup time and rate upper bounds, and exponential growth estimate
(Theorem 3.1, Eqs. (3.1)–(3.3), (3.5)): if $u$ is a maximal weak solution on $[0, T)$
($T \in (0, \infty]$) with $J(u_0) < d$ and $I(u_0) < 0$, then $T$ is finite
($T = T_0 \in \mathbb{R}$) and:
1. $0 < T_0 \le \mathrm{blowupTimeUpperBound}\ s\ p\ u_0$ (Eq. (3.2)),
2. $\lim_{t \to T_0^-} \left(\int_\Omega |x|^{-s} u^2\,dx + \|\nabla u\|_2^2\right) = \infty$
   (Eq. (3.1)),
3. the blowup rate upper bound holds on $[0, T_0)$ (Eq. (3.3)),
4. the exponential growth estimate (Eq. (3.5)) holds on $[0, T_0)$. -/
theorem blowup_upper_bounds_and_growth
    (hn : 2 < n) (hΩ_bdd : Bornology.IsBounded (Ω : Set (Space n)))
    (hΩ_ne : (Ω : Set (Space n)).Nonempty)
    {s p : ℝ} {T : WithTop ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 2)
    (hp_gt : 2 < p) (hp_lt : p < 2 * (n : ℝ) / ((n : ℝ) - 2))
    {u₀ : H10 Ω} {u u_t : ℝ → H10 Ω}
    (hu : IsMaximalWeakSolution s p T u₀ u u_t)
    (hJ₀_lt : energyJ p u₀ < mountainPassLevel Ω p)
    (hI₀ : nehariI p u₀ < 0) :
    ∃ T₀ : ℝ, T = T₀ ∧ 0 < T₀ ∧ T₀ ≤ blowupTimeUpperBound s p u₀ ∧
    Tendsto (fun t ↦ weightedL2Integral s (u t) + gradNorm (u t) ^ 2) (𝓝[<] T₀) atTop ∧
    (∀ t ∈ Ico 0 T₀,
      weightedL2Integral s (u t) + gradNorm (u t) ^ 2 ≤ blowupRateUpperBound s p T₀ t u₀) ∧
    (∀ C_ss : ℝ, 0 < C_ss →
      (∀ φ : H10 Ω, weightedL2Integral s φ ≤ C_ss * gradNorm φ ^ 2) →
      ∀ t ∈ Ico 0 T₀,
        (weightedL2Integral s u₀ + gradNorm u₀ ^ 2) * Real.exp (blowupGrowthC2 p C_ss u₀ * t) ≤
          weightedL2Integral s (u t) + gradNorm (u t) ^ 2) := by
  cases T with
  | top =>
    let b : ℝ := max 1 (blowupTimeUpperBound s p u₀ + 1)
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hw_b : IsWeakSolution s p b u₀ u u_t := hu.2.1 b hb_pos (WithTop.coe_lt_top b)
    have hb_le := time_le_blowupTimeUpperBound_of_isWeakSolution
      hn hΩ_bdd hΩ_ne hs0 hs2 hp_gt hp_lt hw_b hJ₀_lt hI₀
    exact absurd hb_le (not_le_of_gt (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)))
  | coe T₀ =>
    have hT₀ : 0 < T₀ := WithTop.coe_lt_coe.mp hu.1
    have hw : IsWeakSolution s p T₀ u₀ u u_t := hu.isWeakSolution_of_eq_coe
    have hT_le := time_le_blowupTimeUpperBound_of_isWeakSolution
      hn hΩ_bdd hΩ_ne hs0 hs2 hp_gt hp_lt hw hJ₀_lt hI₀
    obtain ⟨hC1_gt2, hH0_pos, hG0_pos, hH_mono, h_ode_cmp⟩ :=
      blowup_ode_comparison hn hΩ_bdd hΩ_ne hs0 hs2 hp_gt hp_lt hw hJ₀_lt hI₀
    have h_tendsto_sum := tendsto_energyNorm_atTop_of_maximal hu.not_bddAbove_of_eq_coe hH_mono
    have hH_tendsto : Tendsto (fun t ↦ halfEnergyNorm s (u t)) (𝓝[<] T₀) atTop := by
      have h1 : (fun t ↦ halfEnergyNorm s (u t)) =
          fun t ↦ (1 / 2 : ℝ) * (weightedL2Integral s (u t) + gradNorm (u t) ^ 2) := by
        ext t; dsimp [halfEnergyNorm]
      rw [h1]
      exact h_tendsto_sum.const_mul_atTop (by norm_num)
    have hrate_upper := blowup_rate_upper_of_ode hC1_gt2 hH0_pos hG0_pos
      (congrArg (halfEnergyNorm s) hw.2.1) hH_mono hH_tendsto h_ode_cmp
    have hgrowth : ∀ C_ss : ℝ, 0 < C_ss →
        (∀ φ : H10 Ω, weightedL2Integral s φ ≤ C_ss * gradNorm φ ^ 2) →
        ∀ t ∈ Ico 0 T₀,
          (weightedL2Integral s u₀ + gradNorm u₀ ^ 2) *
            Real.exp (blowupGrowthC2 p C_ss u₀ * t) ≤
            weightedL2Integral s (u t) + gradNorm (u t) ^ 2 :=
      fun C_ss hC_ss_pos hC_ss ↦
        blowup_exp_growth_step hn hΩ_bdd hΩ_ne hs0 hs2 hp_gt hp_lt hw hJ₀_lt hI₀ hC_ss_pos hC_ss
    exact ⟨T₀, rfl, hT₀, hT_le, h_tendsto_sum, hrate_upper, hgrowth⟩

end UpperBoundsAndGrowth

end Papers.arxiv_2405_11707
