module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Existence of a
   solution to the scattering problem for the ultrahyperbolic equation", arXiv:2410.20093 (v1),
   https://arxiv.org/abs/2410.20093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2410_20093.AuxiliaryLemmas
public import Papers.arxiv_2410_20093.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Rapid-Decay and Global Combined Inverse Fourier Estimates (Lemmas 4–5)

Rapid-decay bounds away from zero (Lemma 4) and global combined bounds, integrability, and
Fourier inversion (Lemma 5) for inverse Fourier transforms of smooth functions with power-law
derivative decay in Maxim N. Demchenko, *Existence of a solution to the scattering problem for the
ultrahyperbolic equation*, `arXiv:2410.20093v1` (under standard Lean axioms).

## Main declarations

* `Papers.«arxiv-2410.20093».lemma_V_eps_high_order_decay`: repaired rapid-decay estimates
  `‖∂^k V(r)‖ ≤ C_{ℓ, k} |r|^{-ℓ - k - 1 + ε}` on `ℝ \ {0}` and `‖∂^k V(r)‖ ≤ C_{ℓ, k} |r|^{-ℓ}`
  on `{|r| ≥ 1}` for smooth functions satisfying the derivative decay bounds at all orders.
* `Papers.«arxiv-2410.20093».lemma_V_eps_high_order_final`: combined global bound
  `‖∂^k V(r)‖ ≤ C_{ℓ, k} |r|^{-k - 1 + ε} (1 + |r|)^{-ℓ}` on `ℝ \ {0}`, integrability on `ℝ`, and
  pointwise Fourier inversion `fourierLine V = f`.

## Source correspondence

Section 4 of `main.tex` (`arXiv:2410.20093v1`):
* Section 4, Lemma 4 (`\label{lemma-V-eps-high-order-decay}`): `lemma_V_eps_high_order_decay`.
* Section 4, Lemma 5 (`\label{lemma-V-eps-high-order-final}`): `lemma_V_eps_high_order_final`.
-/

public section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped FourierTransform NNReal Real

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Papers.arxiv_2410_20093

/-! ### Shared Analytic Helpers for Rapid-Decay and Cone-Profile Estimates -/

/-- Any iterated derivative of a `C^∞` map `ℝ → ℂ` is `C^∞`. -/
lemma contDiff_iteratedDeriv_of_infty {f : ℝ → ℂ} (k : ℕ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  rw [iteratedDeriv_eq_equiv_comp (𝕜 := ℝ)]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℂ).symm.contDiff.comp
    (hf.iteratedFDeriv_right (by simp))

/-- Multiplying an integrable function `ℝ → ℂ` by `exp(i p r)` preserves integrability. -/
lemma integrable_cexp_mul_decay {u : ℝ → ℂ} (hu : Integrable u volume) (r : ℝ) :
    Integrable (fun p : ℝ ↦ Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * u p) volume := by
  refine hu.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hu.1)
    (.of_forall fun p ↦ ?_)
  rw [norm_mul, show Complex.I * (p : ℂ) * (r : ℂ) = ((p * r : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Additivity of `invFourierLine` on integrable functions. -/
lemma invFourierLine_add_decay {u v : ℝ → ℂ} (hu : Integrable u volume)
    (hv : Integrable v volume) (r : ℝ) :
    invFourierLine (fun p ↦ u p + v p) r = invFourierLine u r + invFourierLine v r := by
  simp_rw [invFourierLine_def, mul_add]
  rw [integral_add (integrable_cexp_mul_decay hu r) (integrable_cexp_mul_decay hv r), mul_add]

/-- Scalar homogeneity of `invFourierLine`. -/
lemma invFourierLine_const_mul_decay (c : ℂ) (u : ℝ → ℂ) (r : ℝ) :
    invFourierLine (fun p ↦ c * u p) r = c * invFourierLine u r := by
  simp_rw [invFourierLine_def, show ∀ p : ℝ,
    Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * (c * u p) =
      c * (Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * u p) from fun _ ↦ by ring,
    integral_const_mul]
  ring

/-- A measurable function `h : ℝ → ℂ` bounded by `C (1 + |p|)^{-1 - ε}` (`ε > 0`) is integrable. -/
lemma integrable_of_rpow_bound {ε C : ℝ} {h : ℝ → ℂ} (hε : 0 < ε)
    (hh_meas : AEStronglyMeasurable h volume)
    (hh_bound : ∀ p : ℝ, ‖h p‖ ≤ C / (1 + |p|) ^ (1 + ε)) :
    Integrable h volume := by
  have hpow : Integrable (fun p : ℝ ↦ C / (1 + |p|) ^ (1 + ε)) volume := by
    have h1 : Integrable (fun p : ℝ ↦ (1 + |p|) ^ (-(1 + ε))) volume := by
      have h_pos : IntegrableOn (fun p : ℝ ↦ (1 + p) ^ (-(1 + ε))) (Ioi 0) volume := by
        let F : ℝ → ℝ := fun p ↦ -ε⁻¹ * (1 + p) ^ (-ε)
        have hderiv : ∀ p ∈ Ici (0 : ℝ), HasDerivAt F ((1 + p) ^ (-(1 + ε))) p := fun p hp ↦ by
          have hp1 : 0 < 1 + p := by linarith [mem_Ici.mp hp]
          refine (((hasDerivAt_id p).const_add 1).rpow_const (Or.inl hp1.ne')
            |>.const_mul (-ε⁻¹)).congr_deriv ?_
          dsimp only [id]; rw [show -ε - 1 = -(1 + ε) by ring]; field_simp [hε.ne']
        have htend : Tendsto F atTop (𝓝 0) := by
          simpa [F] using ((tendsto_rpow_neg_atTop hε).comp
            (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_mul (-ε⁻¹)
        have hcont : ContinuousAt F 0 :=
          continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
            (Or.inl (by norm_num)))
        exact integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt (fun p hp ↦ hderiv p hp.le)
          (fun p hp ↦ Real.rpow_nonneg (by linarith [mem_Ioi.mp hp]) _) htend
      have h_neg : IntegrableOn (fun p : ℝ ↦ (1 + (-p)) ^ (-(1 + ε))) (Iic 0) volume := by
        rw [integrableOn_Iic_iff_integrableOn_Iio, ← integrable_indicator_iff measurableSet_Iio]
        have hind := (integrable_indicator_iff measurableSet_Ioi).mpr h_pos
        refine hind.comp_neg.congr (.of_forall fun p ↦ ?_)
        dsimp only; by_cases hp : p < 0
        · rw [indicator_of_mem (neg_pos.mpr hp), indicator_of_mem hp]
        · rw [indicator_of_notMem (by simp [not_lt.mp hp]), indicator_of_notMem hp]
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
      refine ⟨h_neg.congr_fun (fun p hp ↦ ?_) measurableSet_Iic,
          h_pos.congr_fun (fun p hp ↦ ?_) measurableSet_Ioi⟩
      · dsimp only; rw [abs_of_nonpos (mem_Iic.mp hp)]
      · dsimp only; rw [abs_of_nonneg (mem_Ioi.mp hp).le]
    refine (h1.const_mul C).congr (.of_forall fun p ↦ ?_)
    dsimp only; rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
  exact hpow.mono' hh_meas (.of_forall hh_bound)

/-- A function `h : ℝ → ℂ` bounded by `C (1 + |p|)^{-ε}` (`ε > 0`) tends to `0` at `±∞`. -/
lemma tendsto_of_rpow_decay {ε C : ℝ} {h : ℝ → ℂ} (hε : 0 < ε)
    (hh : ∀ p : ℝ, ‖h p‖ ≤ C / (1 + |p|) ^ ε) :
    Tendsto h atTop (𝓝 0) ∧ Tendsto h atBot (𝓝 0) := by
  have h1 : Tendsto (fun p : ℝ ↦ C / (1 + |p|) ^ ε) atTop (𝓝 0) := by
    have ht : Tendsto (fun p : ℝ ↦ C * (1 + p) ^ (-ε)) atTop (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hε).comp
        (tendsto_atTop_add_const_left _ 1 tendsto_id))
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with p hp
    rw [abs_of_nonneg (mem_Ici.mp hp), Real.rpow_neg (by linarith [mem_Ici.mp hp]), div_eq_mul_inv]
  have h2 : Tendsto (fun p : ℝ ↦ C / (1 + |p|) ^ ε) atBot (𝓝 0) := by
    have ht : Tendsto (fun p : ℝ ↦ C * (1 + (-p)) ^ (-ε)) atBot (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hε).comp
        ((tendsto_atTop_add_const_left _ 1 tendsto_id).comp tendsto_neg_atBot_atTop))
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [Iic_mem_atBot (0 : ℝ)] with p hp
    rw [abs_of_nonpos (mem_Iic.mp hp), Real.rpow_neg (by linarith [mem_Iic.mp hp]), div_eq_mul_inv]
  exact ⟨squeeze_zero_norm hh h1, squeeze_zero_norm hh h2⟩

/-- Integration-by-parts identity `regularInvFourier (deriv f) r = -i r * regularInvFourier f r`
for `r ≠ 0` under `C^2` decay bounds on `f'` and `f''`. -/
lemma regularInvFourier_deriv_eq {ε C1 C2 : ℝ} {f : ℝ → ℂ} (hε₀ : 0 < ε)
    (hf_c2 : ContDiff ℝ 2 f)
    (hd1 : ∀ p : ℝ, ‖deriv f p‖ ≤ C1 / (1 + |p|) ^ (1 + ε))
    (hd2 : ∀ p : ℝ, ‖iteratedDeriv 2 f p‖ ≤ C2 / (1 + |p|) ^ (2 + ε)) :
    ∀ r : ℝ, r ≠ 0 →
      regularInvFourier (deriv f) r = -Complex.I * (r : ℂ) * regularInvFourier f r := by
  intro r hr
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hC10 : 0 ≤ C1 := by simpa using (norm_nonneg (deriv f 0)).trans (hd1 0)
  have hC20 : 0 ≤ C2 := by simpa using (norm_nonneg (iteratedDeriv 2 f 0)).trans (hd2 0)
  have hd1_int : Integrable (deriv f) volume :=
    integrable_of_rpow_bound hε₀ ((hf_c2.continuous_iteratedDeriv 1 (by simp)).congr
      (fun p ↦ by rw [iteratedDeriv_one])).aestronglyMeasurable hd1
  have hd2_int : Integrable (iteratedDeriv 2 f) volume :=
    integrable_of_rpow_bound hε₀ (hf_c2.continuous_iteratedDeriv 2 le_rfl).aestronglyMeasurable
      fun p ↦ (hd2 p).trans (div_le_div_of_nonneg_left hC20 (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p]) (by linarith)))
  obtain ⟨hd1_top, hd1_bot⟩ := tendsto_of_rpow_decay hε₀ fun p ↦ (hd1 p).trans
    (div_le_div_of_nonneg_left hC10 (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p]) (by linarith)))
  let ϕ : ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * deriv f p
  have hϕ_deriv : ∀ p : ℝ, HasDerivAt ϕ
      (Complex.I * (r : ℂ) * (Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * deriv f p) +
        Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * iteratedDeriv 2 f p) p := fun p ↦ by
    have hd_exp : HasDerivAt (fun q : ℝ ↦ Complex.I * (q : ℂ) * (r : ℂ))
        (Complex.I * (r : ℂ)) p := by
      simpa using
        ((Complex.ofRealCLM.hasDerivAt (x := p)).const_mul Complex.I).mul_const (r : ℂ)
    have hd_df : HasDerivAt (deriv f) (iteratedDeriv 2 f p) p := by
      have h1 : DifferentiableAt ℝ (deriv f) p := by
        rw [← iteratedDeriv_one]
        exact hf_c2.differentiable_iteratedDeriv 1 (by norm_num) p
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using h1.hasDerivAt
    exact (hd_exp.cexp.mul hd_df).congr_deriv (by ring)
  have hftc : ∀ R : ℝ, ϕ R - ϕ (-R) =
      Complex.I * (r : ℂ) *
        (∫ p in (-R)..R, Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * deriv f p) +
        ∫ p in (-R)..R, Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * iteratedDeriv 2 f p :=
    fun R ↦ by
      have hi1 : IntervalIntegrable
          (fun p ↦ Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * deriv f p) volume (-R) R :=
        (integrable_cexp_mul_decay hd1_int r).intervalIntegrable
      have hi2 : IntervalIntegrable
          (fun p ↦ Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * iteratedDeriv 2 f p)
          volume (-R) R :=
        (integrable_cexp_mul_decay hd2_int r).intervalIntegrable
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ ↦ hϕ_deriv p)
        ((hi1.const_mul (Complex.I * (r : ℂ))).add hi2)
      rw [intervalIntegral.integral_add (hi1.const_mul _) hi2,
        intervalIntegral.integral_const_mul] at heq
      exact heq.symm
  have ht_lhs : Tendsto (fun R : ℝ ↦ ϕ R - ϕ (-R)) atTop (𝓝 0) := by
    have hnorm_ϕ (s : ℝ) : ‖ϕ s‖ ≤ ‖deriv f s‖ := by
      dsimp only [ϕ]
      rw [norm_mul, show Complex.I * (s : ℂ) * (r : ℂ) = ((s * r : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    have ht1 : Tendsto (fun R : ℝ ↦ ϕ R) atTop (𝓝 0) :=
      squeeze_zero_norm hnorm_ϕ (by simpa using hd1_top.norm)
    have ht2 : Tendsto (fun R : ℝ ↦ ϕ (-R)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun R ↦ hnorm_ϕ (-R))
        (by simpa using (hd1_bot.comp tendsto_neg_atTop_atBot).norm)
    simpa using ht1.sub ht2
  have hzero := tendsto_nhds_unique ht_lhs
    ((((intervalIntegral_tendsto_integral (integrable_cexp_mul_decay hd1_int r)
        tendsto_neg_atTop_atBot tendsto_id).const_mul _).add
      (intervalIntegral_tendsto_integral (integrable_cexp_mul_decay hd2_int r)
        tendsto_neg_atTop_atBot tendsto_id)).congr fun R ↦ (hftc R).symm)
  rw [regularInvFourier_of_ne_zero (deriv f) hr, regularInvFourier_of_ne_zero f hr,
    invFourierLine_def (deriv f) r, invFourierLine_def (deriv (deriv f)) r,
    show deriv (deriv f) = iteratedDeriv 2 f from by
      ext p; rw [iteratedDeriv_succ, iteratedDeriv_one],
    eq_neg_of_add_eq_zero_right hzero.symm]
  field_simp [hrC]

private lemma regularInvFourier_iteratedDeriv_eq (ℓ : ℕ) {ε : ℝ} {f : ℝ → ℂ}
    (hε₀ : 0 < ε) (hf_smooth : ContDiff ℝ ∞ f) (C : ℕ → ℝ)
    (hf_deriv : ∀ k : ℕ, 1 ≤ k → ∀ p : ℝ,
      ‖iteratedDeriv k f p‖ ≤ C k / (1 + |p|) ^ ((k : ℝ) + ε)) :
    ∀ r : ℝ, r ≠ 0 →
      regularInvFourier (iteratedDeriv ℓ f) r =
        (-Complex.I * (r : ℂ)) ^ ℓ * regularInvFourier f r := by
  induction ℓ with
  | zero => intro r _; simp [iteratedDeriv_zero]
  | succ m ih =>
    intro r hr
    have hsm : ContDiff ℝ 2 (iteratedDeriv m f) :=
      (contDiff_iteratedDeriv_of_infty m hf_smooth).of_le (by simp)
    have hC1 : 0 ≤ C (m + 1) := by
      simpa using (norm_nonneg (iteratedDeriv (m + 1) f 0)).trans
        (hf_deriv (m + 1) (Nat.succ_pos m) 0)
    have hC2 : 0 ≤ C (m + 2) := by
      simpa using (norm_nonneg (iteratedDeriv (m + 2) f 0)).trans
        (hf_deriv (m + 2) (by omega) 0)
    have h_step := regularInvFourier_deriv_eq (C1 := C (m + 1)) (C2 := C (m + 2)) hε₀ hsm
      (fun p ↦ by
        rw [← iteratedDeriv_succ]
        refine (hf_deriv (m + 1) (Nat.succ_pos m) p).trans
          (div_le_div_of_nonneg_left hC1 (by positivity)
            (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p])
              (by
                have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
                push_cast; linarith))))
      (fun p ↦ by
        rw [iteratedDeriv_succ', iteratedDeriv_one, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
        refine (hf_deriv (m + 2) (by omega) p).trans
          (div_le_div_of_nonneg_left hC2 (by positivity)
            (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p])
              (by
                have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
                push_cast; linarith : (2 : ℝ) + ε ≤ ((m + 2 : ℕ) : ℝ) + ε))))
      r hr
    rw [iteratedDeriv_succ, h_step, ih r hr, pow_succ']; ring

/-! ### Sharp Lemma 4 Decay Bounds (Away from Zero and Global) -/

private lemma contDiffOn_regularInvFourier_of_all_orders {ε : ℝ} {f : ℝ → ℂ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_top : Tendsto f atTop (𝓝 0)) (hf_bot : Tendsto f atBot (𝓝 0))
    (C : ℕ → ℝ) (hf_deriv : ∀ k : ℕ, 1 ≤ k → ∀ p : ℝ,
      ‖iteratedDeriv k f p‖ ≤ C k / (1 + |p|) ^ ((k : ℝ) + ε)) :
    IsRegularInvFourier f (regularInvFourier f) ∧
      ContDiffOn ℝ ∞ (regularInvFourier f) ({0}ᶜ) := by
  have h1 : IsRegularInvFourier f (regularInvFourier f) := by
    refine (lemma_V_eps_high_order_quant (K := 1) (C := C 1) le_rfl hε₀ hε₁
      (hf_smooth.of_le (by simp)) hf_top hf_bot fun k hk1 hkK ↦ ?_).1
    obtain rfl : k = 1 := by omega
    exact hf_deriv 1 le_rfl
  refine ⟨h1, contDiffOn_infty.mpr fun m ↦ ?_⟩
  let K : ℕ := m + 1
  let CK : ℝ := ∑ j ∈ Finset.Icc 1 K, max (C j) 0
  have hCK : ∀ j : ℕ, 1 ≤ j → j ≤ K → ∀ p : ℝ,
      ‖iteratedDeriv j f p‖ ≤ CK / (1 + |p|) ^ ((j : ℝ) + ε) := fun j hj1 hjK p ↦ by
    refine (hf_deriv j hj1 p).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact (le_max_left (C j) 0).trans (Finset.single_le_sum
      (f := fun i ↦ max (C i) 0) (fun i _ ↦ le_max_right _ 0) (Finset.mem_Icc.mpr ⟨hj1, hjK⟩))
  exact (lemma_V_eps_high_order_quant (K := K) (C := CK) (Nat.succ_pos m) hε₀ hε₁
    (hf_smooth.of_le (by simp)) hf_top hf_bot hCK).2.1

/-- Explicit quantitative bound on `‖iteratedDeriv k (regularInvFourier f) r‖` in terms of
`|r|^{-ℓ - k - 1 + ε}` when `f ∈ C^∞(ℝ)` vanishes at `±∞` and satisfies `df-est-K` at every
order `k ≥ 1`. -/
private lemma norm_iteratedDeriv_regularInvFourier_decay_aux (ℓ k : ℕ) {ε : ℝ} {f : ℝ → ℂ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_top : Tendsto f atTop (𝓝 0)) (hf_bot : Tendsto f atBot (𝓝 0))
    (C : ℕ → ℝ) (hf_deriv : ∀ m : ℕ, 1 ≤ m → ∀ p : ℝ,
      ‖iteratedDeriv m f p‖ ≤ C m / (1 + |p|) ^ ((m : ℝ) + ε)) :
    ∃ D ≥ 0, ∀ r : ℝ, r ≠ 0 →
      ‖iteratedDeriv k (regularInvFourier f) r‖ ≤ D / |r| ^ ((ℓ : ℝ) + (k : ℝ) + 1 - ε) := by
  induction k generalizing ℓ f C with
  | zero =>
    have hCℓ1 : ∀ p : ℝ, ‖deriv (iteratedDeriv ℓ f) p‖ ≤ C (ℓ + 1) / (1 + |p|) ^ (1 + ε) :=
      fun p ↦ by
        rw [← iteratedDeriv_succ]
        have hpos : 0 ≤ C (ℓ + 1) := by
          simpa using (norm_nonneg (iteratedDeriv (ℓ + 1) f 0)).trans
            (hf_deriv (ℓ + 1) (Nat.succ_pos ℓ) 0)
        exact (hf_deriv (ℓ + 1) (Nat.succ_pos ℓ) p).trans
          (div_le_div_of_nonneg_left hpos (by positivity)
            (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p])
              (by push_cast; linarith)))
    have hℓ_top_bot : Tendsto (iteratedDeriv ℓ f) atTop (𝓝 0) ∧
        Tendsto (iteratedDeriv ℓ f) atBot (𝓝 0) := by
      cases ℓ with
      | zero => simpa [iteratedDeriv_zero] using ⟨hf_top, hf_bot⟩
      | succ ℓ' =>
        have hC_pos : 0 ≤ C (ℓ' + 1) := by
          simpa using (norm_nonneg (iteratedDeriv (ℓ' + 1) f 0)).trans
            (hf_deriv (ℓ' + 1) (Nat.succ_pos ℓ') 0)
        exact tendsto_of_rpow_decay hε₀ fun p ↦ (hf_deriv (ℓ' + 1) (Nat.succ_pos ℓ') p).trans
          (div_le_div_of_nonneg_left hC_pos (by positivity)
            (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p])
              (by push_cast; linarith)))
    have hsm_ℓ : ContDiff ℝ 1 (iteratedDeriv ℓ f) :=
      (contDiff_iteratedDeriv_of_infty ℓ hf_smooth).of_le (by simp)
    let L_const : ℝ≥0 := ⟨max (C (ℓ + 1)) 0, le_max_right _ 0⟩
    have h_lip : LipschitzWith L_const (iteratedDeriv ℓ f) := by
      refine lipschitzWith_of_nnNorm_deriv_le (hsm_ℓ.differentiable one_ne_zero) fun p ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, show (L_const : ℝ) = max (C (ℓ + 1)) 0 from rfl]
      exact (hCℓ1 p).trans ((div_le_div_of_nonneg_right (le_max_left _ 0)
        (by positivity)).trans (div_le_self (le_max_right _ 0)
          (Real.one_le_rpow (by linarith [abs_nonneg p]) (by linarith))))
    obtain ⟨_, _, hb⟩ := lemma_V_eps_quant hε₀ hε₁ ⟨_, h_lip⟩ hℓ_top_bot.1 hℓ_top_bot.2 hCℓ1
    refine ⟨auxConst2 ε * max (C (ℓ + 1)) 0,
      mul_nonneg (auxConst2_nonneg hε₀ hε₁) (le_max_right _ 0), fun r hr ↦ ?_⟩
    have hrpos : 0 < |r| := abs_pos.mpr hr
    have hpow_norm : ‖(-Complex.I * (r : ℂ)) ^ ℓ * regularInvFourier f r‖ =
        |r| ^ ℓ * ‖regularInvFourier f r‖ := by
      rw [norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    have h_eq := regularInvFourier_iteratedDeriv_eq ℓ hε₀ hf_smooth C hf_deriv r hr
    have hbd := hb r hr
    rw [h_eq, hpow_norm] at hbd
    have hdiv := (le_div_iff₀' (pow_pos hrpos ℓ)).mpr hbd
    rw [iteratedDeriv_zero]
    refine hdiv.trans_eq ?_
    rw [div_div, ← Real.rpow_natCast |r| ℓ, ← Real.rpow_add hrpos]
    congr 2; ring
  | succ m ih =>
    have hreg_smooth := contDiffOn_regularInvFourier_of_all_orders hε₀ hε₁ hf_smooth hf_top hf_bot
      C hf_deriv
    let g : ℝ → ℂ := deriv (fun q : ℝ ↦ (q : ℂ) * f q)
    have hg_eq : ∀ p : ℝ, g p = f p + (p : ℂ) * deriv f p := fun p ↦ by
      dsimp only [g]
      have hd : HasDerivAt (fun q : ℝ ↦ (q : ℂ) * f q) ((1 : ℂ) * f p + (p : ℂ) * deriv f p) p :=
        (Complex.ofRealCLM.hasDerivAt (x := p)).mul
          (hf_smooth.differentiable (by simp) p).hasDerivAt
      rw [hd.deriv]; ring
    have hg_smooth : ContDiff ℝ ∞ g := by
      have h1 : ContDiff ℝ ∞ (fun q : ℝ ↦ (q : ℂ) * f q) :=
        Complex.ofRealCLM.contDiff.mul hf_smooth
      simpa [g, iteratedDeriv_one] using contDiff_iteratedDeriv_of_infty 1 h1
    have hpdf_b : ∀ p : ℝ, ‖(p : ℂ) * deriv f p‖ ≤ max (C 1) 0 / (1 + |p|) ^ ε := fun p ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← iteratedDeriv_one]
      have h1p : 0 < 1 + |p| := by positivity
      have hb1 := mul_le_mul_of_nonneg_left (hf_deriv 1 le_rfl p) (abs_nonneg p)
      have hC1_nn : 0 ≤ C 1 := by
        simpa using (norm_nonneg (iteratedDeriv 1 f 0)).trans (hf_deriv 1 le_rfl 0)
      have hC1m : |p| * (C 1 / (1 + |p|) ^ (((1 : ℕ) : ℝ) + ε)) ≤
          (1 + |p|) * (max (C 1) 0 / (1 + |p|) ^ (((1 : ℕ) : ℝ) + ε)) :=
        mul_le_mul (by linarith [abs_nonneg p])
          (div_le_div_of_nonneg_right (le_max_left (C 1) 0) (by positivity))
          (div_nonneg hC1_nn (by positivity)) (by positivity)
      refine (hb1.trans hC1m).trans_eq ?_
      rw [Nat.cast_one, add_comm (1 : ℝ) ε, Real.rpow_add h1p, Real.rpow_one]
      field_simp [h1p.ne']
    obtain ⟨hpdf_top, hpdf_bot⟩ := tendsto_of_rpow_decay hε₀ hpdf_b
    have hg_top : Tendsto g atTop (𝓝 0) := by rw [funext hg_eq]; simpa using hf_top.add hpdf_top
    have hg_bot : Tendsto g atBot (𝓝 0) := by rw [funext hg_eq]; simpa using hf_bot.add hpdf_bot
    let Cg : ℕ → ℝ := fun k' ↦ ((k' + 2 : ℕ) : ℝ) * max (C k') (max (C (k' + 1)) 0)
    have hg_deriv : ∀ k' : ℕ, 1 ≤ k' → ∀ p : ℝ,
        ‖iteratedDeriv k' g p‖ ≤ Cg k' / (1 + |p|) ^ ((k' : ℝ) + ε) := fun k' hk' p ↦ by
      have hev_d : deriv (fun s : ℝ ↦ (s : ℂ) * f s) =ᶠ[𝓝 p]
          fun s : ℝ ↦ (s : ℂ) * deriv f s + f s := by
        filter_upwards with y
        have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * f s)
            ((1 : ℂ) * f y + (y : ℂ) * deriv f y) y :=
          (Complex.ofRealCLM.hasDerivAt (x := y)).mul
            (hf_smooth.differentiable (by simp) y).hasDerivAt
        rw [hd.deriv]; ring
      have hev_id_df : ∀ (j : ℕ) (q : ℝ), iteratedDeriv j (fun s : ℝ ↦ (s : ℂ) * deriv f s) q =
          (q : ℂ) * iteratedDeriv (j + 1) f q + (j : ℂ) * iteratedDeriv j f q := by
        intro j
        induction j with
        | zero => intro q; simp [iteratedDeriv_one]
        | succ j ih_j =>
          intro q
          have hev_j : iteratedDeriv j (fun s : ℝ ↦ (s : ℂ) * deriv f s) =ᶠ[𝓝 q]
              fun y : ℝ ↦ (y : ℂ) * iteratedDeriv (j + 1) f y +
                (j : ℂ) * iteratedDeriv j f y := by
            filter_upwards with y; exact ih_j y
          have hd1 : DifferentiableAt ℝ (iteratedDeriv (j + 1) f) q :=
            (contDiff_iteratedDeriv_of_infty (j + 1) hf_smooth).differentiable (by simp) q
          have hd0 : DifferentiableAt ℝ (iteratedDeriv j f) q :=
            (contDiff_iteratedDeriv_of_infty j hf_smooth).differentiable (by simp) q
          have hd_prod : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * iteratedDeriv (j + 1) f y)
              ((1 : ℂ) * iteratedDeriv (j + 1) f q +
                (q : ℂ) * deriv (iteratedDeriv (j + 1) f) q) q :=
            (Complex.ofRealCLM.hasDerivAt (x := q)).mul hd1.hasDerivAt
          have hd_rhs : HasDerivAt
              (fun y : ℝ ↦ (y : ℂ) * iteratedDeriv (j + 1) f y +
                (j : ℂ) * iteratedDeriv j f y)
              ((1 : ℂ) * iteratedDeriv (j + 1) f q +
                (q : ℂ) * deriv (iteratedDeriv (j + 1) f) q +
                (j : ℂ) * deriv (iteratedDeriv j f) q) q :=
            hd_prod.add (hd0.hasDerivAt.const_mul (j : ℂ))
          rw [iteratedDeriv_succ, hev_j.deriv_eq, hd_rhs.deriv,
            ← iteratedDeriv_succ, ← iteratedDeriv_succ]
          push_cast; ring
      have hc_id_df : ContDiffAt ℝ k' (fun s : ℝ ↦ (s : ℂ) * deriv f s) p :=
        ((Complex.ofRealCLM.contDiff.mul
          (show ContDiff ℝ ∞ (deriv f) from by
            rw [show deriv f = iteratedDeriv 1 f from (iteratedDeriv_one (f := f)).symm]
            exact contDiff_iteratedDeriv_of_infty 1 hf_smooth)).of_le (by simp)).contDiffAt
      have hf_at : ContDiffAt ℝ k' f p := (hf_smooth.of_le (by simp)).contDiffAt
      rw [show g = deriv (fun s : ℝ ↦ (s : ℂ) * f s) from rfl, hev_d.iteratedDeriv_eq k',
        iteratedDeriv_fun_add hc_id_df hf_at, hev_id_df k' p]
      have h1p : 0 < 1 + |p| := by positivity
      have ht1 : ‖(p : ℂ) * iteratedDeriv (k' + 1) f p‖ ≤
          max (C k') (max (C (k' + 1)) 0) / (1 + |p|) ^ ((k' : ℝ) + ε) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hbd := mul_le_mul_of_nonneg_left (hf_deriv (k' + 1) (by omega) p) (abs_nonneg p)
        have hle_max : C (k' + 1) ≤ max (C k') (max (C (k' + 1)) 0) :=
          (le_max_left _ 0).trans (le_max_right _ _)
        have hCk1_nn : 0 ≤ C (k' + 1) := by
          simpa using (norm_nonneg (iteratedDeriv (k' + 1) f 0)).trans
            (hf_deriv (k' + 1) (by omega) 0)
        have hstep : |p| * (C (k' + 1) / (1 + |p|) ^ (((k' + 1 : ℕ) : ℝ) + ε)) ≤
            (1 + |p|) * (max (C k') (max (C (k' + 1)) 0) /
              (1 + |p|) ^ (((k' + 1 : ℕ) : ℝ) + ε)) :=
          mul_le_mul (by linarith [abs_nonneg p])
            (div_le_div_of_nonneg_right hle_max (by positivity))
            (div_nonneg hCk1_nn (by positivity)) (by positivity)
        refine (hbd.trans hstep).trans_eq ?_
        rw [show (((k' + 1 : ℕ) : ℝ) + ε) = ((k' : ℝ) + ε) + 1 by push_cast; ring,
          Real.rpow_add h1p, Real.rpow_one]
        field_simp [h1p.ne']
      have ht2 : ‖((k' : ℂ) + 1) * iteratedDeriv k' f p‖ ≤
          ((k' + 1 : ℕ) : ℝ) * max (C k') (max (C (k' + 1)) 0) /
            (1 + |p|) ^ ((k' : ℝ) + ε) := by
        rw [show ((k' : ℂ) + 1) = ((k' + 1 : ℕ) : ℂ) by push_cast; ring,
          norm_mul, Complex.norm_natCast, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          ((hf_deriv k' hk' p).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
          (Nat.cast_nonneg _)
      calc ‖(p : ℂ) * iteratedDeriv (k' + 1) f p + (k' : ℂ) * iteratedDeriv k' f p +
              iteratedDeriv k' f p‖
          = ‖(p : ℂ) * iteratedDeriv (k' + 1) f p +
              ((k' : ℂ) + 1) * iteratedDeriv k' f p‖ := by ring_nf
        _ ≤ ‖(p : ℂ) * iteratedDeriv (k' + 1) f p‖ +
              ‖((k' : ℂ) + 1) * iteratedDeriv k' f p‖ := norm_add_le _ _
        _ ≤ max (C k') (max (C (k' + 1)) 0) / (1 + |p|) ^ ((k' : ℝ) + ε) +
              ((k' + 1 : ℕ) : ℝ) * max (C k') (max (C (k' + 1)) 0) /
                (1 + |p|) ^ ((k' : ℝ) + ε) := add_le_add ht1 ht2
        _ = Cg k' / (1 + |p|) ^ ((k' : ℝ) + ε) := by dsimp only [Cg]; push_cast; ring
    obtain ⟨Dg, hDg_nn, hbg⟩ := ih ℓ hg_smooth hg_top hg_bot Cg hg_deriv
    obtain ⟨Df, hDf_nn, hbf⟩ := ih ℓ hf_smooth hf_top hf_bot C hf_deriv
    have hW_eq : ∀ s : ℝ, s ≠ 0 →
        regularInvFourier g s = -(s : ℂ) * deriv (regularInvFourier f) s := fun s hs ↦ by
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
      have hV_eq2 : ∀ t : ℝ, t ≠ 0 →
          regularInvFourier f t = -((t : ℂ)⁻¹ ^ 2) * invFourierLine (iteratedDeriv 2 f) t :=
        fun t ht ↦ by
          have h_d1 := regularInvFourier_deriv_eq (C1 := C 1) (C2 := C 2) hε₀
            (hf_smooth.of_le (by simp))
            (fun p ↦ by simpa [iteratedDeriv_one] using hf_deriv 1 le_rfl p)
            (fun p ↦ hf_deriv 2 (by omega) p) t ht
          rw [regularInvFourier_of_ne_zero (deriv f) ht,
            regularInvFourier_of_ne_zero f ht, show deriv (deriv f) = iteratedDeriv 2 f from by
              ext p; rw [iteratedDeriv_succ, iteratedDeriv_one]] at h_d1
          have hinv_f1 : invFourierLine (deriv f) t =
              (Complex.I / (t : ℂ)) * invFourierLine (iteratedDeriv 2 f) t := by
            have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
            apply mul_left_cancel₀ (div_ne_zero Complex.I_ne_zero htC)
            rw [h_d1]; field_simp [htC]; rw [Complex.I_sq]; ring
          rw [regularInvFourier_of_ne_zero f ht, hinv_f1]
          have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
          field_simp [htC]; rw [Complex.I_sq]; ring
      have hev_V : regularInvFourier f =ᶠ[𝓝 s]
          fun t : ℝ ↦ -((t : ℂ)⁻¹ ^ 2) * invFourierLine (iteratedDeriv 2 f) t := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hs] with t ht using hV_eq2 t ht
      have hd_f2 : HasDerivAt (invFourierLine (iteratedDeriv 2 f))
          (invFourierLine (fun p : ℝ ↦ Complex.I * (p : ℂ) * iteratedDeriv 2 f p) s) s := by
        have hC2 : 0 ≤ C 2 := by
          simpa using (norm_nonneg (iteratedDeriv 2 f 0)).trans (hf_deriv 2 (by omega) 0)
        have hb2 : ∀ p : ℝ, ‖iteratedDeriv 2 f p‖ ≤ C 2 / (1 + |p|) ^ (2 + ε) := fun p ↦ by
          simpa using hf_deriv 2 (by omega) p
        have hb1 : ∀ p : ℝ, ‖iteratedDeriv 2 f p‖ ≤ C 2 / (1 + |p|) ^ (1 + ε) := fun p ↦
          (hb2 p).trans (div_le_div_of_nonneg_left hC2 (by positivity)
            (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p]) (by linarith)))
        have hph_b : ∀ p : ℝ,
            ‖Complex.I * (p : ℂ) * iteratedDeriv 2 f p‖ ≤ C 2 / (1 + |p|) ^ (1 + ε) := fun p ↦ by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1p : 0 < 1 + |p| := by positivity
          have h1 := mul_le_mul_of_nonneg_left (hb2 p) (abs_nonneg p)
          have h2 : |p| * (C 2 / (1 + |p|) ^ (2 + ε)) ≤ (1 + |p|) * (C 2 / (1 + |p|) ^ (2 + ε)) :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg p]) (div_nonneg hC2 (by positivity))
          refine (h1.trans h2).trans_eq ?_
          rw [show (2 + ε : ℝ) = (1 + ε) + 1 by ring, Real.rpow_add h1p, Real.rpow_one]
          field_simp [h1p.ne']
        have hf2_int : Integrable (iteratedDeriv 2 f) volume :=
          integrable_of_rpow_bound hε₀
            (hf_smooth.continuous_iteratedDeriv 2 (by simp)).aestronglyMeasurable hb1
        have hpf2_int : Integrable (fun p : ℝ ↦ Complex.I * (p : ℂ) * iteratedDeriv 2 f p) volume :=
          integrable_of_rpow_bound hε₀
            ((Continuous.aestronglyMeasurable (by fun_prop)).mul
              (hf_smooth.continuous_iteratedDeriv 2 (by simp)).aestronglyMeasurable) hph_b
        let F : ℝ → ℝ → ℂ := fun t p ↦
          Complex.exp (Complex.I * (p : ℂ) * (t : ℂ)) * iteratedDeriv 2 f p
        let F' : ℝ → ℝ → ℂ := fun t p ↦
          Complex.exp (Complex.I * (p : ℂ) * (t : ℂ)) *
            (Complex.I * (p : ℂ) * iteratedDeriv 2 f p)
        have hd_int :=
          (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') univ_mem
          (.of_forall fun t ↦ (integrable_cexp_mul_decay hf2_int t).1)
          (integrable_cexp_mul_decay hf2_int s) (integrable_cexp_mul_decay hpf2_int s).1
          (.of_forall fun p t _ ↦ by
            rw [norm_mul, show Complex.I * (p : ℂ) * (t : ℂ) = ((p * t : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
          hpf2_int.norm (.of_forall fun p t _ ↦ by
            have hd1 : HasDerivAt (fun u : ℝ ↦ Complex.I * (p : ℂ) * (u : ℂ))
                (Complex.I * (p : ℂ)) t := by
              simpa [mul_one] using
                (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (p : ℂ))
            exact (hd1.cexp.mul_const (iteratedDeriv 2 f p)).congr_deriv (by ring))).2
        have hmul := hd_int.const_mul (2 * Real.pi : ℂ)⁻¹
        rw [show (fun t : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, F t p) =
            invFourierLine (iteratedDeriv 2 f) from
          funext fun t ↦ (invFourierLine_def _ t).symm] at hmul
        exact hmul.congr_deriv (invFourierLine_def _ s).symm
      have hd_pow : HasDerivAt (fun t : ℝ ↦ -((t : ℂ)⁻¹ ^ 2)) (2 / (s : ℂ) ^ 3) s := by
        have hd_inv : HasDerivAt (fun t : ℝ ↦ (t : ℂ)⁻¹) (-((s : ℂ)⁻¹ ^ 2)) s := by
          have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) s :=
            Complex.ofRealCLM.hasDerivAt (x := s)
          refine (h1.inv hsC).congr_deriv ?_
          rw [neg_div, one_div, inv_pow]
        have hmul := (hd_inv.pow 2).neg
        refine hmul.congr_deriv ?_
        rw [Nat.cast_ofNat]; simp only [Nat.add_one_sub_one, pow_one]
        field_simp [hsC]
      have hdg_eq : deriv g = fun p : ℝ ↦ 2 * deriv f p + (p : ℂ) * iteratedDeriv 2 f p := by
        funext p
        have hev_d : deriv (fun q : ℝ ↦ (q : ℂ) * f q) =ᶠ[𝓝 p]
            fun q : ℝ ↦ (q : ℂ) * deriv f q + f q := by
          filter_upwards with y
          have hd : HasDerivAt (fun q : ℝ ↦ (q : ℂ) * f q)
              ((1 : ℂ) * f y + (y : ℂ) * deriv f y) y :=
            (Complex.ofRealCLM.hasDerivAt (x := y)).mul
              (hf_smooth.differentiable (by simp) y).hasDerivAt
          rw [hd.deriv]; ring
        have hd_p : HasDerivAt (fun q : ℝ ↦ (q : ℂ) * deriv f q + f q)
            ((1 : ℂ) * deriv f p + (p : ℂ) * iteratedDeriv 2 f p + deriv f p) p := by
          have hd_df : HasDerivAt (deriv f) (iteratedDeriv 2 f p) p := by
            have h1 : DifferentiableAt ℝ (deriv f) p := by
              rw [← iteratedDeriv_one]
              exact hf_smooth.differentiable_iteratedDeriv 1 (by simp) p
            simpa [iteratedDeriv_succ, iteratedDeriv_one] using h1.hasDerivAt
          exact ((Complex.ofRealCLM.hasDerivAt (x := p)).mul hd_df).add
            (hf_smooth.differentiable (by simp) p).hasDerivAt
        rw [show g = deriv (fun q : ℝ ↦ (q : ℂ) * f q) from rfl, hev_d.deriv_eq, hd_p.deriv]
        ring
      have hf1_int : Integrable (deriv f) volume :=
        integrable_of_rpow_bound hε₀
          ((hf_smooth.continuous_iteratedDeriv 1 (by simp)).congr
            (fun p ↦ by rw [iteratedDeriv_one])).aestronglyMeasurable
          fun p ↦ by simpa [iteratedDeriv_one] using hf_deriv 1 le_rfl p
      have hpf2_int : Integrable (fun p : ℝ ↦ (p : ℂ) * iteratedDeriv 2 f p) volume :=
        integrable_of_rpow_bound hε₀
          (Complex.continuous_ofReal.aestronglyMeasurable.mul
            (hf_smooth.continuous_iteratedDeriv 2 (by simp)).aestronglyMeasurable)
          fun p ↦ by
            have hC2 : 0 ≤ C 2 := by
              simpa using (norm_nonneg (iteratedDeriv 2 f 0)).trans (hf_deriv 2 (by omega) 0)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1p : 0 < 1 + |p| := by positivity
            have h1 := mul_le_mul_of_nonneg_left (hf_deriv 2 (by omega) p) (abs_nonneg p)
            have h2 : |p| * (C 2 / (1 + |p|) ^ ((2 : ℝ) + ε)) ≤
                (1 + |p|) * (C 2 / (1 + |p|) ^ ((2 : ℝ) + ε)) :=
              mul_le_mul_of_nonneg_right (by linarith [abs_nonneg p])
                (div_nonneg hC2 (by positivity))
            refine (h1.trans h2).trans_eq ?_
            rw [show ((2 : ℝ) + ε) = (1 + ε) + 1 by ring, Real.rpow_add h1p, Real.rpow_one]
            field_simp [h1p.ne']
      have hinv_f1 : invFourierLine (deriv f) s =
          (Complex.I / (s : ℂ)) * invFourierLine (iteratedDeriv 2 f) s := by
        have hv2 := (regularInvFourier_of_ne_zero f hs).symm.trans (hV_eq2 s hs)
        apply mul_left_cancel₀ (div_ne_zero Complex.I_ne_zero hsC)
        rw [hv2]; field_simp [hsC]; rw [Complex.I_sq]; ring
      have hmul_deriv : deriv
            (fun t : ℝ ↦ -((t : ℂ)⁻¹ ^ 2) * invFourierLine (iteratedDeriv 2 f) t) s =
          (2 / (s : ℂ) ^ 3) * invFourierLine (iteratedDeriv 2 f) s +
            (-((s : ℂ)⁻¹ ^ 2)) *
              invFourierLine (fun p : ℝ ↦ Complex.I * (p : ℂ) * iteratedDeriv 2 f p) s :=
        (hd_pow.mul hd_f2).deriv
      rw [regularInvFourier_of_ne_zero g hs, hdg_eq,
        invFourierLine_add_decay (hf1_int.const_mul 2) hpf2_int, invFourierLine_const_mul_decay 2,
        hinv_f1, hev_V.deriv_eq, hmul_deriv]
      have hI_pull : invFourierLine (fun p : ℝ ↦ Complex.I * (p : ℂ) * iteratedDeriv 2 f p) s =
          Complex.I * invFourierLine (fun p : ℝ ↦ (p : ℂ) * iteratedDeriv 2 f p) s := by
        simpa [mul_assoc] using
          invFourierLine_const_mul_decay Complex.I (fun p : ℝ ↦ (p : ℂ) * iteratedDeriv 2 f p) s
      rw [hI_pull]; field_simp [hsC]; ring_nf; rw [Complex.I_sq]; ring
    refine ⟨Dg + (m : ℝ) * Df, add_nonneg hDg_nn (mul_nonneg (Nat.cast_nonneg m) hDf_nn),
      fun r hr ↦ ?_⟩
    have hrpos : 0 < |r| := abs_pos.mpr hr
    have hev_W : regularInvFourier g =ᶠ[𝓝 r]
        fun s : ℝ ↦ -((s : ℂ) * deriv (regularInvFourier f) s) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hr] with s hs; rw [hW_eq s hs, neg_mul]
    have hV_at : ContDiffAt ℝ (m + 1 : ℕ) (regularInvFourier f) r :=
      (hreg_smooth.2.of_le (by exact_mod_cast le_top)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hr)
    have hW_m : iteratedDeriv m (regularInvFourier g) r =
        -((r : ℂ) * iteratedDeriv (m + 1) (regularInvFourier f) r +
          (m : ℂ) * iteratedDeriv m (regularInvFourier f) r) := by
      have hid_eq : iteratedDeriv m (fun s : ℝ ↦ (s : ℂ) * deriv (regularInvFourier f) s) r =
          (r : ℂ) * iteratedDeriv (m + 1) (regularInvFourier f) r +
            (m : ℂ) * iteratedDeriv m (regularInvFourier f) r := by
        suffices ∀ j : ℕ, j ≤ m → ∀ x : ℝ, ContDiffAt ℝ (j + 1 : ℕ) (regularInvFourier f) x →
            iteratedDeriv j (fun s : ℝ ↦ (s : ℂ) * deriv (regularInvFourier f) s) x =
              (x : ℂ) * iteratedDeriv (j + 1) (regularInvFourier f) x +
                (j : ℂ) * iteratedDeriv j (regularInvFourier f) x from
          this m le_rfl r hV_at
        intro j hj
        induction j with
        | zero => intro x _; simp [iteratedDeriv_one]
        | succ j ih_j =>
          intro x hx
          have hev_j : iteratedDeriv j (fun s : ℝ ↦ (s : ℂ) * deriv (regularInvFourier f) s) =ᶠ[𝓝 x]
              fun y : ℝ ↦ (y : ℂ) * iteratedDeriv (j + 1) (regularInvFourier f) y +
                (j : ℂ) * iteratedDeriv j (regularInvFourier f) y := by
            filter_upwards [hx.eventually (by simp)] with y hy
            exact ih_j (Nat.le_of_succ_le hj) y (hy.of_le (by exact_mod_cast Nat.le_succ (j + 1)))
          have hCD_j1 : ContDiffAt ℝ 1 (iteratedDeriv (j + 1) (regularInvFourier f)) x := by
            rw [iteratedDeriv_eq_equiv_comp (𝕜 := ℝ)]
            exact (ContinuousMultilinearMap.piFieldEquiv ℝ
              (Fin (j + 1)) ℂ).symm.contDiff.contDiffAt.comp x
                (hx.iteratedFDeriv_right
                  (by exact_mod_cast (by omega : 1 + (j + 1) ≤ j + 1 + 1)))
          have hCD_j0 : ContDiffAt ℝ 1 (iteratedDeriv j (regularInvFourier f)) x := by
            rw [iteratedDeriv_eq_equiv_comp (𝕜 := ℝ)]
            exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) ℂ).symm.contDiff.contDiffAt.comp
              x (hx.iteratedFDeriv_right (by exact_mod_cast (by omega : 1 + j ≤ j + 1 + 1)))
          have hd1 := hCD_j1.differentiableAt one_ne_zero
          have hd0 := hCD_j0.differentiableAt one_ne_zero
          have hd_prod : HasDerivAt
              (fun y : ℝ ↦ (y : ℂ) * iteratedDeriv (j + 1) (regularInvFourier f) y)
              ((1 : ℂ) * iteratedDeriv (j + 1) (regularInvFourier f) x +
                (x : ℂ) * deriv (iteratedDeriv (j + 1) (regularInvFourier f)) x) x :=
            (Complex.ofRealCLM.hasDerivAt (x := x)).mul hd1.hasDerivAt
          have hd_rhs : HasDerivAt
              (fun y : ℝ ↦ (y : ℂ) * iteratedDeriv (j + 1) (regularInvFourier f) y +
                (j : ℂ) * iteratedDeriv j (regularInvFourier f) y)
              ((1 : ℂ) * iteratedDeriv (j + 1) (regularInvFourier f) x +
                (x : ℂ) * deriv (iteratedDeriv (j + 1) (regularInvFourier f)) x +
                (j : ℂ) * deriv (iteratedDeriv j (regularInvFourier f)) x) x :=
            hd_prod.add (hd0.hasDerivAt.const_mul (j : ℂ))
          rw [iteratedDeriv_succ, hev_j.deriv_eq, hd_rhs.deriv,
            ← iteratedDeriv_succ, ← iteratedDeriv_succ]
          push_cast; ring
      rw [hev_W.iteratedDeriv_eq m, iteratedDeriv_fun_neg, hid_eq]
    have hmul_eq : (r : ℂ) * iteratedDeriv (m + 1) (regularInvFourier f) r =
        -iteratedDeriv m (regularInvFourier g) r -
          (m : ℂ) * iteratedDeriv m (regularInvFourier f) r := by linear_combination hW_m
    have hnorm_W := hbg r hr
    have hnorm_Vm := hbf r hr
    have hprod_le : |r| * ‖iteratedDeriv (m + 1) (regularInvFourier f) r‖ ≤
        (Dg + (m : ℝ) * Df) / |r| ^ ((ℓ : ℝ) + (m : ℝ) + 1 - ε) := by
      rw [show |r| * ‖iteratedDeriv (m + 1) (regularInvFourier f) r‖ =
        ‖(r : ℂ) * iteratedDeriv (m + 1) (regularInvFourier f) r‖ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs], hmul_eq]
      calc ‖-iteratedDeriv m (regularInvFourier g) r -
              (m : ℂ) * iteratedDeriv m (regularInvFourier f) r‖
          ≤ ‖iteratedDeriv m (regularInvFourier g) r‖ +
              (m : ℝ) * ‖iteratedDeriv m (regularInvFourier f) r‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_neg, norm_mul, Complex.norm_natCast]
        _ ≤ Dg / |r| ^ ((ℓ : ℝ) + (m : ℝ) + 1 - ε) +
              (m : ℝ) * (Df / |r| ^ ((ℓ : ℝ) + (m : ℝ) + 1 - ε)) :=
            add_le_add hnorm_W (mul_le_mul_of_nonneg_left hnorm_Vm (Nat.cast_nonneg m))
        _ = (Dg + (m : ℝ) * Df) / |r| ^ ((ℓ : ℝ) + (m : ℝ) + 1 - ε) := by ring
    have hdiv := (le_div_iff₀' hrpos).mpr hprod_le
    refine hdiv.trans_eq ?_
    rw [div_div, show |r| ^ ((ℓ : ℝ) + (m : ℝ) + 1 - ε) * |r| =
        |r| ^ ((ℓ : ℝ) + ((m + 1 : ℕ) : ℝ) + 1 - ε) by
      calc |r| ^ ((ℓ : ℝ) + (m : ℝ) + 1 - ε) * |r|
          = |r| ^ ((ℓ : ℝ) + (m : ℝ) + 1 - ε) * |r| ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = |r| ^ ((ℓ : ℝ) + ((m + 1 : ℕ) : ℝ) + 1 - ε) := by
            rw [← Real.rpow_add hrpos]; congr 1; push_cast; ring]

/-- Repaired Lemma 4 of Demchenko (2024): if `f ∈ C^∞(ℝ)` vanishes at `±∞` and satisfies the
decay estimates `‖∂^m f(p)‖ ≤ C_m (1 + |p|)^{-m - ε}` for all `m ≥ 1`, then `regularInvFourier f`
is a regular distributional inverse Fourier transform of `f`, is `C^∞` on `ℝ \ {0}`, satisfies the
sharp global bound `‖∂^k V(r)‖ ≤ C_{ℓ, k} |r|^{-ℓ - k - 1 + ε}` on `ℝ \ {0}`, and satisfies the
superpolynomial decay bound `‖∂^k V(r)‖ ≤ C_{ℓ, k} |r|^{-ℓ}` on `{r | 1 ≤ |r|}`. -/
theorem lemma_V_eps_high_order_decay {ε : ℝ} {f : ℝ → ℂ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hf_smooth : ContDiff ℝ ∞ f) (hf_top : Tendsto f atTop (𝓝 0))
    (hf_bot : Tendsto f atBot (𝓝 0)) (C : ℕ → ℝ)
    (hf_deriv : ∀ k : ℕ, 1 ≤ k → ∀ p : ℝ,
      ‖iteratedDeriv k f p‖ ≤ C k / (1 + |p|) ^ ((k : ℝ) + ε)) :
    IsRegularInvFourier f (regularInvFourier f) ∧
      ContDiffOn ℝ ∞ (regularInvFourier f) ({0}ᶜ) ∧
      (∀ ℓ k : ℕ, ∃ D ≥ 0, ∀ r : ℝ, r ≠ 0 →
        ‖iteratedDeriv k (regularInvFourier f) r‖ ≤ D / |r| ^ ((ℓ : ℝ) + (k : ℝ) + 1 - ε)) ∧
      (∀ ℓ k : ℕ, ∃ D ≥ 0, ∀ r : ℝ, 1 ≤ |r| →
        ‖iteratedDeriv k (regularInvFourier f) r‖ ≤ D / |r| ^ (ℓ : ℝ)) := by
  obtain ⟨hreg, hsmooth⟩ :=
    contDiffOn_regularInvFourier_of_all_orders hε₀ hε₁ hf_smooth hf_top hf_bot C hf_deriv
  have hglob : ∀ ℓ k : ℕ, ∃ D ≥ 0, ∀ r : ℝ, r ≠ 0 →
      ‖iteratedDeriv k (regularInvFourier f) r‖ ≤ D / |r| ^ ((ℓ : ℝ) + (k : ℝ) + 1 - ε) :=
    fun ℓ k ↦ norm_iteratedDeriv_regularInvFourier_decay_aux ℓ k hε₀ hε₁ hf_smooth hf_top hf_bot
      C hf_deriv
  refine ⟨hreg, hsmooth, hglob, fun ℓ k ↦ ?_⟩
  obtain ⟨D, hD0, hDb⟩ := hglob ℓ k
  refine ⟨D, hD0, fun r hr1 ↦ ?_⟩
  have hr0 : r ≠ 0 := abs_ne_zero.mp (by linarith)
  refine (hDb r hr0).trans (div_le_div_of_nonneg_left hD0 (by positivity) ?_)
  exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-! ### Global Combined Bounds (Lemma 5) -/

/-- Repaired Lemma 5 of Demchenko (2024): if `f ∈ C^∞(ℝ)` vanishes at `±∞` and satisfies
`‖∂^m f(p)‖ ≤ C_m (1 + |p|)^{-m - ε}` for all `m ≥ 1`, then `V = regularInvFourier f` is
smooth on `ℝ \ {0}`, satisfies the combined global bound
`‖∂^k V(r)‖ ≤ C_{ℓ, k} |r|^{-k - 1 + ε} (1 + |r|)^{-ℓ}` on `ℝ \ {0}`, is integrable on `ℝ`, and
reconstructs `f` pointwise via `fourierLine V = f`. -/
theorem lemma_V_eps_high_order_final {ε : ℝ} {f : ℝ → ℂ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hf_smooth : ContDiff ℝ ∞ f) (hf_top : Tendsto f atTop (𝓝 0))
    (hf_bot : Tendsto f atBot (𝓝 0)) (C : ℕ → ℝ)
    (hf_deriv : ∀ k : ℕ, 1 ≤ k → ∀ p : ℝ,
      ‖iteratedDeriv k f p‖ ≤ C k / (1 + |p|) ^ ((k : ℝ) + ε)) :
    IsRegularInvFourier f (regularInvFourier f) ∧
      ContDiffOn ℝ ∞ (regularInvFourier f) ({0}ᶜ) ∧
      (∀ ℓ k : ℕ, ∃ D ≥ 0, ∀ r : ℝ, r ≠ 0 →
        ‖iteratedDeriv k (regularInvFourier f) r‖ ≤
          D / (|r| ^ ((k : ℝ) + 1 - ε) * (1 + |r|) ^ (ℓ : ℝ))) ∧
      Integrable (regularInvFourier f) volume ∧
      ∀ p : ℝ, fourierLine (regularInvFourier f) p = f p := by
  obtain ⟨hreg, hsmooth, hglob, _⟩ :=
    lemma_V_eps_high_order_decay hε₀ hε₁ hf_smooth hf_top hf_bot C hf_deriv
  have hcomb : ∀ ℓ k : ℕ, ∃ D ≥ 0, ∀ r : ℝ, r ≠ 0 →
      ‖iteratedDeriv k (regularInvFourier f) r‖ ≤
        D / (|r| ^ ((k : ℝ) + 1 - ε) * (1 + |r|) ^ (ℓ : ℝ)) := by
    intro ℓ k
    obtain ⟨D0, hD0_nn, hD0⟩ := hglob 0 k
    obtain ⟨Dℓ, hDℓ_nn, hDℓ⟩ := hglob ℓ k
    let D : ℝ := 2 ^ ℓ * max D0 Dℓ
    have hD_nn : 0 ≤ D := mul_nonneg (by positivity) (le_max_of_le_left hD0_nn)
    refine ⟨D, hD_nn, fun r hr ↦ ?_⟩
    have hrpos : 0 < |r| := abs_pos.mpr hr
    by_cases h1 : |r| ≤ 1
    · have h1r : (1 + |r|) ^ (ℓ : ℝ) ≤ 2 ^ ℓ := by
        rw [← Real.rpow_natCast 2 ℓ]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (Nat.cast_nonneg _)
      have hbd := hD0 r hr
      rw [Nat.cast_zero, zero_add] at hbd
      refine hbd.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc D0 * (|r| ^ ((k : ℝ) + 1 - ε) * (1 + |r|) ^ (ℓ : ℝ))
          ≤ max D0 Dℓ * (|r| ^ ((k : ℝ) + 1 - ε) * 2 ^ ℓ) :=
            mul_le_mul (le_max_left _ _)
              (mul_le_mul_of_nonneg_left h1r (Real.rpow_nonneg hrpos.le _))
              (by positivity) (le_max_of_le_left hD0_nn)
        _ = D * |r| ^ ((k : ℝ) + 1 - ε) := by dsimp only [D]; ring
    · have hr1 : 1 < |r| := not_le.mp h1
      have h1r_le : (1 + |r|) ^ (ℓ : ℝ) ≤ (2 * |r|) ^ (ℓ : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (Nat.cast_nonneg _)
      rw [Real.mul_rpow (by norm_num) hrpos.le, Real.rpow_natCast 2 ℓ] at h1r_le
      have hbd := hDℓ r hr
      refine hbd.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc Dℓ * (|r| ^ ((k : ℝ) + 1 - ε) * (1 + |r|) ^ (ℓ : ℝ))
          ≤ max D0 Dℓ * (|r| ^ ((k : ℝ) + 1 - ε) * (2 ^ ℓ * |r| ^ (ℓ : ℝ))) :=
            mul_le_mul (le_max_right _ _)
              (mul_le_mul_of_nonneg_left h1r_le (Real.rpow_nonneg hrpos.le _))
              (by positivity) (le_max_of_le_right hDℓ_nn)
        _ = D * (|r| ^ ((k : ℝ) + 1 - ε) * |r| ^ (ℓ : ℝ)) := by dsimp only [D]; ring
        _ = D * |r| ^ ((ℓ : ℝ) + (k : ℝ) + 1 - ε) := by
            rw [← Real.rpow_add hrpos]; congr 2; ring
  let L1 : ℝ≥0 := ⟨max (C 1) 0, le_max_right _ 0⟩
  have hV_lip : LipschitzWith L1 f :=
    lipschitzWith_of_nnNorm_deriv_le (hf_smooth.differentiable (by simp)) fun p ↦ by
      change (‖deriv f p‖₊ : ℝ) ≤ max (C 1) 0
      rw [coe_nnNorm, ← iteratedDeriv_one]
      have hp1 : (1 : ℝ) ≤ (1 + |p|) ^ ((1 : ℝ) + ε) :=
        Real.one_le_rpow (by linarith [abs_nonneg p]) (by linarith)
      have h1 := hf_deriv 1 le_rfl p
      rw [Nat.cast_one] at h1
      exact h1.trans ((div_le_div_of_nonneg_right (le_max_left _ 0) (by positivity)).trans
        (div_le_self (le_max_right _ 0) hp1))
  have hV_deriv1 : ∀ p : ℝ, ‖deriv f p‖ ≤ C 1 / (1 + |p|) ^ (1 + ε) := fun p ↦ by
    rw [← iteratedDeriv_one]; simpa using hf_deriv 1 le_rfl p
  have hV_int : Integrable (regularInvFourier f) volume := by
    have h_loc : LocallyIntegrable (regularInvFourier f) volume := by
      rw [isRegularInvFourier_iff] at hreg
      exact hreg.1
    have h_on_Icc : IntegrableOn (regularInvFourier f) (Icc (-1 : ℝ) 1) volume :=
      h_loc.integrableOn_isCompact isCompact_Icc
    obtain ⟨D2, hD2_nn, hD2⟩ := hcomb 2 0
    have hV_meas : AEStronglyMeasurable (regularInvFourier f) volume := h_loc.aestronglyMeasurable
    have h_dom_int : Integrable (fun r : ℝ ↦ ((D2 / (1 + |r|) ^ (1 + (1 : ℝ)) : ℝ) : ℂ)) volume :=
      integrable_of_rpow_bound (ε := 1) (C := D2) one_pos
        (Complex.continuous_ofReal.comp (continuous_const.div
          (((continuous_const (y := (1 : ℝ))).add continuous_abs).rpow_const fun p : ℝ ↦
            Or.inl (by positivity : (1 : ℝ) + |p| ≠ 0))
          fun p ↦
            (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + |p|) _).ne')).aestronglyMeasurable
        fun r ↦ by
          have hnn : 0 ≤ D2 / (1 + |r|) ^ (1 + (1 : ℝ)) :=
            div_nonneg hD2_nn (Real.rpow_nonneg (by positivity) _)
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    have h_on_compl : IntegrableOn (regularInvFourier f) (Icc (-1 : ℝ) 1)ᶜ volume := by
      refine h_dom_int.norm.integrableOn.mono' hV_meas.restrict ?_
      rw [ae_restrict_iff' measurableSet_Icc.compl]
      filter_upwards with r hr
      have hr1 : 1 < |r| := not_le.mp fun hle ↦ hr (abs_le.mp hle)
      have hr0 : r ≠ 0 := abs_ne_zero.mp (by linarith)
      have hbd := hD2 r hr0
      rw [Nat.cast_zero, zero_add] at hbd
      have hden_le : (1 + |r|) ^ (1 + (1 : ℝ)) ≤ |r| ^ (1 - ε) * (1 + |r|) ^ (2 : ℝ) := by
        have h1le : 1 ≤ |r| ^ (1 - ε) := Real.one_le_rpow hr1.le (by linarith)
        rw [show (1 + (1 : ℝ)) = (2 : ℝ) by norm_num]
        exact le_mul_of_one_le_left (by positivity) h1le
      have hnn : 0 ≤ D2 / (1 + |r|) ^ (1 + (1 : ℝ)) :=
        div_nonneg hD2_nn (Real.rpow_nonneg (by positivity) _)
      refine hbd.trans ((div_le_div_of_nonneg_left hD2_nn (by positivity) hden_le).trans_eq ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1), integrableOn_union]
    exact ⟨h_on_Icc, h_on_compl⟩
  refine ⟨hreg, hsmooth, hcomb, hV_int, ?_⟩
  exact fourierLine_regularInvFourier_eq hε₀ hε₁ ⟨L1, hV_lip⟩ hf_top hf_bot hV_deriv1 hV_int

end Papers.arxiv_2410_20093
