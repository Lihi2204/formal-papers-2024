module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Alonso-Marroquin, Yaoyue Tang,
   Fatemeh Gharari, M. N. Najafi, "Closed-form solutions for the Salpeter equation",
   arXiv:2407.00096 (v1), https://arxiv.org/abs/2407.00096. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2407_00096.Defs

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Piecewise

/-!
# Basic Quantum Propagator Properties, Salpeter Hamiltonian, and Scaling (`arXiv:2407.00096v1`)

Foundational propagator identities, Hamiltonian bounds, complex branch-cut limits, classical
Fresnel and diffusion limits, scaling symmetries, massless Cauchy form, and initial harmonic wave
packet properties under standard Lean axioms.

## Source correspondence & errata

* `src/appx0_quantum_propagator.tex` (`eq:schrodinger`–`eq:propagator_simple_app`),
  `src/03_Salpeter_Hamiltonian.tex` (`eq:wavefunction_initial`–`eq:propagator_diffusion`,
  `eq:wave_initial`, `fig:H_Complex`), `src/appx1_scaling.tex` (`Eq:scaling`, massless limit).
* Errata: `propagatorReg_appx0_erratum` (`appx0:102`), `propagator_diffusion_erratum` (`03:97`),
  `salpeterPropagatorReg_appx1_erratum` (`appx1:4`).
-/

public section
noncomputable section

namespace Papers.arxiv_2407_00096

open Complex Filter MeasureTheory Set
open scoped FourierTransform Topology

/-! ### Appendix A: Abstract Evolution Operator and Momentum Propagator -/

section QuantumEvolution
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Time-independent Schrödinger evolution operator $U(t, t_0)$ on a complex Banach space. -/
def quantumEvolutionOp (H : E →L[ℂ] E) (hbar t t₀ : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((-(I * ((t - t₀ : ℝ) : ℂ) / (hbar : ℂ))) • H)

theorem quantumEvolutionOp_def : quantumEvolutionOp (E := E) = fun (H : E →L[ℂ] E)
    (hbar t t₀ : ℝ) ↦ NormedSpace.exp ((-(I * ((t - t₀ : ℝ) : ℂ) / (hbar : ℂ))) • H) := by rfl

@[simp]
theorem quantumEvolutionOp_apply (H : E →L[ℂ] E) (hbar t t₀ : ℝ) :
    quantumEvolutionOp H hbar t t₀ =
      NormedSpace.exp ((-(I * ((t - t₀ : ℝ) : ℂ) / (hbar : ℂ))) • H) := by rfl

/-- Initial condition $U(t_0, t_0) = \mathrm{id}$. -/
theorem quantumEvolutionOp_self (H : E →L[ℂ] E) (hbar t₀ : ℝ) :
    quantumEvolutionOp H hbar t₀ t₀ = 1 := by simp [NormedSpace.exp_zero]

/-- Operator-valued Schrödinger equation $\mathrm{i}\hbar \partial_t U = H \circ U$. -/
theorem hasDerivAt_quantumEvolutionOp [CompleteSpace E] (H : E →L[ℂ] E) {hbar : ℝ}
    (hh : hbar ≠ 0) (t t₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (I * (hbar : ℂ)) • quantumEvolutionOp H hbar s t₀)
      (H ∘L quantumEvolutionOp H hbar t t₀) t := by
  let c : ℝ → ℂ := fun s ↦ -(I * ((s - t₀ : ℝ) : ℂ) / (hbar : ℂ))
  have hc : HasDerivAt c (-(I / (hbar : ℂ))) t := by
    convert (((((hasDerivAt_id t).sub_const t₀).ofReal_comp).const_mul I).div_const
      (hbar : ℂ)).neg using 1 <;> [ext s; skip] <;> simp [c]
  have hU : HasDerivAt (fun s : ℝ ↦ quantumEvolutionOp H hbar s t₀)
      ((-(I / (hbar : ℂ))) • (H ∘L quantumEvolutionOp H hbar t t₀)) t := by
    simpa [Function.comp_def, c, ContinuousLinearMap.mul_def] using
      (hasDerivAt_exp_smul_const' H (c t)).scomp t hc
  convert hU.const_smul (I * (hbar : ℂ)) using 1
  rw [← smul_assoc, smul_eq_mul, show (I * (hbar : ℂ)) * -(I / (hbar : ℂ)) = 1 by
    field_simp [ofReal_ne_zero.mpr hh]; simp [I_sq], one_smul]

/-- State-vector Schrödinger equation $\mathrm{i}\hbar \partial_t (U \psi_0) = H(U \psi_0)$. -/
theorem hasDerivAt_quantumEvolutionOp_apply [CompleteSpace E] (H : E →L[ℂ] E) {hbar : ℝ}
    (hh : hbar ≠ 0) (t t₀ : ℝ) (ψ₀ : E) :
    HasDerivAt (fun s : ℝ ↦ (I * (hbar : ℂ)) • (quantumEvolutionOp H hbar s t₀ ψ₀))
      (H (quantumEvolutionOp H hbar t t₀ ψ₀)) t := by
  let ev : (E →L[ℂ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℂ E ψ₀).restrictScalars ℝ
  convert ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_quantumEvolutionOp H hh t t₀) using 1 <;>
    simp [ev, Function.comp_def]

/-- Semigroup / time-translation property $U(t_2, t_0) = U(t_2, t_1) \circ U(t_1, t_0)$. -/
theorem quantumEvolutionOp_comp [CompleteSpace E] (H : E →L[ℂ] E) (hbar t₂ t₁ t₀ : ℝ) :
    quantumEvolutionOp H hbar t₂ t₀ =
      quantumEvolutionOp H hbar t₂ t₁ ∘L quantumEvolutionOp H hbar t₁ t₀ := by
  simp only [quantumEvolutionOp_apply]
  set c₂ : ℂ := -(I * ((t₂ - t₁ : ℝ) : ℂ) / (hbar : ℂ))
  set c₁ : ℂ := -(I * ((t₁ - t₀ : ℝ) : ℂ) / (hbar : ℂ))
  have hrad := (NormedSpace.expSeries_radius_eq_top ℂ (E →L[ℂ] E)).symm
  rw [show -(I * ((t₂ - t₀ : ℝ) : ℂ) / (hbar : ℂ)) = c₂ + c₁ by simp [c₂, c₁]; ring, add_smul,
    NormedSpace.exp_add_of_commute_of_mem_ball ((Commute.refl H).smul_left c₂ |>.smul_right c₁)
      (hrad ▸ edist_lt_top _ _) (hrad ▸ edist_lt_top _ _)]; rfl
end QuantumEvolution

/-- Two-point UV-regularized momentum-space propagator $G^\varepsilon(x, t; x_0, t_0)$. -/
def propagatorReg2 (H : ℝ → ℝ) (hbar eps x t x₀ t₀ : ℝ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) * ∫ p : ℝ,
    exp (-(((eps : ℂ) + I * ((t - t₀ : ℝ) : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
      I * (p : ℂ) * ((x - x₀ : ℝ) : ℂ) / (hbar : ℂ))

theorem propagatorReg2_def : propagatorReg2 = fun (H : ℝ → ℝ) (hbar eps x t x₀ t₀ : ℝ) ↦
    (1 / (2 * (Real.pi : ℂ))) * ∫ p : ℝ, exp (-(((eps : ℂ) + I * ((t - t₀ : ℝ) : ℂ)) /
      (hbar : ℂ)) * (H p : ℂ) + I * (p : ℂ) * ((x - x₀ : ℝ) : ℂ) / (hbar : ℂ)) := by rfl

@[simp]
theorem propagatorReg2_apply (H : ℝ → ℝ) (hbar eps x t x₀ t₀ : ℝ) :
    propagatorReg2 H hbar eps x t x₀ t₀ = (1 / (2 * (Real.pi : ℂ))) * ∫ p : ℝ,
      exp (-(((eps : ℂ) + I * ((t - t₀ : ℝ) : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
        I * (p : ℂ) * ((x - x₀ : ℝ) : ℂ) / (hbar : ℂ)) := by rfl

/-- Spatial and temporal translation invariance of the two-point propagator. -/
theorem propagatorReg2_eq (H : ℝ → ℝ) (hbar eps x t x₀ t₀ : ℝ) :
    propagatorReg2 H hbar eps x t x₀ t₀ = propagatorReg H hbar eps (x - x₀) (t - t₀) := by
  rw [propagatorReg2_apply, propagatorReg_apply]

private lemma norm_propagatorKernel (H : ℝ → ℝ) {hbar : ℝ} (hh : 0 < hbar) (eps x t p : ℝ) :
    ‖exp (-(((eps : ℂ) + I * (t : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
      I * (p : ℂ) * (x : ℂ) / (hbar : ℂ))‖ = Real.exp (-(eps / hbar) * H p) := by
  rw [Complex.norm_exp, show -(((eps : ℂ) + I * (t : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
      I * (p : ℂ) * (x : ℂ) / (hbar : ℂ) =
      ((-(eps / hbar) * H p : ℝ) : ℂ) + ((p * x / hbar - t * H p / hbar : ℝ) : ℂ) * I by
    push_cast; field_simp [ofReal_ne_zero.mpr hh.ne']; ring]; simp

private lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : ℝ ↦ Real.exp (-a * |p|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact ((integrableOn_exp_mul_Iic ha 0).congr_fun
    (fun p (hp : p ≤ 0) ↦ by rw [abs_of_nonpos hp]; ring_nf) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
      (fun p (hp : 0 < p) ↦ by rw [abs_of_pos hp]) measurableSet_Ioi)

/-- A dispersion relation with `c * |p| - C ≤ H p` (`c > 0`) has integrable `exp (-a * H p)`. -/
theorem integrable_exp_neg_mul_of_linear_lower_bound {H : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable H volume)
    (hbound : ∃ c C : ℝ, 0 < c ∧ ∀ p : ℝ, c * |p| - C ≤ H p) {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : ℝ ↦ Real.exp (-a * H p)) := by
  obtain ⟨c, C, hc, hle⟩ := hbound
  refine ((integrable_exp_neg_mul_abs (mul_pos ha hc)).const_mul (Real.exp (a * C))).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable (hmeas.const_mul (-a)))
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (hle p) ha.le]

/-- Integrability of the UV-regularized momentum propagator kernel for `ħ > 0`. -/
theorem integrable_propagatorKernel {H : ℝ → ℝ} {hbar : ℝ} (hh : 0 < hbar) (eps x t : ℝ)
    (hHmeas : AEStronglyMeasurable H volume)
    (hHint : Integrable (fun p : ℝ ↦ Real.exp (-(eps / hbar) * H p))) :
    Integrable (fun p : ℝ ↦ exp (-(((eps : ℂ) + I * (t : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
      I * (p : ℂ) * (x : ℂ) / (hbar : ℂ))) :=
  hHint.mono' (Complex.continuous_exp.comp_aestronglyMeasurable
    (((Complex.continuous_ofReal.comp_aestronglyMeasurable hHmeas).const_mul _).add
      (Continuous.aestronglyMeasurable (by fun_prop))))
    (Eventually.of_forall fun p ↦ by rw [norm_propagatorKernel H hh eps x t p])

/-- Spatial convolution equals the momentum-space Fourier-multiplier integral for `L¹` `psi0`. -/
theorem propagatorReg_convolution {H : ℝ → ℝ} {hbar : ℝ} (hh : 0 < hbar) (eps x t : ℝ)
    (hHmeas : AEStronglyMeasurable H volume)
    (hHint : Integrable (fun p : ℝ ↦ Real.exp (-(eps / hbar) * H p)))
    {psi0 : ℝ → ℂ} (hpsi : Integrable psi0) :
    (∫ x₀ : ℝ, propagatorReg H hbar eps (x - x₀) t * psi0 x₀) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ p : ℝ,
        exp (-(((eps : ℂ) + I * (t : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
          I * (p : ℂ) * (x : ℂ) / (hbar : ℂ)) *
          ∫ x₀ : ℝ, exp (-I * (p : ℂ) * (x₀ : ℂ) / (hbar : ℂ)) * psi0 x₀ := by
  let K : ℝ → ℂ := fun p ↦ exp (-(((eps : ℂ) + I * (t : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
    I * (p : ℂ) * (x : ℂ) / (hbar : ℂ))
  let F : ℝ → ℝ → ℂ := fun x₀ p ↦ K p * (exp (-I * (p : ℂ) * (x₀ : ℂ) / (hbar : ℂ)) * psi0 x₀)
  have hK := integrable_propagatorKernel hh eps x t hHmeas hHint
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (hpsi.norm.mul_prod hK.norm).mono'
      ((hK.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (hpsi.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst))) (Eventually.of_forall fun q ↦ ?_)
    have hn : ‖exp (-I * (q.2 : ℂ) * (q.1 : ℂ) / (hbar : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    dsimp only [Function.uncurry, F]; rw [norm_mul, norm_mul, hn, one_mul, mul_comm]
  rw [show (∫ x₀ : ℝ, propagatorReg H hbar eps (x - x₀) t * psi0 x₀) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ p : ℝ, ∫ x₀ : ℝ, F x₀ p by
    rw [← integral_integral_swap hF, ← integral_const_mul]; congr 1 with x₀
    rw [propagatorReg_apply, mul_assoc, ← integral_mul_const]; congr 1; congr 1 with p
    dsimp only [F, K]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring]
  congr 1; congr 1 with p; rw [← integral_const_mul]

/-- Convolution identity specialized to Schwartz initial data `psi0 : SchwartzMap ℝ ℂ`. -/
theorem propagatorReg_convolution_schwartz {H : ℝ → ℝ} {hbar : ℝ} (hh : 0 < hbar)
    (eps x t : ℝ) (hHmeas : AEStronglyMeasurable H volume)
    (hHint : Integrable (fun p : ℝ ↦ Real.exp (-(eps / hbar) * H p)))
    (psi0 : SchwartzMap ℝ ℂ) :
    (∫ x₀ : ℝ, propagatorReg H hbar eps (x - x₀) t * psi0 x₀) =
      (1 / (2 * (Real.pi : ℂ))) * ∫ p : ℝ,
        exp (-(((eps : ℂ) + I * (t : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
          I * (p : ℂ) * (x : ℂ) / (hbar : ℂ)) *
          ∫ x₀ : ℝ, exp (-I * (p : ℂ) * (x₀ : ℂ) / (hbar : ℂ)) * psi0 x₀ :=
  propagatorReg_convolution hh eps x t hHmeas hHint psi0.integrable

/-- Fourier inversion recovery at `t = 0` as `ε → 0⁺` for Schwartz initial data. -/
theorem tendsto_propagatorReg_convolution_schwartz {H : ℝ → ℝ} {hbar : ℝ} (hh : 0 < hbar)
    (x : ℝ) (hHmeas : AEStronglyMeasurable H volume) (hHnn : ∀ p : ℝ, 0 ≤ H p)
    (hHint : ∀ eps : ℝ, 0 < eps → Integrable (fun p : ℝ ↦ Real.exp (-(eps / hbar) * H p)))
    (psi0 : SchwartzMap ℝ ℂ) :
    Tendsto (fun eps : ℝ ↦
        (hbar : ℂ)⁻¹ * ∫ x₀ : ℝ, propagatorReg H hbar eps (x - x₀) 0 * psi0 x₀)
      (𝓝[>] 0) (𝓝 (psi0 x)) := by
  let c : ℝ := 2 * Real.pi * hbar; have hhC : (hbar : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hc : 0 < c := by positivity
  let G : ℝ → ℂ := fun u ↦ exp (((2 * Real.pi * u * x : ℝ) : ℂ) * I) * (𝓕 (psi0 : ℝ → ℂ) u)
  have hev : (fun eps : ℝ ↦ (hbar : ℂ)⁻¹ * ∫ x₀ : ℝ, propagatorReg H hbar eps (x - x₀) 0 *
      psi0 x₀) =ᶠ[𝓝[>] 0] fun eps : ℝ ↦
      ∫ u : ℝ, ((Real.exp (-(eps / hbar) * H (c * u)) : ℝ) : ℂ) * G u := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    rw [propagatorReg_convolution_schwartz hh eps x 0 hHmeas (hHint eps heps) psi0]
    simp only [ofReal_zero, mul_zero, add_zero]
    have hcomp := Measure.integral_comp_mul_left (fun p : ℝ ↦
      exp (-((eps : ℂ) / (hbar : ℂ)) * (H p : ℂ) + I * (p : ℂ) * (x : ℂ) / (hbar : ℂ)) *
        ∫ x₀ : ℝ, exp (-I * (p : ℂ) * (x₀ : ℂ) / (hbar : ℂ)) * psi0 x₀) c
    rw [Complex.real_smul, abs_of_pos (inv_pos.mpr hc), ofReal_inv] at hcomp
    rw [← mul_assoc, show (hbar : ℂ)⁻¹ * (1 / (2 * (Real.pi : ℂ))) = (c : ℂ)⁻¹ by
        simp only [c, ofReal_mul, ofReal_ofNat]
        field_simp [hhC, ofReal_ne_zero.mpr Real.pi_ne_zero], ← hcomp]; congr 1 with u
    dsimp only [G]; rw [Real.fourier_real_eq_integral_exp_smul, Complex.ofReal_exp, ← mul_assoc,
      ← Complex.exp_add]; congr 1
    · congr 1; simp only [c]; push_cast; field_simp [hhC]
    · congr 1 with x₀; rw [smul_eq_mul]; congr 2; simp only [c]; push_cast; field_simp [hhC]
  have hfour_int : Integrable (𝓕 (psi0 : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 psi0).integrable
  have hG_int : Integrable G := hfour_int.norm.mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hfour_int.aestronglyMeasurable)
    (Eventually.of_forall fun u ↦ by dsimp only [G]; rw [norm_mul, Complex.norm_exp]; simp)
  have hHc := hHmeas.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul volume hc.ne')
  have hinv : (∫ u : ℝ, (1 : ℂ) * G u) = psi0 x := by
    have hx := congrFun (psi0.continuous.fourierInv_fourier_eq psi0.integrable hfour_int) x
    rw [Real.fourierInv_eq'] at hx; simpa [G, smul_eq_mul, mul_comm (x : ℂ), mul_assoc] using hx
  refine (hinv ▸ tendsto_integral_filter_of_dominated_convergence (F := fun eps u ↦
      ((Real.exp (-(eps / hbar) * H (c * u)) : ℝ) : ℂ) * G u)
      (fun u ↦ ‖𝓕 (psi0 : ℝ → ℂ) u‖) ?_ ?_ hfour_int.norm ?_).congr' hev.symm
  · exact eventually_of_mem self_mem_nhdsWithin fun _ _ ↦
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_exp.comp_aestronglyMeasurable (hHc.const_mul _))).mul
        hG_int.aestronglyMeasurable
  · refine eventually_of_mem self_mem_nhdsWithin fun eps (heps : 0 < eps) ↦
      Eventually.of_forall fun u ↦ ?_
    have hle : Real.exp (-(eps / hbar) * H (c * u)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos heps hh).le) (hHnn _))
    dsimp only [G]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Complex.norm_exp]; simp only [mul_I_re, ofReal_im, neg_zero,
      Real.exp_zero, one_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hle
  · exact Eventually.of_forall fun u ↦ by
      simpa using ((by fun_prop : Continuous fun eps : ℝ ↦
        ((Real.exp (-(eps / hbar) * H (c * u)) : ℝ) : ℂ) * G u).tendsto 0).mono_left
          nhdsWithin_le_nhds

/-- Refutation of replacing `\mathrm{i}p x/\hbar` with `\mathrm{i}\hbar p x` for $\hbar \ne 1$. -/
theorem propagatorReg_appx0_erratum :
    ¬ (∀ (H : ℝ → ℝ) (hbar eps x t : ℝ), 0 < hbar → 0 < eps → Continuous H →
        (∀ p, 0 ≤ H p) → Integrable (fun p : ℝ ↦ Real.exp (-(eps / hbar) * H p)) →
        (1 / (2 * (Real.pi : ℂ))) * ∫ p : ℝ,
          exp (-(((eps : ℂ) + I * (t : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
            I * (hbar : ℂ) * (p : ℂ) * (x : ℂ)) = propagatorReg H hbar eps x t) := by
  intro h; have hspec := h (fun p ↦ p ^ 2) 2 1 1 0 (by norm_num) (by norm_num) (by fun_prop)
    (fun p ↦ sq_nonneg p) (by simpa [neg_div, neg_mul] using
      integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num))
  rw [propagatorReg_apply] at hspec
  have hspec' : (∫ p : ℝ, exp ((-1 / 2 : ℂ) * (p : ℂ) ^ 2 + (2 * I) * (p : ℂ) + 0)) =
      ∫ p : ℝ, exp ((-1 / 2 : ℂ) * (p : ℂ) ^ 2 + (I / 2) * (p : ℂ) + 0) := by
    refine (Eq.trans ?_ (mul_left_cancel₀ (by simp [Real.pi_ne_zero] :
      (1 / (2 * (Real.pi : ℂ))) ≠ 0) hspec)).trans ?_ <;>
      (congr 1 with p; congr 1; push_cast; ring)
  rw [integral_cexp_quadratic (by norm_num), integral_cexp_quadratic (by norm_num)] at hspec'
  have hexp := mul_left_cancel₀ (cpow_ne_zero_iff.mpr (Or.inl (by simp [Real.pi_ne_zero]))) hspec'
  rw [show (0 - (2 * I) ^ 2 / (4 * (-1 / 2 : ℂ))) = ((-2 : ℝ) : ℂ) by
        rw [mul_pow, I_sq]; norm_num,
    show (0 - (I / 2) ^ 2 / (4 * (-1 / 2 : ℂ))) = ((-1 / 8 : ℝ) : ℂ) by
      rw [div_pow, I_sq]; norm_num,
    ← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.ofReal_inj] at hexp
  have := Real.exp_injective hexp; norm_num at this

/-- At $\hbar = 1$, the `+\mathrm{i}\hbar p x` form coincides with `propagatorReg`. -/
theorem propagatorReg_appx0_eq_of_hbar_eq_one (H : ℝ → ℝ) (eps x t : ℝ) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ p : ℝ,
        exp (-(((eps : ℂ) + I * (t : ℂ)) / (1 : ℂ)) * (H p : ℂ) +
          I * (1 : ℂ) * (p : ℂ) * (x : ℂ)) = propagatorReg H 1 eps x t := by
  rw [propagatorReg_apply]; congr 1; congr 1 with p; simp

/-! ### Evenness and Cosine Integral Representation (`03:20-37`) -/
section EvennessAndCosine
/-- Parity for even Hamiltonians: $G^\varepsilon(-x, t) = G^\varepsilon(x, t)$. -/
theorem propagatorReg_neg_x {H : ℝ → ℝ} (hHeven : ∀ p : ℝ, H (-p) = H p) (hbar eps x t : ℝ) :
    propagatorReg H hbar eps (-x) t = propagatorReg H hbar eps x t := by
  rw [propagatorReg_apply, propagatorReg_apply]; congr 1; rw [← integral_neg_eq_self]
  congr 1 with p; rw [hHeven p]; simp only [ofReal_neg]; ring_nf

/-- Splitting into outgoing and incoming momentum half-line components. -/
theorem propagatorReg_eq_add_pm {H : ℝ → ℝ} (hHeven : ∀ p : ℝ, H (-p) = H p)
    {hbar : ℝ} (hh : 0 < hbar) (eps x t : ℝ) (hHmeas : AEStronglyMeasurable H volume)
    (hHint : Integrable (fun p : ℝ ↦ Real.exp (-(eps / hbar) * H p))) :
    propagatorReg H hbar eps x t =
      propagatorPMReg H hbar eps x t 1 + propagatorPMReg H hbar eps x t (-1) := by
  let K : ℝ → ℂ := fun p ↦ exp (-(((eps : ℂ) + I * (t : ℂ)) / (hbar : ℂ)) * (H p : ℂ) +
    I * (p : ℂ) * (x : ℂ) / (hbar : ℂ))
  have hsplit := (integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (integrable_propagatorKernel hh eps x t hHmeas hHint)).symm
  have hpre : (Ioi (0 : ℝ))ᶜ =ᵐ[volume] Neg.neg ⁻¹' Ioi (0 : ℝ) := by
    rw [compl_Ioi, show Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 by ext p; simp]; exact Iio_ae_eq_Iic.symm
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (measurableEmbedding_neg (α := ℝ)) (fun p : ℝ ↦ K (-p)) (Ioi 0)
  dsimp only [K] at hmp; simp only [neg_neg] at hmp
  rw [propagatorReg_apply, hsplit, setIntegral_congr_set hpre, hmp, propagatorPMReg_apply,
    propagatorPMReg_apply, ← mul_add]
  congr 2
  · congr 1 with p; simp
  · exact setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ by
      simp only [hHeven p, ofReal_neg, ofReal_one]; ring_nf

/-- Cosine-integral representation of the propagator for an even Hamiltonian. -/
theorem propagatorReg_eq_cos {H : ℝ → ℝ} (hHeven : ∀ p : ℝ, H (-p) = H p)
    {hbar : ℝ} (hh : 0 < hbar) (eps x t : ℝ) (hHmeas : AEStronglyMeasurable H volume)
    (hHint : Integrable (fun p : ℝ ↦ Real.exp (-(eps / hbar) * H p))) :
    propagatorReg H hbar eps x t =
      (1 / (Real.pi : ℂ)) * ∫ p in Ioi (0 : ℝ),
        exp (-(((eps : ℂ) + I * (t : ℂ)) / (hbar : ℂ)) * (H p : ℂ)) *
          ((Real.cos (p * x / hbar) : ℝ) : ℂ) := by
  rw [propagatorReg_eq_add_pm hHeven hh eps x t hHmeas hHint, propagatorPMReg_apply,
    propagatorPMReg_apply, ← mul_add, ← integral_add ?_ ?_]
  · rw [show (1 / (Real.pi : ℂ)) = (1 / (2 * (Real.pi : ℂ))) * 2 by
        field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero], mul_assoc]; congr 1
    rw [← integral_const_mul]; congr 1 with p
    rw [Complex.ofReal_cos, Complex.cos,
      show ((p * x / hbar : ℝ) : ℂ) * I = I * (p : ℂ) * (x : ℂ) / (hbar : ℂ) by push_cast; ring,
      show -((p * x / hbar : ℝ) : ℂ) * I = -I * (p : ℂ) * (x : ℂ) / (hbar : ℂ) by
        push_cast; ring]
    simp only [ofReal_one, ofReal_neg, one_mul, neg_mul, Complex.exp_add]; ring_nf
  · exact (integrable_propagatorKernel hh eps x t hHmeas hHint).integrableOn.congr_fun
      (fun _ _ ↦ by simp only [ofReal_one, one_mul]) measurableSet_Ioi
  · exact (integrable_propagatorKernel hh eps (-x) t hHmeas hHint).integrableOn.congr_fun
      (fun p _ ↦ by simp only [ofReal_neg, ofReal_one]; ring_nf) measurableSet_Ioi
end EvennessAndCosine

/-! ### Salpeter Hamiltonian, Non-Relativistic Limit, and Complex Branch Cut (`03:39-83`) -/
section SalpeterHamiltonian
private lemma continuous_salpeterHamiltonian (m : ℝ) : Continuous (salpeterHamiltonian m) := by
  rw [salpeterHamiltonian_def]; fun_prop

private lemma le_sqrt_sq_add {m : ℝ} (hm : 0 ≤ m) (p : ℝ) : m ≤ Real.sqrt (m ^ 2 + p ^ 2) := by
  nth_rw 1 [← Real.sqrt_sq hm]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p])

/-- Evenness of the natural-units Salpeter Hamiltonian $H_S(-p) = H_S(p)$. -/
theorem salpeterHamiltonian_even (m p : ℝ) :
    salpeterHamiltonian m (-p) = salpeterHamiltonian m p := by simp [salpeterHamiltonian_apply]

/-- Nonnegativity of $H_S(m, p)$ for $m \ge 0$. -/
theorem salpeterHamiltonian_nonneg {m : ℝ} (hm : 0 ≤ m) (p : ℝ) :
    0 ≤ salpeterHamiltonian m p := by
  rw [salpeterHamiltonian_apply, sub_nonneg]; exact le_sqrt_sq_add hm p

/-- Linear lower bound $|p| - m \le H_S(m, p)$ for all $m, p \in \mathbb{R}$. -/
theorem salpeterHamiltonian_linear_lower (m p : ℝ) : |p| - m ≤ salpeterHamiltonian m p := by
  rw [salpeterHamiltonian_apply, sub_le_sub_iff_right, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg m])

/-- Integrability of $\exp(-a H_S(m, p))$ on $\mathbb{R}$ for every $a > 0$. -/
theorem integrable_exp_neg_mul_salpeterHamiltonian {a : ℝ} (ha : 0 < a) (m : ℝ) :
    Integrable (fun p : ℝ ↦ Real.exp (-a * salpeterHamiltonian m p)) :=
  integrable_exp_neg_mul_of_linear_lower_bound
    (continuous_salpeterHamiltonian m).aestronglyMeasurable
    ⟨1, m, zero_lt_one, fun p ↦ by simpa using salpeterHamiltonian_linear_lower m p⟩ ha

/-- Physical Salpeter Hamiltonian reduces to `salpeterHamiltonian` at $c = 1$. -/
theorem salpeterHamiltonianPhys_rescale_one (m p : ℝ) :
    salpeterHamiltonianPhys m 1 p = salpeterHamiltonian m p := by
  simp [salpeterHamiltonianPhys_apply, salpeterHamiltonian_apply]

/-- Rescaled physical Salpeter Hamiltonian for $m > 0$ and $c > 0$. -/
theorem salpeterHamiltonianPhys_rescale {m c : ℝ} (hm : 0 < m) (hc : 0 < c) (p : ℝ) :
    salpeterHamiltonianPhys m c p = m * c ^ 2 * (Real.sqrt (1 + (p / (m * c)) ^ 2) - 1) := by
  rw [salpeterHamiltonianPhys_apply, ← show (m * c ^ 2) ^ 2 * (1 + (p / (m * c)) ^ 2) =
      m ^ 2 * c ^ 4 + c ^ 2 * p ^ 2 by field_simp [hm.ne', hc.ne'], Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ m * c ^ 2)]; ring

private lemma schrodinger_sub_salpeter_eq {m : ℝ} (hm : 0 < m) (p : ℝ) :
    schrodingerHamiltonian m p - salpeterHamiltonian m p =
      p ^ 4 / (2 * m * (Real.sqrt (m ^ 2 + p ^ 2) + m) ^ 2) := by
  rw [schrodingerHamiltonian_apply, salpeterHamiltonian_apply]
  set S : ℝ := Real.sqrt (m ^ 2 + p ^ 2); have hSm := le_sqrt_sq_add hm.le p
  have hS2 : S ^ 2 = m ^ 2 + p ^ 2 := Real.sq_sqrt (by positivity)
  have hS_pos : 0 < S + m := by linarith
  rw [show S - m = p ^ 2 / (S + m) by rw [eq_div_iff hS_pos.ne']; linarith [hS2]]
  field_simp [hm.ne', hS_pos.ne']; nlinarith [hS2]

/-- Upper bound $H_S(m, p) \le p^2 / (2m)$ for $m > 0$. -/
theorem salpeterHamiltonian_le_schrodinger {m : ℝ} (hm : 0 < m) (p : ℝ) :
    salpeterHamiltonian m p ≤ schrodingerHamiltonian m p := by
  rw [← sub_nonneg, schrodinger_sub_salpeter_eq hm p]; positivity

/-- Explicit quartic error bound $|H_S(m, p) - p^2 / (2m)| \le p^4 / (8 m^3)$ for $m > 0$. -/
theorem salpeterHamiltonian_sub_schrodinger_abs_le {m : ℝ} (hm : 0 < m) (p : ℝ) :
    |salpeterHamiltonian m p - schrodingerHamiltonian m p| ≤ p ^ 4 / (8 * m ^ 3) := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (salpeterHamiltonian_le_schrodinger hm p)),
    schrodinger_sub_salpeter_eq hm p]
  have hSm := le_sqrt_sq_add hm.le p
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  nlinarith [show (2 * m) ^ 2 ≤ (Real.sqrt (m ^ 2 + p ^ 2) + m) ^ 2 by nlinarith]

/-- Non-relativistic asymptotic expansion $H_S(m, p) - \frac{p^2}{2m} = O(p^4)$ near $p = 0$. -/
theorem salpeterHamiltonian_isBigO_schrodinger {m : ℝ} (hm : 0 < m) :
    (fun p : ℝ ↦ salpeterHamiltonian m p - schrodingerHamiltonian m p) =O[𝓝 0]
      (fun p : ℝ ↦ p ^ 4) := by
  refine Asymptotics.IsBigO.of_bound (1 / (8 * m ^ 3)) (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ p ^ 4),
    one_div_mul_eq_div]; exact salpeterHamiltonian_sub_schrodinger_abs_le hm p

/-- $1 + z^2 \in \mathrm{slitPlane} \iff \mathrm{Re}\,z \ne 0 \lor |\mathrm{Im}\,z| < 1$. -/
theorem one_add_sq_mem_slitPlane_iff (z : ℂ) :
    1 + z ^ 2 ∈ Complex.slitPlane ↔ z.re ≠ 0 ∨ |z.im| < 1 := by
  have hre : (1 + z ^ 2).re = 1 + z.re ^ 2 - z.im ^ 2 := by simp [sq]; ring
  have him : (1 + z ^ 2).im = 2 * z.re * z.im := by simp [sq]; ring
  rw [Complex.mem_slitPlane_iff, hre, him]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hpos | hne
    · exact if hz : z.re = 0 then
        Or.inr (abs_lt.mpr (by rw [hz] at hpos; constructor <;> nlinarith)) else Or.inl hz
    · exact Or.inl fun hz ↦ hne (by simp [hz])
  · rcases h with hz | himlt
    · exact if hi : z.im = 0 then Or.inl (by rw [hi]; nlinarith [sq_nonneg z.re])
        else Or.inr (mul_ne_zero (mul_ne_zero two_ne_zero hz) hi)
    · by_cases h0 : z.re = 0 ∨ z.im = 0
      · left; rcases h0 with hz | hi <;> [rw [hz]; rw [hi]] <;>
          nlinarith [abs_lt.mp himlt, sq_nonneg z.re]
      · push Not at h0; exact Or.inr (mul_ne_zero (mul_ne_zero two_ne_zero h0.1) h0.2)

/-- Complex analyticity of `sqrtOneAddSq` away from $\pm \mathrm{i}[1, \infty)$. -/
theorem analyticOnNhd_sqrtOneAddSq :
    AnalyticOnNhd ℂ sqrtOneAddSq {z : ℂ | z.re ≠ 0 ∨ |z.im| < 1} := by
  rw [sqrtOneAddSq_def]
  exact (analyticOnNhd_const.add (analyticOnNhd_id.pow 2)).cpow analyticOnNhd_const
    fun z hz ↦ (one_add_sq_mem_slitPlane_iff z).mpr hz

/-- Analyticity of `sqrtOneAddSq` on the open right half-plane (first and fourth quadrants). -/
theorem analyticOnNhd_sqrtOneAddSq_re_pos :
    AnalyticOnNhd ℂ sqrtOneAddSq {z : ℂ | 0 < z.re} :=
  analyticOnNhd_sqrtOneAddSq.mono fun _ hz ↦ Or.inl hz.ne'

/-- Restriction of `sqrtOneAddSq` to the real axis. -/
theorem sqrtOneAddSq_ofReal (p : ℝ) :
    sqrtOneAddSq (p : ℂ) = (Real.sqrt (1 + p ^ 2) : ℂ) := by
  rw [sqrtOneAddSq_apply, Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (1 : ℂ) + (p : ℂ) ^ 2 = ((1 + p ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity)]

private lemma tendsto_sqrtOneAddSq_imag_aux {q s : ℝ} (hq : 1 < q) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun eps : ℝ ↦ sqrtOneAddSq ((eps : ℂ) + (s : ℂ) * I * (q : ℂ)))
      (𝓝[>] 0) (𝓝 ((s : ℂ) * I * (Real.sqrt (q ^ 2 - 1) : ℂ))) := by
  let w : ℝ → ℂ := fun eps ↦ 1 + ((eps : ℂ) + (s : ℂ) * I * (q : ℂ)) ^ 2
  let z₀ : ℂ := ((1 - q ^ 2 : ℝ) : ℂ)
  have hz₀_re : z₀.re < 0 := by simp only [z₀, ofReal_re]; nlinarith
  have hw0 : w 0 = z₀ := by
    have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    simp only [w, z₀, ofReal_zero, zero_add, mul_pow, I_sq, hs2]; push_cast; ring
  have hw_im (eps : ℝ) : (w eps).im = 2 * s * eps * q := by simp [w, sq]; ring
  have hw_cont : Tendsto w (𝓝[>] 0) (𝓝 z₀) := hw0 ▸
    ((by fun_prop : Continuous w).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have harg : Tendsto (fun eps : ℝ ↦ arg (w eps)) (𝓝[>] 0) (𝓝 (s * Real.pi)) := by
    rcases hs with rfl | rfl
    · rw [one_mul]; exact (tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hz₀_re
        (ofReal_im _)).comp (tendsto_nhdsWithin_iff.mpr ⟨hw_cont, eventually_of_mem
          self_mem_nhdsWithin fun eps (heps : 0 < eps) ↦ by
            change 0 ≤ (w eps).im; rw [hw_im]; positivity⟩)
    · rw [show (-1 : ℝ) * Real.pi = -Real.pi by ring]
      exact (tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero hz₀_re (ofReal_im _)).comp
        (tendsto_nhdsWithin_iff.mpr ⟨hw_cont, eventually_of_mem self_mem_nhdsWithin
          fun eps (heps : 0 < eps) ↦ by
            change (w eps).im < 0; rw [hw_im]; nlinarith [heps, hq]⟩)
  have hnorm : Tendsto (fun eps : ℝ ↦ ‖w eps‖) (𝓝[>] 0) (𝓝 (q ^ 2 - 1)) := (show ‖w 0‖ = q ^ 2 - 1
      by rw [hw0, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith : 1 - q ^ 2 < 0)]
         ring) ▸ ((by fun_prop : Continuous fun eps : ℝ ↦ ‖w eps‖).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hexp : Tendsto (fun eps : ℝ ↦ exp (log (w eps) * (1 / 2 : ℂ))) (𝓝[>] 0)
      (𝓝 (exp (((Real.log (q ^ 2 - 1) : ℂ) + ((s * Real.pi : ℝ) : ℂ) * I) *
        (1 / 2 : ℂ)))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp
      (((Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuousAt_log (by nlinarith : q ^ 2 - 1 ≠ 0)).tendsto.comp hnorm)).add
        (((Complex.continuous_ofReal.continuousAt (x := s * Real.pi)).tendsto.comp harg).mul
          (tendsto_const_nhds (x := I)))).mul (tendsto_const_nhds (x := (1 / 2 : ℂ))))
  have heq : (fun eps : ℝ ↦ sqrtOneAddSq ((eps : ℂ) + (s : ℂ) * I * (q : ℂ))) =ᶠ[𝓝[>] 0]
      fun eps : ℝ ↦ exp (log (w eps) * (1 / 2 : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    have hw_ne : w eps ≠ 0 := fun h0 ↦ by
      have him0 : (w eps).im = 0 := by rw [h0]; simp
      rw [hw_im] at him0; rcases hs with rfl | rfl <;> nlinarith
    rw [sqrtOneAddSq_apply]; exact Complex.cpow_def_of_ne_zero hw_ne _
  have hlim_val : exp (((Real.log (q ^ 2 - 1) : ℂ) + ((s * Real.pi : ℝ) : ℂ) * I) * (1 / 2 : ℂ)) =
      (s : ℂ) * I * (Real.sqrt (q ^ 2 - 1) : ℂ) := by
    rw [show (((Real.log (q ^ 2 - 1) : ℂ) + ((s * Real.pi : ℝ) : ℂ) * I) * (1 / 2 : ℂ)) =
        ((Real.log (q ^ 2 - 1) * (1 / 2) : ℝ) : ℂ) + (s : ℂ) * ((Real.pi : ℂ) / 2 * I) by
          push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp,
      ← Real.rpow_def_of_pos (by nlinarith : 0 < q ^ 2 - 1), ← Real.sqrt_eq_rpow]
    rcases hs with rfl | rfl
    · rw [ofReal_one, one_mul, one_mul, Complex.exp_pi_div_two_mul_I, mul_comm]
    · simp only [ofReal_neg, ofReal_one, neg_mul, one_mul,
        show -((Real.pi : ℂ) / 2 * I) = -(Real.pi : ℂ) / 2 * I by ring,
        Complex.exp_neg_pi_div_two_mul_I]; ring
  exact (hlim_val ▸ hexp).congr' heq.symm

/-- Upper imaginary branch-cut limit in the first quadrant. -/
theorem tendsto_sqrtOneAddSq_upper_imag {q : ℝ} (hq : 1 < q) :
    Tendsto (fun eps : ℝ ↦ sqrtOneAddSq ((eps : ℂ) + I * (q : ℂ)))
      (𝓝[>] 0) (𝓝 (I * (Real.sqrt (q ^ 2 - 1) : ℂ))) := by
  simpa using tendsto_sqrtOneAddSq_imag_aux hq (Or.inl rfl)

/-- Lower imaginary branch-cut limit in the fourth quadrant. -/
theorem tendsto_sqrtOneAddSq_lower_imag {q : ℝ} (hq : 1 < q) :
    Tendsto (fun eps : ℝ ↦ sqrtOneAddSq ((eps : ℂ) - I * (q : ℂ)))
      (𝓝[>] 0) (𝓝 (-I * (Real.sqrt (q ^ 2 - 1) : ℂ))) := by
  simpa [sub_eq_add_neg, neg_mul] using tendsto_sqrtOneAddSq_imag_aux hq (Or.inr rfl)
end SalpeterHamiltonian

/-! ### Classical Fresnel Limit and Diffusion Erratum (`03:84-100`) -/
section ClassicalLimit
/-- Complex Gaussian Fourier integral for $\mathrm{Re}\,a > 0$. -/
theorem integral_exp_neg_mul_sq_add_I_mul {a : ℂ} (ha : 0 < a.re) (x : ℝ) :
    (∫ p : ℝ, exp (-a * (p : ℂ) ^ 2 + I * (p : ℂ) * (x : ℂ))) =
      ((Real.pi : ℂ) / a) ^ (1 / 2 : ℂ) * exp (-((x : ℂ) ^ 2) / (4 * a)) := by
  have h := integral_cexp_quadratic (b := -a) (c := I * (x : ℂ)) (d := 0) (by simpa using ha)
  rw [show (∫ p : ℝ, exp (-a * (p : ℂ) ^ 2 + I * (p : ℂ) * (x : ℂ))) =
      ∫ p : ℝ, exp (-a * (p : ℂ) ^ 2 + (I * (x : ℂ)) * (p : ℂ) + 0) by
        congr 1 with p; congr 1; ring, h, neg_neg]
  congr 2; rw [mul_pow, I_sq]; ring

private lemma ofReal_mul_cpow_half {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    ((r : ℂ) * z) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * z ^ (1 / 2 : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hz),
    Complex.cpow_def_of_ne_zero hz, show log ((r : ℂ) * z) = (Real.log r : ℂ) + log z by
      rw [Complex.log, Complex.log, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hz), Complex.arg_real_mul z hr]
      push_cast; ring, add_mul, Complex.exp_add,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]

/-- Fresnel limit of the regularized Gaussian propagator as $\varepsilon \to 0^+$. -/
theorem tendsto_fresnel_gaussian_limit {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (x : ℝ) :
    Tendsto (fun eps : ℝ ↦
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ p : ℝ, exp (-(((eps : ℂ) + I * (t : ℂ) / (2 * (m : ℂ))) * (p : ℂ) ^ 2) +
            I * (p : ℂ) * (x : ℂ)))
      (𝓝[>] 0)
      (𝓝 (((m : ℂ) / (2 * (Real.pi : ℂ) * I * (t : ℂ))) ^ (1 / 2 : ℂ) *
        exp (-((m : ℂ) * (x : ℂ) ^ 2) / (2 * I * (t : ℂ))))) := by
  let a : ℝ → ℂ := fun eps ↦ (eps : ℂ) + I * (t : ℂ) / (2 * (m : ℂ))
  let a₀ : ℂ := I * (t : ℂ) / (2 * (m : ℂ))
  let F : ℂ → ℂ := fun z ↦ ((Real.pi : ℂ) / z) ^ (1 / 2 : ℂ) * exp (-((x : ℂ) ^ 2) / (4 * z))
  have ha_tend : Tendsto a (𝓝[>] 0) (𝓝 a₀) := by simpa [a, a₀] using
    ((by fun_prop : Continuous a).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun eps : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * ∫ p : ℝ,
      exp (-(((eps : ℂ) + I * (t : ℂ) / (2 * (m : ℂ))) * (p : ℂ) ^ 2) +
        I * (p : ℂ) * (x : ℂ))) =ᶠ[𝓝[>] 0] fun eps : ℝ ↦
      (1 / (2 * (Real.pi : ℂ))) * F (a eps) := by
    filter_upwards [self_mem_nhdsWithin] with eps (heps : 0 < eps)
    have hre : 0 < (a eps).re := by
      simpa [a, show (I * (t : ℂ) / (2 * (m : ℂ))).re = 0 by
        rw [show I * (t : ℂ) / (2 * (m : ℂ)) = ((t / (2 * m) : ℝ) : ℂ) * I by
          push_cast; ring, mul_I_re, ofReal_im, neg_zero]] using heps
    dsimp only [F]; rw [← integral_exp_neg_mul_sq_add_I_mul hre x]
    congr 1; congr 1 with p; congr 1; ring
  have ha₀_ne : a₀ ≠ 0 := div_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht.ne'))
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hm.ne'))
  have harg1 : (Real.pi : ℂ) / a₀ = ((2 * Real.pi * m / t : ℝ) : ℂ) * (-I) := by
    simp only [a₀]; push_cast; field_simp [ht.ne', hm.ne']; ring_nf; simp [I_sq]
  have hslit : (Real.pi : ℂ) / a₀ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, harg1]; right; simp [Real.pi_ne_zero, hm.ne', ht.ne']
  have hF : ContinuousAt (fun z ↦ (1 / (2 * (Real.pi : ℂ))) * F z) a₀ :=
    continuousAt_const.mul (((continuousAt_const.div continuousAt_id ha₀_ne).cpow
      continuousAt_const hslit).mul ((continuousAt_const.div
      (continuousAt_const.mul continuousAt_id) (mul_ne_zero (by norm_num) ha₀_ne)).cexp))
  have harg2 : (m : ℂ) / (2 * (Real.pi : ℂ) * I * (t : ℂ)) =
      ((m / (2 * Real.pi * t) : ℝ) : ℂ) * (-I) := by
    push_cast; field_simp [Real.pi_ne_zero, ht.ne']; ring_nf; simp [I_sq]
  have hlim_eq : (1 / (2 * (Real.pi : ℂ))) * F a₀ =
      ((m : ℂ) / (2 * (Real.pi : ℂ) * I * (t : ℂ))) ^ (1 / 2 : ℂ) *
        exp (-((m : ℂ) * (x : ℂ) ^ 2) / (2 * I * (t : ℂ))) := by
    have hsqrt_rel : (1 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi * m / t) =
        Real.sqrt (m / (2 * Real.pi * t)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * Real.pi)), ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp [Real.pi_ne_zero, ht.ne']
    dsimp only [F]; rw [harg1, harg2,
      ofReal_mul_cpow_half (by positivity) (neg_ne_zero.mpr I_ne_zero),
      ofReal_mul_cpow_half (by positivity) (neg_ne_zero.mpr I_ne_zero), ← mul_assoc, ← mul_assoc,
      show (1 / (2 * (Real.pi : ℂ))) * (Real.sqrt (2 * Real.pi * m / t) : ℂ) =
        (Real.sqrt (m / (2 * Real.pi * t)) : ℂ) by
          simpa using congrArg ((↑) : ℝ → ℂ) hsqrt_rel,
      show -((x : ℂ) ^ 2) / (4 * a₀) = -((m : ℂ) * (x : ℂ) ^ 2) / (2 * I * (t : ℂ)) by
        simp only [a₀]; field_simp [hm.ne', ht.ne', I_ne_zero]; ring]
  exact (hlim_eq ▸ (hF.tendsto.comp ha_tend)).congr' hev.symm

/-- Fresnel limit of `propagatorReg (schrodingerHamiltonian m) 1` as $\varepsilon \to 0^+$. -/
theorem tendsto_propagatorReg_schrodinger {m t : ℝ} (hm : 0 < m) (ht : 0 < t) (x : ℝ) :
    Tendsto (fun eps : ℝ ↦ propagatorReg (schrodingerHamiltonian m) 1 eps x t)
      (𝓝[>] 0)
      (𝓝 (((m : ℂ) / (2 * (Real.pi : ℂ) * I * (t : ℂ))) ^ (1 / 2 : ℂ) *
        exp (-((m : ℂ) * (x : ℂ) ^ 2) / (2 * I * (t : ℂ))))) := by
  have heq : (fun eps : ℝ ↦ propagatorReg (schrodingerHamiltonian m) 1 eps x t) =
      fun eps : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) * ∫ p : ℝ,
        exp (-(((eps / (2 * m) : ℝ) : ℂ) + I * (t : ℂ) / (2 * (m : ℂ))) * (p : ℂ) ^ 2 +
          I * (p : ℂ) * (x : ℂ)) := by
    ext eps; rw [propagatorReg_apply]; congr 1; congr 1 with p
    rw [schrodingerHamiltonian_apply]; congr 1; push_cast; field_simp [hm.ne']
  have hcomp : Tendsto (fun eps : ℝ ↦ eps / (2 * m)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_of_mem self_mem_nhdsWithin fun _ h ↦ div_pos h (by positivity)⟩
    simpa using ((continuous_id.div_const (2 * m)).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  rw [heq]; exact ((tendsto_fresnel_gaussian_limit hm ht x).comp hcomp).congr fun _ ↦ by
    simp only [Function.comp_def, neg_mul]

/-- Repaired diffusion kernel identity under $t \mapsto -\mathrm{i}t$ and $D = 1/(2m)$. -/
theorem diffusionKernel_repaired_eq {m D t : ℝ} (hm : 0 < m) (hD : D = 1 / (2 * m))
    (ht : 0 < t) (x : ℝ) :
    ((m : ℂ) / (2 * (Real.pi : ℂ) * I * (-I * (t : ℂ)))) ^ (1 / 2 : ℂ) *
        exp (-((m : ℂ) * (x : ℂ) ^ 2) / (2 * I * (-I * (t : ℂ)))) =
      (((1 / Real.sqrt (4 * Real.pi * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)) : ℝ) : ℂ) ∧
    Real.sqrt (m / (2 * Real.pi * t)) * Real.exp (-m * x ^ 2 / (2 * t)) =
      (1 / Real.sqrt (4 * Real.pi * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)) := by
  have hDpos : 0 < D := by rw [hD]; positivity
  have hreal : Real.sqrt (m / (2 * Real.pi * t)) * Real.exp (-m * x ^ 2 / (2 * t)) =
      (1 / Real.sqrt (4 * Real.pi * D * t)) * Real.exp (-x ^ 2 / (4 * D * t)) := by
    rw [show m = 1 / (2 * D) by rw [hD]; field_simp [hm.ne'], one_div,
      show (2 * D)⁻¹ / (2 * Real.pi * t) = (4 * Real.pi * D * t)⁻¹ by
        field_simp [hDpos.ne', Real.pi_ne_zero, ht.ne']; ring,
      show -(2 * D)⁻¹ * x ^ 2 / (2 * t) = -x ^ 2 / (4 * D * t) by
        field_simp [hDpos.ne', ht.ne']; ring, Real.sqrt_inv, one_div]
  refine ⟨?_, hreal⟩
  have hpi : 2 * (Real.pi : ℂ) * I * (-I * (t : ℂ)) = 2 * (Real.pi : ℂ) * (t : ℂ) := by
    ring_nf; simp [I_sq]
  have h2I : 2 * I * (-I * (t : ℂ)) = 2 * (t : ℂ) := by ring_nf; simp [I_sq]
  rw [hpi, h2I, show (m : ℂ) / (2 * (Real.pi : ℂ) * (t : ℂ)) =
      ((m / (2 * Real.pi * t) : ℝ) : ℂ) by push_cast; rfl,
    show -((m : ℂ) * (x : ℂ) ^ 2) / (2 * (t : ℂ)) = ((-m * x ^ 2 / (2 * t) : ℝ) : ℂ) by
      push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity),
    ← Real.sqrt_eq_rpow, ← Complex.ofReal_exp, ← Complex.ofReal_mul, hreal]

/-- Refutation of the diffusion formula missing factors of $4$ in both denominators. -/
theorem propagator_diffusion_erratum :
    ¬ (∀ (m D t x : ℝ), 0 < m → D = 1 / (2 * m) → 0 < t →
        Real.sqrt (m / (2 * Real.pi * t)) * Real.exp (-m * x ^ 2 / (2 * t)) =
          (1 / Real.sqrt (Real.pi * D * t)) * Real.exp (-x ^ 2 / (D * t))) := by
  intro h; have h0 := h (1 / 2) 1 1 0 (by norm_num) (by norm_num) (by norm_num)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [show Real.sqrt ((1 / 2 : ℝ) / (2 * Real.pi * 1)) * Real.exp (-(1 / 2) * (0 : ℝ) ^ 2 /
        (2 * 1)) = 1 / (2 * Real.sqrt Real.pi) by
      rw [show ((1 / 2 : ℝ) / (2 * Real.pi * 1)) = (2 ^ 2 * Real.pi)⁻¹ by ring, Real.sqrt_inv,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num,
    show (1 / Real.sqrt (Real.pi * 1 * 1)) * Real.exp (-(0 : ℝ) ^ 2 / (1 * 1)) =
      1 / Real.sqrt Real.pi by norm_num] at h0
  field_simp [hpi.ne'] at h0; linarith
end ClassicalLimit

/-! ### Appendix B: Scaling Relations and Massless Limit (`appx1`) -/
section ScalingAndMassless
/-- Exact scaling symmetry of the closed-form Salpeter propagator. -/
theorem salpeterPropagator_scaling {lam : ℝ} (hlam : 0 < lam) (m x t : ℝ) :
    salpeterPropagator m (lam * x) (lam * t) =
      (lam : ℂ)⁻¹ * salpeterPropagator (lam * m) x t := by
  have hlamC : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam.ne'
  have hlt {a b : ℝ} : (lam * a) ^ 2 < (lam * b) ^ 2 ↔ a ^ 2 < b ^ 2 := by
    simp only [mul_pow]; exact mul_lt_mul_iff_right₀ (sq_pos_of_pos hlam)
  have hrt (a b : ℝ) : Real.sqrt ((lam * a) ^ 2 - (lam * b) ^ 2) =
      lam * Real.sqrt (a ^ 2 - b ^ 2) := by
    rw [show (lam * a) ^ 2 - (lam * b) ^ 2 = lam ^ 2 * (a ^ 2 - b ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
  by_cases hm : m = 0
  · subst hm; simp only [mul_zero, salpeterPropagator_massless]; push_cast; field_simp [hlamC]
  · have hlm : lam * m ≠ 0 := mul_ne_zero hlam.ne' hm
    by_cases h1 : t ^ 2 < x ^ 2
    · rw [salpeterPropagator_outer hm (hlt.mpr h1), salpeterPropagator_outer hlm h1, hrt,
        mul_left_comm m lam]; push_cast; field_simp [hlamC]
    · by_cases h2 : x ^ 2 < t ^ 2
      · rw [salpeterPropagator_inner hm (hlt.mpr h2), salpeterPropagator_inner hlm h2, hrt,
          mul_left_comm m lam]; push_cast; field_simp [hlamC]
      · rw [salpeterPropagator_def]; dsimp only
        simp only [hm, hlm, h1, h2, hlt, ↓reduceIte, mul_zero]

/-- Exact scaling symmetry of the UV-regularized Salpeter propagator. -/
theorem salpeterPropagatorReg_scaling {lam : ℝ} (hlam : 0 < lam) (m eps x t : ℝ) :
    salpeterPropagatorReg m eps (lam * x) (lam * t) =
      (lam : ℂ)⁻¹ * salpeterPropagatorReg (lam * m) (eps / lam) x t := by
  rw [salpeterPropagatorReg_apply, salpeterPropagatorReg_apply, propagatorReg_apply,
    propagatorReg_apply]; simp only [ofReal_one, div_one]
  have hcomp := Measure.integral_comp_div (fun p : ℝ ↦
    exp (-((eps : ℂ) + I * ((lam * t : ℝ) : ℂ)) * (salpeterHamiltonian m p : ℂ) +
      I * (p : ℂ) * ((lam * x : ℝ) : ℂ))) lam
  rw [Complex.real_smul, abs_of_pos hlam] at hcomp
  have hlamC : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam.ne'
  have h1 := congrArg ((lam : ℂ)⁻¹ * ·) hcomp.symm
  rw [← mul_assoc, inv_mul_cancel₀ hlamC, one_mul] at h1; rw [h1, mul_left_comm]
  congr 2; congr 1 with q
  rw [show salpeterHamiltonian m (q / lam) = lam⁻¹ * salpeterHamiltonian (lam * m) q by
    rw [salpeterHamiltonian_apply, salpeterHamiltonian_apply,
      show m ^ 2 + (q / lam) ^ 2 = lam⁻¹ ^ 2 * ((lam * m) ^ 2 + q ^ 2) by field_simp [hlam.ne'],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hlam).le]; field_simp [hlam.ne']]
  congr 1; push_cast; field_simp [hlamC]

private lemma integral_exp_neg_mul_Ioi {a : ℂ} (ha : 0 < a.re) :
    (∫ p in Ioi (0 : ℝ), exp (-a * (p : ℂ))) = a⁻¹ := by
  have ha0 : a ≠ 0 := ne_of_apply_ne Complex.re ha.ne'
  let F : ℝ → ℂ := fun p ↦ -a⁻¹ * exp (-a * (p : ℂ))
  have hderiv : ∀ p ∈ Ici (0 : ℝ), HasDerivAt F (exp (-a * (p : ℂ))) p := fun p _ ↦ by
    convert ((((hasDerivAt_id p).ofReal_comp).const_mul (-a)).cexp).const_mul (-a⁻¹) using 1 <;>
      [ext y; skip] <;> [simp [F]; (simp; field_simp [ha0])]
  have htend : Tendsto F atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
    (by simpa [mul_zero] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop ha))).const_mul ‖-a⁻¹‖ :
      Tendsto (fun p : ℝ ↦ ‖-a⁻¹‖ * Real.exp (-a.re * p)) atTop (𝓝 0)).congr fun p ↦ by
      simp [F, Complex.norm_exp]
  have hint : IntegrableOn (fun p : ℝ ↦ exp (-a * (p : ℂ))) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).mono'
      (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun p ↦ by simp [Complex.norm_exp])
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]; simp [F]

/-- Exact regularized massless Salpeter propagator. -/
theorem salpeterPropagatorReg_massless_eq {eps : ℝ} (heps : 0 < eps) (x t : ℝ) :
    salpeterPropagatorReg 0 eps x t =
      (1 / (2 * (Real.pi : ℂ))) *
        (I / ((x : ℂ) - (t : ℂ) + I * (eps : ℂ)) -
          I / ((x : ℂ) + (t : ℂ) - I * (eps : ℂ))) := by
  rw [salpeterPropagatorReg_apply, propagatorReg_eq_add_pm (salpeterHamiltonian_even 0)
    zero_lt_one eps x t (continuous_salpeterHamiltonian 0).aestronglyMeasurable
    (by simpa using integrable_exp_neg_mul_salpeterHamiltonian heps 0),
    propagatorPMReg_apply, propagatorPMReg_apply, ← mul_add]
  simp only [ofReal_one, ofReal_neg, div_one]; congr 1
  have hpm (sgn : ℝ) : (∫ p in Ioi (0 : ℝ),
      exp (-((eps : ℂ) + I * (t : ℂ)) * (salpeterHamiltonian 0 p : ℂ) +
        (sgn : ℂ) * I * (p : ℂ) * (x : ℂ))) =
      ((eps : ℂ) + I * ((t - sgn * x : ℝ) : ℂ))⁻¹ := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun p (hp : 0 < p) ↦ ?_).trans
      (integral_exp_neg_mul_Ioi (by simpa using heps))
    rw [show salpeterHamiltonian 0 p = p by simp [salpeterHamiltonian_apply, Real.sqrt_sq hp.le]]
    congr 1; push_cast; ring
  have h1 := hpm 1; have h2 := hpm (-1); simp only [ofReal_one, ofReal_neg] at h1 h2
  rw [h1, h2]; simp only [one_mul, neg_mul, sub_neg_eq_add]
  rw [show (x : ℂ) - (t : ℂ) + I * (eps : ℂ) = I * ((eps : ℂ) + I * ((t - x : ℝ) : ℂ)) by
      push_cast; simp only [mul_add, ← mul_assoc, I_mul_I]; ring,
    show (x : ℂ) + (t : ℂ) - I * (eps : ℂ) = -I * ((eps : ℂ) + I * ((t + x : ℝ) : ℂ)) by
      push_cast; simp only [mul_add, neg_mul, ← mul_assoc, I_mul_I]; ring,
    div_mul_eq_div_div, div_self I_ne_zero, one_div, div_mul_eq_div_div,
    show I / -I = -1 by field_simp [I_ne_zero], neg_div, sub_neg_eq_add, one_div]

/-- Limit of the regularized massless propagator off the light cone $x^2 \ne t^2$. -/
theorem tendsto_salpeterPropagatorReg_massless {x t : ℝ} (hxt : x ^ 2 ≠ t ^ 2) :
    Tendsto (fun eps : ℝ ↦ salpeterPropagatorReg 0 eps x t)
      (𝓝[>] 0) (𝓝 (salpeterPropagator 0 x t)) := by
  let f : ℝ → ℂ := fun eps ↦ (1 / (2 * (Real.pi : ℂ))) *
    (I / ((x : ℂ) - (t : ℂ) + I * (eps : ℂ)) - I / ((x : ℂ) + (t : ℂ) - I * (eps : ℂ)))
  have hev : (fun eps : ℝ ↦ salpeterPropagatorReg 0 eps x t) =ᶠ[𝓝[>] 0] f :=
    eventually_of_mem self_mem_nhdsWithin fun _ heps ↦ salpeterPropagatorReg_massless_eq heps x t
  have hsub : (x : ℂ) - (t : ℂ) ≠ 0 := fun h ↦ hxt (by rw [ofReal_inj.mp (sub_eq_zero.mp h)])
  have hadd : (x : ℂ) + (t : ℂ) ≠ 0 := fun h ↦ by
    have hx : (x : ℂ) = ((-t : ℝ) : ℂ) := by simpa [ofReal_neg] using eq_neg_of_add_eq_zero_left h
    exact hxt (by rw [ofReal_inj.mp hx, neg_sq])
  have hcont : ContinuousAt f 0 :=
    continuousAt_const.mul ((continuousAt_const.div (continuousAt_const.add
      (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)) (by simpa using hsub)).sub
      (continuousAt_const.div (continuousAt_const.sub
        (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)) (by simpa using hadd)))
  have hval : f 0 = salpeterPropagator 0 x t := by
    dsimp only [f]; rw [salpeterPropagator_massless]; simp only [ofReal_zero, mul_zero, add_zero,
      sub_zero]
    have hden : (x : ℂ) ^ 2 - (t : ℂ) ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero hadd hsub
    field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, hsub, hadd, hden]; ring
  exact (hval ▸ (hcont.tendsto.mono_left nhdsWithin_le_nhds)).congr' hev.symm

/-- Refutation of the `1/(2\pi)` prefactor in the half-line cosine representation (`1/\pi`),
matching `appx1:4` under UV regularization $t \mapsto t - \mathrm{i}\varepsilon$ without
double-counting $\mathrm{e}^{\mathrm{i}mt}$. -/
theorem salpeterPropagatorReg_appx1_erratum :
    ¬ (∀ (m eps x t : ℝ), 0 < m → 0 < eps →
        (1 / (2 * (Real.pi : ℂ))) * exp (((eps : ℂ) + I * (t : ℂ)) * (m : ℂ)) *
          ∫ p in Ioi (0 : ℝ),
            exp (-(((eps : ℂ) + I * (t : ℂ)) * (Real.sqrt (m ^ 2 + p ^ 2) : ℂ))) *
              ((Real.cos (p * x) : ℝ) : ℂ) =
          salpeterPropagatorReg m eps x t) := by
  intro h; have h1 := h 1 1 0 0 zero_lt_one zero_lt_one
  rw [salpeterPropagatorReg_apply, propagatorReg_eq_cos (salpeterHamiltonian_even 1) zero_lt_one 1
    0 0 (continuous_salpeterHamiltonian 1).aestronglyMeasurable
    (by simpa using integrable_exp_neg_mul_salpeterHamiltonian zero_lt_one 1)] at h1
  simp only [ofReal_one, ofReal_zero, mul_zero, add_zero, one_mul, Real.cos_zero,
    neg_mul, div_one, mul_one] at h1
  let I_val : ℝ := ∫ p in Ioi (0 : ℝ), Real.exp (-salpeterHamiltonian 1 p)
  have hI_int : IntegrableOn (fun p : ℝ ↦ Real.exp (-salpeterHamiltonian 1 p)) (Ioi 0) :=
    (integrable_exp_neg_mul_salpeterHamiltonian zero_lt_one 1).integrableOn.congr_fun
      (fun p _ ↦ by simp) measurableSet_Ioi
  have hI_pos : 0 < I_val := by
    have hle : ∫ _ in Ioc (0 : ℝ) 1, Real.exp (-Real.sqrt 2) ≤ I_val :=
      (setIntegral_mono_on (integrableOn_const (by simp)) (hI_int.mono_set Ioc_subset_Ioi_self)
        measurableSet_Ioc fun p hp ↦ by
          rw [Real.exp_le_exp, neg_le_neg_iff, salpeterHamiltonian_apply]
          linarith [Real.sqrt_le_sqrt (by nlinarith [hp.1, hp.2] : 1 ^ 2 + p ^ 2 ≤ 2)]).trans
        (setIntegral_mono_set hI_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          Ioc_subset_Ioi_self.eventuallySubset)
    linarith [hle, show (0 : ℝ) < ∫ _ in Ioc (0 : ℝ) 1, Real.exp (-Real.sqrt 2) by
      simp [Real.exp_pos]]
  have hI_eq : exp (1 : ℂ) * ∫ p in Ioi (0 : ℝ),
      exp (-(Real.sqrt (1 ^ 2 + p ^ 2) : ℂ)) = (I_val : ℂ) := by
    rw [← integral_const_mul]
    have hcongr : (∫ p in Ioi (0 : ℝ), exp (1 : ℂ) * exp (-(Real.sqrt (1 ^ 2 + p ^ 2) : ℂ))) =
        ∫ p in Ioi (0 : ℝ), ((Real.exp (-salpeterHamiltonian 1 p) : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ by
        rw [← Complex.exp_add, salpeterHamiltonian_apply, Complex.ofReal_exp, Complex.ofReal_neg,
          Complex.ofReal_sub, Complex.ofReal_one]; ring_nf
    have hof := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi 0))
      (f := fun p : ℝ ↦ Real.exp (-salpeterHamiltonian 1 p))
    simp only [RCLike.ofReal_eq_complex_ofReal] at hof
    exact hcongr.trans hof
  have hI_eq_rhs : (∫ p in Ioi (0 : ℝ), exp (-(salpeterHamiltonian 1 p : ℂ))) = (I_val : ℂ) := by
    have hof := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi 0))
      (f := fun p : ℝ ↦ Real.exp (-salpeterHamiltonian 1 p))
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_exp, Complex.ofReal_neg] at hof
    exact hof
  rw [mul_assoc, hI_eq, hI_eq_rhs] at h1
  have hcoeff := mul_right_cancel₀ (ofReal_ne_zero.mpr hI_pos.ne') h1
  field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero] at hcoeff; norm_num at hcoeff
end ScalingAndMassless

/-! ### Initial Harmonic Wave Packet (`03:296-300`, `eq:wave_initial`) -/

section InitialWavePacket
/-- Continuity of the harmonic initial wave packet on $\mathbb{R}$ for $\delta > 0$. -/
theorem continuous_harmonicInitialWave {delta : ℝ} (hd : 0 < delta) :
    Continuous (harmonicInitialWave delta) := by
  rw [show harmonicInitialWave delta = fun x : ℝ ↦ if |x| < delta / 2 then
    ((Real.sqrt (2 / delta) * Real.cos (Real.pi * x / delta) : ℝ) : ℂ) else 0 by
      ext x; exact harmonicInitialWave_apply delta x]
  refine Continuous.if (fun a ha ↦ ?_) (by fun_prop) continuous_const
  rw [show {x : ℝ | |x| < delta / 2} = Ioo (-(delta / 2)) (delta / 2) by ext x; simp [abs_lt],
    frontier_Ioo (by linarith)] at ha
  rcases ha with rfl | rfl
  · rw [show Real.pi * -(delta / 2) / delta = -(Real.pi / 2) by field_simp [hd.ne'],
      Real.cos_neg, Real.cos_pi_div_two]; simp
  · rw [show Real.pi * (delta / 2) / delta = Real.pi / 2 by field_simp [hd.ne'],
      Real.cos_pi_div_two]; simp

/-- Vanishing of `harmonicInitialWave delta` outside `(-delta/2, delta/2)`. -/
theorem harmonicInitialWave_eq_zero_of_le {delta x : ℝ} (hx : delta / 2 ≤ |x|) :
    harmonicInitialWave delta x = 0 :=
  (harmonicInitialWave_apply delta x).trans
    (ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt.mpr hx hlt))

/-- Support containment of `harmonicInitialWave delta` inside `(-delta/2, delta/2)`. -/
theorem harmonicInitialWave_support (delta : ℝ) :
    Function.support (harmonicInitialWave delta) ⊆ Ioo (-(delta / 2)) (delta / 2) := by
  intro x hx; rw [Function.mem_support] at hx
  have hlt : |x| < delta / 2 := not_le.mp fun hle ↦ hx (harmonicInitialWave_eq_zero_of_le hle)
  simpa [abs_lt] using hlt

/-- $L^2$-normalization $\int |\psi_0(x)|^2\,\mathrm{d}x = 1$ for $\delta > 0$. -/
theorem integral_norm_sq_harmonicInitialWave {delta : ℝ} (hd : 0 < delta) :
    (∫ x : ℝ, ‖harmonicInitialWave delta x‖ ^ 2) = 1 := by
  have hfun : (fun x : ℝ ↦ ‖harmonicInitialWave delta x‖ ^ 2) =
      (Ioo (-(delta / 2)) (delta / 2)).indicator
        (fun x : ℝ ↦ (2 / delta) * (Real.cos (Real.pi * x / delta)) ^ 2) := by
    ext x; rw [harmonicInitialWave_apply, Set.indicator_apply]
    by_cases h1 : |x| < delta / 2
    · have h2 : x ∈ Ioo (-(delta / 2)) (delta / 2) := by simpa [abs_lt] using h1
      simp only [h1, h2, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ 2 / delta)]
    · have h2 : x ∉ Ioo (-(delta / 2)) (delta / 2) := by simpa [abs_lt] using h1
      simp [h1, h2]
  rw [hfun, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  let a : ℝ := Real.pi / delta; have ha : a ≠ 0 := div_ne_zero Real.pi_ne_zero hd.ne'
  let F : ℝ → ℝ := fun x ↦ (2 / delta) * (x / 2 + Real.sin (2 * a * x) / (4 * a))
  have hderiv : ∀ x ∈ uIcc (-(delta / 2)) (delta / 2),
      HasDerivAt F ((2 / delta) * (Real.cos (Real.pi * x / delta)) ^ 2) x := fun x _ ↦ by
    refine (((((hasDerivAt_id x).div_const 2).add
      ((((hasDerivAt_id x).const_mul (2 * a)).sin).div_const (4 * a)))).const_mul
        (2 / delta)).congr_deriv ?_
    rw [id_eq, mul_one, show 2 * a * x = 2 * (Real.pi * x / delta) by simp only [a]; ring,
      Real.cos_two_mul]; field_simp [ha]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [F, show 2 * a * (delta / 2) = Real.pi by simp only [a]; field_simp [hd.ne'],
    show 2 * a * (-(delta / 2)) = -Real.pi by simp only [a]; field_simp [hd.ne'],
    Real.sin_pi, Real.sin_neg, neg_zero, zero_div, add_zero]
  field_simp [hd.ne']; ring
end InitialWavePacket

end Papers.arxiv_2407_00096

end
