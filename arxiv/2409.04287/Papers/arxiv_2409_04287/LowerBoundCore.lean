module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Duong, Tuan Anh Dao, "Sharp
   higher-order $L^2$-asymptotic expansion of solutions to \sigma-evolution equations with
   different damping types", arXiv:2409.04287, https://arxiv.org/abs/2409.04287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04287.UpperEstimates

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Physical-Space Solution Bridge and Lower-Bound Asymptotics Toolkit

This module provides the physical-space inverse-Fourier solution carrier (`solPhysical`), the
Fourier-space ODE verification (`solFourier_solves_ode`), Plancherel $L^2$ norm identities, and
reusable $L^2$ scaling and $L^1$-concentration (`IsLittleO`) tools shared by the sharp lower
bounds of Theorems 2.1 and 2.2 under standard Lean axioms.

## Main declarations

* `memLp_solFourier`, `solPhysical`, `memLp_solPhysical`, `fourier_solPhysical_ae`,
  `eLpNorm_fourierInv_toLp_eq`, `eLpNorm_fourier_toLp_eq`: $L^2$ membership of `solFourier`,
  physical-space inverse-Fourier solution `solPhysical`, and Plancherel norm preservation.
* `solFourier_solves_ode`: verification that `solFourier` satisfies the damped $\sigma$-evolution
  ODE in Fourier space with the prescribed initial data.
* `isLittleO_rpow_of_lt`, `isLittleO_one_add_rpow_of_lt`: asymptotic small-$o$ comparisons for
  decaying power laws.
* `memLp_radialPolyExp_mul_fourier`, `isLittleO_radialPolyExp_mul_fourier`: $L^2$ membership and
  $o(t^{-\gamma})$ decay of radial polynomial-exponential multipliers acting on $L^1 \cap L^2$
  Fourier transforms.
* `memLp_and_bound_sum_mixedPartial`, `isLittleO_sum_mixedPartial_mul_fourier`,
  `isLittleO_sum_mixedPartial_sub_integral`: $L^2$ bounds and `lemma2_8_fourier_isLittleO`
  concentration estimates for finite antidiagonal sums of origin derivatives.
* `eventually_lower_of_sub_isLittleO`: strict positive leading-order $t^{-\gamma}$ lower bound
  and absorption of $o(t^{-\gamma})$ error terms for sufficiently large time $t \ge T_0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04287v2`), Section 3.1
(`Main.Eq.1_Fourier`) and Section 3.4 (the $J_1 - J_2 - J_3 - J_4$ decomposition,
Young $L^2 \cdot L^\infty$, `lemma2.8`, and leading-term scaling arguments in the proofs
of `LowerEs2.1` and `LowerEs2.2`), formalized under standard Lean axioms.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_04287

public section

noncomputable section

open Asymptotics BesselPotentialSpace Filter FourierTransform MeasureTheory
open scoped BesselPotentialSpace ENNReal

/-! ### Physical-Space Solution Carrier, Plancherel Bridge, and Fourier-Space ODE -/

private lemma ae_ne_zero_lc {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
    simp at h0⟩
  rw [ae_iff]
  have hbot : {a : EuclideanSpace ℝ (Fin n) | ¬a ≠ 0} =
      ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Set _) := by
    ext x; simp
  rw [hbot]
  exact Measure.addHaar_submodule volume ⊥ bot_ne_top

private lemma hasDerivAt_exp_mul_lc (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)

private lemma hasDerivAt_cos_mul_lc (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)

private lemma hasDerivAt_sin_mul_lc (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t := by
  simpa [Function.comp_def, mul_comm] using
    (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id t).const_mul ω)

private lemma differentiable_kernel01_time (σ σ₁ σ₂ r : ℝ) :
    Differentiable ℝ (fun t ↦ targetKernelHat0 σ σ₁ σ₂ t r) ∧
      Differentiable ℝ (fun t ↦ deriv (fun s ↦ targetKernelHat0 σ σ₁ σ₂ s r) t) := by
  by_cases hpos : 0 < charDisc σ σ₁ σ₂ r
  · set A := dampSum σ₁ σ₂ r
    set g := Real.sqrt (charDisc σ σ₁ σ₂ r)
    set l₁ := (-A + g) / 2
    set l₂ := (-A - g) / 2
    have hfn : (fun t ↦ targetKernelHat0 σ σ₁ σ₂ t r) =
        fun t ↦ (l₁ * Real.exp (l₂ * t) - l₂ * Real.exp (l₁ * t)) / g := by
      funext t; rw [targetKernelHat0_def]; split_ifs; rfl
    rw [hfn]
    have hdrv : (fun t ↦ deriv (fun s ↦ (l₁ * Real.exp (l₂ * s) - l₂ * Real.exp (l₁ * s)) / g)
        t) = fun t ↦ (l₁ * l₂ * Real.exp (l₂ * t) - l₂ * l₁ * Real.exp (l₁ * t)) / g := by
      funext t
      convert (((hasDerivAt_exp_mul_lc l₂ t).const_mul l₁).sub
        ((hasDerivAt_exp_mul_lc l₁ t).const_mul l₂)).div_const g |>.deriv using 1
      ring
    rw [hdrv]
    exact ⟨by fun_prop, by fun_prop⟩
  · by_cases hneg : charDisc σ σ₁ σ₂ r < 0
    · set γ := dampSum σ₁ σ₂ r / 2
      set ω := Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2
      have hfn : (fun t ↦ targetKernelHat0 σ σ₁ σ₂ t r) =
          fun t ↦ Real.exp (-γ * t) * (Real.cos (ω * t) + γ / ω * Real.sin (ω * t)) := by
        funext t; rw [targetKernelHat0_def]; split_ifs; rfl
      rw [hfn]
      have hdrv : (fun t ↦ deriv (fun s ↦
          Real.exp (-γ * s) * (Real.cos (ω * s) + γ / ω * Real.sin (ω * s))) t) =
          fun t ↦ (-γ * Real.exp (-γ * t)) * (Real.cos (ω * t) + γ / ω * Real.sin (ω * t)) +
            Real.exp (-γ * t) * (-ω * Real.sin (ω * t) + γ / ω * (ω * Real.cos (ω * t))) := by
        funext t
        exact ((hasDerivAt_exp_mul_lc (-γ) t).mul
          ((hasDerivAt_cos_mul_lc ω t).add
            ((hasDerivAt_sin_mul_lc ω t).const_mul (γ / ω)))).deriv
      rw [hdrv]
      exact ⟨by fun_prop, by fun_prop⟩
    · set γ := dampSum σ₁ σ₂ r / 2
      have hfn : (fun t ↦ targetKernelHat0 σ σ₁ σ₂ t r) =
          fun t ↦ Real.exp (-γ * t) * (1 + γ * t) := by
        funext t; rw [targetKernelHat0_def]; split_ifs; rfl
      rw [hfn]
      have hdrv : (fun t ↦ deriv (fun s ↦ Real.exp (-γ * s) * (1 + γ * s)) t) =
          fun t ↦ (-γ * Real.exp (-γ * t)) * (1 + γ * t) + Real.exp (-γ * t) * γ := by
        funext t
        have hl : HasDerivAt (fun s ↦ 1 + γ * s) γ t := by
          simpa using ((hasDerivAt_id t).const_mul γ).const_add 1
        exact ((hasDerivAt_exp_mul_lc (-γ) t).mul hl).deriv
      rw [hdrv]
      exact ⟨by fun_prop, by fun_prop⟩

private lemma differentiable_kernel1_time (σ σ₁ σ₂ r : ℝ) :
    Differentiable ℝ (fun t ↦ targetKernelHat1 σ σ₁ σ₂ t r) ∧
      Differentiable ℝ (fun t ↦ deriv (fun s ↦ targetKernelHat1 σ σ₁ σ₂ s r) t) := by
  by_cases hpos : 0 < charDisc σ σ₁ σ₂ r
  · set A := dampSum σ₁ σ₂ r
    set g := Real.sqrt (charDisc σ σ₁ σ₂ r)
    set l₁ := (-A + g) / 2
    set l₂ := (-A - g) / 2
    have hfn : (fun t ↦ targetKernelHat1 σ σ₁ σ₂ t r) =
        fun t ↦ (Real.exp (l₁ * t) - Real.exp (l₂ * t)) / g := by
      funext t; rw [targetKernelHat1_def]; split_ifs; rfl
    rw [hfn]
    have hdrv : (fun t ↦ deriv (fun s ↦ (Real.exp (l₁ * s) - Real.exp (l₂ * s)) / g) t) =
        fun t ↦ (l₁ * Real.exp (l₁ * t) - l₂ * Real.exp (l₂ * t)) / g := by
      funext t
      exact (((hasDerivAt_exp_mul_lc l₁ t).sub (hasDerivAt_exp_mul_lc l₂ t)).div_const g).deriv
    rw [hdrv]
    exact ⟨by fun_prop, by fun_prop⟩
  · by_cases hneg : charDisc σ σ₁ σ₂ r < 0
    · set γ := dampSum σ₁ σ₂ r / 2
      set ω := Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2
      have hfn : (fun t ↦ targetKernelHat1 σ σ₁ σ₂ t r) =
          fun t ↦ Real.exp (-γ * t) * (Real.sin (ω * t) / ω) := by
        funext t; rw [targetKernelHat1_def]; split_ifs; rfl
      rw [hfn]
      have hdrv : (fun t ↦ deriv (fun s ↦ Real.exp (-γ * s) * (Real.sin (ω * s) / ω)) t) =
          fun t ↦ (-γ * Real.exp (-γ * t)) * (Real.sin (ω * t) / ω) +
            Real.exp (-γ * t) * ((ω * Real.cos (ω * t)) / ω) := by
        funext t
        exact ((hasDerivAt_exp_mul_lc (-γ) t).mul
          ((hasDerivAt_sin_mul_lc ω t).div_const ω)).deriv
      rw [hdrv]
      exact ⟨by fun_prop, by fun_prop⟩
    · set γ := dampSum σ₁ σ₂ r / 2
      have hfn : (fun t ↦ targetKernelHat1 σ σ₁ σ₂ t r) =
          fun t ↦ t * Real.exp (-γ * t) := by
        funext t; rw [targetKernelHat1_def]; split_ifs; rfl
      rw [hfn]
      have hdrv : (fun t ↦ deriv (fun s ↦ s * Real.exp (-γ * s)) t) =
          fun t ↦ 1 * Real.exp (-γ * t) + t * (-γ * Real.exp (-γ * t)) := by
        funext t
        exact ((hasDerivAt_id t).mul (hasDerivAt_exp_mul_lc (-γ) t)).deriv
      rw [hdrv]
      exact ⟨by fun_prop, by fun_prop⟩

/-- `solFourier` satisfies the Fourier-space damped $\sigma$-evolution Cauchy problem
$\partial_t^2 \widehat{u} + (\|\xi\|^{2\sigma_1} + \|\xi\|^{2\sigma_2})\partial_t \widehat{u} +
\|\xi\|^{2\sigma} \widehat{u} = 0$ with $\widehat{u}(0,\xi) = \widehat{u_0}(\xi)$ and
$\partial_t \widehat{u}(0,\xi) = \widehat{u_1}(\xi)$ for every frequency $\xi$. -/
theorem solFourier_solves_ode {n : ℕ} (σ σ₁ σ₂ : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    solFourier σ σ₁ σ₂ hs u₀ u₁ 0 ξ =
      ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) ∧
    deriv (fun t ↦ solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ) 0 =
      ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) ∧
    ∀ t : ℝ,
      deriv (deriv (fun τ ↦ solFourier σ σ₁ σ₂ hs u₀ u₁ τ ξ)) t +
        (dampSum σ₁ σ₂ ‖ξ‖ : ℂ) * deriv (fun τ ↦ solFourier σ σ₁ σ₂ hs u₀ u₁ τ ξ) t +
        ((‖ξ‖ ^ (2 * σ) : ℝ) : ℂ) * solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let c₀ : ℂ := ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp : Lp ℂ 2 (volume : Measure E)) ξ)
  let c₁ : ℂ := ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
    Lp ℂ 2 (volume : Measure E)) ξ)
  let k0 : ℝ → ℝ := fun t ↦ targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖
  let k1 : ℝ → ℝ := fun t ↦ targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖
  obtain ⟨hk0_0, hk0_d0, hk0_ode⟩ := targetKernelHat0_solves_ode σ σ₁ σ₂ ‖ξ‖
  obtain ⟨hk1_0, hk1_d0, hk1_ode⟩ := targetKernelHat1_solves_ode σ σ₁ σ₂ ‖ξ‖
  obtain ⟨hd0, hdd0⟩ := differentiable_kernel01_time σ σ₁ σ₂ ‖ξ‖
  obtain ⟨hd1, hdd1⟩ := differentiable_kernel1_time σ σ₁ σ₂ ‖ξ‖
  have hfn : (fun t ↦ solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ) =
      fun t ↦ (k0 t : ℂ) * c₀ + (k1 t : ℂ) * c₁ := by
    funext t; exact solFourier_def σ σ₁ σ₂ hs u₀ u₁ t ξ
  have hdrv1 : ∀ t : ℝ, deriv (fun τ ↦ solFourier σ σ₁ σ₂ hs u₀ u₁ τ ξ) t =
      ((deriv k0 t : ℝ) : ℂ) * c₀ + ((deriv k1 t : ℝ) : ℂ) * c₁ := by
    intro t
    rw [hfn]
    have h0 : HasDerivAt (fun τ ↦ (k0 τ : ℂ)) ((deriv k0 t : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd0 t).hasDerivAt
    have h1 : HasDerivAt (fun τ ↦ (k1 τ : ℂ)) ((deriv k1 t : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd1 t).hasDerivAt
    exact ((h0.mul_const c₀).add (h1.mul_const c₁)).deriv
  have hdrv2 : ∀ t : ℝ, deriv (deriv (fun τ ↦ solFourier σ σ₁ σ₂ hs u₀ u₁ τ ξ)) t =
      ((deriv (deriv k0) t : ℝ) : ℂ) * c₀ + ((deriv (deriv k1) t : ℝ) : ℂ) * c₁ := by
    intro t
    have hdrv1_fn : deriv (fun τ ↦ solFourier σ σ₁ σ₂ hs u₀ u₁ τ ξ) =
        fun τ ↦ ((deriv k0 τ : ℝ) : ℂ) * c₀ + ((deriv k1 τ : ℝ) : ℂ) * c₁ :=
      funext hdrv1
    rw [hdrv1_fn]
    have h0 : HasDerivAt (fun τ ↦ ((deriv k0 τ : ℝ) : ℂ)) ((deriv (deriv k0) t : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hdd0 t).hasDerivAt
    have h1 : HasDerivAt (fun τ ↦ ((deriv k1 τ : ℝ) : ℂ)) ((deriv (deriv k1) t : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hdd1 t).hasDerivAt
    exact ((h0.mul_const c₀).add (h1.mul_const c₁)).deriv
  refine ⟨?_, ?_, fun t ↦ ?_⟩
  · rw [solFourier_def]
    rw [hk0_0, hk1_0, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero]
  · rw [hdrv1 0]
    dsimp only [k0, k1]
    rw [hk0_d0, hk1_d0, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, zero_add]
  · rw [hdrv2 t, hdrv1 t, solFourier_def]
    dsimp only [k0, k1]
    have h0 := congr_arg Complex.ofReal (hk0_ode t)
    have h1 := congr_arg Complex.ofReal (hk1_ode t)
    push_cast at h0 h1
    change ((deriv (deriv (fun s ↦ targetKernelHat0 σ σ₁ σ₂ s ‖ξ‖)) t : ℝ) : ℂ) * c₀ +
        ((deriv (deriv (fun s ↦ targetKernelHat1 σ σ₁ σ₂ s ‖ξ‖)) t : ℝ) : ℂ) * c₁ +
        (dampSum σ₁ σ₂ ‖ξ‖ : ℂ) *
          (((deriv (fun s ↦ targetKernelHat0 σ σ₁ σ₂ s ‖ξ‖) t : ℝ) : ℂ) * c₀ +
           ((deriv (fun s ↦ targetKernelHat1 σ σ₁ σ₂ s ‖ξ‖) t : ℝ) : ℂ) * c₁) +
        ((‖ξ‖ ^ (2 * σ) : ℝ) : ℂ) *
          ((targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * c₀ +
           (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * c₁) = 0
    linear_combination c₀ * h0 + c₁ * h1

/-- Plancherel $L^2$ norm identity for the unitary inverse Fourier transform `𝓕⁻` on
$L^2(\mathbb{R}^n)$. -/
theorem eLpNorm_fourierInv_toLp_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 volume) :
    (eLpNorm ((𝓕⁻ (hf.toLp f) :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℂ) 2 volume).toReal =
      (eLpNorm f 2 volume).toReal := by
  have hnorm :
      ‖(𝓕⁻ (hf.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))‖ =
        ‖hf.toLp f‖ :=
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).symm.norm_map (hf.toLp f)
  rw [Lp.norm_def, Lp.norm_toLp] at hnorm
  exact hnorm

/-- Plancherel $L^2$ norm identity for the unitary Fourier transform `𝓕` on
$L^2(\mathbb{R}^n)$. -/
theorem eLpNorm_fourier_toLp_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 volume) :
    (eLpNorm ((𝓕 (hf.toLp f) :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℂ) 2 volume).toReal =
      (eLpNorm f 2 volume).toReal := by
  have hnorm :
      ‖(𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))‖ =
        ‖hf.toLp f‖ :=
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin n)) ℂ).norm_map (hf.toLp f)
  rw [Lp.norm_def, Lp.norm_toLp] at hnorm
  exact hnorm

/-- Square-integrability ($L^2$ membership) of `solFourier σ σ₁ σ₂ hs u₀ u₁ t` for
$0 \le \sigma_1 < \sigma / 2 < \sigma_2 \le \sigma$, $n > 4\sigma_1$, $s \ge 0$, and $t \ge 1$. -/
theorem memLp_solFourier {n : ℕ} {σ σ₁ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (hn : 4 * σ₁ < (n : ℝ)) (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (hi₁ : Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    {t : ℝ} (ht : 1 ≤ t) :
    MemLp (solFourier σ σ₁ σ₂ hs u₀ u₁ t) 2 volume := by
  have hn1 : 1 ≤ n := by
    by_contra hlt; push Not at hlt
    have hn0 : n = 0 := by omega
    subst hn0; norm_num at hn; linarith
  let E := EuclideanSpace ℝ (Fin n)
  let fu₀ : Lp ℂ 2 (volume : Measure E) := 𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp
  let fu₁ : Lp ℂ 2 (volume : Measure E) :=
    𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp
  have hm_k0 : Measurable (fun ξ : E ↦ (targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_targetKernelHat0 σ σ₁ σ₂ t).comp continuous_norm.measurable)
  have hm_k1 : Measurable (fun ξ : E ↦ (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_targetKernelHat1 σ σ₁ σ₂ t).comp continuous_norm.measurable)
  have hm_chiL : Measurable (fun ξ : E ↦ (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_cutoffLow_norm σ σ₁ σ₂)
  have hm_chiH : Measurable (fun ξ : E ↦ (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_cutoffHigh_norm σ σ₁ σ₂)
  obtain ⟨c0H, hc0H, C0H, _, h0H⟩ := targetKernelHat0_high_bound hσ hσ₁ hσ₁' hσ₂ hσ₂'
  obtain ⟨c1H, hc1H, C1H, _, h1H⟩ := rpow_mul_targetKernelHat1_high_bound hσ hσ₁ hσ₁' hσ₂ hσ₂'
  obtain ⟨c0L, hc0L, C0L, hC0L, h0L⟩ := targetKernelHat0_sub_profileA0_low hσ₁ hσ₁' hσ₂ hσ₂' 0
  obtain ⟨c1L, hc1L, C1L, hC1L, h1L⟩ := targetKernelHat1_sub_profileA1_low hσ₁ hσ₁' hσ₂ hσ₂' 0
  have h0_mem : MemLp (fun ξ : E ↦ (targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * fu₀ ξ) 2 volume := by
    let B0 : ℝ := max C0H (2 * C0L)
    have hB0 : 0 ≤ B0 := le_trans (by positivity : (0 : ℝ) ≤ C0H) (le_max_left _ _)
    refine ((Lp.memLp fu₀).const_smul (B0 : ℂ)).mono
      (hm_k0.aestronglyMeasurable.mul (Lp.aestronglyMeasurable fu₀)) ?_
    filter_upwards [ae_ne_zero_lc hn1] with ξ hξ
    have hr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hle : |targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖| ≤ B0 := by
      by_cases hhi : epsStar σ σ₁ σ₂ / 2 ≤ ‖ξ‖
      · have hexp_le : Real.exp (-c0H * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        calc |targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖|
            ≤ C0H * Real.exp (-c0H * t) := h0H t ht ‖ξ‖ hhi
          _ ≤ C0H * 1 := by gcongr
          _ = C0H := mul_one _
          _ ≤ B0 := le_max_left _ _
      · push Not at hhi
        have hmem : ‖ξ‖ ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂) :=
          ⟨hr_pos, hhi.le.trans (by linarith [epsStar_pos σ σ₁ σ₂])⟩
        have hbd := h0L ‖ξ‖ hmem t (by linarith)
        simp only [asympProfileA0_zero, sub_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero,
          Real.rpow_zero, mul_one] at hbd
        have hr_le1 : ‖ξ‖ ≤ 1 := hmem.2.trans (epsStar_le_one σ σ₁ σ₂)
        have hpow_le : ‖ξ‖ ^ (2 * (σ - 2 * σ₁)) ≤ 1 :=
          Real.rpow_le_one hr_pos.le hr_le1 (by linarith)
        have he1 : Real.exp (-c0L * ‖ξ‖ ^ (2 * σ₁) * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ c0L * ‖ξ‖ ^ (2 * σ₁) * t := by positivity
            linarith)
        have he2 : Real.exp (-c0L * ‖ξ‖ ^ (2 * (σ - σ₁)) * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ c0L * ‖ξ‖ ^ (2 * (σ - σ₁)) * t := by positivity
            linarith)
        calc |targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖|
            ≤ C0L * (Real.exp (-c0L * ‖ξ‖ ^ (2 * σ₁) * t) * ‖ξ‖ ^ (2 * (σ - 2 * σ₁)) +
                Real.exp (-c0L * ‖ξ‖ ^ (2 * (σ - σ₁)) * t)) := hbd
          _ ≤ C0L * (1 * 1 + 1) := by gcongr
          _ = 2 * C0L := by ring
          _ ≤ B0 := le_max_right _ _
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hB0]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have h1_hi : MemLp (fun ξ : E ↦
      (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * fu₁ ξ * (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume := by
    let r₀ : ℝ := epsStar σ σ₁ σ₂ / 2
    have hr₀_pos : 0 < r₀ := half_pos (epsStar_pos σ σ₁ σ₂)
    let B1 : ℝ := C1H * r₀ ^ (-(2 * σ₂))
    have hB1 : 0 ≤ B1 := by positivity
    refine ((Lp.memLp fu₁).const_smul (B1 : ℂ)).mono
      ((hm_k1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable fu₁)).mul
        hm_chiH.aestronglyMeasurable) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.smul_apply, smul_eq_mul]
    by_cases hlow : ‖ξ‖ ≤ r₀
    · rw [cutoffHigh_eq_zero_of_le σ σ₁ σ₂ (norm_nonneg ξ) hlow, Complex.ofReal_zero, mul_zero,
        norm_zero]
      exact norm_nonneg _
    · push Not at hlow
      have hr_ge : r₀ ≤ ‖ξ‖ := hlow.le
      have hbd := h1H t ht ‖ξ‖ hr_ge
      have hker : |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖| ≤ B1 := by
        have hpow_le : r₀ ^ (2 * σ₂) ≤ ‖ξ‖ ^ (2 * σ₂) :=
          Real.rpow_le_rpow hr₀_pos.le hr_ge (by linarith)
        have hmul : r₀ ^ (2 * σ₂) * |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖| ≤ C1H :=
          ((mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)).trans hbd).trans
            (mul_le_of_le_one_right (by positivity)
              (Real.exp_le_one_iff.mpr (by nlinarith)))
        calc |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖|
            = r₀ ^ (-(2 * σ₂)) * (r₀ ^ (2 * σ₂) * |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖|) := by
              rw [← mul_assoc, ← Real.rpow_add hr₀_pos, neg_add_cancel, Real.rpow_zero, one_mul]
          _ ≤ r₀ ^ (-(2 * σ₂)) * C1H :=
              mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hr₀_pos.le _)
          _ = B1 := by dsimp [B1]; ring
      have hchi : |cutoffHigh σ σ₁ σ₂ ‖ξ‖| ≤ 1 := by
        rw [abs_of_nonneg (cutoffHigh_nonneg σ σ₁ σ₂ ‖ξ‖)]
        exact cutoffHigh_le_one σ σ₁ σ₂ ‖ξ‖
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hB1]
      calc |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖| * ‖fu₁ ξ‖ * |cutoffHigh σ σ₁ σ₂ ‖ξ‖|
          ≤ B1 * ‖fu₁ ξ‖ * 1 := by gcongr
        _ = B1 * ‖fu₁ ξ‖ := mul_one _
  have h1_lo : MemLp (fun ξ : E ↦
      (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * fu₁ ξ * (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume := by
    have haes : AEStronglyMeasurable (fun ξ : E ↦
        (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * fu₁ ξ * (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) volume :=
      (hm_k1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable fu₁)).mul
        hm_chiL.aestronglyMeasurable
    rcases eq_or_lt_of_le hσ₁ with rfl | hσ₁_pos
    · refine ((Lp.memLp fu₁).const_smul ((2 * C1L : ℝ) : ℂ)).mono haes ?_
      filter_upwards [ae_ne_zero_lc hn1] with ξ hξ
      dsimp only [Pi.smul_apply, smul_eq_mul]
      by_cases hhi : epsStar σ 0 σ₂ ≤ ‖ξ‖
      · rw [cutoffLow_eq_zero_of_ge σ 0 σ₂ hhi, Complex.ofReal_zero, mul_zero, norm_zero]
        exact norm_nonneg _
      · push Not at hhi
        have hr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        have hbd := h1L ‖ξ‖ ⟨hr_pos, hhi.le⟩ t (by linarith)
        simp only [asympProfileA1_zero, sub_zero, Nat.cast_zero, mul_zero, zero_mul,
          add_zero, Real.rpow_zero, mul_one] at hbd
        have he1 : Real.exp (-c1L * ‖ξ‖ ^ (2 * σ) * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ c1L * ‖ξ‖ ^ (2 * σ) * t := by positivity
            linarith)
        have he2 : Real.exp (-c1L * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hker : |targetKernelHat1 σ 0 σ₂ t ‖ξ‖| ≤ 2 * C1L := by
          calc |targetKernelHat1 σ 0 σ₂ t ‖ξ‖|
              ≤ C1L * (Real.exp (-c1L * ‖ξ‖ ^ (2 * σ) * t) + Real.exp (-c1L * t)) := hbd
            _ ≤ C1L * (1 + 1) := by gcongr
            _ = 2 * C1L := by ring
        have hchi : |cutoffLow σ 0 σ₂ ‖ξ‖| ≤ 1 := by
          rw [abs_of_nonneg (cutoffLow_nonneg σ 0 σ₂ ‖ξ‖)]
          exact cutoffLow_le_one σ 0 σ₂ ‖ξ‖
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 * C1L)]
        calc |targetKernelHat1 σ 0 σ₂ t ‖ξ‖| * ‖fu₁ ξ‖ * |cutoffLow σ 0 σ₂ ‖ξ‖|
            ≤ (2 * C1L) * ‖fu₁ ξ‖ * 1 := by gcongr
          _ = 2 * C1L * ‖fu₁ ξ‖ := mul_one _
    · have ht_pos : 0 < t := zero_lt_one.trans_le ht
      have hα : -(n : ℝ) / 2 < -2 * σ₁ := by linarith
      let L₁ : ℝ := ∫ x, ‖((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0)
        u₁).toLp : E → ℂ) x‖
      have hL₁ : 0 ≤ L₁ := integral_nonneg fun _ ↦ norm_nonneg _
      let g1 : E → ℂ := fun ξ ↦
        (((‖ξ‖ ^ (-2 * σ₁) * Real.exp (-c1L * ‖ξ‖ ^ (2 * (σ - σ₁)) * t) *
          cutoffLow σ σ₁ σ₂ ‖ξ‖) : ℝ) : ℂ)
      let g2 : E → ℂ := fun ξ ↦
        (((‖ξ‖ ^ (-2 * σ₁) * Real.exp (-c1L * ‖ξ‖ ^ (2 * σ₁) * t) *
          cutoffLow σ σ₁ σ₂ ‖ξ‖) : ℝ) : ℂ)
      have hm1 : MemLp g1 2 volume :=
        memLp_lemma2_7 hn1 σ σ₁ σ₂ hc1L (by linarith) hα ht_pos
      have hm2 : MemLp g2 2 volume :=
        memLp_lemma2_7 hn1 σ σ₁ σ₂ hc1L (by linarith) hα ht_pos
      let maj : E → ℝ := (C1L * L₁) • (fun ξ ↦ ‖g1 ξ‖) + (C1L * L₁) • (fun ξ ↦ ‖g2 ξ‖)
      have hmaj_mem : MemLp maj 2 volume :=
        (hm1.norm.const_smul (C1L * L₁)).add (hm2.norm.const_smul (C1L * L₁))
      refine hmaj_mem.mono haes ?_
      filter_upwards [ae_ne_zero_lc hn1, norm_fourier_lp_ae_le_integral_norm hi₁] with ξ hξ hfu₁
      have hmaj_nn : 0 ≤ maj ξ := by
        dsimp only [maj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
      rw [Real.norm_of_nonneg hmaj_nn]
      by_cases hhi : epsStar σ σ₁ σ₂ ≤ ‖ξ‖
      · rw [cutoffLow_eq_zero_of_ge σ σ₁ σ₂ hhi, Complex.ofReal_zero, mul_zero, norm_zero]
        exact hmaj_nn
      · push Not at hhi
        have hr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        have hbd := h1L ‖ξ‖ ⟨hr_pos, hhi.le⟩ t (by linarith)
        simp only [asympProfileA1_zero, sub_zero, Nat.cast_zero, mul_zero, zero_mul,
          add_zero] at hbd
        have hchi_nn : 0 ≤ cutoffLow σ σ₁ σ₂ ‖ξ‖ := cutoffLow_nonneg σ σ₁ σ₂ ‖ξ‖
        have hg1_eq : ‖g1 ξ‖ =
            ‖ξ‖ ^ (-2 * σ₁) * Real.exp (-c1L * ‖ξ‖ ^ (2 * (σ - σ₁)) * t) *
              cutoffLow σ σ₁ σ₂ ‖ξ‖ := by
          dsimp only [g1]
          rw [Complex.norm_real, Real.norm_of_nonneg
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _) (Real.exp_nonneg _)) hchi_nn)]
        have hg2_eq : ‖g2 ξ‖ =
            ‖ξ‖ ^ (-2 * σ₁) * Real.exp (-c1L * ‖ξ‖ ^ (2 * σ₁) * t) *
              cutoffLow σ σ₁ σ₂ ‖ξ‖ := by
          dsimp only [g2]
          rw [Complex.norm_real, Real.norm_of_nonneg
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg hr_pos.le _) (Real.exp_nonneg _)) hchi_nn)]
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hchi_nn]
        calc |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖| * ‖fu₁ ξ‖ * cutoffLow σ σ₁ σ₂ ‖ξ‖
            ≤ (C1L * (Real.exp (-c1L * ‖ξ‖ ^ (2 * (σ - σ₁)) * t) * ‖ξ‖ ^ (-2 * σ₁) +
                Real.exp (-c1L * ‖ξ‖ ^ (2 * σ₁) * t) * ‖ξ‖ ^ (-2 * σ₁))) * L₁ *
                cutoffLow σ σ₁ σ₂ ‖ξ‖ := by gcongr; exact hfu₁
          _ = maj ξ := by dsimp [maj]; rw [hg1_eq, hg2_eq]; ring
  have h1_mem : MemLp (fun ξ : E ↦ (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * fu₁ ξ) 2 volume := by
    have hsplit : (fun ξ : E ↦ (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * fu₁ ξ) =
        (fun ξ : E ↦ (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * fu₁ ξ *
            (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) +
          (fun ξ : E ↦ (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * fu₁ ξ *
            (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) := by
      funext ξ
      simp only [Pi.add_apply, cutoffHigh_def, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hsplit]
    exact h1_lo.add h1_hi
  rw [funext (solFourier_def σ σ₁ σ₂ hs u₀ u₁ t)]
  exact h0_mem.add h1_mem

/-- Physical-space solution $u(t, \cdot) := \mathcal{F}^{-1} \widehat{u}(t, \cdot) \in
L^2(\mathbb{R}^n)$ reconstructed from `solFourier` for $t \ge 1$. -/
def solPhysical {n : ℕ} {σ σ₁ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (hn : 4 * σ₁ < (n : ℝ)) (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (hi₁ : Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    {t : ℝ} (ht : 1 ≤ t) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((𝓕⁻ ((memLp_solFourier hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs u₀ u₁ hi₁ ht).toLp
    (solFourier σ σ₁ σ₂ hs u₀ u₁ t)) :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℂ) x

/-- Square-integrability ($L^2$ membership) of the physical-space solution `solPhysical`. -/
theorem memLp_solPhysical {n : ℕ} {σ σ₁ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (hn : 4 * σ₁ < (n : ℝ)) (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (hi₁ : Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    {t : ℝ} (ht : 1 ≤ t) :
    MemLp (solPhysical hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs u₀ u₁ hi₁ ht) 2 volume :=
  Lp.memLp _

/-- Fourier inversion recovery: the unitary $L^2$ Fourier transform of `solPhysical` agrees
almost everywhere with `solFourier`. -/
theorem fourier_solPhysical_ae {n : ℕ} {σ σ₁ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (hn : 4 * σ₁ < (n : ℝ)) (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (hi₁ : Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    {t : ℝ} (ht : 1 ≤ t) :
    ((𝓕 ((memLp_solPhysical hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs u₀ u₁ hi₁ ht).toLp
      (solPhysical hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs u₀ u₁ hi₁ ht)) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
          EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      solFourier σ σ₁ σ₂ hs u₀ u₁ t := by
  have hm := memLp_solFourier hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs u₀ u₁ hi₁ ht
  have hto : (memLp_solPhysical hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs u₀ u₁ hi₁ ht).toLp
      (solPhysical hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs u₀ u₁ hi₁ ht) =
      (𝓕⁻ (hm.toLp (solFourier σ σ₁ σ₂ hs u₀ u₁ t)) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :=
    Lp.toLp_coeFn _ _
  rw [hto, FourierInvPair.fourier_fourierInv_eq]
  exact hm.coeFn_toLp

/-! ### Power-Law `IsLittleO`, Radial Multiplier Sums, and `L¹`-Concentration Bridge -/

/-- Asymptotic small-$o$ comparison $t^{-b} = o(t^{-a})$ as $t \to \infty$ whenever $a < b$. -/
theorem isLittleO_rpow_of_lt {a b : ℝ} (hab : a < b) :
    (fun t : ℝ ↦ t ^ (-b)) =o[atTop] (fun t : ℝ ↦ t ^ (-a)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(tendsto_rpow_neg_atTop (sub_pos.mpr hab)).eventually (Iic_mem_nhds hc),
    eventually_gt_atTop (0 : ℝ)] with t ht_le ht_pos
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le (-b)),
    Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le (-a))]
  calc t ^ (-b) = t ^ (-(b - a)) * t ^ (-a) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
    _ ≤ c * t ^ (-a) := mul_le_mul_of_nonneg_right ht_le (Real.rpow_nonneg ht_pos.le (-a))

/-- Asymptotic small-$o$ comparison $(1 + t)^{-b} = o(t^{-a})$ as $t \to \infty$ whenever
$a < b$. -/
theorem isLittleO_one_add_rpow_of_lt {a b : ℝ} (hab : a < b) :
    (fun t : ℝ ↦ (1 + t) ^ (-b)) =o[atTop] (fun t : ℝ ↦ t ^ (-a)) := by
  have ho := isLittleO_rpow_of_lt hab
  let C : ℝ := max 1 ((2 : ℝ) ^ (-b))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbig : (fun t : ℝ ↦ (1 + t) ^ (-b)) =O[atTop] (fun t : ℝ ↦ t ^ (-b)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have h1t_pos : 0 < 1 + t := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h1t_pos.le (-b)),
      Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le (-b))]
    rcases le_or_gt (-b) 0 with hb | hb
    · exact (Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) hb).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg ht_pos.le (-b)) (le_max_left _ _))
    · have h1 : (1 + t) ^ (-b) ≤ (2 * t) ^ (-b) :=
        Real.rpow_le_rpow h1t_pos.le (by linarith) hb.le
      rw [Real.mul_rpow (by norm_num) ht_pos.le] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg ht_pos.le (-b)))
  exact hbig.trans_isLittleO ho

/-- $L^2$ membership and $L^1 \cdot L^2$ norm bound for a radial polynomial-exponential multiplier
multiplying the Fourier transform of an $L^1 \cap L^2$ function. -/
theorem memLp_radialPolyExp_mul_fourier {n : ℕ} (hn : 1 ≤ n) {c β s α : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hα : -(n : ℝ) / 2 < s + α)
    (M : ℕ) (coeff : ℕ → ℝ)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf₁ : Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ) volume)
    {t : ℝ} (ht : 0 < t) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      radialPolyExp c β (s + α) M coeff t ξ * ((𝓕 f : Lp ℂ 2 volume) ξ)) 2 volume ∧
    (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      radialPolyExp c β (s + α) M coeff t ξ * ((𝓕 f : Lp ℂ 2 volume) ξ)) 2 volume).toReal ≤
      (∫ x, ‖(f : EuclideanSpace ℝ (Fin n) → ℂ) x‖) *
        (eLpNorm (radialPolyExp (n := n) c β (s + α) M coeff 1) 2 volume).toReal *
          t ^ (-(n : ℝ) / (2 * β) - (s + α) / β) := by
  let E := EuclideanSpace ℝ (Fin n)
  let L₁ : ℝ := ∫ x, ‖(f : E → ℂ) x‖
  have hL₁ : 0 ≤ L₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hm_rad : MemLp (radialPolyExp (n := n) c β (s + α) M coeff t) 2 volume :=
    memLp_radial_poly_exp hn hc hβ hα M coeff ht
  have haes : AEStronglyMeasurable (fun ξ : E ↦
      radialPolyExp c β (s + α) M coeff t ξ * ((𝓕 f : Lp ℂ 2 volume) ξ)) volume :=
    hm_rad.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (𝓕 f))
  have hae : ∀ᵐ ξ : E ∂volume,
      ‖radialPolyExp c β (s + α) M coeff t ξ * ((𝓕 f : Lp ℂ 2 volume) ξ)‖ ≤
        ‖(L₁ : ℂ) • radialPolyExp (n := n) c β (s + α) M coeff t ξ‖ := by
    filter_upwards [norm_fourier_lp_ae_le_integral_norm hf₁] with ξ hξ
    rw [smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hL₁, mul_comm]
    exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
  have hdom : MemLp ((L₁ : ℂ) • radialPolyExp (n := n) c β (s + α) M coeff t) 2 volume :=
    hm_rad.const_smul (L₁ : ℂ)
  refine ⟨hdom.mono haes hae, ?_⟩
  have heLp_le : eLpNorm (fun ξ : E ↦
      radialPolyExp c β (s + α) M coeff t ξ * ((𝓕 f : Lp ℂ 2 volume) ξ)) 2 volume ≤
      ENNReal.ofReal L₁ * eLpNorm (radialPolyExp (n := n) c β (s + α) M coeff t) 2 volume := by
    calc eLpNorm _ 2 volume
        ≤ eLpNorm ((L₁ : ℂ) • radialPolyExp (n := n) c β (s + α) M coeff t) 2 volume :=
          eLpNorm_mono_ae haes hae
      _ = ENNReal.ofReal L₁ * eLpNorm (radialPolyExp (n := n) c β (s + α) M coeff t) 2 volume := by
          rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hL₁]
  have hfin : ENNReal.ofReal L₁ *
      eLpNorm (radialPolyExp (n := n) c β (s + α) M coeff t) 2 volume ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm_rad.eLpNorm_lt_top).ne
  have htr := ENNReal.toReal_mono hfin heLp_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL₁,
    eLpNorm_radial_poly_exp_scaling hβ M coeff ht] at htr
  exact htr.trans_eq (mul_assoc _ _ _).symm

/-- Strict power-law $o(t^{-\gamma})$ decay for a radial polynomial-exponential multiplier acting
on an $L^1 \cap L^2$ Fourier transform whenever its scaling exponent is strictly less than
$-\gamma$. -/
theorem isLittleO_radialPolyExp_mul_fourier {n : ℕ} (hn : 1 ≤ n) {c β s α γ : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (hα : -(n : ℝ) / 2 < s + α)
    (hexp : -(n : ℝ) / (2 * β) - (s + α) / β < -γ)
    (M : ℕ) (coeff : ℕ → ℝ)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf₁ : Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ) volume) :
    (fun t : ℝ ↦ (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      radialPolyExp c β (s + α) M coeff t ξ * ((𝓕 f : Lp ℂ 2 volume) ξ)) 2 volume).toReal)
      =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) := by
  let L₁ : ℝ := ∫ x, ‖(f : EuclideanSpace ℝ (Fin n) → ℂ) x‖
  let C₀ : ℝ := L₁ * (eLpNorm (radialPolyExp (n := n) c β (s + α) M coeff 1) 2 volume).toReal
  have hneg : -(n : ℝ) / (2 * β) = -((n : ℝ) / (2 * β)) := neg_div _ _
  have hlt : γ < (n : ℝ) / (2 * β) + (s + α) / β := by linarith
  have ho : (fun t : ℝ ↦ C₀ * t ^ (-(n : ℝ) / (2 * β) - (s + α) / β)) =o[atTop]
      (fun t : ℝ ↦ t ^ (-γ)) := by
    simpa only [show -((n : ℝ) / (2 * β) + (s + α) / β) =
      -(n : ℝ) / (2 * β) - (s + α) / β by ring] using
      (isLittleO_rpow_of_lt hlt).const_mul_left C₀
  refine IsBigO.trans_isLittleO ?_ ho
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hC₀ : 0 ≤ C₀ := mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) ENNReal.toReal_nonneg
  rw [one_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    Real.norm_of_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg ht_pos.le _))]
  exact (memLp_radialPolyExp_mul_fourier hn hc hβ hα M coeff hf₁ ht_pos).2

private lemma ae_sum_antidiagonal_mixedPartial_eq {n : ℕ} (hn : 1 ≤ n)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ) (c β s : ℝ) (α : ℕ → ℕ → ℝ)
    (M : ℕ → ℕ → ℕ) (C_star : ℕ → ℕ → ℕ → ℝ) (k : ℕ)
    (hK : ∀ p ∈ Finset.antidiagonal k, ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB p.1 p.2 (K t r) 0 0 =
        Real.exp (-c * r ^ β * t) * r ^ (α p.1 p.2) *
          ∑ h ∈ Finset.range (M p.1 p.2 + 1), C_star p.1 p.2 h * (r ^ β * t) ^ h)
    (t : ℝ) :
    (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
      ((∑ p ∈ Finset.antidiagonal k,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (K t ‖ξ‖) 0 0 : ℝ) : ℂ)) =ᵐ[volume]
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ∑ p ∈ Finset.antidiagonal k,
          ((1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) : ℝ) : ℂ) *
            radialPolyExp c β (s + α p.1 p.2) (M p.1 p.2) (C_star p.1 p.2) t ξ) := by
  filter_upwards [ae_ne_zero_lc hn] with ξ hξ
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Complex.ofReal_mul, hK p hp hr t, radialPolyExp_apply]
  have hrpow : ‖ξ‖ ^ s * ‖ξ‖ ^ (α p.1 p.2) = ‖ξ‖ ^ (s + α p.1 p.2) :=
    (Real.rpow_add hr s (α p.1 p.2)).symm
  have hreal : ‖ξ‖ ^ s * (Real.exp (-c * ‖ξ‖ ^ β * t) * ‖ξ‖ ^ (α p.1 p.2) *
      ∑ h ∈ Finset.range (M p.1 p.2 + 1), C_star p.1 p.2 h * (‖ξ‖ ^ β * t) ^ h) =
      Real.exp (-c * ‖ξ‖ ^ β * t) * ‖ξ‖ ^ (s + α p.1 p.2) *
      ∑ h ∈ Finset.range (M p.1 p.2 + 1), C_star p.1 p.2 h * (‖ξ‖ ^ β * t) ^ h := by
    rw [← hrpow]; ring
  rw [mul_left_comm ((‖ξ‖ ^ s : ℝ) : ℂ), ← Complex.ofReal_mul, hreal]

/-- $L^2$ membership and uniform $t^{-\gamma}$ bound for an antidiagonal origin-derivative sum of
order $k$ when every summand scales with exponent at most $-\gamma$. -/
theorem memLp_and_bound_sum_mixedPartial {n : ℕ} (hn : 1 ≤ n)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ) (c β s γ : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (α : ℕ → ℕ → ℝ) (M : ℕ → ℕ → ℕ) (C_star : ℕ → ℕ → ℕ → ℝ) (k : ℕ)
    (hK : ∀ p ∈ Finset.antidiagonal k, ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB p.1 p.2 (K t r) 0 0 =
        Real.exp (-c * r ^ β * t) * r ^ (α p.1 p.2) *
          ∑ h ∈ Finset.range (M p.1 p.2 + 1), C_star p.1 p.2 h * (r ^ β * t) ^ h)
    (hα : ∀ p ∈ Finset.antidiagonal k, -(n : ℝ) / 2 < s + α p.1 p.2)
    (hγ : ∀ p ∈ Finset.antidiagonal k, -(n : ℝ) / (2 * β) - (s + α p.1 p.2) / β ≤ -γ) :
    ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
      MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
        ((∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (K t ‖ξ‖) 0 0 : ℝ) : ℂ)) 2 volume ∧
      (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
        ((∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (K t ‖ξ‖) 0 0 : ℝ) : ℂ)) 2 volume).toReal ≤
        C * t ^ (-γ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let B : ℕ × ℕ → ℝ := fun p ↦
    (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      (eLpNorm (radialPolyExp (n := n) c β (s + α p.1 p.2) (M p.1 p.2) (C_star p.1 p.2) 1)
        2 volume).toReal
  let C : ℝ := (∑ p ∈ Finset.antidiagonal k, B p) + 1
  have hC : 0 < C := by
    have hsum_nn : 0 ≤ ∑ p ∈ Finset.antidiagonal k, B p :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg
    linarith
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  let f : ℕ × ℕ → E → ℂ := fun p ↦
    ((1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) : ℝ) : ℂ) •
      radialPolyExp (n := n) c β (s + α p.1 p.2) (M p.1 p.2) (C_star p.1 p.2) t
  have hterm : ∀ p ∈ Finset.antidiagonal k, MemLp (f p) 2 volume ∧
      (eLpNorm (f p) 2 volume).toReal ≤ B p * t ^ (-γ) := by
    intro p hp
    have hm := memLp_radial_poly_exp hn hc hβ (hα p hp) (M p.1 p.2) (C_star p.1 p.2) ht_pos
    refine ⟨hm.const_smul _, ?_⟩
    rw [eLpNorm_const_smul]
    have hw_nn : 0 ≤ 1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) := by positivity
    have hnorm_w : ‖((1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) : ℝ) : ℂ)‖ₑ =
        ENNReal.ofReal (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hw_nn]
    rw [hnorm_w, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw_nn,
      eLpNorm_radial_poly_exp_scaling hβ (M p.1 p.2) (C_star p.1 p.2) ht_pos]
    have hp_le : t ^ (-(n : ℝ) / (2 * β) - (s + α p.1 p.2) / β) ≤ t ^ (-γ) :=
      Real.rpow_le_rpow_of_exponent_le ht (hγ p hp)
    calc (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          ((eLpNorm (radialPolyExp (n := n) c β (s + α p.1 p.2) (M p.1 p.2) (C_star p.1 p.2) 1)
              2 volume).toReal *
            t ^ (-(n : ℝ) / (2 * β) - (s + α p.1 p.2) / β))
        = B p * t ^ (-(n : ℝ) / (2 * β) - (s + α p.1 p.2) / β) := by dsimp [B]; ring
      _ ≤ B p * t ^ (-γ) := by gcongr
  have hsum_mem : MemLp (∑ p ∈ Finset.antidiagonal k, f p) 2 volume := by
    rw [show (∑ p ∈ Finset.antidiagonal k, f p) = fun ξ ↦ ∑ p ∈ Finset.antidiagonal k, f p ξ
      from funext fun _ ↦ Finset.sum_apply _ _ _]
    exact memLp_finsetSum (Finset.antidiagonal k) fun p hp ↦ (hterm p hp).1
  have hae := ae_sum_antidiagonal_mixedPartial_eq hn K c β s α M C_star k hK t
  have heq_f : (fun ξ : E ↦ ∑ p ∈ Finset.antidiagonal k,
      ((1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) : ℝ) : ℂ) *
        radialPolyExp c β (s + α p.1 p.2) (M p.1 p.2) (C_star p.1 p.2) t ξ) =
      ∑ p ∈ Finset.antidiagonal k, f p := by
    funext ξ; simp only [Finset.sum_apply, f, Pi.smul_apply, smul_eq_mul]
  rw [heq_f] at hae
  refine ⟨hsum_mem.ae_eq hae.symm, ?_⟩
  rw [eLpNorm_congr_ae hae]
  have htri : eLpNorm (∑ p ∈ Finset.antidiagonal k, f p) 2 volume ≤
      ∑ p ∈ Finset.antidiagonal k, eLpNorm (f p) 2 volume :=
    eLpNorm_sum_le one_le_two
  have hfin : ∑ p ∈ Finset.antidiagonal k, eLpNorm (f p) 2 volume ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun p hp ↦ (hterm p hp).1.eLpNorm_lt_top).ne
  have hto := ENNReal.toReal_mono hfin htri
  rw [ENNReal.toReal_sum fun p hp ↦ (hterm p hp).1.eLpNorm_lt_top.ne] at hto
  calc (eLpNorm (∑ p ∈ Finset.antidiagonal k, f p) 2 volume).toReal
      ≤ ∑ p ∈ Finset.antidiagonal k, (eLpNorm (f p) 2 volume).toReal := hto
    _ ≤ ∑ p ∈ Finset.antidiagonal k, B p * t ^ (-γ) :=
        Finset.sum_le_sum fun p hp ↦ (hterm p hp).2
    _ = (∑ p ∈ Finset.antidiagonal k, B p) * t ^ (-γ) := (Finset.sum_mul _ _ _).symm
    _ ≤ C * t ^ (-γ) := by gcongr; linarith

/-- $L^2$ membership and $o(t^{-\gamma})$ decay for an antidiagonal origin-derivative sum acting
on the Fourier transform of an $L^1 \cap L^2$ function when every summand has scaling exponent
strictly less than $-\gamma$. -/
theorem isLittleO_sum_mixedPartial_mul_fourier {n : ℕ} (hn : 1 ≤ n)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ) (c β s γ : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (α : ℕ → ℕ → ℝ) (M : ℕ → ℕ → ℕ) (C_star : ℕ → ℕ → ℕ → ℝ) (k : ℕ)
    (hK : ∀ p ∈ Finset.antidiagonal k, ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB p.1 p.2 (K t r) 0 0 =
        Real.exp (-c * r ^ β * t) * r ^ (α p.1 p.2) *
          ∑ h ∈ Finset.range (M p.1 p.2 + 1), C_star p.1 p.2 h * (r ^ β * t) ^ h)
    (hα : ∀ p ∈ Finset.antidiagonal k, -(n : ℝ) / 2 < s + α p.1 p.2)
    (hγ : ∀ p ∈ Finset.antidiagonal k, -(n : ℝ) / (2 * β) - (s + α p.1 p.2) / β < -γ)
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf₁ : Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ) volume) :
    (∀ t : ℝ, 1 ≤ t →
      MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
        ((∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (K t ‖ξ‖) 0 0 : ℝ) : ℂ) *
        ((𝓕 f : Lp ℂ 2 volume) ξ)) 2 volume) ∧
    (fun t : ℝ ↦ (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
        ((∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (K t ‖ξ‖) 0 0 : ℝ) : ℂ) *
        ((𝓕 f : Lp ℂ 2 volume) ξ)) 2 volume).toReal) =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let term : ℕ × ℕ → ℝ → E → ℂ := fun p t ↦
    ((1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) : ℝ) : ℂ) •
      (fun ξ ↦ radialPolyExp c β (s + α p.1 p.2) (M p.1 p.2) (C_star p.1 p.2) t ξ *
        ((𝓕 f : Lp ℂ 2 volume) ξ))
  have hm_term : ∀ p ∈ Finset.antidiagonal k, ∀ t : ℝ, 1 ≤ t →
      MemLp (term p t) 2 volume := fun p hp t ht ↦
    (memLp_radialPolyExp_mul_fourier hn hc hβ (hα p hp) (M p.1 p.2) (C_star p.1 p.2) hf₁
      (zero_lt_one.trans_le ht)).1.const_smul _
  have hae_eq : ∀ t : ℝ, (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
        ((∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (K t ‖ξ‖) 0 0 : ℝ) : ℂ) *
        ((𝓕 f : Lp ℂ 2 volume) ξ)) =ᵐ[volume]
      ∑ p ∈ Finset.antidiagonal k, term p t := by
    intro t
    filter_upwards [ae_sum_antidiagonal_mixedPartial_eq hn K c β s α M C_star k hK t]
      with ξ hξ
    rw [hξ, Finset.sum_mul, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [term, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hsum_m : MemLp (∑ p ∈ Finset.antidiagonal k, term p t) 2 volume := by
      rw [show (∑ p ∈ Finset.antidiagonal k, term p t) =
          fun ξ ↦ ∑ p ∈ Finset.antidiagonal k, term p t ξ
        from funext fun _ ↦ Finset.sum_apply _ _ _]
      exact memLp_finsetSum (Finset.antidiagonal k) fun p hp ↦ hm_term p hp t ht
    exact hsum_m.ae_eq (hae_eq t).symm
  · have ho_sum : (fun t : ℝ ↦ ∑ p ∈ Finset.antidiagonal k,
        (eLpNorm (term p t) 2 volume).toReal) =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) := by
      have ho_each : ∀ p ∈ Finset.antidiagonal k,
          (fun t : ℝ ↦ (eLpNorm (term p t) 2 volume).toReal) =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) := by
        intro p hp
        have ho_p := isLittleO_radialPolyExp_mul_fourier hn hc hβ (hα p hp) (hγ p hp)
          (M p.1 p.2) (C_star p.1 p.2) hf₁
        have hsm : (fun t : ℝ ↦ (eLpNorm (term p t) 2 volume).toReal) =
            fun t : ℝ ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
              (eLpNorm (fun ξ : E ↦
                radialPolyExp c β (s + α p.1 p.2) (M p.1 p.2) (C_star p.1 p.2) t ξ *
                  ((𝓕 f : Lp ℂ 2 volume) ξ)) 2 volume).toReal := by
          funext t
          have hw_nn : 0 ≤ 1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) := by positivity
          dsimp only [term]
          rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hw_nn,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal hw_nn]
        rw [hsm]
        exact ho_p.const_mul_left _
      exact (Asymptotics.IsLittleO.sum ho_each).congr'
        (Filter.Eventually.of_forall fun _ ↦ Finset.sum_apply _ _ _)
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine IsBigO.trans_isLittleO ?_ ho_sum
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [one_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
      eLpNorm_congr_ae (hae_eq t)]
    have htri : eLpNorm (∑ p ∈ Finset.antidiagonal k, term p t) 2 volume ≤
        ∑ p ∈ Finset.antidiagonal k, eLpNorm (term p t) 2 volume :=
      eLpNorm_sum_le one_le_two
    have hfin : ∑ p ∈ Finset.antidiagonal k, eLpNorm (term p t) 2 volume ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun p hp ↦ (hm_term p hp t ht).eLpNorm_lt_top).ne
    have hto := ENNReal.toReal_mono hfin htri
    rwa [ENNReal.toReal_sum fun p hp ↦ (hm_term p hp t ht).eLpNorm_lt_top.ne] at hto

/-- `lemma2_8_fourier_isLittleO` bridge for an antidiagonal origin-derivative sum acting on
$(\widehat{h}(\xi) - \int_{\mathbb{R}^n} h)$ for
$h \in L^1(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$. -/
theorem isLittleO_sum_mixedPartial_sub_integral {n : ℕ} (hn : 1 ≤ n)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ) (c β s γ : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (α : ℕ → ℕ → ℝ) (M : ℕ → ℕ → ℕ) (C_star : ℕ → ℕ → ℕ → ℝ) (k : ℕ)
    (hK : ∀ p ∈ Finset.antidiagonal k, ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB p.1 p.2 (K t r) 0 0 =
        Real.exp (-c * r ^ β * t) * r ^ (α p.1 p.2) *
          ∑ h ∈ Finset.range (M p.1 p.2 + 1), C_star p.1 p.2 h * (r ^ β * t) ^ h)
    (hs : 0 ≤ s)
    (hα : ∀ p ∈ Finset.antidiagonal k, -(n : ℝ) / 2 < s + α p.1 p.2)
    (hγ : ∀ p ∈ Finset.antidiagonal k, -(n : ℝ) / (2 * β) - (s + α p.1 p.2) / β ≤ -γ)
    {h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hh₁ : Integrable (h : EuclideanSpace ℝ (Fin n) → ℂ) volume) :
    (fun t : ℝ ↦ (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
        ((∑ p ∈ Finset.antidiagonal k,
          (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (K t ‖ξ‖) 0 0 : ℝ) : ℂ) *
        (((𝓕 h : Lp ℂ 2 volume) ξ) - ∫ y, (h : EuclideanSpace ℝ (Fin n) → ℂ) y))
      2 volume).toReal) =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let N : ℝ → E → ℂ := fun t ξ ↦
    ((∑ p ∈ Finset.antidiagonal k,
      (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
        mixedPartialAB p.1 p.2 (K t ‖ξ‖) 0 0 : ℝ) : ℂ)
  obtain ⟨C₀, _, hbd₀⟩ :=
    memLp_and_bound_sum_mixedPartial hn K c β s γ hc hβ α M C_star k hK hα hγ
  have hα1 : ∀ p ∈ Finset.antidiagonal k, -(n : ℝ) / 2 < (s + 1) + α p.1 p.2 :=
    fun p hp ↦ by linarith [hα p hp]
  have hγ1 : ∀ p ∈ Finset.antidiagonal k,
      -(n : ℝ) / (2 * β) - ((s + 1) + α p.1 p.2) / β ≤ -(γ + 1 / β) := by
    intro p hp
    have hsub : -(n : ℝ) / (2 * β) - ((s + 1) + α p.1 p.2) / β =
        (-(n : ℝ) / (2 * β) - (s + α p.1 p.2) / β) - 1 / β := by ring
    linarith [hγ p hp]
  obtain ⟨C₁, _, hbd₁⟩ :=
    memLp_and_bound_sum_mixedPartial hn K c β (s + 1) (γ + 1 / β) hc hβ α M C_star k hK hα1 hγ1
  have hbd₁' : ∀ t : ℝ, 1 ≤ t →
      MemLp (fun ξ : E ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) * N t ξ) 2 volume ∧
      (eLpNorm (fun ξ : E ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) * N t ξ) 2 volume).toReal ≤
        C₁ * t ^ (-γ - 1 / β) := by
    intro t ht
    simpa only [show -γ - 1 / β = -(γ + 1 / β) by ring] using hbd₁ t ht
  have ho := lemma2_8_fourier_isLittleO hs (one_div_pos.mpr hβ) hh₁ (M := N) hbd₀ hbd₁'
  refine ho.congr'
    (Filter.Eventually.of_forall fun t ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  filter_upwards [fourier_lp_eq_fourierIntegral_ae hh₁] with ξ hξ
  rw [hξ]

/-- Strict $t^{-\gamma}$ lower bound for a nonzero complex scalar multiplying a radial
polynomial-exponential multiplier whose constant term `coeff 0` is nonzero. -/
theorem eLpNorm_complex_mul_radialPolyExp_lower {n : ℕ} (hn : 1 ≤ n)
    {c β α : ℝ} (hc : 0 < c) (hβ : 0 < β) (hα : -(n : ℝ) / 2 < α)
    (M : ℕ) (coeff : ℕ → ℝ) (h0 : coeff 0 ≠ 0) {P : ℂ} (hP : P ≠ 0) :
    ∃ c₀ > 0, ∀ t : ℝ, 1 ≤ t →
      c₀ * t ^ (-(n : ℝ) / (2 * β) - α / β) ≤
        (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          P * radialPolyExp c β α M coeff t ξ) 2 volume).toReal := by
  have hpos : 0 < (eLpNorm (radialPolyExp (n := n) c β α M coeff 1) 2 volume).toReal :=
    eLpNorm_radial_poly_exp_pos hn hc hβ hα M coeff h0
  have hPpos : 0 < ‖P‖ := norm_pos_iff.mpr hP
  refine ⟨‖P‖ * (eLpNorm (radialPolyExp (n := n) c β α M coeff 1) 2 volume).toReal,
    mul_pos hPpos hpos, fun t ht ↦ ?_⟩
  have hsm : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ P * radialPolyExp c β α M coeff t ξ) =
      P • radialPolyExp (n := n) c β α M coeff t := rfl
  rw [hsm, eLpNorm_const_smul, ← ofReal_norm, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hPpos.le,
    eLpNorm_radial_poly_exp_scaling hβ M coeff (zero_lt_one.trans_le ht), mul_assoc]

/-- Large-time absorption of an $o(t^{-\gamma})$ error term into a positive $c_{\mathrm{lead}}
t^{-\gamma}$ leading lower bound, yielding a $(c_{\mathrm{lead}} / 2) (1 + t)^{-\gamma}$ lower
bound for all $t \ge T_0$ (with $T_0 \ge 1$). -/
theorem eventually_lower_of_sub_isLittleO {γ c_lead : ℝ}
    (hγ : 0 ≤ γ) (hc_lead : 0 < c_lead)
    {R Err : ℝ → ℝ}
    (hbound : ∀ t : ℝ, 1 ≤ t → c_lead * t ^ (-γ) ≤ R t + Err t)
    (herr_nn : ∀ t : ℝ, 1 ≤ t → 0 ≤ Err t)
    (herr_o : Err =o[atTop] (fun t : ℝ ↦ t ^ (-γ))) :
    ∃ T₀ ≥ (1 : ℝ), ∃ C > 0, ∀ t : ℝ, T₀ ≤ t → C * (1 + t) ^ (-γ) ≤ R t := by
  rw [Asymptotics.isLittleO_iff] at herr_o
  obtain ⟨T, hT⟩ := eventually_atTop.mp (herr_o (half_pos hc_lead))
  refine ⟨max T 1, le_max_right T 1, c_lead / 2, half_pos hc_lead, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_right T 1).trans ht
  have htT : T ≤ t := (le_max_left T 1).trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have herr_le : Err t ≤ (c_lead / 2) * t ^ (-γ) := by
    have h1 := hT t htT
    rw [Real.norm_of_nonneg (herr_nn t ht1),
      Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le (-γ))] at h1
    exact h1
  have h1t_le : (1 + t) ^ (-γ) ≤ t ^ (-γ) :=
    Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by linarith)
  have hR_t : (c_lead / 2) * t ^ (-γ) ≤ R t := by linarith [hbound t ht1]
  calc (c_lead / 2) * (1 + t) ^ (-γ)
      ≤ (c_lead / 2) * t ^ (-γ) := by gcongr
    _ ≤ R t := hR_t

end

end

end Papers.arxiv_2409_04287
