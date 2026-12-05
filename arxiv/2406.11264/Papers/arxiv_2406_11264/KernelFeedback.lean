module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchun Bi, Jun Zheng, Guchuan Zhu,
   "Input-to-State Stabilization of 1-D Parabolic PDEs under Output Feedback Control",
   arXiv:2406.11264, https://arxiv.org/abs/2406.11264. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11264.CharCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Closed-Form State-Feedback Backstepping Kernels `k` and `l`

Defines the closed-form forward and inverse state-feedback kernels `kernelK` (`k`, equation `(6)`)
and `kernelL` (`l`, equation `(10)`) via the parametric family `K_gen μ q`, proves `C^∞(ℝ²)`
regularity, verifies `IsKernelKTypeSolOn` for `(5)` and `(10)`, and proves the modified-Bessel
representation `(6)` (`kernelK_eq_bessel`).

## Source correspondence

* `ISS_Dirichlet_arxiv_0617.tex` (`arXiv:2406.11264`, §3 Lemma
  `proposition kernel` `(5)-(6)`, Lemma `lem.1'` `(10)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

namespace Papers.arxiv_2406_11264

/-! ### 1. Characteristic Integral `kernelPhi` and `kernelF` -/

private def kernelPhi (μ q τ : ℝ) : ℝ :=
  Real.exp (-q * τ / 2) * sinhcDiv (μ + q ^ 2) τ

private theorem contDiff_kernelPhi (μ q : ℝ) : ContDiff ℝ ∞ (kernelPhi μ q) := by
  have h1 : ContDiff ℝ ∞ (fun τ : ℝ ↦ Real.exp (-q * τ / 2)) := by fun_prop
  have h2 : ContDiff ℝ ∞ (sinhcDiv (μ + q ^ 2)) :=
    contDiff_sinhcDiv.comp (contDiff_const.prodMk contDiff_id)
  exact h1.mul h2

private theorem kernelPhi_zero (μ q : ℝ) : kernelPhi μ q 0 = 0 := by
  simp [kernelPhi]

private theorem deriv_kernelPhi_zero (μ q : ℝ) : deriv (kernelPhi μ q) 0 = 1 / 2 := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-q * τ / 2)) (-q / 2) 0 := by
    have hm : HasDerivAt (fun τ : ℝ ↦ -q * τ / 2) (-q / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-q)).div_const 2
    simpa using hm.exp
  have h2 : HasDerivAt (sinhcDiv (μ + q ^ 2)) (1 / 2) 0 := by
    rw [← deriv_sinhcDiv_zero (μ + q ^ 2)]
    exact ((contDiff_sinhcDiv.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) 0).hasDerivAt
  have h : HasDerivAt (kernelPhi μ q) (1 / 2) 0 := by
    refine (h1.fun_mul h2).congr_deriv ?_
    simp
  exact h.deriv

private theorem kernelPhi_ode (μ q τ : ℝ) :
    deriv (deriv (kernelPhi μ q)) τ + q * deriv (kernelPhi μ q) τ =
      (μ / 4) * kernelPhi μ q τ := by
  let S : ℝ → ℝ := sinhcDiv (μ + q ^ 2)
  let E : ℝ → ℝ := fun s ↦ Real.exp (-q * s / 2)
  have hS : ContDiff ℝ ∞ S := contDiff_sinhcDiv.comp (contDiff_const.prodMk contDiff_id)
  have hS1 : ∀ s, HasDerivAt S (deriv S s) s := fun s ↦
    (hS.differentiable (by simp) s).hasDerivAt
  have hS2 : ∀ s, HasDerivAt (deriv S) (((μ + q ^ 2) / 4) * S s) s :=
    hasDerivAt_deriv_sinhcDiv (μ + q ^ 2)
  have hE : ∀ s, HasDerivAt E ((-q / 2) * E s) s := fun s ↦ by
    have hm : HasDerivAt (fun t : ℝ ↦ -q * t / 2) (-q / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul (-q)).div_const 2
    simpa [E, mul_comm] using hm.exp
  have hP1 : ∀ s, HasDerivAt (kernelPhi μ q) (E s * (deriv S s - q / 2 * S s)) s := fun s ↦ by
    have h := (hE s).mul (hS1 s)
    refine h.congr_deriv ?_
    ring
  have hP_eq : deriv (kernelPhi μ q) = fun s ↦ E s * (deriv S s - q / 2 * S s) := by
    ext s; exact (hP1 s).deriv
  have hsub : HasDerivAt (fun s ↦ deriv S s - q / 2 * S s)
      (((μ + q ^ 2) / 4) * S τ - q / 2 * deriv S τ) τ :=
    (hS2 τ).sub ((hS1 τ).const_mul (q / 2))
  have hP2 : HasDerivAt (deriv (kernelPhi μ q))
      ((-q / 2 * E τ) * (deriv S τ - q / 2 * S τ) +
        E τ * (((μ + q ^ 2) / 4) * S τ - q / 2 * deriv S τ)) τ := by
    rw [hP_eq]
    exact (hE τ).mul hsub
  rw [hP2.deriv, (hP1 τ).deriv]
  dsimp [E, S, kernelPhi]
  ring

private def kernelF (μ q : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..p.2, kernelPhi μ q τ * regHypE 0 (μ * p.1 * (p.2 - τ) / 4)

private theorem kernelF_eq_zero_one (μ q ξ η : ℝ) :
    kernelF μ q (ξ, η) =
      η * ∫ s in (0 : ℝ)..1,
        kernelPhi μ q (η * s) * regHypE 0 (μ * ξ * η * (1 - s) / 4) := by
  rcases eq_or_ne η 0 with rfl | hη
  · simp [kernelF]
  · simp only [kernelF]
    have h := intervalIntegral.integral_comp_mul_left
      (fun τ ↦ kernelPhi μ q τ * regHypE 0 (μ * ξ * (η - τ) / 4)) hη
      (a := (0 : ℝ)) (b := 1)
    rw [mul_zero, mul_one] at h
    have h' := congrArg (fun x ↦ η * x) h
    simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hη, one_mul] at h'
    rw [← h']
    refine congrArg (fun x ↦ η * x) (intervalIntegral.integral_congr fun s _ ↦ ?_)
    have : η - η * s = η * (1 - s) := by ring
    rw [this, mul_assoc (μ * ξ) η (1 - s)]

private theorem contDiff_kernelF (μ q : ℝ) : ContDiff ℝ ∞ (kernelF μ q) := by
  let H : (ℝ × ℝ) × ℝ → ℝ := fun q' ↦
    q'.1.2 * (kernelPhi μ q (q'.1.2 * q'.2) *
      regHypE 0 (μ * q'.1.1 * q'.1.2 * (1 - q'.2) / 4))
  have hH : ContDiff ℝ ∞ H := by
    have hPhi := (contDiff_kernelPhi μ q).comp
      (by fun_prop : ContDiff ℝ ∞ fun q' : (ℝ × ℝ) × ℝ ↦ q'.1.2 * q'.2)
    have hE := (contDiff_regHypE 0).comp
      (by fun_prop : ContDiff ℝ ∞ fun q' : (ℝ × ℝ) × ℝ ↦ μ * q'.1.1 * q'.1.2 * (1 - q'.2) / 4)
    exact (contDiff_snd.comp contDiff_fst).mul (hPhi.mul hE)
  have heq : kernelF μ q = fun p ↦ ∫ s in (0 : ℝ)..1, H (p, s) := by
    ext p
    rw [← Prod.eta p, kernelF_eq_zero_one, ← intervalIntegral.integral_const_mul]
  rw [heq]
  exact contDiff_intervalIntegral_zero_one hH

private theorem partialFst_kernelF (μ q ξ η : ℝ) :
    partialFst (kernelF μ q) (ξ, η) =
      ∫ τ in (0 : ℝ)..η, kernelPhi μ q τ * (μ * (η - τ) / 4) *
        regHypE 1 (μ * ξ * (η - τ) / 4) := by
  let G : ℝ × ℝ → ℝ := fun p ↦ kernelPhi μ q p.2 * regHypE 0 (μ * p.1 * (η - p.2) / 4)
  have hG : ContDiffOn ℝ 1 G univ := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ kernelPhi μ q p.2 :=
      (contDiff_kernelPhi μ q).comp contDiff_snd
    have h2 := (contDiff_regHypE 0).comp
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ μ * p.1 * (η - p.2) / 4)
    exact ((h1.mul h2).of_le (by simp)).contDiffOn
  have hres := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG
    (x₀ := ξ) (a := (0 : ℝ)) (b := η) (subset_univ _)).2
  rw [partialFst_def]
  change deriv (fun x ↦ ∫ τ in (0 : ℝ)..η, G (x, τ)) ξ = _
  rw [hres.deriv]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have harg : HasDerivAt (fun x : ℝ ↦ μ * x * (η - τ) / 4) (μ * (η - τ) / 4) ξ := by
    have hmul : HasDerivAt (fun x : ℝ ↦ μ * x * (η - τ)) (μ * (η - τ)) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul μ).mul_const (η - τ)
    exact hmul.div_const 4
  have hd_slice : HasDerivAt (fun x ↦ G (x, τ))
      (kernelPhi μ q τ * (μ * (η - τ) / 4) * regHypE 1 (μ * ξ * (η - τ) / 4)) ξ := by
    have h := ((hasDerivAt_regHypE 0 _).comp ξ harg).const_mul (kernelPhi μ q τ)
    refine h.congr_deriv ?_
    ring
  have hd_full := ((hG.contDiffAt (isOpen_univ.mem_nhds (mem_univ (ξ, τ)))).differentiableAt
    one_ne_zero).hasFDerivAt
  rw [hd_full.hasDerivAt_fst.unique hd_slice]

private theorem partialSnd_kernelF (μ q ξ η : ℝ) :
    partialSnd (kernelF μ q) (ξ, η) =
      kernelPhi μ q η +
        ∫ τ in (0 : ℝ)..η, kernelPhi μ q τ * (μ * ξ / 4) *
          regHypE 1 (μ * ξ * (η - τ) / 4) := by
  let G : ℝ × ℝ → ℝ := fun p ↦
    ∫ τ in (0 : ℝ)..p.2, kernelPhi μ q τ * regHypE 0 (μ * ξ * (p.1 - τ) / 4)
  let H : (ℝ × ℝ) × ℝ → ℝ := fun q' ↦
    q'.1.2 * (kernelPhi μ q (q'.1.2 * q'.2) *
      regHypE 0 (μ * ξ * (q'.1.1 - q'.1.2 * q'.2) / 4))
  have hG_eq : G = fun p ↦ ∫ s in (0 : ℝ)..1, H (p, s) := by
    ext p
    rcases eq_or_ne p.2 0 with h0 | hp2
    · simp [G, H, h0]
    · dsimp [G, H]
      rw [intervalIntegral.integral_const_mul]
      have h := intervalIntegral.integral_comp_mul_left
        (fun τ ↦ kernelPhi μ q τ * regHypE 0 (μ * ξ * (p.1 - τ) / 4)) hp2
        (a := (0 : ℝ)) (b := 1)
      rw [mul_zero, mul_one] at h
      have h' := congrArg (fun x ↦ p.2 * x) h
      simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp2, one_mul] at h'
      exact h'.symm
  have hH : ContDiff ℝ ∞ H := by
    have hPhi := (contDiff_kernelPhi μ q).comp
      (by fun_prop : ContDiff ℝ ∞ fun q' : (ℝ × ℝ) × ℝ ↦ q'.1.2 * q'.2)
    have hE := (contDiff_regHypE 0).comp
      (by fun_prop : ContDiff ℝ ∞ fun q' : (ℝ × ℝ) × ℝ ↦ μ * ξ * (q'.1.1 - q'.1.2 * q'.2) / 4)
    exact (contDiff_snd.comp contDiff_fst).mul (hPhi.mul hE)
  have hG_cd : ContDiff ℝ ∞ G := by
    rw [hG_eq]; exact contDiff_intervalIntegral_zero_one hH
  have hG_fst : partialFst G (η, η) =
      ∫ τ in (0 : ℝ)..η, kernelPhi μ q τ * (μ * ξ / 4) * regHypE 1 (μ * ξ * (η - τ) / 4) := by
    let K : ℝ × ℝ → ℝ := fun p ↦ kernelPhi μ q p.2 * regHypE 0 (μ * ξ * (p.1 - p.2) / 4)
    have hK : ContDiffOn ℝ 1 K univ := by
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ kernelPhi μ q p.2 :=
        (contDiff_kernelPhi μ q).comp contDiff_snd
      have h2 := (contDiff_regHypE 0).comp
        (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ μ * ξ * (p.1 - p.2) / 4)
      exact ((h1.mul h2).of_le (by simp)).contDiffOn
    have hres := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hK
      (x₀ := η) (a := (0 : ℝ)) (b := η) (subset_univ _)).2
    rw [partialFst_def]
    change deriv (fun x ↦ ∫ τ in (0 : ℝ)..η, K (x, τ)) η = _
    rw [hres.deriv]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have harg : HasDerivAt (fun x : ℝ ↦ μ * ξ * (x - τ) / 4) (μ * ξ / 4) η := by
      simpa using (((hasDerivAt_id η).sub_const τ).const_mul (μ * ξ)).div_const 4
    have hd_slice : HasDerivAt (fun x ↦ K (x, τ))
        (kernelPhi μ q τ * (μ * ξ / 4) * regHypE 1 (μ * ξ * (η - τ) / 4)) η := by
      have h := ((hasDerivAt_regHypE 0 _).comp η harg).const_mul (kernelPhi μ q τ)
      refine h.congr_deriv ?_
      ring
    have hd_full := ((hK.contDiffAt (isOpen_univ.mem_nhds (mem_univ (η, τ)))).differentiableAt
      one_ne_zero).hasFDerivAt
    rw [hd_full.hasDerivAt_fst.unique hd_slice]
  have hG_snd : partialSnd G (η, η) = kernelPhi μ q η := by
    let g : ℝ → ℝ := fun τ ↦ kernelPhi μ q τ * regHypE 0 (μ * ξ * (η - τ) / 4)
    have hg : Continuous g :=
      (contDiff_kernelPhi μ q).continuous.mul
        ((contDiff_regHypE 0).continuous.comp (by fun_prop))
    have hftc := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 η)
      (hg.stronglyMeasurableAtFilter volume (𝓝 η)) hg.continuousAt
    rw [partialSnd_def]
    change deriv (fun v ↦ ∫ τ in (0 : ℝ)..v, g τ) η = kernelPhi μ q η
    rw [hftc.deriv]
    simp [g]
  have hcurve := hasDerivAt_comp_curve isOpen_univ (hG_cd.of_le (by simp)).contDiffOn
    (x := id) (y := id) (x' := 1) (y' := 1) (t := η) (mem_univ _)
    (hasDerivAt_id η) (hasDerivAt_id η)
  have hdiag : (fun s ↦ G (id s, id s)) = fun s ↦ kernelF μ q (ξ, s) := rfl
  rw [hdiag, one_smul, one_smul] at hcurve
  rw [partialSnd_def]
  change deriv (fun s ↦ kernelF μ q (ξ, s)) η = _
  rw [hcurve.deriv]
  dsimp only [id_eq]
  rw [hG_fst, hG_snd]
  ring

private theorem partialFst_partialSnd_kernelF (μ q ξ η : ℝ) :
    partialFst (partialSnd (kernelF μ q)) (ξ, η) = (μ / 4) * kernelF μ q (ξ, η) := by
  have heq : (fun x : ℝ ↦ partialSnd (kernelF μ q) (x, η)) = fun x : ℝ ↦
      kernelPhi μ q η +
        ∫ τ in (0 : ℝ)..η, kernelPhi μ q τ * (μ * x / 4) * regHypE 1 (μ * x * (η - τ) / 4) := by
    ext x; exact partialSnd_kernelF μ q x η
  rw [partialFst_def]
  change deriv (fun x ↦ partialSnd (kernelF μ q) (x, η)) ξ = _
  rw [heq]
  let K : ℝ × ℝ → ℝ := fun p ↦
    kernelPhi μ q p.2 * (μ * p.1 / 4) * regHypE 1 (μ * p.1 * (η - p.2) / 4)
  have hK : ContDiffOn ℝ 1 K univ := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ kernelPhi μ q p.2 * (μ * p.1 / 4)) :=
      ((contDiff_kernelPhi μ q).comp contDiff_snd).mul (by fun_prop)
    have h2 := (contDiff_regHypE 1).comp
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ μ * p.1 * (η - p.2) / 4)
    exact ((h1.mul h2).of_le (by simp)).contDiffOn
  have hres := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hK
    (x₀ := ξ) (a := (0 : ℝ)) (b := η) (subset_univ _)).2
  have hfull : HasDerivAt
      (fun x ↦ kernelPhi μ q η + ∫ τ in (0 : ℝ)..η, K (x, τ))
      (0 + ∫ τ in (0 : ℝ)..η, fderiv ℝ K (ξ, τ) (1, 0)) ξ :=
    (hasDerivAt_const ξ (kernelPhi μ q η)).fun_add hres
  rw [hfull.deriv, zero_add, kernelF, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have h1 : HasDerivAt (fun x : ℝ ↦ μ * x / 4) (μ / 4) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul μ).div_const 4
  have harg : HasDerivAt (fun x : ℝ ↦ μ * x * (η - τ) / 4) (μ * (η - τ) / 4) ξ := by
    have hmul : HasDerivAt (fun x : ℝ ↦ μ * x * (η - τ)) (μ * (η - τ)) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul μ).mul_const (η - τ)
    exact hmul.div_const 4
  have h2 : HasDerivAt (fun x ↦ regHypE 1 (μ * x * (η - τ) / 4))
      (regHypE 2 (μ * ξ * (η - τ) / 4) * (μ * (η - τ) / 4)) ξ :=
    (hasDerivAt_regHypE 1 _).comp ξ harg
  have hd_slice : HasDerivAt (fun x ↦ K (x, τ))
      ((μ / 4) * (kernelPhi μ q τ * regHypE 0 (μ * ξ * (η - τ) / 4))) ξ := by
    have h := (h1.const_mul (kernelPhi μ q τ)).fun_mul h2
    refine h.congr_deriv ?_
    have hrec := regHypE_recurrence 0 (μ * ξ * (η - τ) / 4)
    simp only [Nat.zero_add, Nat.cast_one] at hrec
    calc kernelPhi μ q τ * (μ / 4) * regHypE 1 (μ * ξ * (η - τ) / 4) +
          kernelPhi μ q τ * (μ * ξ / 4) *
            (regHypE 2 (μ * ξ * (η - τ) / 4) * (μ * (η - τ) / 4))
        = (μ / 4) * (kernelPhi μ q τ * (1 * regHypE 1 (μ * ξ * (η - τ) / 4) +
            (μ * ξ * (η - τ) / 4) * regHypE 2 (μ * ξ * (η - τ) / 4))) := by ring
      _ = (μ / 4) * (kernelPhi μ q τ * regHypE 0 (μ * ξ * (η - τ) / 4)) := by rw [← hrec]
  have hd_full := ((hK.contDiffAt (isOpen_univ.mem_nhds (mem_univ (ξ, τ)))).differentiableAt
    one_ne_zero).hasFDerivAt
  rw [hd_full.hasDerivAt_fst.unique hd_slice]

private theorem robin_identity_kernelF (μ q x : ℝ) :
    (1 / 2 : ℝ) * x * regHypE 1 (μ * x ^ 2 / 4) +
      partialFst (kernelF μ q) (x, x) - partialSnd (kernelF μ q) (x, x) -
      q * kernelF μ q (x, x) = 0 := by
  let Φ : ℝ → ℝ := kernelPhi μ q
  let Φ' : ℝ → ℝ := deriv Φ
  let B : ℝ → ℝ := fun τ ↦
    (x - τ) * (Φ' τ + q * Φ τ) * regHypE 1 (μ * x * (x - τ) / 4) +
      Φ τ * regHypE 0 (μ * x * (x - τ) / 4)
  have hΦ_cd : ContDiff ℝ ∞ Φ := contDiff_kernelPhi μ q
  have hΦ'1 : ∀ τ, HasDerivAt Φ (Φ' τ) τ := fun τ ↦
    (hΦ_cd.differentiable (by simp) τ).hasDerivAt
  have hΦ'_cd : ContDiff ℝ ∞ Φ' := by
    have heq : Φ' = fun t ↦ fderiv ℝ Φ t 1 := by
      ext t; rw [fderiv_eq_smul_deriv]; simp [Φ']
    rw [heq]
    exact (hΦ_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hΦ'2 : ∀ τ, HasDerivAt Φ' ((μ / 4) * Φ τ - q * Φ' τ) τ := fun τ ↦ by
    have hd : HasDerivAt Φ' (deriv Φ' τ) τ := (hΦ'_cd.differentiable (by simp) τ).hasDerivAt
    refine hd.congr_deriv ?_
    linarith [kernelPhi_ode μ q τ]
  have hB : ∀ τ, HasDerivAt B
      (-q * Φ τ * regHypE 0 (μ * x * (x - τ) / 4) -
        (μ / 4) * τ * Φ τ * regHypE 1 (μ * x * (x - τ) / 4)) τ := by
    intro τ
    have hxm : HasDerivAt (fun s : ℝ ↦ x - s) (-1) τ := (hasDerivAt_id τ).const_sub x
    have hw : HasDerivAt (fun s : ℝ ↦ μ * x * (x - s) / 4) (-(μ * x / 4)) τ := by
      have hmul := (hxm.const_mul (μ * x)).div_const 4
      refine hmul.congr_deriv ?_; ring
    have hE1 : HasDerivAt (fun s ↦ regHypE 1 (μ * x * (x - s) / 4))
        (regHypE 2 (μ * x * (x - τ) / 4) * (-(μ * x / 4))) τ :=
      (hasDerivAt_regHypE 1 _).comp τ hw
    have hE0 : HasDerivAt (fun s ↦ regHypE 0 (μ * x * (x - s) / 4))
        (regHypE 1 (μ * x * (x - τ) / 4) * (-(μ * x / 4))) τ :=
      (hasDerivAt_regHypE 0 _).comp τ hw
    have hcomb : HasDerivAt (fun s ↦ Φ' s + q * Φ s)
        (((μ / 4) * Φ τ - q * Φ' τ) + q * Φ' τ) τ :=
      (hΦ'2 τ).fun_add ((hΦ'1 τ).const_mul q)
    have hprod1 : HasDerivAt (fun s ↦ (x - s) * (Φ' s + q * Φ s))
        (-1 * (Φ' τ + q * Φ τ) + (x - τ) * ((μ / 4 * Φ τ - q * Φ' τ) + q * Φ' τ)) τ :=
      hxm.fun_mul hcomb
    have hterm1 := hprod1.fun_mul hE1
    have hterm2 := (hΦ'1 τ).fun_mul hE0
    have hsum : HasDerivAt B _ τ := hterm1.fun_add hterm2
    refine hsum.congr_deriv ?_
    have hrec := regHypE_recurrence 0 (μ * x * (x - τ) / 4)
    simp only [Nat.zero_add, Nat.cast_one] at hrec
    have hE0' : regHypE 0 (μ * x * (x - τ) / 4) - regHypE 1 (μ * x * (x - τ) / 4) =
        (μ * x * (x - τ) / 4) * regHypE 2 (μ * x * (x - τ) / 4) := by linarith
    calc ((-1 * (Φ' τ + q * Φ τ) + (x - τ) * ((μ / 4 * Φ τ - q * Φ' τ) + q * Φ' τ)) *
          regHypE 1 (μ * x * (x - τ) / 4) +
          (x - τ) * (Φ' τ + q * Φ τ) * (regHypE 2 (μ * x * (x - τ) / 4) * -(μ * x / 4))) +
          (Φ' τ * regHypE 0 (μ * x * (x - τ) / 4) +
            Φ τ * (regHypE 1 (μ * x * (x - τ) / 4) * -(μ * x / 4)))
        = Φ' τ * (regHypE 0 (μ * x * (x - τ) / 4) - regHypE 1 (μ * x * (x - τ) / 4) -
            (μ * x * (x - τ) / 4) * regHypE 2 (μ * x * (x - τ) / 4)) -
          q * Φ τ * (1 * regHypE 1 (μ * x * (x - τ) / 4) +
            (μ * x * (x - τ) / 4) * regHypE 2 (μ * x * (x - τ) / 4)) -
          (μ / 4) * τ * Φ τ * regHypE 1 (μ * x * (x - τ) / 4) := by ring
      _ = -q * Φ τ * regHypE 0 (μ * x * (x - τ) / 4) -
          (μ / 4) * τ * Φ τ * regHypE 1 (μ * x * (x - τ) / 4) := by
          rw [hE0', sub_self, mul_zero, zero_sub, ← hrec]; ring
  have hcE0 : Continuous (fun τ : ℝ ↦ regHypE 0 (μ * x * (x - τ) / 4)) :=
    (contDiff_regHypE 0).continuous.comp (by fun_prop)
  have hcE1 : Continuous (fun τ : ℝ ↦ regHypE 1 (μ * x * (x - τ) / 4)) :=
    (contDiff_regHypE 1).continuous.comp (by fun_prop)
  have hrhs_cont : Continuous (fun τ ↦
      -q * Φ τ * regHypE 0 (μ * x * (x - τ) / 4) -
        (μ / 4) * τ * Φ τ * regHypE 1 (μ * x * (x - τ) / 4)) :=
    ((continuous_const.mul hΦ_cd.continuous).mul hcE0).sub
      (((continuous_const.mul continuous_id).mul hΦ_cd.continuous).mul hcE1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := B) (a := (0 : ℝ)) (b := x) (fun τ _ ↦ hB τ) (hrhs_cont.intervalIntegrable 0 x)
  have hBx : B x = Φ x := by simp [B]
  have hB0 : B 0 = (1 / 2 : ℝ) * x * regHypE 1 (μ * x ^ 2 / 4) := by
    have h0 : Φ 0 = 0 := kernelPhi_zero μ q
    have h'0 : Φ' 0 = 1 / 2 := deriv_kernelPhi_zero μ q
    simp only [B, sub_zero, h0, mul_zero, add_zero, h'0, zero_mul]
    rw [show μ * x * x / 4 = μ * x ^ 2 / 4 by ring]
    ring
  rw [hBx, hB0] at hftc
  have hint1 : IntervalIntegrable (fun τ ↦ -q * Φ τ * regHypE 0 (μ * x * (x - τ) / 4))
      volume 0 x :=
    ((continuous_const.mul hΦ_cd.continuous).mul hcE0).intervalIntegrable 0 x
  have hint2 : IntervalIntegrable (fun τ ↦ (μ / 4) * τ * Φ τ * regHypE 1 (μ * x * (x - τ) / 4))
      volume 0 x :=
    (((continuous_const.mul continuous_id).mul hΦ_cd.continuous).mul hcE1).intervalIntegrable 0 x
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  have hr1 : ∫ τ in (0 : ℝ)..x, -q * Φ τ * regHypE 0 (μ * x * (x - τ) / 4) =
      -q * kernelF μ q (x, x) := by
    rw [kernelF, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp [Φ]; ring
  have hr2 : ∫ τ in (0 : ℝ)..x, (μ / 4) * τ * Φ τ * regHypE 1 (μ * x * (x - τ) / 4) =
      partialSnd (kernelF μ q) (x, x) - Φ x - partialFst (kernelF μ q) (x, x) := by
    rw [partialFst_kernelF, partialSnd_kernelF]
    have ha : IntervalIntegrable (fun τ ↦ Φ τ * (μ * x / 4) * regHypE 1 (μ * x * (x - τ) / 4))
        volume 0 x :=
      ((hΦ_cd.continuous.mul continuous_const).mul hcE1).intervalIntegrable 0 x
    have hb : IntervalIntegrable
        (fun τ ↦ Φ τ * (μ * (x - τ) / 4) * regHypE 1 (μ * x * (x - τ) / 4)) volume 0 x :=
      ((hΦ_cd.continuous.mul (by fun_prop)).mul hcE1).intervalIntegrable 0 x
    have hdiff : (Φ x + ∫ τ in (0 : ℝ)..x,
        Φ τ * (μ * x / 4) * regHypE 1 (μ * x * (x - τ) / 4)) - Φ x -
        ∫ τ in (0 : ℝ)..x, Φ τ * (μ * (x - τ) / 4) * regHypE 1 (μ * x * (x - τ) / 4) =
        ∫ τ in (0 : ℝ)..x,
          (Φ τ * (μ * x / 4) * regHypE 1 (μ * x * (x - τ) / 4) -
            Φ τ * (μ * (x - τ) / 4) * regHypE 1 (μ * x * (x - τ) / 4)) := by
      rw [add_sub_cancel_left, ← intervalIntegral.integral_sub ha hb]
    rw [hdiff]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    dsimp [Φ]; ring
  rw [hr1, hr2] at hftc
  linarith

/-! ### 2. Feedback Kernels `K_gen`, `kernelK`, and `kernelL` -/

/-- Parametric closed-form kernel `K_gen μ q (x, z)` from `(6)`. -/
def K_gen (μ q : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(μ / 2) * p.1 * regHypE 1 (μ * (p.1 ^ 2 - p.2 ^ 2) / 4) +
    q * μ * ∫ τ in (0 : ℝ)..(p.1 - p.2),
      Real.exp (-q * τ / 2) * sinhcDiv (μ + q ^ 2) τ *
        regHypE 0 (μ * (p.1 + p.2) * (p.1 - p.2 - τ) / 4)

/-- Closed-form state-feedback backstepping kernel `k(x, z)` from `(6)`. -/
def kernelK (c₀ q : ℝ) (p : ℝ × ℝ) : ℝ := K_gen c₀ q p

/-- Closed-form inverse feedback kernel `l(x, z) = -K_gen(-c₀, q)(x, z)` for `(10)`. -/
def kernelL (c₀ q : ℝ) (p : ℝ × ℝ) : ℝ := -K_gen (-c₀) q p

theorem K_gen_def (μ q : ℝ) (p : ℝ × ℝ) :
    K_gen μ q p = -(μ / 2) * p.1 * regHypE 1 (μ * (p.1 ^ 2 - p.2 ^ 2) / 4) +
      q * μ * ∫ τ in (0 : ℝ)..(p.1 - p.2),
        Real.exp (-q * τ / 2) * sinhcDiv (μ + q ^ 2) τ *
          regHypE 0 (μ * (p.1 + p.2) * (p.1 - p.2 - τ) / 4) := by rfl

theorem kernelK_def (c₀ q : ℝ) (p : ℝ × ℝ) : kernelK c₀ q p = K_gen c₀ q p := by rfl

theorem kernelL_def (c₀ q : ℝ) (p : ℝ × ℝ) : kernelL c₀ q p = -K_gen (-c₀) q p := by rfl

private theorem K_gen_eq_char (μ q : ℝ) (p : ℝ × ℝ) :
    K_gen μ q p =
      -(μ / 4) * linWave 1 μ (p.1 + p.2, p.1 - p.2) +
        q * μ * kernelF μ q (p.1 + p.2, p.1 - p.2) := by
  rw [K_gen_def, linWave_def, kernelF]
  have h1 : (p.1 + p.2) + 1 * (p.1 - p.2) = 2 * p.1 := by ring
  have h2 : μ * (p.1 + p.2) * (p.1 - p.2) / 4 = μ * (p.1 ^ 2 - p.2 ^ 2) / 4 := by ring
  rw [h1, h2]
  simp only [kernelPhi, mul_assoc]
  ring

/-- `K_gen μ q` is `C^∞` on all of `ℝ × ℝ`. -/
theorem contDiff_K_gen (μ q : ℝ) : ContDiff ℝ ∞ (K_gen μ q) := by
  have heq : K_gen μ q = fun p ↦
      -(μ / 4) * linWave 1 μ (p.1 + p.2, p.1 - p.2) +
        q * μ * kernelF μ q (p.1 + p.2, p.1 - p.2) := by
    ext p; exact K_gen_eq_char μ q p
  rw [heq]
  have hlin : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1 - p.2)) := by fun_prop
  exact (contDiff_const.mul ((contDiff_linWave 1 μ).comp hlin)).add
    (contDiff_const.mul ((contDiff_kernelF μ q).comp hlin))

/-- `K_gen μ q` satisfies `IsKernelKTypeSolOn μ (-(μ / 2)) q`. -/
theorem isKernelKTypeSolOn_K_gen (μ q : ℝ) :
    IsKernelKTypeSolOn μ (-(μ / 2)) q (K_gen μ q) := by
  have hCD : ContDiff ℝ ∞ (K_gen μ q) := contDiff_K_gen μ q
  have hCD2 : ContDiff ℝ 2 (K_gen μ q) := hCD.of_le (by simp)
  rw [isKernelKTypeSolOn_iff]
  refine ⟨hCD2.contDiffOn, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [triPartialFst_triPartialFst_eq_of_contDiff hCD2 hp,
      triPartialSnd_triPartialSnd_eq_of_contDiff hCD2 hp]
    let F : ℝ × ℝ → ℝ := fun q' ↦ -(μ / 4) * linWave 1 μ q' + q * μ * kernelF μ q q'
    have hF_cd : ContDiff ℝ 2 F :=
      ((contDiff_const.mul (contDiff_linWave 1 μ)).add
        (contDiff_const.mul (contDiff_kernelF μ q))).of_le (by simp)
    have hF_char : ∀ ξ η : ℝ, partialFst (partialSnd F) (ξ, η) = (μ / 4) * F (ξ, η) := by
      intro ξ η
      have hS1 : ∀ u v, partialSnd F (u, v) =
          -(μ / 4) * partialSnd (linWave 1 μ) (u, v) +
            q * μ * partialSnd (kernelF μ q) (u, v) := fun u v ↦ by
        have d1 : HasDerivAt (fun y ↦ -(μ / 4) * linWave 1 μ (u, y))
            (-(μ / 4) * partialSnd (linWave 1 μ) (u, v)) v :=
          (((contDiff_linWave 1 μ).differentiable (by simp)
            (u, v)).hasFDerivAt.hasDerivAt_snd).const_mul (-(μ / 4)) |>.congr_deriv
            (by rw [((contDiff_linWave 1 μ).differentiable (by simp)
              (u, v)).hasFDerivAt.partialSnd_eq])
        have d2 : HasDerivAt (fun y ↦ q * μ * kernelF μ q (u, y))
            (q * μ * partialSnd (kernelF μ q) (u, v)) v :=
          (((contDiff_kernelF μ q).differentiable (by simp)
            (u, v)).hasFDerivAt.hasDerivAt_snd).const_mul (q * μ) |>.congr_deriv
            (by rw [((contDiff_kernelF μ q).differentiable (by simp)
              (u, v)).hasFDerivAt.partialSnd_eq])
        have hsum : HasDerivAt (fun y ↦ F (u, y))
            (-(μ / 4) * partialSnd (linWave 1 μ) (u, v) +
              q * μ * partialSnd (kernelF μ q) (u, v)) v :=
          d1.fun_add d2
        rw [partialSnd_def]
        exact hsum.deriv
      have hPS_eq : (fun u ↦ partialSnd F (u, η)) = fun u ↦
          -(μ / 4) * partialSnd (linWave 1 μ) (u, η) +
            q * μ * partialSnd (kernelF μ q) (u, η) := funext fun u ↦ hS1 u η
      have hlw_pS : ContDiff ℝ 1 (partialSnd (linWave 1 μ)) :=
        contDiff_partialSnd (n := 1) ((contDiff_linWave 1 μ).of_le (by simp))
      have hkf_pS : ContDiff ℝ 1 (partialSnd (kernelF μ q)) :=
        contDiff_partialSnd (n := 1) ((contDiff_kernelF μ q).of_le (by simp))
      have d1 : HasDerivAt (fun u ↦ -(μ / 4) * partialSnd (linWave 1 μ) (u, η))
          (-(μ / 4) * partialFst (partialSnd (linWave 1 μ)) (ξ, η)) ξ := by
        have h := ((hlw_pS.differentiable one_ne_zero (ξ, η)).hasFDerivAt.hasDerivAt_fst).const_mul
          (-(μ / 4))
        simpa [((hlw_pS.differentiable one_ne_zero (ξ, η)).hasFDerivAt.partialFst_eq)] using h
      have d2 : HasDerivAt (fun u ↦ q * μ * partialSnd (kernelF μ q) (u, η))
          (q * μ * partialFst (partialSnd (kernelF μ q)) (ξ, η)) ξ := by
        have h := ((hkf_pS.differentiable one_ne_zero (ξ, η)).hasFDerivAt.hasDerivAt_fst).const_mul
          (q * μ)
        simpa [((hkf_pS.differentiable one_ne_zero (ξ, η)).hasFDerivAt.partialFst_eq)] using h
      rw [partialFst_def]
      change deriv (fun u ↦ partialSnd F (u, η)) ξ = _
      rw [hPS_eq, (d1.fun_add d2).deriv, partialFst_partialSnd_linWave,
        partialFst_partialSnd_kernelF]
      dsimp [F]
      ring
    have heqK : K_gen μ q = fun q' ↦ F (q'.1 + q'.2, q'.1 - q'.2) := by
      ext q'; exact K_gen_eq_char μ q q'
    rw [heqK]
    exact wave_of_char_fwd hF_cd μ hF_char p.1 p.2
  · intro x hx
    have hx_tri : (x, x) ∈ kernelTriangle := by simp [hx.1, hx.2]
    rw [triPartialFst_eq_of_contDiff hCD2 hx_tri, triPartialSnd_eq_of_contDiff hCD2 hx_tri]
    have hdiag : (fun s : ℝ ↦ K_gen μ q (s, s)) = fun s : ℝ ↦ -(μ / 2) * s := by
      ext s; simp [K_gen_def]
    have hline : HasDerivAt (fun s : ℝ ↦ K_gen μ q (s, s))
        (partialFst (K_gen μ q) (x, x) + partialSnd (K_gen μ q) (x, x)) x := by
      have h := hasDerivAt_comp_curve isOpen_univ (hCD.of_le (by simp)).contDiffOn
        (x := id) (y := id) (x' := 1) (y' := 1) (t := x) (mem_univ _)
        (hasDerivAt_id x) (hasDerivAt_id x)
      simpa using h
    have hlin : HasDerivAt (fun s : ℝ ↦ -(μ / 2) * s) (-(μ / 2)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(μ / 2))
    rw [hdiag] at hline
    exact hline.unique hlin
  · intro x hx
    have hx_tri : (x, 0) ∈ kernelTriangle := by simp [hx.1, hx.2]
    rw [triPartialSnd_eq_of_contDiff hCD2 hx_tri]
    let T1 : ℝ × ℝ → ℝ := fun p ↦ -(μ / 2) * p.1 * regHypE 1 (μ * (p.1 ^ 2 - p.2 ^ 2) / 4)
    have hT1_z : HasDerivAt (fun z : ℝ ↦ T1 (x, z)) 0 0 := by
      have harg : HasDerivAt (fun z : ℝ ↦ μ * (x ^ 2 - z ^ 2) / 4) 0 0 := by
        have hz2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) 0 0 := by
          simpa using hasDerivAt_pow 2 (0 : ℝ)
        have h := (((hasDerivAt_const (0 : ℝ) (x ^ 2)).sub hz2).const_mul μ).div_const 4
        simpa using h
      have h := ((hasDerivAt_regHypE 1 _).comp 0 harg).const_mul (-(μ / 2) * x)
      simpa [T1, mul_assoc] using h
    have hF_cd := contDiff_kernelF μ q
    have hF_z : HasDerivAt (fun z : ℝ ↦ kernelF μ q (x + z, x - z))
        (partialFst (kernelF μ q) (x, x) - partialSnd (kernelF μ q) (x, x)) 0 := by
      have hc := hasDerivAt_comp_curve isOpen_univ (hF_cd.of_le (by simp)).contDiffOn
        (x := fun z ↦ x + z) (y := fun z ↦ x - z) (x' := 1) (y' := -1) (t := 0) (mem_univ _)
        ((hasDerivAt_id 0).const_add x) ((hasDerivAt_id 0).const_sub x)
      simpa [sub_eq_add_neg] using hc
    have hK_z : HasDerivAt (fun z : ℝ ↦ K_gen μ q (x, z))
        (q * μ * (partialFst (kernelF μ q) (x, x) - partialSnd (kernelF μ q) (x, x))) 0 := by
      have heq : (fun z : ℝ ↦ K_gen μ q (x, z)) =
          fun z : ℝ ↦ T1 (x, z) + q * μ * kernelF μ q (x + z, x - z) := by
        ext z
        simp only [K_gen_def, T1, kernelF, kernelPhi, mul_assoc]
      rw [heq]
      have h := hT1_z.fun_add (hF_z.const_mul (q * μ))
      simpa using h
    rw [partialSnd_def]
    change deriv (fun z ↦ K_gen μ q (x, z)) 0 = _
    rw [hK_z.deriv, K_gen_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero]
    have hF_val : ∫ τ in (0 : ℝ)..x,
        Real.exp (-q * τ / 2) * sinhcDiv (μ + q ^ 2) τ *
          regHypE 0 (μ * x * (x - τ) / 4) = kernelF μ q (x, x) := by
      simp only [kernelF, kernelPhi, mul_assoc]
    rw [hF_val]
    have hrob := congrArg (fun t ↦ q * μ * t) (robin_identity_kernelF μ q x)
    linarith
  · simp [K_gen_def]

/-- `kernelK c₀ q` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_kernelK (c₀ q : ℝ) : ContDiff ℝ ∞ (kernelK c₀ q) :=
  contDiff_K_gen c₀ q

/-- `kernelL c₀ q` is `C^∞` on `ℝ × ℝ`. -/
theorem contDiff_kernelL (c₀ q : ℝ) : ContDiff ℝ ∞ (kernelL c₀ q) :=
  (contDiff_K_gen (-c₀) q).neg

/-- `kernelK c₀ q` solves `(5)`. -/
theorem kernelK_isKernelKTypeSolOn (c₀ q : ℝ) :
    IsKernelKTypeSolOn c₀ (-(c₀ / 2)) q (kernelK c₀ q) :=
  isKernelKTypeSolOn_K_gen c₀ q

/-- `kernelL c₀ q` solves `(10)`. -/
theorem kernelL_isKernelKTypeSolOn (c₀ q : ℝ) :
    IsKernelKTypeSolOn (-c₀) (-(c₀ / 2)) q (kernelL c₀ q) := by
  have hK := isKernelKTypeSolOn_K_gen (-c₀) q
  rw [isKernelKTypeSolOn_iff] at hK ⊢
  have hL_eq : kernelL c₀ q = fun p ↦ -K_gen (-c₀) q p := funext (kernelL_def c₀ q)
  have hCD : ContDiff ℝ 2 (K_gen (-c₀) q) := (contDiff_K_gen (-c₀) q).of_le (by simp)
  have hCDL : ContDiff ℝ 2 (kernelL c₀ q) := by rw [hL_eq]; exact hCD.neg
  have hp1 : ∀ p, partialFst (kernelL c₀ q) p = -partialFst (K_gen (-c₀) q) p := fun p ↦ by
    rw [hL_eq, partialFst_neg]
  have hp2 : ∀ p, partialSnd (kernelL c₀ q) p = -partialSnd (K_gen (-c₀) q) p := fun p ↦ by
    rw [hL_eq, partialSnd_neg]
  have hp11 : ∀ p, partialFst (partialFst (kernelL c₀ q)) p =
      -partialFst (partialFst (K_gen (-c₀) q)) p := fun p ↦ by
    have : partialFst (kernelL c₀ q) = fun q' ↦ -partialFst (K_gen (-c₀) q) q' := funext hp1
    rw [this, partialFst_neg]
  have hp22 : ∀ p, partialSnd (partialSnd (kernelL c₀ q)) p =
      -partialSnd (partialSnd (K_gen (-c₀) q)) p := fun p ↦ by
    have : partialSnd (kernelL c₀ q) = fun q' ↦ -partialSnd (K_gen (-c₀) q) q' := funext hp2
    rw [this, partialSnd_neg]
  refine ⟨hK.1.neg, fun p hp ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have hK_eq := hK.2.1 p hp
    rw [triPartialFst_triPartialFst_eq_of_contDiff hCD hp,
      triPartialSnd_triPartialSnd_eq_of_contDiff hCD hp] at hK_eq
    rw [triPartialFst_triPartialFst_eq_of_contDiff hCDL hp,
      triPartialSnd_triPartialSnd_eq_of_contDiff hCDL hp, hp11, hp22, kernelL_def]
    linarith
  · have hxx : (x, x) ∈ kernelTriangle := by simp [hx.1, hx.2]
    have hK_eq := hK.2.2.1 x hx
    rw [triPartialFst_eq_of_contDiff hCD hxx, triPartialSnd_eq_of_contDiff hCD hxx] at hK_eq
    rw [triPartialFst_eq_of_contDiff hCDL hxx, triPartialSnd_eq_of_contDiff hCDL hxx, hp1, hp2]
    linarith
  · have hx0 : (x, 0) ∈ kernelTriangle := by simp [hx.1, hx.2]
    have hK_eq := hK.2.2.2.1 x hx
    rw [triPartialSnd_eq_of_contDiff hCD hx0] at hK_eq
    rw [triPartialSnd_eq_of_contDiff hCDL hx0, hp2, kernelL_def]
    linarith
  · simp [kernelL_def, hK.2.2.2.2]

/-- Closed-form Bessel formula `(6)` for `kernelK c₀ q (x, z)` when `0 < c₀` and `0 ≤ z < x ≤ 1`. -/
theorem kernelK_eq_bessel {c₀ : ℝ} (hc₀ : 0 < c₀) (q : ℝ) {x z : ℝ} (hz : 0 ≤ z) (hzx : z < x) :
    kernelK c₀ q (x, z) =
      -c₀ * x * (Real.besselI 1 (√(c₀ * (x ^ 2 - z ^ 2))) / √(c₀ * (x ^ 2 - z ^ 2))) +
        (q * c₀ / √(c₀ + q ^ 2)) * ∫ τ in (0 : ℝ)..(x - z),
          Real.exp (-q * τ / 2) *
            Real.besselI 0 (√(c₀ * (x + z) * (x - z - τ))) *
            Real.sinh (√(c₀ + q ^ 2) / 2 * τ) := by
  have hxz_pos : 0 < x ^ 2 - z ^ 2 := by nlinarith
  have hw_pos : 0 < c₀ * (x ^ 2 - z ^ 2) / 4 := by positivity
  have hcxz_pos : 0 < c₀ * (x ^ 2 - z ^ 2) := by positivity
  have hw_sq : 2 * √(c₀ * (x ^ 2 - z ^ 2) / 4) = √(c₀ * (x ^ 2 - z ^ 2)) := by
    rw [show c₀ * (x ^ 2 - z ^ 2) / 4 = (c₀ * (x ^ 2 - z ^ 2)) * (1 / 2) ^ 2 by ring,
      Real.sqrt_mul hcxz_pos.le, Real.sqrt_sq (by norm_num)]
    ring
  have hw_half : √(c₀ * (x ^ 2 - z ^ 2) / 4) = √(c₀ * (x ^ 2 - z ^ 2)) / 2 := by linarith
  have h1 := regHypE_one_eq_besselI_div hw_pos
  rw [hw_sq, hw_half] at h1
  have hterm1 : -(c₀ / 2) * x * regHypE 1 (c₀ * (x ^ 2 - z ^ 2) / 4) =
      -c₀ * x * (Real.besselI 1 (√(c₀ * (x ^ 2 - z ^ 2))) / √(c₀ * (x ^ 2 - z ^ 2))) := by
    rw [h1]
    have hsqrt_ne : √(c₀ * (x ^ 2 - z ^ 2)) ≠ 0 := (Real.sqrt_pos.2 hcxz_pos).ne'
    field_simp [hsqrt_ne]
  have hα : 0 < c₀ + q ^ 2 := by positivity
  have hint : ∫ τ in (0 : ℝ)..(x - z),
      Real.exp (-q * τ / 2) * sinhcDiv (c₀ + q ^ 2) τ *
        regHypE 0 (c₀ * (x + z) * (x - z - τ) / 4) =
      (√(c₀ + q ^ 2))⁻¹ * ∫ τ in (0 : ℝ)..(x - z),
        Real.exp (-q * τ / 2) * Real.besselI 0 (√(c₀ * (x + z) * (x - z - τ))) *
          Real.sinh (√(c₀ + q ^ 2) / 2 * τ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le (sub_nonneg.2 hzx.le)] at hτ
    have h1τ : 0 ≤ x - z - τ := sub_nonneg.2 hτ.2
    have h2τ : 0 ≤ x + z := by linarith
    have hwτ_nonneg : 0 ≤ c₀ * (x + z) * (x - z - τ) := by positivity
    have hwτ : 0 ≤ c₀ * (x + z) * (x - z - τ) / 4 := by positivity
    have h0 := regHypE_zero_eq_besselI hwτ
    have h0sq : 2 * √(c₀ * (x + z) * (x - z - τ) / 4) = √(c₀ * (x + z) * (x - z - τ)) := by
      rw [show c₀ * (x + z) * (x - z - τ) / 4 =
        (c₀ * (x + z) * (x - z - τ)) * (1 / 2) ^ 2 by ring,
        Real.sqrt_mul hwτ_nonneg, Real.sqrt_sq (by norm_num)]
      ring
    rw [h0sq] at h0
    rw [h0, sinhcDiv_eq_sinh_div hα]
    have hmul : √(c₀ + q ^ 2) * τ / 2 = √(c₀ + q ^ 2) / 2 * τ := by ring
    rw [hmul]
    ring
  rw [kernelK_def, K_gen_def, hterm1, hint]
  ring

end Papers.arxiv_2406_11264
