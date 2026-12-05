module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora A. F. Albanez, Maicon Jose
   Benvenutti, Samuel Little, Jing Tian, "Parameter Analysis in Continuous Data Assimilation for
   Various Turbulence Models", arXiv:2409.03042 (v1), https://arxiv.org/abs/2409.03042. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03042.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.PSeries

/-!
# Nonlinear Operators, Interpolants, and Turbulence CDA Systems

This module defines the bilinear convective and rotational operators $B(u, v)$ and
$\tilde{B}(u, v)$ on periodic 3D divergence-free velocity fields, the linear observational
interpolant approximation condition (`IsInterpolantApprox`), the forcing supremum (`IsForceBound`)
and reference energy bound (`refBoundM1`), and the strong global solution predicates for the four
PDE systems in Section 2.2 of `arXiv:2409.03042v1`:

* `Papers.«arxiv-2409.03042».IsBardinaSol`: simplified Bardina system (`\eqref{Bardina1Leray}`).
* `Papers.«arxiv-2409.03042».IsNSAlphaSol`: Navier–Stokes-$\alpha$ system (`\eqref{NSalpha1Leray}`).
* `Papers.«arxiv-2409.03042».IsBardinaCDASol`: data-assimilated simplified Bardina system
  (`\eqref{Bardina1LerayCDA}`).
* `Papers.«arxiv-2409.03042».IsNSAlphaCDASol`: data-assimilated Navier–Stokes-$\alpha$ system
  (`\eqref{NSalpha1LerayCDA}`).

## Source correspondence

* `Section 1` (`09-03.tex:112`): `IsInterpolantApprox`.
* `Section 2.1–2.2` (`09-03.tex:262-322`): `bilinearBModes`, `bilinearBTildeModes`,
  `IsBardinaSol`, `IsNSAlphaSol`, `IsBardinaCDASol`, `IsNSAlphaCDASol`.
* `Lemma \ref{lem1}` (`09-03.tex:354`): `IsForceBound`, `refBoundM1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_03042

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Interval RealInnerProductSpace

/-! ### 1. Convective and rotational bilinear operators $B$ and $\tilde{B}$ -/

/-- Fourier modes of the convective nonlinearity $(u \cdot \nabla) v$ on $[0, L]^3$. -/
def convectModes (L : ℝ) (u v : TauCeti.PDE.Mode3 → Fin 3 → ℂ)
    (k : TauCeti.PDE.Mode3) (j : Fin 3) : ℂ :=
  ∑ l : Fin 3, TauCeti.PDE.fourierConv (fun m ↦ u m l)
    (fun m ↦ Complex.I * (cubeFreq L m l : ℂ) * v m j) k

theorem convectModes_def (L : ℝ) (u v : TauCeti.PDE.Mode3 → Fin 3 → ℂ)
    (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    convectModes L u v k j =
      ∑ l : Fin 3, TauCeti.PDE.fourierConv (fun m ↦ u m l)
        (fun m ↦ Complex.I * (cubeFreq L m l : ℂ) * v m j) k := rfl

/-- Leray-projected convective bilinear operator $B(u, v) = \mathcal{P}[(u \cdot \nabla) v]$
(`09-03.tex:263`). -/
def bilinearBModes (L : ℝ) (u v : TauCeti.PDE.Mode3 → Fin 3 → ℂ) :
    TauCeti.PDE.Mode3 → Fin 3 → ℂ :=
  lerayProjModes (convectModes L u v)

theorem bilinearBModes_def (L : ℝ) (u v : TauCeti.PDE.Mode3 → Fin 3 → ℂ) :
    bilinearBModes L u v = lerayProjModes (convectModes L u v) := rfl

@[simp] theorem bilinearBModes_zero_left (L : ℝ) (v : TauCeti.PDE.Mode3 → Fin 3 → ℂ) :
    bilinearBModes L 0 v = 0 := by
  have hconv : convectModes L 0 v = 0 := by
    ext k j; simp [convectModes, TauCeti.PDE.fourierConv_def]
  simp [bilinearBModes, hconv]

@[simp] theorem bilinearBModes_zero_right (L : ℝ) (u : TauCeti.PDE.Mode3 → Fin 3 → ℂ) :
    bilinearBModes L u 0 = 0 := by
  have hconv : convectModes L u 0 = 0 := by
    ext k j; simp [convectModes, TauCeti.PDE.fourierConv_def]
  simp [bilinearBModes, hconv]

private theorem summable_mul_shift {a b : TauCeti.PDE.Mode3 → ℂ}
    (ha : Summable fun m ↦ ‖a m‖ ^ 2) (hb : Summable fun m ↦ ‖b m‖ ^ 2)
    (k : TauCeti.PDE.Mode3) :
    Summable fun m ↦ a m * b (k - m) := by
  have hb' : Summable fun m ↦ ‖b (k - m)‖ ^ 2 :=
    (Equiv.subLeft k).summable_iff.mpr hb
  refine Summable.of_norm_bounded ((ha.add hb').mul_left (1 / 2)) fun m ↦ ?_
  rw [norm_mul]
  nlinarith [sq_nonneg (‖a m‖ - ‖b (k - m)‖)]

private theorem summable_vvel_norm_sq {L : ℝ} (hL : 0 < L) (u : VVelField L 2) (l : Fin 3) :
    Summable fun m : TauCeti.PDE.Mode3 ↦ ‖u.hat m l‖ ^ 2 := by
  have hs := (u.embed hL zero_le_two).summable_sobolev
  simp only [Real.rpow_zero, one_mul] at hs
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hs
  rw [modeVecNormSq_def]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖u.hat m j‖)) (Finset.mem_univ l)

private theorem summable_vvel0_norm_sq {L : ℝ} (v : VVelField L 0) (l : Fin 3) :
    Summable fun m : TauCeti.PDE.Mode3 ↦ ‖v.hat m l‖ ^ 2 := by
  have hs := v.summable_sobolev
  simp only [Real.rpow_zero, one_mul] at hs
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hs
  rw [modeVecNormSq_def]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖v.hat m j‖)) (Finset.mem_univ l)

private theorem summable_vvel_grad_norm_sq {L : ℝ} (hL : 0 < L) (u : VVelField L 2)
    (l j : Fin 3) :
    Summable fun m : TauCeti.PDE.Mode3 ↦
      ‖Complex.I * (cubeFreq L m l : ℂ) * u.hat m j‖ ^ 2 := by
  have hs := (u.embed hL one_le_two).summable_sobolev
  simp only [Real.rpow_one] at hs
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hs
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have hfreq : cubeFreq L m l ^ 2 ≤ cubeFreqSq L m := by
    rw [cubeFreqSq_eq]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (cubeFreq L m i)) (Finset.mem_univ l)
  have hcomp : ‖u.hat m j‖ ^ 2 ≤ modeVecNormSq (u.hat m) := by
    rw [modeVecNormSq_def]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (‖u.hat m i‖)) (Finset.mem_univ j)
  exact mul_le_mul hfreq hcomp (sq_nonneg _) (cubeFreqSq_nonneg L m)

/-- Fourier modes of the vorticity $\nabla \times v = i \omega_k \times \hat{v}_k$ on $[0, L]^3$. -/
def curlModes (L : ℝ) (v : TauCeti.PDE.Mode3 → Fin 3 → ℂ)
    (k : TauCeti.PDE.Mode3) (j : Fin 3) : ℂ :=
  match j with
  | ⟨0, _⟩ => Complex.I * ((cubeFreq L k 1 : ℂ) * v k 2 - (cubeFreq L k 2 : ℂ) * v k 1)
  | ⟨1, _⟩ => Complex.I * ((cubeFreq L k 2 : ℂ) * v k 0 - (cubeFreq L k 0 : ℂ) * v k 2)
  | ⟨2, _⟩ => Complex.I * ((cubeFreq L k 0 : ℂ) * v k 1 - (cubeFreq L k 1 : ℂ) * v k 0)

theorem curlModes_def (L : ℝ) (v : TauCeti.PDE.Mode3 → Fin 3 → ℂ)
    (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    curlModes L v k j =
      match j with
      | ⟨0, _⟩ => Complex.I * ((cubeFreq L k 1 : ℂ) * v k 2 - (cubeFreq L k 2 : ℂ) * v k 1)
      | ⟨1, _⟩ => Complex.I * ((cubeFreq L k 2 : ℂ) * v k 0 - (cubeFreq L k 0 : ℂ) * v k 2)
      | ⟨2, _⟩ => Complex.I * ((cubeFreq L k 0 : ℂ) * v k 1 - (cubeFreq L k 1 : ℂ) * v k 0) := by
  fin_cases j <;> rfl

private theorem summable_vvel_mul_curl_term {L : ℝ} (hL : 0 < L) (u : VVelField L 2)
    (v : VVelField L 0) (a p q : Fin 3) (m : TauCeti.PDE.Mode3) :
    Summable fun n : TauCeti.PDE.Mode3 ↦
      u.hat n a * (Complex.I * (cubeFreq L (m - n) p : ℂ) * v.hat (m - n) q) := by
  have hu0 : Summable fun n ↦ ‖u.hat n a‖ ^ 2 := summable_vvel_norm_sq hL u a
  have hu1 : Summable fun n ↦ (|cubeFreq L n p| * ‖u.hat n a‖) ^ 2 := by
    refine (summable_vvel_grad_norm_sq hL u p a).congr fun n ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hv0 : Summable fun n ↦ ‖v.hat (m - n) q‖ ^ 2 :=
    (Equiv.subLeft m).summable_iff.mpr (summable_vvel0_norm_sq v q)
  have hs0 : Summable fun n ↦ ‖u.hat n a‖ * ‖v.hat (m - n) q‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun n ↦ ?_) ((hu0.add hv0).mul_left (1 / 2))
    nlinarith [sq_nonneg (‖u.hat n a‖ - ‖v.hat (m - n) q‖)]
  have hs1 : Summable fun n ↦ (|cubeFreq L n p| * ‖u.hat n a‖) * ‖v.hat (m - n) q‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (norm_nonneg _))
      (fun n ↦ ?_) ((hu1.add hv0).mul_left (1 / 2))
    nlinarith [sq_nonneg (|cubeFreq L n p| * ‖u.hat n a‖ - ‖v.hat (m - n) q‖)]
  refine Summable.of_norm_bounded ((hs0.mul_left |cubeFreq L m p|).add hs1) fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hfreq : |cubeFreq L (m - n) p| ≤ |cubeFreq L m p| + |cubeFreq L n p| := by
    have heq : cubeFreq L (m - n) p = cubeFreq L m p - cubeFreq L n p := by
      rw [cubeFreq_eq, cubeFreq_eq, cubeFreq_eq, Pi.sub_apply, Int.cast_sub]; ring
    rw [heq]
    exact abs_sub _ _
  have hu_nn : 0 ≤ ‖u.hat n a‖ := norm_nonneg _
  have hv_nn : 0 ≤ ‖v.hat (m - n) q‖ := norm_nonneg _
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfreq hv_nn) hu_nn
  linarith

private theorem summable_vvel_mul_curl {L : ℝ} (hL : 0 < L) (u : VVelField L 2)
    (v : VVelField L 0) (a b : Fin 3) (m : TauCeti.PDE.Mode3) :
    Summable fun n : TauCeti.PDE.Mode3 ↦ u.hat n a * curlModes L v.hat (m - n) b := by
  fin_cases b
  · have h1 := summable_vvel_mul_curl_term hL u v a 1 2 m
    have h2 := summable_vvel_mul_curl_term hL u v a 2 1 m
    refine (h1.sub h2).congr fun n ↦ ?_
    simp only [curlModes]; ring
  · have h1 := summable_vvel_mul_curl_term hL u v a 2 0 m
    have h2 := summable_vvel_mul_curl_term hL u v a 0 2 m
    refine (h1.sub h2).congr fun n ↦ ?_
    simp only [curlModes]; ring
  · have h1 := summable_vvel_mul_curl_term hL u v a 0 1 m
    have h2 := summable_vvel_mul_curl_term hL u v a 1 0 m
    refine (h1.sub h2).congr fun n ↦ ?_
    simp only [curlModes]; ring

theorem bilinearBModes_add_left_VVel {L : ℝ} (hL : 0 < L)
    (u₁ u₂ v : VVelField L 2) :
    bilinearBModes L (u₁ + u₂).hat v.hat =
      bilinearBModes L u₁.hat v.hat + bilinearBModes L u₂.hat v.hat := by
  ext k j
  have hconv : ∀ m j', convectModes L (u₁ + u₂).hat v.hat m j' =
      convectModes L u₁.hat v.hat m j' + convectModes L u₂.hat v.hat m j' := fun m j' ↦ by
    simp only [convectModes, VVelField.add_hat, TauCeti.PDE.fourierConv_def,
      add_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact (summable_mul_shift (summable_vvel_norm_sq hL u₁ l)
      (summable_vvel_grad_norm_sq hL v l j') m).tsum_add
      (summable_mul_shift (summable_vvel_norm_sq hL u₂ l)
      (summable_vvel_grad_norm_sq hL v l j') m)
  by_cases hk : k = 0
  · simp [bilinearBModes, hk]
  · simp only [bilinearBModes, lerayProjModes_def, hk, ↓reduceIte, Pi.add_apply, hconv, add_mul,
      Finset.sum_add_distrib, add_div]
    ring

theorem bilinearBModes_add_right_VVel {L : ℝ} (hL : 0 < L)
    (u v₁ v₂ : VVelField L 2) :
    bilinearBModes L u.hat (v₁ + v₂).hat =
      bilinearBModes L u.hat v₁.hat + bilinearBModes L u.hat v₂.hat := by
  ext k j
  have hconv : ∀ m j', convectModes L u.hat (v₁ + v₂).hat m j' =
      convectModes L u.hat v₁.hat m j' + convectModes L u.hat v₂.hat m j' := fun m j' ↦ by
    simp only [convectModes, VVelField.add_hat, TauCeti.PDE.fourierConv_def,
      mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact (summable_mul_shift (summable_vvel_norm_sq hL u l)
      (summable_vvel_grad_norm_sq hL v₁ l j') m).tsum_add
      (summable_mul_shift (summable_vvel_norm_sq hL u l)
      (summable_vvel_grad_norm_sq hL v₂ l j') m)
  by_cases hk : k = 0
  · simp [bilinearBModes, hk]
  · simp only [bilinearBModes, lerayProjModes_def, hk, ↓reduceIte, Pi.add_apply, hconv, add_mul,
      Finset.sum_add_distrib, add_div]
    ring

theorem bilinearBModes_sub_left_VVel {L : ℝ} (hL : 0 < L)
    (u₁ u₂ v : VVelField L 2) :
    bilinearBModes L (u₁ - u₂).hat v.hat =
      bilinearBModes L u₁.hat v.hat - bilinearBModes L u₂.hat v.hat := by
  have h := bilinearBModes_add_left_VVel hL (u₁ - u₂) u₂ v
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem bilinearBModes_sub_right_VVel {L : ℝ} (hL : 0 < L)
    (u v₁ v₂ : VVelField L 2) :
    bilinearBModes L u.hat (v₁ - v₂).hat =
      bilinearBModes L u.hat v₁.hat - bilinearBModes L u.hat v₂.hat := by
  have h := bilinearBModes_add_right_VVel hL u (v₁ - v₂) v₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Fourier modes of $-(u \times (\nabla \times v))$ on $[0, L]^3$. -/
def rotConvModes (L : ℝ) (u v : TauCeti.PDE.Mode3 → Fin 3 → ℂ)
    (k : TauCeti.PDE.Mode3) (j : Fin 3) : ℂ :=
  match j with
  | ⟨0, _⟩ => -(TauCeti.PDE.fourierConv (fun m ↦ u m 1) (fun m ↦ curlModes L v m 2) k -
      TauCeti.PDE.fourierConv (fun m ↦ u m 2) (fun m ↦ curlModes L v m 1) k)
  | ⟨1, _⟩ => -(TauCeti.PDE.fourierConv (fun m ↦ u m 2) (fun m ↦ curlModes L v m 0) k -
      TauCeti.PDE.fourierConv (fun m ↦ u m 0) (fun m ↦ curlModes L v m 2) k)
  | ⟨2, _⟩ => -(TauCeti.PDE.fourierConv (fun m ↦ u m 0) (fun m ↦ curlModes L v m 1) k -
      TauCeti.PDE.fourierConv (fun m ↦ u m 1) (fun m ↦ curlModes L v m 0) k)

theorem rotConvModes_def (L : ℝ) (u v : TauCeti.PDE.Mode3 → Fin 3 → ℂ)
    (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    rotConvModes L u v k j =
      match j with
      | ⟨0, _⟩ => -(TauCeti.PDE.fourierConv (fun m ↦ u m 1) (fun m ↦ curlModes L v m 2) k -
          TauCeti.PDE.fourierConv (fun m ↦ u m 2) (fun m ↦ curlModes L v m 1) k)
      | ⟨1, _⟩ => -(TauCeti.PDE.fourierConv (fun m ↦ u m 2) (fun m ↦ curlModes L v m 0) k -
          TauCeti.PDE.fourierConv (fun m ↦ u m 0) (fun m ↦ curlModes L v m 2) k)
      | ⟨2, _⟩ => -(TauCeti.PDE.fourierConv (fun m ↦ u m 0) (fun m ↦ curlModes L v m 1) k -
          TauCeti.PDE.fourierConv (fun m ↦ u m 1) (fun m ↦ curlModes L v m 0) k) := rfl

/-- Leray-projected rotational bilinear operator
$\tilde{B}(u, v) = -\mathcal{P}(u \times (\nabla \times v))$ (`09-03.tex:263`). -/
def bilinearBTildeModes (L : ℝ) (u v : TauCeti.PDE.Mode3 → Fin 3 → ℂ) :
    TauCeti.PDE.Mode3 → Fin 3 → ℂ :=
  lerayProjModes (rotConvModes L u v)

theorem bilinearBTildeModes_def (L : ℝ) (u v : TauCeti.PDE.Mode3 → Fin 3 → ℂ) :
    bilinearBTildeModes L u v = lerayProjModes (rotConvModes L u v) := rfl

@[simp] theorem bilinearBTildeModes_zero_left (L : ℝ) (v : TauCeti.PDE.Mode3 → Fin 3 → ℂ) :
    bilinearBTildeModes L 0 v = 0 := by
  have hrot : rotConvModes L 0 v = 0 := by
    ext k j; fin_cases j <;> simp [rotConvModes, TauCeti.PDE.fourierConv_def]
  simp [bilinearBTildeModes, hrot]

@[simp] theorem bilinearBTildeModes_zero_right (L : ℝ) (u : TauCeti.PDE.Mode3 → Fin 3 → ℂ) :
    bilinearBTildeModes L u 0 = 0 := by
  have hrot : rotConvModes L u 0 = 0 := by
    ext k j; fin_cases j <;> simp [rotConvModes, curlModes, TauCeti.PDE.fourierConv_def]
  simp [bilinearBTildeModes, hrot]

theorem bilinearBTildeModes_add_left_VVel {L : ℝ} (hL : 0 < L)
    (u₁ u₂ : VVelField L 2) (v : VVelField L 0) :
    bilinearBTildeModes L (u₁ + u₂).hat v.hat =
      bilinearBTildeModes L u₁.hat v.hat + bilinearBTildeModes L u₂.hat v.hat := by
  ext k j
  have hrot : ∀ m j', rotConvModes L (u₁ + u₂).hat v.hat m j' =
      rotConvModes L u₁.hat v.hat m j' + rotConvModes L u₂.hat v.hat m j' := fun m j' ↦ by
    have hstep : ∀ a b : Fin 3,
        TauCeti.PDE.fourierConv (fun n ↦ (u₁ + u₂).hat n a) (fun n ↦ curlModes L v.hat n b) m =
        TauCeti.PDE.fourierConv (fun n ↦ u₁.hat n a) (fun n ↦ curlModes L v.hat n b) m +
        TauCeti.PDE.fourierConv (fun n ↦ u₂.hat n a) (fun n ↦ curlModes L v.hat n b) m :=
      fun a b ↦ by
        simp only [TauCeti.PDE.fourierConv_def, VVelField.add_hat, add_mul]
        exact (summable_vvel_mul_curl hL u₁ v a b m).tsum_add
          (summable_vvel_mul_curl hL u₂ v a b m)
    fin_cases j' <;> (simp only [rotConvModes, hstep]; ring)
  by_cases hk : k = 0
  · simp [bilinearBTildeModes, hk]
  · simp only [bilinearBTildeModes, lerayProjModes_def, hk, ↓reduceIte, Pi.add_apply, hrot, add_mul,
      Finset.sum_add_distrib, add_div]
    ring

theorem bilinearBTildeModes_add_right_VVel {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (v₁ v₂ : VVelField L 0) :
    bilinearBTildeModes L u.hat (v₁ + v₂).hat =
      bilinearBTildeModes L u.hat v₁.hat + bilinearBTildeModes L u.hat v₂.hat := by
  ext k j
  have hcurl : ∀ m j', curlModes L (v₁ + v₂).hat m j' =
      curlModes L v₁.hat m j' + curlModes L v₂.hat m j' := fun m j' ↦ by
    fin_cases j' <;> (simp only [curlModes, VVelField.add_hat]; ring)
  have hrot : ∀ m j', rotConvModes L u.hat (v₁ + v₂).hat m j' =
      rotConvModes L u.hat v₁.hat m j' + rotConvModes L u.hat v₂.hat m j' := fun m j' ↦ by
    have hstep : ∀ a b : Fin 3,
        TauCeti.PDE.fourierConv (fun n ↦ u.hat n a) (fun n ↦ curlModes L (v₁ + v₂).hat n b) m =
        TauCeti.PDE.fourierConv (fun n ↦ u.hat n a) (fun n ↦ curlModes L v₁.hat n b) m +
        TauCeti.PDE.fourierConv (fun n ↦ u.hat n a) (fun n ↦ curlModes L v₂.hat n b) m :=
      fun a b ↦ by
        simp only [TauCeti.PDE.fourierConv_def, hcurl, mul_add]
        exact (summable_vvel_mul_curl hL u v₁ a b m).tsum_add
          (summable_vvel_mul_curl hL u v₂ a b m)
    fin_cases j' <;> (simp only [rotConvModes, hstep]; ring)
  by_cases hk : k = 0
  · simp [bilinearBTildeModes, hk]
  · simp only [bilinearBTildeModes, lerayProjModes_def, hk, ↓reduceIte, Pi.add_apply, hrot, add_mul,
      Finset.sum_add_distrib, add_div]
    ring

theorem bilinearBTildeModes_sub_right_VVel {L : ℝ} (hL : 0 < L)
    (u : VVelField L 2) (v₁ v₂ : VVelField L 0) :
    bilinearBTildeModes L u.hat (v₁ - v₂).hat =
      bilinearBTildeModes L u.hat v₁.hat - bilinearBTildeModes L u.hat v₂.hat := by
  have h := bilinearBTildeModes_add_right_VVel hL u (v₁ - v₂) v₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem bilinearBTildeModes_smul_right_VVel (L c : ℝ)
    (u : VVelField L 2) (v : VVelField L 0) :
    bilinearBTildeModes L u.hat (c • v).hat =
      fun m j ↦ (c : ℂ) * bilinearBTildeModes L u.hat v.hat m j := by
  ext k j
  have hcurl : ∀ m j', curlModes L (c • v).hat m j' =
      (c : ℂ) * curlModes L v.hat m j' := fun m j' ↦ by
    fin_cases j' <;> (simp only [curlModes, VVelField.smul_hat]; ring)
  have hrot : ∀ m j', rotConvModes L u.hat (c • v).hat m j' =
      (c : ℂ) * rotConvModes L u.hat v.hat m j' := fun m j' ↦ by
    have hstep : ∀ a b : Fin 3,
        TauCeti.PDE.fourierConv (fun n ↦ u.hat n a) (fun n ↦ curlModes L (c • v).hat n b) m =
        (c : ℂ) * TauCeti.PDE.fourierConv (fun n ↦ u.hat n a) (fun n ↦ curlModes L v.hat n b) m :=
      fun a b ↦ by
        simp only [TauCeti.PDE.fourierConv_def, hcurl]
        have hm : (fun n ↦ u.hat n a * ((c : ℂ) * curlModes L v.hat (m - n) b)) =
            (fun n ↦ (c : ℂ) * (u.hat n a * curlModes L v.hat (m - n) b)) := by
          ext n; ring
        rw [hm, tsum_mul_left]
    fin_cases j' <;> (simp only [rotConvModes, hstep]; ring)
  by_cases hk : k = 0
  · simp [bilinearBTildeModes, hk]
  · simp only [bilinearBTildeModes, lerayProjModes_def, hk, ↓reduceIte, hrot]
    have hsum : (∑ l : Fin 3, (c : ℂ) * rotConvModes L u.hat v.hat k l * (k l : ℂ)) =
        (c : ℂ) * ∑ l : Fin 3, rotConvModes L u.hat v.hat k l * (k l : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum]; ring

/-- $H$-inner product pairing of a mode sequence $F \in \dot{H}_0$ with $w \in \dot{V}_0$. -/
def innerModesH (L : ℝ) (F : TauCeti.PDE.Mode3 → Fin 3 → ℂ) (w : VVelField L 0) : ℝ :=
  L ^ 3 * ∑' k : TauCeti.PDE.Mode3, modeVecInner (F k) (w.hat k)

theorem innerModesH_def (L : ℝ) (F : TauCeti.PDE.Mode3 → Fin 3 → ℂ) (w : VVelField L 0) :
    innerModesH L F w = L ^ 3 * ∑' k : TauCeti.PDE.Mode3, modeVecInner (F k) (w.hat k) := rfl

@[simp] theorem innerModesH_zero_left (L : ℝ) (w : VVelField L 0) : innerModesH L 0 w = 0 := by
  simp [innerModesH, modeVecInner_def]

theorem innerModesH_add_left_of_summable (L : ℝ)
    {F G : TauCeti.PDE.Mode3 → Fin 3 → ℂ} {w : VVelField L 0}
    (hF : Summable fun k ↦ modeVecInner (F k) (w.hat k))
    (hG : Summable fun k ↦ modeVecInner (G k) (w.hat k)) :
    innerModesH L (F + G) w = innerModesH L F w + innerModesH L G w := by
  have hstep : (fun k ↦ modeVecInner ((F + G) k) (w.hat k)) =
      (fun k ↦ modeVecInner (F k) (w.hat k) + modeVecInner (G k) (w.hat k)) := by
    ext k
    simp only [Pi.add_apply, modeVecInner_def, add_mul, Complex.add_re, Finset.sum_add_distrib]
  simp only [innerModesH, hstep, hF.tsum_add hG]; ring

theorem innerModesH_smul_left (L c : ℝ) (F : TauCeti.PDE.Mode3 → Fin 3 → ℂ) (w : VVelField L 0) :
    innerModesH L (fun m j ↦ (c : ℂ) * F m j) w = c * innerModesH L F w := by
  simp only [innerModesH, modeVecInner_def]
  have h1 : ∀ k, (∑ j : Fin 3, ((c : ℂ) * F k j * starRingEnd ℂ (w.hat k j)).re) =
      c * ∑ j : Fin 3, (F k j * starRingEnd ℂ (w.hat k j)).re := fun k ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm : (c : ℂ) * F k j * starRingEnd ℂ (w.hat k j) =
        (c : ℂ) * (F k j * starRingEnd ℂ (w.hat k j)) := by ring
    rw [hm, Complex.re_ofReal_mul]
  simp_rw [h1, ← tsum_mul_left, mul_left_comm]

/-- Orthogonal invariance $(\mathcal{P} F, w)_H = (F, w)_H$ for any $w \in \dot{V}_0$
(`09-03.tex:221`). -/
theorem innerModesH_lerayProjModes_eq {L : ℝ} (hL : 0 < L)
    (F : TauCeti.PDE.Mode3 → Fin 3 → ℂ) (w : VVelField L 0) :
    innerModesH L (lerayProjModes F) w = innerModesH L F w := by
  simp only [innerModesH]
  congr 1; refine tsum_congr fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk; simp [w.zero_mean, modeVecInner_def]
  · simp only [modeVecInner_def, lerayProjModes_def, hk, ↓reduceIte, sub_mul, Complex.sub_re,
      Finset.sum_sub_distrib]
    suffices hzero : ∑ j : Fin 3,
        (((∑ l : Fin 3, F k l * (k l : ℂ)) / ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ)) *
          (k j : ℂ) * starRingEnd ℂ (w.hat k j)).re = 0 by linarith
    have hdiv : ∑ j : Fin 3, (k j : ℂ) * starRingEnd ℂ (w.hat k j) = 0 := by
      have hd := congrArg (starRingEnd ℂ) (w.div_free k)
      simp only [map_sum, map_mul, Complex.conj_ofReal, map_zero, cubeFreq_eq] at hd
      have hfac : ∀ j : Fin 3,
          ((2 * Real.pi * (k j : ℝ) / L : ℝ) : ℂ) * starRingEnd ℂ (w.hat k j) =
            ((2 * Real.pi / L : ℝ) : ℂ) * ((k j : ℂ) * starRingEnd ℂ (w.hat k j)) := fun j ↦ by
        push_cast; ring
      simp_rw [hfac, ← Finset.mul_sum] at hd
      have hpi : ((2 * Real.pi / L : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]; have := Real.pi_pos; positivity
      exact (mul_eq_zero.mp hd).resolve_left hpi
    set c : ℂ := (∑ l : Fin 3, F k l * (k l : ℂ)) / ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ)
    have hsum : ∑ j : Fin 3, c * (k j : ℂ) * starRingEnd ℂ (w.hat k j) = 0 := by
      calc ∑ j : Fin 3, c * (k j : ℂ) * starRingEnd ℂ (w.hat k j)
          = c * ∑ j : Fin 3, (k j : ℂ) * starRingEnd ℂ (w.hat k j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [hdiv, mul_zero]
    rw [← Complex.re_sum, hsum, Complex.zero_re]

private lemma summable_int_one_add_sq_rpow :
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) := by
  have hnat : Summable fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) := by
    have hp : Summable fun n : ℕ ↦ ((n : ℝ) ^ (4 / 3 : ℝ))⁻¹ := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 4 / 3))
    rw [← summable_nat_add_iff 1] at hp ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) (fun n ↦ ?_) hp
    have hnpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hle : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + ((n + 1 : ℕ) : ℝ) ^ 2 := by linarith
    have hrp := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hnpos) hle
      (by norm_num : -(2 / 3 : ℝ) ≤ 0)
    have heq : (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) =
        (((n + 1 : ℕ) : ℝ) ^ (4 / 3 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((2 : ℕ) : ℝ) * -(2 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num,
        Real.rpow_neg (Nat.cast_nonneg _)]
    linarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, Summable.congr hnat fun n ↦ ?_⟩
  simp

/-- Any uniformly bounded 3D mode sequence $B : \mathbb{Z}^3 \to \mathbb{C}^3$ has an absolutely
summable $L^2$-pairing against every velocity field $g \in \dot{V}_2$. -/
theorem summable_modeVecInner_of_bounded {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (B : TauCeti.PDE.Mode3 → Fin 3 → ℂ)
    (hB : ∀ k : TauCeti.PDE.Mode3, modeVecNormSq (B k) ≤ M ^ 2)
    (g : VVelField L 2) :
    Summable fun k : TauCeti.PDE.Mode3 ↦ modeVecInner (B k) (g.hat k) := by
  have h1d := summable_int_one_add_sq_rpow
  have h12 : Summable fun p : ℤ × ℤ ↦
      (1 + (p.1 : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) * (1 + (p.2 : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) :=
    h1d.mul_of_nonneg h1d (fun _ ↦ Real.rpow_nonneg (by positivity) _)
      (fun _ ↦ Real.rpow_nonneg (by positivity) _)
  have h123 : Summable fun q : ℤ × (ℤ × ℤ) ↦
      (1 + (q.1 : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) *
        ((1 + (q.2.1 : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) *
          (1 + (q.2.2 : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))) :=
    h1d.mul_of_nonneg h12 (fun _ ↦ Real.rpow_nonneg (by positivity) _)
      (fun _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _))
  let e : TauCeti.PDE.Mode3 ≃ ℤ × (ℤ × ℤ) :=
    { toFun := fun k ↦ (k 0, (k 1, k 2))
      invFun := fun q ↦ ![q.1, q.2.1, q.2.2]
      left_inv := fun k ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  have h3d : Summable fun k : TauCeti.PDE.Mode3 ↦
      (1 + (k 0 : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) *
        ((1 + (k 1 : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) *
          (1 + (k 2 : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))) :=
    e.summable_iff.mpr h123
  set c0 : ℝ := min 1 ((2 * Real.pi / L) ^ 2)
  have hc0_pos : 0 < c0 := by
    have := Real.pi_pos; exact lt_min zero_lt_one (by positivity)
  have hinv_sum : Summable fun k : TauCeti.PDE.Mode3 ↦ (1 + cubeFreqSq L k)⁻¹ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (h3d.mul_left (c0⁻¹ ^ 2))
    set a : ℝ := (k 0 : ℝ) ^ 2
    set b : ℝ := (k 1 : ℝ) ^ 2
    set d : ℝ := (k 2 : ℝ) ^ 2
    have ha : 0 ≤ a := sq_nonneg _
    have hb : 0 ≤ b := sq_nonneg _
    have hd : 0 ≤ d := sq_nonneg _
    have hcf : cubeFreqSq L k = (2 * Real.pi / L) ^ 2 * (a + b + d) := by
      rw [cubeFreqSq_eq, Fin.sum_univ_three, cubeFreq_eq, cubeFreq_eq, cubeFreq_eq]
      dsimp only [a, b, d]; ring
    have hden_pos : 0 < 1 + cubeFreqSq L k := by
      have := cubeFreqSq_nonneg L k; positivity
    have hlow1 : c0 * (1 + a + b + d) ≤ 1 + cubeFreqSq L k := by
      have hc0_1 : c0 ≤ 1 := min_le_left _ _
      have hc0_2 : c0 ≤ (2 * Real.pi / L) ^ 2 := min_le_right _ _
      rw [hcf]; nlinarith
    have hinv1 : (1 + cubeFreqSq L k)⁻¹ ≤ c0⁻¹ * (1 + a + b + d)⁻¹ := by
      have h1 : (1 + cubeFreqSq L k)⁻¹ ≤ (c0 * (1 + a + b + d))⁻¹ :=
        inv_anti₀ (by positivity) hlow1
      rwa [mul_inv] at h1
    have hinv_sq : (1 + cubeFreqSq L k)⁻¹ ^ 2 ≤ c0⁻¹ ^ 2 * (1 + a + b + d)⁻¹ ^ 2 := by
      calc (1 + cubeFreqSq L k)⁻¹ ^ 2
          ≤ (c0⁻¹ * (1 + a + b + d)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.mpr hden_pos.le) hinv1 2
        _ = c0⁻¹ ^ 2 * (1 + a + b + d)⁻¹ ^ 2 := by ring
    have hpoly : (1 + a) * (1 + b) * (1 + d) ≤ (1 + a + b + d) ^ 3 := by
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d, sq_nonneg (a + b + d)]
    have hrp := Real.rpow_le_rpow_of_nonpos (by positivity) hpoly (by norm_num : -(2 / 3 : ℝ) ≤ 0)
    have hlhs_rpow : ((1 + a + b + d) ^ 3) ^ (-(2 / 3 : ℝ)) = (1 + a + b + d)⁻¹ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hrhs_rpow : ((1 + a) * (1 + b) * (1 + d)) ^ (-(2 / 3 : ℝ)) =
        (1 + a) ^ (-(2 / 3 : ℝ)) * ((1 + b) ^ (-(2 / 3 : ℝ)) * (1 + d) ^ (-(2 / 3 : ℝ))) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
      ring
    rw [hlhs_rpow, hrhs_rpow] at hrp
    exact hinv_sq.trans (mul_le_mul_of_nonneg_left hrp (sq_nonneg _))
  have hg0 : Summable fun k : TauCeti.PDE.Mode3 ↦ modeVecNormSq (g.hat k) := by
    have h := (g.embed hL zero_le_two).summable_sobolev
    have hembed : (g.embed hL zero_le_two).hat = g.hat := by ext k j; rfl
    simpa only [Real.rpow_zero, one_mul, hembed] using h
  have hg2 : Summable fun k : TauCeti.PDE.Mode3 ↦ cubeFreqSq L k ^ 2 * modeVecNormSq (g.hat k) := by
    have h := g.summable_sobolev
    simpa only [Real.rpow_two] using h
  refine Summable.of_norm_bounded
    ((hinv_sum.mul_left (M ^ 2 / 2)).add (hg2.add hg0)) fun k ↦ ?_
  rw [Real.norm_eq_abs]
  have hcs := abs_modeVecInner_le (B k) (g.hat k)
  have hBrt : Real.sqrt (modeVecNormSq (B k)) ≤ M := by
    rw [Real.sqrt_le_left hM]; exact hB k
  have h1 : |modeVecInner (B k) (g.hat k)| ≤ M * Real.sqrt (modeVecNormSq (g.hat k)) :=
    hcs.trans (mul_le_mul_of_nonneg_right hBrt (Real.sqrt_nonneg _))
  have hden : 0 < 1 + cubeFreqSq L k := by have := cubeFreqSq_nonneg L k; positivity
  set X := M * (1 + cubeFreqSq L k)⁻¹
  set Y := (1 + cubeFreqSq L k) * Real.sqrt (modeVecNormSq (g.hat k))
  have hXY : M * Real.sqrt (modeVecNormSq (g.hat k)) = X * Y := by
    dsimp only [X, Y]
    calc M * Real.sqrt (modeVecNormSq (g.hat k))
        = M * (((1 + cubeFreqSq L k)⁻¹ * (1 + cubeFreqSq L k)) *
            Real.sqrt (modeVecNormSq (g.hat k))) := by
          rw [inv_mul_cancel₀ hden.ne', one_mul]
      _ = X * Y := by ring
  have hamgm : X * Y ≤ X ^ 2 / 2 + Y ^ 2 / 2 := by
    nlinarith [sq_nonneg (X - Y)]
  have hX2 : X ^ 2 / 2 = (M ^ 2 / 2) * (1 + cubeFreqSq L k)⁻¹ ^ 2 := by
    dsimp only [X]; ring
  have hY2 : Y ^ 2 / 2 ≤
      cubeFreqSq L k ^ 2 * modeVecNormSq (g.hat k) + modeVecNormSq (g.hat k) := by
    dsimp only [Y]
    rw [mul_pow, Real.sq_sqrt (modeVecNormSq_nonneg _)]
    have hsq1 : (1 + cubeFreqSq L k) ^ 2 ≤ 2 * cubeFreqSq L k ^ 2 + 2 := by
      nlinarith [sq_nonneg (cubeFreqSq L k - 1)]
    have hnn := modeVecNormSq_nonneg (g.hat k)
    nlinarith
  linarith

/-- Squared $H$-norm of a mode sequence $F$ after Helmholtz smoothing $(I + \alpha^2 A)^{-1}$. -/
def helmholtzSmoothedNormHSq (L α : ℝ) (F : TauCeti.PDE.Mode3 → Fin 3 → ℂ) : ℝ :=
  L ^ 3 * ∑' k : TauCeti.PDE.Mode3,
    (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (F k)

theorem helmholtzSmoothedNormHSq_def (L α : ℝ) (F : TauCeti.PDE.Mode3 → Fin 3 → ℂ) :
    helmholtzSmoothedNormHSq L α F =
      L ^ 3 * ∑' k : TauCeti.PDE.Mode3,
        (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (F k) := rfl

@[simp] theorem helmholtzSmoothedNormHSq_zero (L α : ℝ) :
    helmholtzSmoothedNormHSq L α 0 = 0 := by
  simp [helmholtzSmoothedNormHSq]

theorem helmholtzSmoothedNormHSq_nonneg {L : ℝ} (hL : 0 ≤ L) (α : ℝ)
    (F : TauCeti.PDE.Mode3 → Fin 3 → ℂ) :
    0 ≤ helmholtzSmoothedNormHSq L α F := by
  rw [helmholtzSmoothedNormHSq]
  exact mul_nonneg (pow_nonneg hL 3) (tsum_nonneg fun k ↦
    mul_nonneg (sq_nonneg _) (modeVecNormSq_nonneg _))

/-! ### 2. Linear observational interpolant approximation -/

/-- Approximation-of-identity condition for a linear observational interpolant
$I_h : \dot{V}_2 \to \dot{V}_0$ (`\eqref{Ih}`, `09-03.tex:112`, `495`, `634`, `640`):
$\|I_h \varphi - \varphi\|^2 \le c_1 h^2 \|\nabla \varphi\|^2 + c_2 h^4 \|A \varphi\|^2$. -/
def IsInterpolantApprox (L c₁ c₂ h : ℝ) (I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0) : Prop :=
  0 < c₁ ∧ 0 < c₂ ∧ 0 < h ∧
  ∀ (hL : 0 < L) (φ : VVelField L 2),
    normHSq L (I_h φ - φ.embed hL zero_le_two) ≤
      c₁ * h ^ 2 * normVSq L (φ.embed hL one_le_two) + c₂ * h ^ 4 * normDASq L φ

/-- The identity embedding $\dot{V}_2 \hookrightarrow \dot{V}_0$ satisfies `IsInterpolantApprox`
for any positive constants $c_1, c_2, h > 0$, establishing non-vacuity of the interpolant
condition. -/
theorem isInterpolantApprox_embed {L c₁ c₂ h : ℝ} (hL : 0 < L) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hh : 0 < h) :
    IsInterpolantApprox L c₁ c₂ h
      { toFun := fun φ ↦ φ.embed hL zero_le_two
        map_add' := fun φ ψ ↦ by ext k j; rfl
        map_smul' := fun r φ ↦ by ext k j; rfl } := by
  refine ⟨hc₁, hc₂, hh, fun hL' φ ↦ ?_⟩
  have heq : φ.embed hL zero_le_two - φ.embed hL' zero_le_two = 0 := by ext k j; simp
  change normHSq L (φ.embed hL zero_le_two - φ.embed hL' zero_le_two) ≤
    c₁ * h ^ 2 * normVSq L (φ.embed hL' one_le_two) + c₂ * h ^ 4 * normDASq L φ
  rw [heq, normHSq_zero]
  have h1 := normVSq_nonneg hL.le (φ.embed hL' one_le_two)
  have h2 := normDASq_nonneg hL.le φ
  positivity

/-! ### 3. Forcing bound, reference energy bound $M_1$, and the four PDE systems -/

/-- Uniform-in-time forcing bound $F_\infty^2 \ge \sup_{s \ge 0} \|f(s)\|^2$ (`09-03.tex:352`). -/
def IsForceBound (L : ℝ) (f : ℝ → VVelField L 0) (F_sq : ℝ) : Prop :=
  0 ≤ F_sq ∧ ∀ t ≥ 0, normHSq L (f t) ≤ F_sq

/-- Reference solution energy bound $M_1$ (`\eqref{M1}`, `09-03.tex:354`):
$M_1 = \|u(0)\|^2 + \alpha^2 \|\nabla u(0)\|^2 + \frac{1}{\lambda_1^2 \nu^2} F_\infty^2$. -/
def refBoundM1 (L ν α : ℝ) (hL : 0 < L) (u₀ : VVelField L 2) (F_sq : ℝ) : ℝ :=
  normHSq L (u₀.embed hL zero_le_two) + α ^ 2 * normVSq L (u₀.embed hL one_le_two) +
    (1 / (lambda1 L ^ 2 * ν ^ 2)) * F_sq

theorem refBoundM1_def (L ν α : ℝ) (hL : 0 < L) (u₀ : VVelField L 2) (F_sq : ℝ) :
    refBoundM1 L ν α hL u₀ F_sq =
      normHSq L (u₀.embed hL zero_le_two) + α ^ 2 * normVSq L (u₀.embed hL one_le_two) +
        (1 / (lambda1 L ^ 2 * ν ^ 2)) * F_sq := rfl

theorem refBoundM1_nonneg {L ν α : ℝ} (hL : 0 < L) (u₀ : VVelField L 2) {F_sq : ℝ}
    (hF : 0 ≤ F_sq) :
    0 ≤ refBoundM1 L ν α hL u₀ F_sq := by
  rw [refBoundM1]
  have h1 := normHSq_nonneg hL.le (u₀.embed hL zero_le_two)
  have h2 := normVSq_nonneg hL.le (u₀.embed hL one_le_two)
  positivity

/-- Strong global solution of the 3D simplified Bardina model (`\eqref{Bardina1Leray}`,
`09-03.tex:284-291`, `322`) on $[0, \infty)$. -/
structure IsBardinaSol (L ν α : ℝ) (u₀ : VVelField L 2) (f : ℝ → VVelField L 0)
    (u : ℝ → VVelField L 2) (u_t : ℝ → VVelField L 0) : Prop where
  init : u 0 = u₀
  mode_deriv : ∀ t ≥ 0, ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
    HasDerivAt (fun s ↦ (u s).hat k j) ((u_t t).hat k j) t
  energy_deriv : ∀ (hL : 0 < L) (t : ℝ), 0 ≤ t →
    HasDerivAt (fun s ↦ normHSq L ((u s).embed hL zero_le_two) +
        α ^ 2 * normVSq L ((u s).embed hL one_le_two))
      (2 * (innerH L (u_t t) ((u t).embed hL zero_le_two) +
        α ^ 2 * innerH L (u_t t) (stokesOp L (u t)))) t
  energy_deriv_int : ∀ (hL : 0 < L) (a b : ℝ), 0 ≤ a → a ≤ b →
    IntervalIntegrable (fun s ↦ 2 * (innerH L (u_t s) ((u s).embed hL zero_le_two) +
      α ^ 2 * innerH L (u_t s) (stokesOp L (u s)))) volume a b
  dissip_int : ∀ (hL : 0 < L) (a b : ℝ), 0 ≤ a → a ≤ b →
    IntervalIntegrable (fun s ↦ normVSq L ((u s).embed hL one_le_two) +
      α ^ 2 * normDASq L (u s)) volume a b
  ut_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    IntervalIntegrable (fun s ↦ normHSq L (u_t s)) volume a b
  da_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    IntervalIntegrable (fun s ↦ normDASq L (u s)) volume a b
  pde_mode : ∀ t ≥ 0, ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
    ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * (u_t t).hat k j +
      ((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * (u t).hat k j +
      bilinearBModes L (u t).hat (u t).hat k j = (f t).hat k j

/-- Strong global solution of the 3D Navier–Stokes-$\alpha$ model (`\eqref{NSalpha1Leray}`,
`09-03.tex:295-301`, `322`) on $[0, \infty)$. -/
structure IsNSAlphaSol (L ν α : ℝ) (u₀ : VVelField L 2) (f : ℝ → VVelField L 0)
    (u : ℝ → VVelField L 2) (u_t : ℝ → VVelField L 0) : Prop where
  init : u 0 = u₀
  mode_deriv : ∀ t ≥ 0, ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
    HasDerivAt (fun s ↦ (u s).hat k j) ((u_t t).hat k j) t
  energy_deriv : ∀ (hL : 0 < L) (t : ℝ), 0 ≤ t →
    HasDerivAt (fun s ↦ normHSq L ((u s).embed hL zero_le_two) +
        α ^ 2 * normVSq L ((u s).embed hL one_le_two))
      (2 * (innerH L (u_t t) ((u t).embed hL zero_le_two) +
        α ^ 2 * innerH L (u_t t) (stokesOp L (u t)))) t
  energy_deriv_int : ∀ (hL : 0 < L) (a b : ℝ), 0 ≤ a → a ≤ b →
    IntervalIntegrable (fun s ↦ 2 * (innerH L (u_t s) ((u s).embed hL zero_le_two) +
      α ^ 2 * innerH L (u_t s) (stokesOp L (u s)))) volume a b
  dissip_int : ∀ (hL : 0 < L) (a b : ℝ), 0 ≤ a → a ≤ b →
    IntervalIntegrable (fun s ↦ normVSq L ((u s).embed hL one_le_two) +
      α ^ 2 * normDASq L (u s)) volume a b
  ut_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    IntervalIntegrable (fun s ↦ normHSq L (u_t s)) volume a b
  da_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
    IntervalIntegrable (fun s ↦ normDASq L (u s)) volume a b
  pde_mode : ∀ (hL : 0 < L), ∀ t ≥ 0, ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
    ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * (u_t t).hat k j +
      ((ν * cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * (u t).hat k j +
      bilinearBTildeModes L (u t).hat
        (((u t).embed hL zero_le_two) + α ^ 2 • stokesOp L (u t)).hat k j = (f t).hat k j

/-- Strong global solution of the data-assimilated 3D simplified Bardina system
(`\eqref{Bardina1LerayCDA}`, `09-03.tex:304-310`, `322`) on $[0, \infty)$. -/
structure IsBardinaCDASol (L ν β η : ℝ) (I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0)
    (w₀ : VVelField L 2) (f : ℝ → VVelField L 0) (u : ℝ → VVelField L 2)
    (w : ℝ → VVelField L 2) (w_t : ℝ → VVelField L 0) : Prop where
  init : w 0 = w₀
  mode_deriv : ∀ t ≥ 0, ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
    HasDerivAt (fun s ↦ (w s).hat k j) ((w_t t).hat k j) t
  diff_deriv : ∀ (hL : 0 < L) {u_t : ℝ → VVelField L 0},
    (∀ t ≥ 0, ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      HasDerivAt (fun s ↦ (u s).hat k j) ((u_t t).hat k j) t) →
    ∀ (t : ℝ), 0 ≤ t →
    HasDerivAt (fun s ↦ normHSq L ((w s - u s).embed hL zero_le_two) +
        β ^ 2 * normVSq L ((w s - u s).embed hL one_le_two))
      (2 * (innerH L (w_t t - u_t t) ((w t - u t).embed hL zero_le_two) +
        β ^ 2 * innerH L (w_t t - u_t t) (stokesOp L (w t - u t)))) t
  diff_deriv_int : ∀ (hL : 0 < L) {u_t : ℝ → VVelField L 0},
    (∀ t ≥ 0, ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      HasDerivAt (fun s ↦ (u s).hat k j) ((u_t t).hat k j) t) →
    ∀ (a b : ℝ), 0 ≤ a → a ≤ b →
    IntervalIntegrable (fun s ↦ 2 * (innerH L (w_t s - u_t s) ((w s - u s).embed hL zero_le_two) +
      β ^ 2 * innerH L (w_t s - u_t s) (stokesOp L (w s - u s)))) volume a b
  pde_mode : ∀ t ≥ 0, ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
    ((1 + β ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * (w_t t).hat k j +
      ((ν * cubeFreqSq L k * (1 + β ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * (w t).hat k j +
      bilinearBModes L (w t).hat (w t).hat k j =
      (f t).hat k j - (η : ℂ) * lerayProjModes (I_h (w t) - I_h (u t)).hat k j

/-- Strong global solution of the data-assimilated 3D Navier–Stokes-$\alpha$ system
(`\eqref{NSalpha1LerayCDA}`, `09-03.tex:314-319`, `322`) on $[0, \infty)$. -/
structure IsNSAlphaCDASol (L ν β η : ℝ) (I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0)
    (w₀ : VVelField L 2) (f : ℝ → VVelField L 0) (u : ℝ → VVelField L 2)
    (w : ℝ → VVelField L 2) (w_t : ℝ → VVelField L 0) : Prop where
  init : w 0 = w₀
  mode_deriv : ∀ t ≥ 0, ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
    HasDerivAt (fun s ↦ (w s).hat k j) ((w_t t).hat k j) t
  diff_deriv : ∀ (hL : 0 < L) {u_t : ℝ → VVelField L 0},
    (∀ t ≥ 0, ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      HasDerivAt (fun s ↦ (u s).hat k j) ((u_t t).hat k j) t) →
    ∀ (t : ℝ), 0 ≤ t →
    HasDerivAt (fun s ↦ normHSq L ((w s - u s).embed hL zero_le_two) +
        β ^ 2 * normVSq L ((w s - u s).embed hL one_le_two))
      (2 * (innerH L (w_t t - u_t t) ((w t - u t).embed hL zero_le_two) +
        β ^ 2 * innerH L (w_t t - u_t t) (stokesOp L (w t - u t)))) t
  diff_deriv_int : ∀ (hL : 0 < L) {u_t : ℝ → VVelField L 0},
    (∀ t ≥ 0, ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
      HasDerivAt (fun s ↦ (u s).hat k j) ((u_t t).hat k j) t) →
    ∀ (a b : ℝ), 0 ≤ a → a ≤ b →
    IntervalIntegrable (fun s ↦ 2 * (innerH L (w_t s - u_t s) ((w s - u s).embed hL zero_le_two) +
      β ^ 2 * innerH L (w_t s - u_t s) (stokesOp L (w s - u s)))) volume a b
  pde_mode : ∀ (hL : 0 < L), ∀ t ≥ 0, ∀ (k : TauCeti.PDE.Mode3) (j : Fin 3),
    ((1 + β ^ 2 * cubeFreqSq L k : ℝ) : ℂ) * (w_t t).hat k j +
      ((ν * cubeFreqSq L k * (1 + β ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) * (w t).hat k j +
      bilinearBTildeModes L (w t).hat
        (((w t).embed hL zero_le_two) + β ^ 2 • stokesOp L (w t)).hat k j =
      (f t).hat k j -
        ((η * (1 + β ^ 2 * cubeFreqSq L k) : ℝ) : ℂ) *
          lerayProjModes (I_h (w t) - I_h (u t)).hat k j

/-- Zero equilibrium solution inhabits `IsBardinaSol`, `IsNSAlphaSol`, `IsBardinaCDASol`, and
`IsNSAlphaCDASol`. -/
theorem zero_solutions_inhabited (L ν α β η : ℝ)
    (I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0) :
    IsBardinaSol L ν α 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
    IsNSAlphaSol L ν α 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
    IsBardinaCDASol L ν β η I_h 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
    IsNSAlphaCDASol L ν β η I_h 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  have hhat : (0 : VVelField L 2).hat = 0 := rfl
  have hleray0 : ∀ k j, lerayProjModes (0 : VVelField L 0).hat k j = 0 := fun k j ↦ by
    have h0 : (0 : VVelField L 0).hat = 0 := rfl
    rw [h0, lerayProjModes_zero_seq]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, fun t _ k j ↦ hasDerivAt_const t ((0 : VVelField L 2).hat k j),
      fun hL t _ ↦ ?_, fun _ _ _ _ _ ↦ intervalIntegrable_const,
      fun _ _ _ _ _ ↦ intervalIntegrable_const, fun _ _ _ _ ↦ intervalIntegrable_const,
      fun _ _ _ _ ↦ intervalIntegrable_const, fun t _ k j ↦ ?_⟩
    · have hc : (fun _ : ℝ ↦ normHSq L ((0 : VVelField L 2).embed hL zero_le_two) +
          α ^ 2 * normVSq L ((0 : VVelField L 2).embed hL one_le_two)) = fun _ ↦ 0 := by
        ext s
        have h0 : (0 : VVelField L 2).embed hL zero_le_two = 0 := by ext k j; rfl
        have h1 : (0 : VVelField L 2).embed hL one_le_two = 0 := by ext k j; rfl
        simp [h0, h1]
      rw [hc]
      simpa using hasDerivAt_const t (0 : ℝ)
    · rw [hhat, bilinearBModes_zero_left]; simp
  · refine ⟨rfl, fun t _ k j ↦ hasDerivAt_const t ((0 : VVelField L 2).hat k j),
      fun hL t _ ↦ ?_, fun _ _ _ _ _ ↦ intervalIntegrable_const,
      fun _ _ _ _ _ ↦ intervalIntegrable_const, fun _ _ _ _ ↦ intervalIntegrable_const,
      fun _ _ _ _ ↦ intervalIntegrable_const, fun hL t _ k j ↦ ?_⟩
    · have hc : (fun _ : ℝ ↦ normHSq L ((0 : VVelField L 2).embed hL zero_le_two) +
          α ^ 2 * normVSq L ((0 : VVelField L 2).embed hL one_le_two)) = fun _ ↦ 0 := by
        ext s
        have h0 : (0 : VVelField L 2).embed hL zero_le_two = 0 := by ext k j; rfl
        have h1 : (0 : VVelField L 2).embed hL one_le_two = 0 := by ext k j; rfl
        simp [h0, h1]
      rw [hc]
      simpa using hasDerivAt_const t (0 : ℝ)
    · rw [hhat, bilinearBTildeModes_zero_left]; simp
  · refine ⟨rfl, fun t _ k j ↦ hasDerivAt_const t ((0 : VVelField L 2).hat k j),
      fun hL _ _ t _ ↦ ?_, fun hL u_t _ a b _ _ ↦ ?_, fun t _ k j ↦ ?_⟩
    · have hc : (fun _ : ℝ ↦ normHSq L (((0 : VVelField L 2) - 0).embed hL zero_le_two) +
          β ^ 2 * normVSq L (((0 : VVelField L 2) - 0).embed hL one_le_two)) = fun _ ↦ 0 := by
        ext s
        have h0 : ((0 : VVelField L 2) - 0).embed hL zero_le_two = 0 := by ext k j; simp
        have h1 : ((0 : VVelField L 2) - 0).embed hL one_le_two = 0 := by ext k j; simp
        rw [h0, h1]; simp
      rw [hc]
      have h0 : ((0 : VVelField L 2) - 0).embed hL zero_le_two = 0 := by ext k j; simp
      have h1 : stokesOp L ((0 : VVelField L 2) - 0) = 0 := by ext k j; simp
      rw [h0, h1]; simpa using hasDerivAt_const t (0 : ℝ)
    · have hz : (fun s ↦ 2 * (innerH L (0 - u_t s)
          (((0 : VVelField L 2) - 0).embed hL zero_le_two) +
          β ^ 2 * innerH L (0 - u_t s) (stokesOp L ((0 : VVelField L 2) - 0)))) =
          fun _ ↦ 0 := by
        ext s
        have h0 : ((0 : VVelField L 2) - 0).embed hL zero_le_two = 0 := by ext k j; simp
        have h1 : stokesOp L ((0 : VVelField L 2) - 0) = 0 := by ext k j; simp
        rw [h0, h1]; simp
      exact hz ▸ intervalIntegrable_const
    · rw [hhat, bilinearBModes_zero_left]; simp [hleray0]
  · refine ⟨rfl, fun t _ k j ↦ hasDerivAt_const t ((0 : VVelField L 2).hat k j),
      fun hL _ _ t _ ↦ ?_, fun hL u_t _ a b _ _ ↦ ?_, fun hL t _ k j ↦ ?_⟩
    · have hc : (fun _ : ℝ ↦ normHSq L (((0 : VVelField L 2) - 0).embed hL zero_le_two) +
          β ^ 2 * normVSq L (((0 : VVelField L 2) - 0).embed hL one_le_two)) = fun _ ↦ 0 := by
        ext s
        have h0 : ((0 : VVelField L 2) - 0).embed hL zero_le_two = 0 := by ext k j; simp
        have h1 : ((0 : VVelField L 2) - 0).embed hL one_le_two = 0 := by ext k j; simp
        rw [h0, h1]; simp
      rw [hc]
      have h0 : ((0 : VVelField L 2) - 0).embed hL zero_le_two = 0 := by ext k j; simp
      have h1 : stokesOp L ((0 : VVelField L 2) - 0) = 0 := by ext k j; simp
      rw [h0, h1]; simpa using hasDerivAt_const t (0 : ℝ)
    · have hz : (fun s ↦ 2 * (innerH L (0 - u_t s)
          (((0 : VVelField L 2) - 0).embed hL zero_le_two) +
          β ^ 2 * innerH L (0 - u_t s) (stokesOp L ((0 : VVelField L 2) - 0)))) =
          fun _ ↦ 0 := by
        ext s
        have h0 : ((0 : VVelField L 2) - 0).embed hL zero_le_two = 0 := by ext k j; simp
        have h1 : stokesOp L ((0 : VVelField L 2) - 0) = 0 := by ext k j; simp
        rw [h0, h1]; simp
      exact hz ▸ intervalIntegrable_const
    · rw [hhat, bilinearBTildeModes_zero_left]; simp [hleray0]

end Papers.arxiv_2409_03042
