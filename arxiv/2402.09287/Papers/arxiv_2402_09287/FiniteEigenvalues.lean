module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Dashdondog Tsedenbayar,
   "On the real and imaginary parts of powers of the Volterra operator", arXiv:2402.09287,
   https://arxiv.org/abs/2402.09287. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2402_09287.VolterraPowers

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Finite-Rank Eigenvalue Structure of $\mathrm{Re}(V^n)$ and $\mathrm{Im}(V^n)$

This module formalizes Section 2 (`\label{S:eigenvalues}`, Lemma `\ref{L:finite}` and
Theorem `\ref{T:finite}`) of Ransford and Tsedenbayar's paper on the real and imaginary parts of
powers of the Volterra operator (`arXiv:2402.09287v4`).

## Main declarations

- `Papers.«arxiv-2402.09287».finiteEigenvalueMatA`,
  `Papers.«arxiv-2402.09287».finiteEigenvalueMatA_def`,
  `Papers.«arxiv-2402.09287».finiteEigenvalueMatA_apply`,
  `Papers.«arxiv-2402.09287».finiteEigenvalueMatB`,
  `Papers.«arxiv-2402.09287».finiteEigenvalueMatB_def`,
  `Papers.«arxiv-2402.09287».finiteEigenvalueMatB_apply`: the $n \times n$ matrices $A$ and $B$
  governing the finite-rank eigenvalue equation $\det(A - \mu B) = 0$.
- `Papers.«arxiv-2402.09287».hasEigenvalue_realPart_I_pow_mul_volterraPow_iff`:
  characterization of the eigenvalues of $\mathrm{Re}(i^{n - 1} V^n)$ as $0$ together with the
  roots of $\det(A - \mu B) = 0$ (Lemma `\ref{L:finite}`).
- `Papers.«arxiv-2402.09287».hasEigenvalue_realPart_volterraPow_iff_of_odd`,
  `Papers.«arxiv-2402.09287».hasEigenvalue_imaginaryPart_volterraPow_iff_of_even_pos`:
  odd-power real-part and positive-even-power imaginary-part determinantal eigenvalue
  characterizations.
- `Papers.«arxiv-2402.09287».finite_nonZero_eigenvalues_realPart_volterraPow_of_odd`,
  `Papers.«arxiv-2402.09287».ncard_nonZero_eigenvalues_realPart_volterraPow_le_of_odd`,
  `Papers.«arxiv-2402.09287».finite_nonZero_eigenvalues_imaginaryPart_volterraPow_of_even`,
  `Papers.«arxiv-2402.09287».ncard_nonZero_eigenvalues_imaginaryPart_volterraPow_le_of_even`:
  finiteness and upper bound $n$ on the number of nonzero eigenvalues of $\mathrm{Re}(V^n)$ for
  odd $n$ and $\mathrm{Im}(V^n)$ for even $n$ (Theorem `\ref{T:finite}`).

## Source correspondence

- `paper_v4.tex` (`arXiv:2402.09287v4`), Section 2
  (`\label{S:eigenvalues}`):
  - Theorem `\ref{T:finite}` (lines 137–140)
  - Lemma `\ref{L:finite}` (lines 145–209)
-/

public section

noncomputable section

namespace Papers.arxiv_2402_09287

open ComplexStarModule ContinuousLinearMap Filter MeasureTheory Set intervalIntegral
open scoped ENNReal Topology InnerProductSpace Matrix

section Matrices

/-- The $n \times n$ matrix $A = (a_{jk})_{j,k=0}^{n-1}$ with $a_{jk} = i^{n-1} / (j + n - k)!$
from Lemma `\ref{L:finite}`. -/
def finiteEigenvalueMatA (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k : Fin n ↦
    Complex.I ^ (n - 1) / (((j.val + n - k.val).factorial : ℝ) : ℂ)

/-- Definitional unfolding of `finiteEigenvalueMatA`. -/
theorem finiteEigenvalueMatA_def (n : ℕ) :
    finiteEigenvalueMatA n = Matrix.of fun j k : Fin n ↦
      Complex.I ^ (n - 1) / (((j.val + n - k.val).factorial : ℝ) : ℂ) := by
  rw [finiteEigenvalueMatA]

/-- Entry formula for `finiteEigenvalueMatA`. -/
@[simp]
theorem finiteEigenvalueMatA_apply (n : ℕ) (j k : Fin n) :
    finiteEigenvalueMatA n j k =
      Complex.I ^ (n - 1) / (((j.val + n - k.val).factorial : ℝ) : ℂ) := by
  rw [finiteEigenvalueMatA_def, Matrix.of_apply]

/-- The lower-triangular $n \times n$ matrix $B = (b_{jk})_{j,k=0}^{n-1}$ with
$b_{jk} = 2 / (j - k)!$ for $j \ge k$ and $0$ for $j < k$ from Lemma `\ref{L:finite}`. -/
def finiteEigenvalueMatB (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k : Fin n ↦
    if k.val ≤ j.val then (2 / (((j.val - k.val).factorial : ℝ) : ℂ)) else 0

/-- Definitional unfolding of `finiteEigenvalueMatB`. -/
theorem finiteEigenvalueMatB_def (n : ℕ) :
    finiteEigenvalueMatB n = Matrix.of fun j k : Fin n ↦
      if k.val ≤ j.val then (2 / (((j.val - k.val).factorial : ℝ) : ℂ)) else 0 := by
  rw [finiteEigenvalueMatB]

/-- Entry formula for `finiteEigenvalueMatB`. -/
@[simp]
theorem finiteEigenvalueMatB_apply (n : ℕ) (j k : Fin n) :
    finiteEigenvalueMatB n j k =
      if k.val ≤ j.val then (2 / (((j.val - k.val).factorial : ℝ) : ℂ)) else 0 := by
  rw [finiteEigenvalueMatB_def, Matrix.of_apply]

end Matrices

section IteratedVolterraCalculus

private def fwdVolterraInt (g : ℝ → ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..x, (((x - t) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * g t

private def bwdVolterraInt (g : ℝ → ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  ∫ t in x..(1 : ℝ), (((t - x) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * g t

private lemma fwdVolterraInt_zero (g : ℝ → ℂ) :
    fwdVolterraInt g 0 = fun x ↦ ∫ t in (0 : ℝ)..x, g t := by
  ext x; simp [fwdVolterraInt]

private lemma bwdVolterraInt_zero (g : ℝ → ℂ) :
    bwdVolterraInt g 0 = fun x ↦ ∫ t in x..(1 : ℝ), g t := by
  ext x; simp [bwdVolterraInt]

private lemma hasDerivAt_fwdVolterraInt_zero {g : ℝ → ℂ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fwdVolterraInt g 0) (g x) x := by
  rw [fwdVolterraInt_zero]
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
    (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt

private lemma hasDerivAt_bwdVolterraInt_zero {g : ℝ → ℂ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (bwdVolterraInt g 0) (-g x) x := by
  rw [bwdVolterraInt_zero]
  exact intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable x 1)
    (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt

private lemma continuous_fwdVolterraInt_zero {g : ℝ → ℂ} (hg : Continuous g) :
    Continuous (fwdVolterraInt g 0) :=
  Differentiable.continuous fun x ↦ (hasDerivAt_fwdVolterraInt_zero hg x).differentiableAt

private lemma continuous_bwdVolterraInt_zero {g : ℝ → ℂ} (hg : Continuous g) :
    Continuous (bwdVolterraInt g 0) :=
  Differentiable.continuous fun x ↦ (hasDerivAt_bwdVolterraInt_zero hg x).differentiableAt

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ (f t : ℂ)) (f' : ℂ) x := by
  simpa [Function.comp_def, Complex.ofRealCLM_apply] using
    (Complex.ofRealCLM.hasDerivAt (x := f x)).scomp x hf

private lemma fwdVolterraInt_succ {g : ℝ → ℂ} (hg : Continuous g) (k : ℕ) (x : ℝ) :
    fwdVolterraInt g (k + 1) x = fwdVolterraInt (fwdVolterraInt g 0) k x := by
  let u : ℝ → ℂ := fwdVolterraInt g 0
  let v : ℝ → ℂ := fun t ↦ -(((x - t) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ)
  let v' : ℝ → ℂ := fun t ↦ (((x - t) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)
  have hu : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt u (g t) t :=
    fun t _ ↦ hasDerivAt_fwdVolterraInt_zero hg t
  have hv : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt v (v' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := (hasDerivAt_id t).const_sub x
    have h2 : HasDerivAt (fun s : ℝ ↦ (x - s) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (x - t) ^ k * (-1)) t := by
      simpa [Nat.cast_add, Nat.cast_one] using h1.fun_pow (k + 1)
    have h3 := (hasDerivAt_ofReal_comp (h2.div_const ((k + 1).factorial : ℝ))).neg
    have hval : -((((((k + 1 : ℕ) : ℝ) * (x - t) ^ k * (-1)) /
        ((k + 1).factorial : ℝ) : ℝ) : ℂ)) = v' t := by
      simp only [v']; rw [Nat.factorial_succ]; push_cast; field_simp
    rwa [hval] at h3
  have hv' : IntervalIntegrable v' volume 0 x :=
    (by fun_prop : Continuous v').intervalIntegrable 0 x
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hg.intervalIntegrable 0 x) hv'
  have hu0 : u 0 = 0 := by simp [u, fwdVolterraInt_zero]
  have hvx : v x = 0 := by simp [v]
  calc
    fwdVolterraInt g (k + 1) x = -(∫ t in (0 : ℝ)..x, g t * v t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [v]; ring
    _ = ∫ t in (0 : ℝ)..x, u t * v' t := by rw [hibp, hu0, hvx]; ring
    _ = fwdVolterraInt (fwdVolterraInt g 0) k x := by
      rw [fwdVolterraInt]
      refine intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _

private lemma bwdVolterraInt_succ {g : ℝ → ℂ} (hg : Continuous g) (k : ℕ) (x : ℝ) :
    bwdVolterraInt g (k + 1) x = bwdVolterraInt (bwdVolterraInt g 0) k x := by
  let u : ℝ → ℂ := bwdVolterraInt g 0
  let v : ℝ → ℂ := fun t ↦ (((t - x) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ)
  let v' : ℝ → ℂ := fun t ↦ (((t - x) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)
  have hu : ∀ t ∈ uIcc x (1 : ℝ), HasDerivAt u (-g t) t :=
    fun t _ ↦ hasDerivAt_bwdVolterraInt_zero hg t
  have hv : ∀ t ∈ uIcc x (1 : ℝ), HasDerivAt v (v' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - x) 1 t := (hasDerivAt_id t).sub_const x
    have h2 : HasDerivAt (fun s : ℝ ↦ (s - x) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (t - x) ^ k * 1) t := by
      simpa [Nat.cast_add, Nat.cast_one] using h1.fun_pow (k + 1)
    have h3 := hasDerivAt_ofReal_comp (h2.div_const ((k + 1).factorial : ℝ))
    have hval : (((((k + 1 : ℕ) : ℝ) * (t - x) ^ k * 1) /
        ((k + 1).factorial : ℝ) : ℝ) : ℂ) = v' t := by
      simp only [v']; rw [Nat.factorial_succ]; push_cast; field_simp
    rwa [hval] at h3
  have hv' : IntervalIntegrable v' volume x 1 :=
    (by fun_prop : Continuous v').intervalIntegrable x 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hg.neg.intervalIntegrable x 1) hv'
  have hu1 : u 1 = 0 := by simp [u, bwdVolterraInt_zero]
  have hvx : v x = 0 := by simp [v]
  calc
    bwdVolterraInt g (k + 1) x = -(∫ t in x..(1 : ℝ), (-g t) * v t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [v]; ring
    _ = ∫ t in x..(1 : ℝ), u t * v' t := by rw [hibp, hu1, hvx]; ring
    _ = bwdVolterraInt (bwdVolterraInt g 0) k x := by
      rw [bwdVolterraInt]
      refine intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _

private lemma deriv_fwdVolterraInt_succ :
    ∀ (k : ℕ) {g : ℝ → ℂ}, Continuous g →
      deriv (fwdVolterraInt g (k + 1)) = fwdVolterraInt g k
  | 0, g, hg => by
    rw [show fwdVolterraInt g 1 = fwdVolterraInt (fwdVolterraInt g 0) 0 from
      funext (fwdVolterraInt_succ hg 0)]
    exact funext fun x ↦
      (hasDerivAt_fwdVolterraInt_zero (continuous_fwdVolterraInt_zero hg) x).deriv
  | k + 1, g, hg => by
    rw [show fwdVolterraInt g (k + 2) = fwdVolterraInt (fwdVolterraInt g 0) (k + 1) from
      funext (fwdVolterraInt_succ hg (k + 1)),
      deriv_fwdVolterraInt_succ k (continuous_fwdVolterraInt_zero hg)]
    exact funext fun x ↦ (fwdVolterraInt_succ hg k x).symm

private lemma deriv_bwdVolterraInt_succ :
    ∀ (k : ℕ) {g : ℝ → ℂ}, Continuous g →
      deriv (bwdVolterraInt g (k + 1)) = fun x ↦ -bwdVolterraInt g k x
  | 0, g, hg => by
    rw [show bwdVolterraInt g 1 = bwdVolterraInt (bwdVolterraInt g 0) 0 from
      funext (bwdVolterraInt_succ hg 0)]
    exact funext fun x ↦
      (hasDerivAt_bwdVolterraInt_zero (continuous_bwdVolterraInt_zero hg) x).deriv
  | k + 1, g, hg => by
    rw [show bwdVolterraInt g (k + 2) = bwdVolterraInt (bwdVolterraInt g 0) (k + 1) from
      funext (bwdVolterraInt_succ hg (k + 1)),
      deriv_bwdVolterraInt_succ k (continuous_bwdVolterraInt_zero hg)]
    exact funext fun x ↦ by simp only [bwdVolterraInt_succ hg k x]

private lemma fwdVolterraInt_regularity :
    ∀ (k : ℕ) {g : ℝ → ℂ}, Continuous g →
      ContDiff ℝ (k + 1) (fwdVolterraInt g k) ∧
      iteratedDeriv (k + 1) (fwdVolterraInt g k) = g ∧
      ∀ r ≤ k, iteratedDeriv r (fwdVolterraInt g k) = fwdVolterraInt g (k - r)
  | 0, g, hg => by
    have hd : deriv (fwdVolterraInt g 0) = g :=
      funext fun x ↦ (hasDerivAt_fwdVolterraInt_zero hg x).deriv
    refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x ↦
      (hasDerivAt_fwdVolterraInt_zero hg x).differentiableAt, hd.symm ▸ hg⟩,
      by rw [iteratedDeriv_one, hd], fun r hr ↦ by obtain rfl := Nat.eq_zero_of_le_zero hr; rfl⟩
  | k + 1, g, hg => by
    let G : ℝ → ℂ := fwdVolterraInt g 0
    have hG_deriv : deriv G = g := funext fun x ↦ (hasDerivAt_fwdVolterraInt_zero hg x).deriv
    have hG_cd1 : ContDiff ℝ 1 G := contDiff_one_iff_deriv.mpr
      ⟨fun x ↦ (hasDerivAt_fwdVolterraInt_zero hg x).differentiableAt, hG_deriv.symm ▸ hg⟩
    have heq : fwdVolterraInt g (k + 1) = fwdVolterraInt G k :=
      funext (fwdVolterraInt_succ hg k)
    obtain ⟨hcd, hit_top, _⟩ := fwdVolterraInt_regularity k (continuous_fwdVolterraInt_zero hg)
    have htop : iteratedDeriv (k + 2) (fwdVolterraInt g (k + 1)) = g := by
      rw [heq, iteratedDeriv_succ, hit_top, hG_deriv]
    have hcd_succ : ContDiff ℝ (k + 2) (fwdVolterraInt g (k + 1)) := by
      rw [heq, show (k + 2 : WithTop ℕ∞) = ((k + 1 + 1 : ℕ) : WithTop ℕ∞) by norm_cast,
        contDiff_nat_succ_iff_contDiff_one_iteratedDeriv]
      exact ⟨hcd, hit_top ▸ hG_cd1⟩
    refine ⟨hcd_succ, htop, fun r hr ↦ ?_⟩
    rcases r with _ | s
    · simp
    · rw [iteratedDeriv_succ', deriv_fwdVolterraInt_succ k hg,
        show k + 1 - (s + 1) = k - s by omega]
      exact (fwdVolterraInt_regularity k hg).2.2 s (Nat.succ_le_succ_iff.mp hr)

private lemma bwdVolterraInt_regularity :
    ∀ (k : ℕ) {g : ℝ → ℂ}, Continuous g →
      ContDiff ℝ (k + 1) (bwdVolterraInt g k) ∧
      iteratedDeriv (k + 1) (bwdVolterraInt g k) = (fun x ↦ (-1 : ℂ) ^ (k + 1) * g x) ∧
      ∀ r ≤ k, iteratedDeriv r (bwdVolterraInt g k) =
        fun x ↦ (-1 : ℂ) ^ r * bwdVolterraInt g (k - r) x
  | 0, g, hg => by
    have hd : deriv (bwdVolterraInt g 0) = fun x ↦ -g x :=
      funext fun x ↦ (hasDerivAt_bwdVolterraInt_zero hg x).deriv
    refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x ↦
      (hasDerivAt_bwdVolterraInt_zero hg x).differentiableAt, hd.symm ▸ hg.neg⟩,
      by ext x; rw [iteratedDeriv_one, hd]; ring,
      fun r hr ↦ by obtain rfl := Nat.eq_zero_of_le_zero hr; ext x; simp⟩
  | k + 1, g, hg => by
    let H : ℝ → ℂ := bwdVolterraInt g 0
    have hH_deriv : deriv H = fun x ↦ -g x :=
      funext fun x ↦ (hasDerivAt_bwdVolterraInt_zero hg x).deriv
    have hH_cd1 : ContDiff ℝ 1 H := contDiff_one_iff_deriv.mpr
      ⟨fun x ↦ (hasDerivAt_bwdVolterraInt_zero hg x).differentiableAt, hH_deriv.symm ▸ hg.neg⟩
    have heq : bwdVolterraInt g (k + 1) = bwdVolterraInt H k :=
      funext (bwdVolterraInt_succ hg k)
    obtain ⟨hcd, hit_top, _⟩ := bwdVolterraInt_regularity k (continuous_bwdVolterraInt_zero hg)
    have htop : iteratedDeriv (k + 2) (bwdVolterraInt g (k + 1)) =
        fun x ↦ (-1 : ℂ) ^ (k + 2) * g x := by
      ext x
      rw [heq, iteratedDeriv_succ, hit_top, deriv_const_mul_field, hH_deriv, pow_succ]
      ring
    have hcd_succ : ContDiff ℝ (k + 2) (bwdVolterraInt g (k + 1)) := by
      rw [heq, show (k + 2 : WithTop ℕ∞) = ((k + 1 + 1 : ℕ) : WithTop ℕ∞) by norm_cast,
        contDiff_nat_succ_iff_contDiff_one_iteratedDeriv]
      exact ⟨hcd, by rw [hit_top]; exact contDiff_const.mul hH_cd1⟩
    refine ⟨hcd_succ, htop, fun r hr ↦ ?_⟩
    rcases r with _ | s
    · ext x; simp
    · ext x
      rw [iteratedDeriv_succ', deriv_bwdVolterraInt_succ k hg,
        iteratedDeriv_fun_neg,
        (bwdVolterraInt_regularity k hg).2.2 s (Nat.succ_le_succ_iff.mp hr),
        show k + 1 - (s + 1) = k - s by omega, pow_succ']
      ring

private def symmVolterraCombo (n : ℕ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2⁻¹ * Complex.I ^ (n - 1)) *
    (fwdVolterraInt g (n - 1) x + (-1 : ℂ) ^ (n - 1) * bwdVolterraInt g (n - 1) x)

private lemma contDiff_symmVolterraCombo {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℂ} (hg : Continuous g) :
    ContDiff ℝ n (symmVolterraCombo n g) := by
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [← hn_eq]
  exact contDiff_const.mul ((fwdVolterraInt_regularity (n - 1) hg).1.add
    (contDiff_const.mul (bwdVolterraInt_regularity (n - 1) hg).1))

private lemma iteratedDeriv_symmVolterraCombo_lt {n : ℕ} {g : ℝ → ℂ} (hg : Continuous g)
    {r : ℕ} (hr : r ≤ n - 1) (x : ℝ) :
    iteratedDeriv r (symmVolterraCombo n g) x =
      (2⁻¹ * Complex.I ^ (n - 1)) *
        (fwdVolterraInt g (n - 1 - r) x +
          (-1 : ℂ) ^ (n - 1) * ((-1 : ℂ) ^ r * bwdVolterraInt g (n - 1 - r) x)) := by
  obtain ⟨hfwd_cd, _, hfwd_le⟩ := fwdVolterraInt_regularity (n - 1) hg
  obtain ⟨hbwd_cd, _, hbwd_le⟩ := bwdVolterraInt_regularity (n - 1) hg
  rw [show symmVolterraCombo n g = fun y ↦ (2⁻¹ * Complex.I ^ (n - 1)) *
      (fwdVolterraInt g (n - 1) y + (-1 : ℂ) ^ (n - 1) * bwdVolterraInt g (n - 1) y) from rfl,
    iteratedDeriv_const_mul_field]
  change (2⁻¹ * Complex.I ^ (n - 1)) *
    iteratedDeriv r
      (fwdVolterraInt g (n - 1) + fun y ↦ (-1 : ℂ) ^ (n - 1) * bwdVolterraInt g (n - 1) y) x = _
  rw [iteratedDeriv_add ((hfwd_cd.of_le (by norm_cast; omega)).contDiffAt)
    (((contDiff_const.mul hbwd_cd).of_le (by norm_cast; omega)).contDiffAt),
    iteratedDeriv_const_mul_field, hfwd_le r hr, hbwd_le r hr]

private lemma iteratedDeriv_symmVolterraCombo_top {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℂ}
    (hg : Continuous g) (x : ℝ) :
    iteratedDeriv n (symmVolterraCombo n g) x = 0 := by
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  obtain ⟨hfwd_cd, hfwd_top, _⟩ := fwdVolterraInt_regularity (n - 1) hg
  obtain ⟨hbwd_cd, hbwd_top, _⟩ := bwdVolterraInt_regularity (n - 1) hg
  rw [show symmVolterraCombo n g = fun y ↦ (2⁻¹ * Complex.I ^ (n - 1)) *
      (fwdVolterraInt g (n - 1) y + (-1 : ℂ) ^ (n - 1) * bwdVolterraInt g (n - 1) y) from rfl,
    ← hn_eq, iteratedDeriv_const_mul_field]
  change (2⁻¹ * Complex.I ^ (n - 1)) *
    iteratedDeriv (n - 1 + 1)
      (fwdVolterraInt g (n - 1) + fun y ↦ (-1 : ℂ) ^ (n - 1) * bwdVolterraInt g (n - 1) y) x = 0
  rw [iteratedDeriv_add ((hfwd_cd.of_le (by norm_cast)).contDiffAt)
    (((contDiff_const.mul hbwd_cd).of_le (by norm_cast)).contDiffAt),
    iteratedDeriv_const_mul_field, hfwd_top, hbwd_top]
  have hsign : (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ n = -1 := by
    rw [← pow_add, show n - 1 + n = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  change (2⁻¹ * Complex.I ^ (n - 1)) *
    (g x + (-1 : ℂ) ^ (n - 1) * ((-1 : ℂ) ^ (n - 1 + 1) * g x)) = 0
  rw [hn_eq]
  linear_combination (2⁻¹ * Complex.I ^ (n - 1) * g x) * hsign

end IteratedVolterraCalculus

section ODEAndBoundary

private lemma eqOn_Icc_of_ae_eq_unitIccMeasure {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hae : f =ᵐ[unitIccMeasure] g) : EqOn f g (Icc (0 : ℝ) 1) := by
  intro x hx
  by_contra hne
  obtain ⟨U, hUo, hxU, hUne⟩ :=
    continuousOn_iff.mp (hf.sub hg) x hx (Metric.ball (f x - g x) ‖f x - g x‖)
      Metric.isOpen_ball (Metric.mem_ball_self (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
  have hIoo_sub : Ioo (max 0 (x - δ / 2)) (min 1 (x + δ / 2)) ⊆ U ∩ Icc 0 1 := by
    intro y hy
    refine ⟨hball (Metric.mem_ball.mpr ?_), ⟨(le_max_left _ _).trans hy.1.le,
      hy.2.le.trans (min_le_left _ _)⟩⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, le_max_right (0 : ℝ) (x - δ / 2)],
      by linarith [hy.2, min_le_right (1 : ℝ) (x + δ / 2)]⟩
  have hlt : max 0 (x - δ / 2) < min 1 (x + δ / 2) := by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hpos : 0 < unitIccMeasure (Ioo (max 0 (x - δ / 2)) (min 1 (x + δ / 2))) := by
    change 0 < (volume.restrict (Icc (0 : ℝ) 1)) (Ioo (max 0 (x - δ / 2)) (min 1 (x + δ / 2)))
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))),
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  have hnull : unitIccMeasure (U ∩ Icc (0 : ℝ) 1) = 0 := by
    have hsub : U ∩ Icc (0 : ℝ) 1 ⊆ {y : ℝ | ¬ f y = g y} := by
      intro y hy hfy
      have hball0 := hUne hy
      rw [Set.mem_preimage, Pi.sub_apply, Metric.mem_ball, dist_eq_norm, hfy, sub_self,
        zero_sub, norm_neg] at hball0
      exact hball0.false
    exact measure_mono_null hsub (ae_iff.mp hae)
  exact hpos.ne' (measure_mono_null hIoo_sub hnull)

private lemma exists_poly_coeffs_of_iteratedDeriv_eq_zero :
    ∀ (n : ℕ) {g : ℝ → ℂ}, ContDiff ℝ n g → (∀ x ∈ Icc (0 : ℝ) 1, iteratedDeriv n g x = 0) →
      ∃ c : Fin n → ℂ, ∀ x ∈ Icc (0 : ℝ) 1, g x = ∑ j : Fin n, c j * (x : ℂ) ^ j.val
  | 0, g, _, h0 => ⟨Fin.elim0, fun x hx ↦ by
    simpa only [iteratedDeriv_zero, Finset.univ_eq_empty, Finset.sum_empty] using h0 x hx⟩
  | n + 1, g, hcd, h0 => by
    obtain ⟨d, hd⟩ := exists_poly_coeffs_of_iteratedDeriv_eq_zero n
      (contDiff_succ_iff_deriv.mp hcd).2.2
      (fun x hx ↦ by rw [← iteratedDeriv_succ']; exact h0 x hx)
    let c : Fin (n + 1) → ℂ := Fin.cons (g 0) fun j : Fin n ↦ d j / ((j.val + 1 : ℝ) : ℂ)
    refine ⟨c, fun x hx ↦ ?_⟩
    let P : ℝ → ℂ := fun t ↦ ∑ j : Fin (n + 1), c j * (t : ℂ) ^ j.val
    have hP0 : P 0 = g 0 := by simp [P, Fin.sum_univ_succ, c]
    have hP_deriv : ∀ t : ℝ, HasDerivAt P (∑ j : Fin n, d j * (t : ℂ) ^ j.val) t := fun t ↦ by
      simp only [P, Fin.sum_univ_succ, pow_zero, mul_one, Fin.val_zero, Fin.val_succ, c,
        Fin.cons_zero, Fin.cons_succ]
      refine (HasDerivAt.fun_sum fun j _ ↦ ?_).const_add (g 0)
      have hpow : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (j.val + 1))
          (((j.val + 1 : ℕ) : ℂ) * (t : ℂ) ^ j.val) t := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (hasDerivAt_ofReal_comp (hasDerivAt_id t)).fun_pow (j.val + 1)
      have hne : ((j.val + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hmul : (d j / ((j.val + 1 : ℝ) : ℂ)) * (((j.val + 1 : ℕ) : ℂ) * (t : ℂ) ^ j.val) =
          d j * (t : ℂ) ^ j.val := by
        push_cast; field_simp [hne]
      rw [← hmul]
      exact hpow.const_mul _
    have hg_diff : Differentiable ℝ g := hcd.differentiable (by norm_cast)
    have hsub_deriv : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun s ↦ g s - P s) 0 t := fun t ht ↦ by
      have h1 := (hg_diff t).hasDerivAt.sub (hP_deriv t)
      rwa [hd t ((uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx) ht), sub_self] at h1
    have hint0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hsub_deriv intervalIntegrable_const
    rw [intervalIntegral.integral_zero, hP0, sub_self, sub_zero] at hint0
    exact sub_eq_zero.mp hint0.symm

private lemma eq_zero_of_iteratedDeriv_eq_zero_of_iteratedDeriv_one_eq_zero :
    ∀ (n : ℕ) {h : ℝ → ℂ}, ContDiff ℝ n h →
      (∀ x : ℝ, iteratedDeriv n h x = 0) →
      (∀ k < n, iteratedDeriv k h 1 = 0) →
      ∀ x : ℝ, h x = 0
  | 0, h, _, hn, _, x => by simpa only [iteratedDeriv_zero] using hn x
  | n + 1, h, hcd, hn, hk, x => by
    have hderiv0 : ∀ y : ℝ, deriv h y = 0 :=
      eq_zero_of_iteratedDeriv_eq_zero_of_iteratedDeriv_one_eq_zero n
        (contDiff_succ_iff_deriv.mp hcd).2.2
        (fun y ↦ by rw [← iteratedDeriv_succ']; exact hn y)
        (fun k hkn ↦ by rw [← iteratedDeriv_succ']; exact hk (k + 1) (Nat.succ_lt_succ hkn))
    have hdiff : Differentiable ℝ h := hcd.differentiable (by norm_cast)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := 1)
      (fun y _ ↦ (hderiv0 y ▸ (hdiff y).hasDerivAt : HasDerivAt h 0 y)) intervalIntegrable_const
    have h1 : h 1 = 0 := by simpa only [iteratedDeriv_zero] using hk 0 (Nat.zero_lt_succ n)
    rw [intervalIntegral.integral_zero, h1, zero_sub] at hint
    exact neg_eq_zero.mp hint.symm

private lemma integral_one_sub_pow_mul_pow :
    ∀ (m j : ℕ),
      ∫ t in (0 : ℝ)..(1 : ℝ),
        (((1 - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ j =
        ((j.factorial : ℝ) : ℂ) / (((j + m + 1).factorial : ℝ) : ℂ)
  | 0, j => by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Complex.ofReal_one, one_mul,
      Nat.add_zero]
    have hpow : ∫ t in (0 : ℝ)..(1 : ℝ), (t : ℂ) ^ j = (1 : ℂ) / ((j + 1 : ℕ) : ℂ) := by
      have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ j) volume 0 1 :=
        (by fun_prop : Continuous fun t : ℝ ↦ t ^ j).intervalIntegrable 0 1
      have hcast : (((∫ t in (0 : ℝ)..(1 : ℝ), t ^ j : ℝ)) : ℂ) =
          ∫ t in (0 : ℝ)..(1 : ℝ), (t : ℂ) ^ j := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using
          (Complex.ofRealCLM.intervalIntegral_comp_comm hint).symm
      rw [← hcast, integral_pow]
      simp [Nat.cast_add, Nat.cast_one]
    have hne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [hpow, Nat.factorial_succ]
    push_cast
    field_simp [hne]
    exact (div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))).symm
  | m + 1, j => by
    let u : ℝ → ℂ := fun t ↦ (((1 - t) ^ (m + 1) / ((m + 1).factorial : ℝ) : ℝ) : ℂ)
    let u' : ℝ → ℂ := fun t ↦ -(((1 - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)
    let v : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (j + 1) / ((j + 1 : ℝ) : ℂ)
    let v' : ℝ → ℂ := fun t ↦ (t : ℂ) ^ j
    have hu : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (1 - t) ^ m * (-1)) t := by
        simpa [Nat.cast_add, Nat.cast_one] using h1.fun_pow (m + 1)
      have h3 := hasDerivAt_ofReal_comp (h2.div_const ((m + 1).factorial : ℝ))
      have hval : (((((m + 1 : ℕ) : ℝ) * (1 - t) ^ m * (-1)) /
          ((m + 1).factorial : ℝ) : ℝ) : ℂ) = u' t := by
        simp only [u']; rw [Nat.factorial_succ]; push_cast; field_simp
      rwa [hval] at h3
    have hv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (j + 1))
          (((j + 1 : ℕ) : ℂ) * (t : ℂ) ^ j) t := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (hasDerivAt_ofReal_comp (hasDerivAt_id t)).fun_pow (j + 1)
      have hne : ((j + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hdiv := h1.div_const ((j + 1 : ℝ) : ℂ)
      have hval : (((j + 1 : ℕ) : ℂ) * (t : ℂ) ^ j) / ((j + 1 : ℝ) : ℂ) = v' t := by
        simp only [v']; push_cast; field_simp [hne]
      rwa [hval] at hdiv
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((by fun_prop : Continuous u').intervalIntegrable 0 1)
      ((by fun_prop : Continuous v').intervalIntegrable 0 1)
    have hne : ((j + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    calc
      ∫ t in (0 : ℝ)..(1 : ℝ),
          (((1 - t) ^ (m + 1) / ((m + 1).factorial : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ j
          = -(∫ t in (0 : ℝ)..(1 : ℝ), u' t * v t) := by
              change ∫ t in (0 : ℝ)..(1 : ℝ), u t * v' t = _
              rw [hibp, show u 1 = 0 by simp [u], show v 0 = 0 by simp [v]]; ring
      _ = ((j + 1 : ℝ) : ℂ)⁻¹ *
            ∫ t in (0 : ℝ)..(1 : ℝ),
              (((1 - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (j + 1) := by
          have hcongr : ∫ t in (0 : ℝ)..(1 : ℝ), u' t * v t =
              ∫ t in (0 : ℝ)..(1 : ℝ), -(((j + 1 : ℝ) : ℂ)⁻¹ *
                ((((1 - t) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (j + 1))) := by
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            simp only [u', v]; ring
          rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]; ring
      _ = ((j.factorial : ℝ) : ℂ) / (((j + (m + 1) + 1).factorial : ℝ) : ℂ) := by
          rw [integral_one_sub_pow_mul_pow m (j + 1),
            show j + 1 + m + 1 = j + (m + 1) + 1 by omega, Nat.factorial_succ j]
          push_cast; field_simp [hne]

private lemma iteratedDeriv_ofReal_pow :
    ∀ (k m : ℕ) (x : ℝ),
      iteratedDeriv k (fun t : ℝ ↦ (t : ℂ) ^ m) x =
        ((m.descFactorial k : ℝ) : ℂ) * (x : ℂ) ^ (m - k)
  | 0, m, x => by simp
  | k + 1, 0, x => by
    rw [show (fun t : ℝ ↦ (t : ℂ) ^ 0) = fun _ ↦ (1 : ℂ) by ext t; simp, iteratedDeriv_const]
    simp
  | k + 1, m + 1, x => by
    have hderiv : deriv (fun t : ℝ ↦ (t : ℂ) ^ (m + 1)) =
        fun t : ℝ ↦ (((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ m) := by
      ext t
      have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (m + 1))
          (((m + 1 : ℕ) : ℂ) * (t : ℂ) ^ m) t := by
        simpa [Nat.cast_add, Nat.cast_one] using
          (hasDerivAt_ofReal_comp (hasDerivAt_id t)).fun_pow (m + 1)
      exact hd.deriv
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, iteratedDeriv_ofReal_pow k m x,
      Nat.succ_descFactorial_succ]
    push_cast; ring

private lemma contDiff_ofReal_pow (m : ℕ) : ContDiff ℝ ⊤ (fun t : ℝ ↦ (t : ℂ) ^ m) :=
  (Complex.ofRealCLM.contDiff (n := ⊤)).pow m

private lemma iteratedDeriv_poly_at_one {n : ℕ} (c : Fin n → ℂ) (k : Fin n) :
    2 * iteratedDeriv k.val (fun x : ℝ ↦ ∑ j : Fin n, c j * (x : ℂ) ^ j.val) 1 =
      ∑ j : Fin n, finiteEigenvalueMatB n j k * (((j.val.factorial : ℝ) : ℂ) * c j) := by
  rw [iteratedDeriv_fun_sum fun j _ ↦
    ((contDiff_const.mul (contDiff_ofReal_pow j.val)).of_le le_top).contDiffAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_ofReal_pow]
  simp only [Complex.ofReal_one, one_pow, mul_one, finiteEigenvalueMatB_apply]
  split_ifs with hle
  · have hdesc : (j.val.descFactorial k.val : ℝ) * ((j.val - k.val).factorial : ℝ) =
        (j.val.factorial : ℝ) := by
      have hnat : j.val.descFactorial k.val * (j.val - k.val).factorial = j.val.factorial := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (k.val.factorial),
          Nat.choose_mul_factorial_mul_factorial hle]
      exact_mod_cast hnat
    have hfac_ne : (((j.val - k.val).factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [show ((j.val.descFactorial k.val : ℝ) : ℂ) =
      ((j.val.factorial : ℝ) : ℂ) / (((j.val - k.val).factorial : ℝ) : ℂ) by
        rw [eq_div_iff hfac_ne]; exact_mod_cast hdesc]
    ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.not_le.mp hle)]; simp

private lemma intervalIntegral_sum_fin :
    ∀ {n : ℕ} (f : Fin n → ℝ → ℂ) (_ : ∀ j, Continuous (f j)) (a b : ℝ),
      ∫ t in a..b, ∑ j : Fin n, f j t = ∑ j : Fin n, ∫ t in a..b, f j t
  | 0, _, _, a, b => by simp
  | n + 1, f, hf, a, b => by
    simp only [Fin.sum_univ_succ]
    have hcont : Continuous fun t ↦ ∑ j : Fin n, f j.succ t := by fun_prop
    rw [intervalIntegral.integral_add ((hf 0).intervalIntegrable a b)
      (hcont.intervalIntegrable a b),
      intervalIntegral_sum_fin (fun j ↦ f j.succ) (fun j ↦ hf j.succ) a b]

private lemma fwdVolterraInt_poly_at_one {n : ℕ} (c : Fin n → ℂ) (k : Fin n) :
    Complex.I ^ (n - 1) *
      fwdVolterraInt (fun x : ℝ ↦ ∑ j : Fin n, c j * (x : ℂ) ^ j.val) (n - 1 - k.val) 1 =
      ∑ j : Fin n, finiteEigenvalueMatA n j k * (((j.val.factorial : ℝ) : ℂ) * c j) := by
  rw [fwdVolterraInt]
  have hcongr : ∫ t in (0 : ℝ)..(1 : ℝ),
      ((((1 - t) ^ (n - 1 - k.val) / ((n - 1 - k.val).factorial : ℝ) : ℝ) : ℂ)) *
        (∑ j : Fin n, c j * (t : ℂ) ^ j.val) =
      ∑ j : Fin n, c j * ∫ t in (0 : ℝ)..(1 : ℝ),
        ((((1 - t) ^ (n - 1 - k.val) / ((n - 1 - k.val).factorial : ℝ) : ℝ) : ℂ)) *
          (t : ℂ) ^ j.val := by
    have hmul : (fun t : ℝ ↦
        ((((1 - t) ^ (n - 1 - k.val) / ((n - 1 - k.val).factorial : ℝ) : ℝ) : ℂ)) *
          (∑ j : Fin n, c j * (t : ℂ) ^ j.val)) =
        fun t : ℝ ↦ ∑ j : Fin n, c j *
          (((((1 - t) ^ (n - 1 - k.val) / ((n - 1 - k.val).factorial : ℝ) : ℝ) : ℂ)) *
            (t : ℂ) ^ j.val) := by
      ext t; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, intervalIntegral_sum_fin _ (fun j ↦ by fun_prop) 0 1]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  rw [hcongr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_one_sub_pow_mul_pow (n - 1 - k.val) j.val, finiteEigenvalueMatA_apply,
    show j.val + (n - 1 - k.val) + 1 = j.val + n - k.val by omega]
  ring

end ODEAndBoundary

section LinearSystemAndDeterminant

private lemma exists_ne_zero_mulVec_eq_zero_iff_det_eq_zero {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) :
    (∃ v : Fin n → ℂ, v ≠ 0 ∧ M *ᵥ v = 0) ↔ M.det = 0 := by
  have hinj : Function.Injective M.mulVec ↔ ∀ v : Fin n → ℂ, M *ᵥ v = 0 → v = 0 :=
    injective_iff_map_eq_zero M.mulVecLin
  have hiff : (∀ v : Fin n → ℂ, M *ᵥ v = 0 → v = 0) ↔ M.det ≠ 0 := by
    rw [← hinj, Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero]
  refine ⟨fun ⟨v, hv0, hMv⟩ ↦ by_contra fun hdet ↦ hv0 (hiff.mpr hdet v hMv), fun hdet ↦ ?_⟩
  by_contra! hno
  exact hiff.mp (fun v hMv ↦ by_contra fun hv0 ↦ hno v hv0 hMv) hdet

private def detPencilPoly (n : ℕ) : Polynomial ℂ :=
  (Matrix.of fun j k : Fin n ↦
    Polynomial.C (finiteEigenvalueMatA n j k) -
      Polynomial.X * Polynomial.C (finiteEigenvalueMatB n j k)).det

private lemma eval_detPencilPoly (n : ℕ) (μ : ℂ) :
    (detPencilPoly n).eval μ =
      Matrix.det (finiteEigenvalueMatA n - μ • finiteEigenvalueMatB n) := by
  rw [detPencilPoly]
  have hev := RingHom.map_det (Polynomial.evalRingHom μ)
    (Matrix.of fun j k : Fin n ↦
      Polynomial.C (finiteEigenvalueMatA n j k) -
        Polynomial.X * Polynomial.C (finiteEigenvalueMatB n j k))
  change (Polynomial.evalRingHom μ) _ = _
  rw [hev]
  congr 1
  refine Matrix.ext fun j k ↦ ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coe_evalRingHom,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, finiteEigenvalueMatB_apply]

private lemma detPencilPoly_natDegree_le (n : ℕ) :
    (detPencilPoly n).natDegree ≤ n := by
  rw [detPencilPoly, Matrix.det_apply']
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le n, fun σ _ ↦ (Polynomial.natDegree_mul_le).trans ?_⟩
  have hsign : (Equiv.Perm.sign σ : Polynomial ℂ).natDegree = 0 := by
    have : (Equiv.Perm.sign σ : Polynomial ℂ) = Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      simp
    rw [this, Polynomial.natDegree_C]
  rw [hsign, zero_add]
  let f : Fin n → Polynomial ℂ := fun i ↦
    Polynomial.C (finiteEigenvalueMatA n (σ i) i) -
      Polynomial.X * Polynomial.C (finiteEigenvalueMatB n (σ i) i)
  refine (Polynomial.natDegree_prod_le Finset.univ f).trans ?_
  calc
    ∑ i : Fin n, (f i).natDegree ≤ ∑ _ : Fin n, (1 : ℕ) :=
      Finset.sum_le_sum (f := fun i : Fin n ↦ (f i).natDegree) fun i _ ↦
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_mul_le).trans (by simp)))
    _ = n := by simp

private lemma coeff_prod_C_sub_X_mul_C {ι : Type*} (s : Finset ι) (a b : ι → ℂ) :
    (∏ i ∈ s, (Polynomial.C (a i) - Polynomial.X * Polynomial.C (b i))).coeff s.card =
      ∏ i ∈ s, (-b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, Finset.prod_insert hx]
    set P : Polynomial ℂ := ∏ i ∈ s, (Polynomial.C (a i) - Polynomial.X * Polynomial.C (b i))
    let f : ι → Polynomial ℂ := fun i ↦ Polynomial.C (a i) - Polynomial.X * Polynomial.C (b i)
    have hdeg : P.natDegree ≤ s.card := by
      refine (Polynomial.natDegree_prod_le s f).trans ?_
      calc
        ∑ i ∈ s, (f i).natDegree ≤ ∑ _ ∈ s, (1 : ℕ) :=
          Finset.sum_le_sum (f := fun i ↦ (f i).natDegree) fun i _ ↦
            (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
              ((Polynomial.natDegree_mul_le).trans (by simp)))
        _ = s.card := by simp
    have hcoeff_gt : P.coeff (s.card + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg)
    have hsplit : Polynomial.C (a x) - Polynomial.X * Polynomial.C (b x) =
        Polynomial.C (a x) + Polynomial.C (-b x) * Polynomial.X := by rw [map_neg]; ring
    rw [hsplit, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, hcoeff_gt, mul_zero,
      zero_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Polynomial.coeff_add, ih]

private lemma detPencilPoly_coeff_self (n : ℕ) :
    (detPencilPoly n).coeff n = (-2 : ℂ) ^ n := by
  rw [detPencilPoly, Matrix.det_apply', coeff_finset_sum]
  rw [Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one,
      id_eq, Matrix.of_apply]
    conv_lhs => arg 2; rw [← Finset.card_fin n]
    rw [coeff_prod_C_sub_X_mul_C]
    simp [finiteEigenvalueMatB_apply]
  · intro σ _ hσ
    have hsign : (Equiv.Perm.sign σ : Polynomial ℂ) = Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) :=
      by simp
    rw [hsign, Polynomial.coeff_C_mul]
    simp only [Matrix.of_apply]
    conv_lhs => arg 2; arg 2; rw [← Finset.card_fin n]
    rw [coeff_prod_C_sub_X_mul_C]
    have hex : ∃ i : Fin n, (σ i).val < i.val := by
      by_contra hno
      push Not at hno
      apply hσ
      ext i
      have hsum : ∑ j : Fin n, j.val = ∑ j : Fin n, (σ j).val :=
        (Equiv.sum_comp σ fun j : Fin n ↦ j.val).symm
      exact ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hno j)).mp hsum i (Finset.mem_univ i)).symm
    obtain ⟨i₀, hi₀⟩ := hex
    have hzero : ∏ i : Fin n, (-finiteEigenvalueMatB n (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by simp [finiteEigenvalueMatB_apply, Nat.not_le.mpr hi₀])
    rw [hzero, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ 1) hnot

private lemma detPencilPoly_ne_zero (n : ℕ) : detPencilPoly n ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff n) h0
  rw [detPencilPoly_coeff_self, Polynomial.coeff_zero] at hc
  exact pow_ne_zero n (by norm_num : (-2 : ℂ) ≠ 0) hc

private lemma subset_detPencilPoly_roots (n : ℕ) :
    {μ : ℂ | Matrix.det (finiteEigenvalueMatA n - μ • finiteEigenvalueMatB n) = 0} ⊆
      ((detPencilPoly n).roots.toFinset : Set ℂ) := by
  intro μ hμ
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (detPencilPoly_ne_zero n),
    Polynomial.IsRoot, eval_detPencilPoly]
  exact hμ

private lemma finite_det_sub_smul_eq_zero (n : ℕ) :
    {μ : ℂ | Matrix.det (finiteEigenvalueMatA n - μ • finiteEigenvalueMatB n) = 0}.Finite :=
  ((detPencilPoly n).roots.toFinset.finite_toSet).subset (subset_detPencilPoly_roots n)

private lemma ncard_det_sub_smul_eq_zero_le (n : ℕ) :
    {μ : ℂ | Matrix.det (finiteEigenvalueMatA n - μ • finiteEigenvalueMatB n) = 0}.ncard ≤ n := by
  calc
    {μ : ℂ | Matrix.det (finiteEigenvalueMatA n - μ • finiteEigenvalueMatB n) = 0}.ncard
        ≤ ((detPencilPoly n).roots.toFinset : Set ℂ).ncard :=
          Set.ncard_le_ncard (subset_detPencilPoly_roots n)
            ((detPencilPoly n).roots.toFinset.finite_toSet)
    _ = (detPencilPoly n).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card (detPencilPoly n).roots := Multiset.toFinset_card_le _
    _ ≤ (detPencilPoly n).natDegree := Polynomial.card_roots' _
    _ ≤ n := detPencilPoly_natDegree_le n

end LinearSystemAndDeterminant

section LemmaFinite

private lemma adjoint_smul_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (c : ℂ) (T : E →L[ℂ] E) :
    (c • T).adjoint = star c • T.adjoint := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  simp [adjoint_inner_left, smul_apply, inner_smul_right, inner_smul_left]

private lemma adjoint_pow_clm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) :
    ∀ n : ℕ, (T ^ n).adjoint = T.adjoint ^ n
  | 0 => by simp [ContinuousLinearMap.adjoint_one]
  | n + 1 => by
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      adjoint_pow_clm T n, pow_succ, ContinuousLinearMap.mul_def]

private lemma coeFn_realPart_I_pow_mul_volterraPow {n : ℕ} (hn : 1 ≤ n)
    (f : Lp ℂ 2 unitIccMeasure) :
    ((ℜ (Complex.I ^ (n - 1) • volterraL2CLM ℂ ^ n) :
      Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f : ℝ → ℂ) =ᵐ[unitIccMeasure]
      symmVolterraCombo n f := by
  have hop :
      (ℜ (Complex.I ^ (n - 1) • volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f =
        (2⁻¹ * Complex.I ^ (n - 1)) •
          ((volterraL2CLM ℂ ^ n) f +
            ((-1 : ℂ) ^ (n - 1)) • (((volterraL2CLM ℂ).adjoint ^ n) f)) := by
    rw [realPart_coe_eq, smul_apply, add_apply, smul_apply, adjoint_smul_clm,
      adjoint_pow_clm, smul_apply, RCLike.star_def, map_pow, Complex.conj_I,
      show (-Complex.I) ^ (n - 1) = (-1 : ℂ) ^ (n - 1) * Complex.I ^ (n - 1) by
        rw [← mul_pow]; ring_nf,
      smul_add, smul_smul, smul_smul,
      show (2⁻¹ : ℂ) * ((-1 : ℂ) ^ (n - 1) * Complex.I ^ (n - 1)) =
        (2⁻¹ * Complex.I ^ (n - 1)) * (-1 : ℂ) ^ (n - 1) by ring]
    module
  rw [hop]
  filter_upwards [Lp.coeFn_smul (2⁻¹ * Complex.I ^ (n - 1))
      ((volterraL2CLM ℂ ^ n) f + ((-1 : ℂ) ^ (n - 1)) • (((volterraL2CLM ℂ).adjoint ^ n) f)),
    Lp.coeFn_add ((volterraL2CLM ℂ ^ n) f)
      (((-1 : ℂ) ^ (n - 1)) • (((volterraL2CLM ℂ).adjoint ^ n) f)),
    Lp.coeFn_smul ((-1 : ℂ) ^ (n - 1)) (((volterraL2CLM ℂ).adjoint ^ n) f),
    coeFn_volterraL2CLM_pow (𝕜 := ℂ) hn f,
    coeFn_adjoint_volterraL2CLM_pow (𝕜 := ℂ) hn f] with x h1 h2 h3 h4 h5
  simp only [h1, h2, h3, h4, h5, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    symmVolterraCombo, fwdVolterraInt, bwdVolterraInt]
  rfl

private lemma exists_continuous_ae_eq_volterraPow {n : ℕ} (hn : 1 ≤ n)
    (f : Lp ℂ 2 unitIccMeasure) :
    ∃ φ : ℝ → ℂ, Continuous φ ∧
      ((volterraL2CLM ℂ ^ n) f : ℝ → ℂ) =ᵐ[unitIccMeasure] φ := by
  have hex : ∀ h : Lp ℂ 2 unitIccMeasure,
      ∃ φ : ℝ → ℂ, Continuous φ ∧ (volterraL2CLM ℂ h : ℝ → ℂ) =ᵐ[unitIccMeasure] φ := by
    intro h
    have hint_on : IntegrableOn h (Icc (0 : ℝ) 1) volume := (Lp.memLp h).integrable one_le_two
    have hint_ind : Integrable ((Icc (0 : ℝ) 1).indicator h) volume :=
      hint_on.integrable_indicator measurableSet_Icc
    refine ⟨fun x ↦ ∫ t in (0 : ℝ)..x, (Icc (0 : ℝ) 1).indicator h t,
      intervalIntegral.continuous_primitive (fun _ _ ↦ hint_ind.intervalIntegrable) 0, ?_⟩
    filter_upwards [coeFn_volterraL2CLM h, ae_restrict_mem measurableSet_Icc] with x hx hxIcc
    rw [hx]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    simp [Set.indicator_of_mem ((uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hxIcc) ht)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  exact hex ((volterraL2CLM ℂ ^ m) f)

private lemma exists_continuous_ae_eq_adjoint_volterraPow {n : ℕ} (hn : 1 ≤ n)
    (f : Lp ℂ 2 unitIccMeasure) :
    ∃ ψ : ℝ → ℂ, Continuous ψ ∧
      (((volterraL2CLM ℂ).adjoint ^ n) f : ℝ → ℂ) =ᵐ[unitIccMeasure] ψ := by
  have hex : ∀ h : Lp ℂ 2 unitIccMeasure,
      ∃ ψ : ℝ → ℂ, Continuous ψ ∧
        ((volterraL2CLM ℂ).adjoint h : ℝ → ℂ) =ᵐ[unitIccMeasure] ψ := by
    intro h
    have hint_on : IntegrableOn h (Icc (0 : ℝ) 1) volume := (Lp.memLp h).integrable one_le_two
    have hint_ind : Integrable ((Icc (0 : ℝ) 1).indicator h) volume :=
      hint_on.integrable_indicator measurableSet_Icc
    refine ⟨fun x ↦ ∫ t in x..(1 : ℝ), (Icc (0 : ℝ) 1).indicator h t, ?_, ?_⟩
    · have hc : Continuous fun x ↦
          (∫ t in (0 : ℝ)..(1 : ℝ), (Icc (0 : ℝ) 1).indicator h t) -
          (∫ t in (0 : ℝ)..x, (Icc (0 : ℝ) 1).indicator h t) :=
        continuous_const.sub
          (intervalIntegral.continuous_primitive (fun _ _ ↦ hint_ind.intervalIntegrable) 0)
      convert hc using 1
      ext x
      have hadj := intervalIntegral.integral_add_adjacent_intervals (a := (0 : ℝ)) (b := x)
        (c := (1 : ℝ)) hint_ind.intervalIntegrable hint_ind.intervalIntegrable
      exact eq_sub_of_add_eq' hadj
    · filter_upwards [coeFn_adjoint_volterraL2CLM h, ae_restrict_mem measurableSet_Icc]
        with x hx hxIcc
      rw [hx]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      simp [Set.indicator_of_mem ((uIcc_subset_Icc hxIcc ⟨zero_le_one, le_rfl⟩) ht)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  exact hex (((volterraL2CLM ℂ).adjoint ^ m) f)

private lemma fwdVolterraInt_congr_ae_unitIcc {f g : ℝ → ℂ}
    (hae : f =ᵐ[unitIccMeasure] g) (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    fwdVolterraInt f k x = fwdVolterraInt g k x := by
  refine intervalIntegral.integral_congr_ae ?_
  refine ((ae_restrict_iff' measurableSet_Icc).mp hae).mono fun t ht hmem ↦ ?_
  rw [ht ((uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)) hmem)]

private lemma bwdVolterraInt_congr_ae_unitIcc {f g : ℝ → ℂ}
    (hae : f =ᵐ[unitIccMeasure] g) (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    bwdVolterraInt f k x = bwdVolterraInt g k x := by
  refine intervalIntegral.integral_congr_ae ?_
  refine ((ae_restrict_iff' measurableSet_Icc).mp hae).mono fun t ht hmem ↦ ?_
  rw [ht ((uIoc_subset_uIcc.trans (uIcc_subset_Icc hx ⟨zero_le_one, le_rfl⟩)) hmem)]

private lemma det_eq_zero_of_hasEigenvalue_ne_zero {n : ℕ} (hn : 1 ≤ n) {μ : ℂ} (hμ : μ ≠ 0)
    (hev : Module.End.HasEigenvalue
      ((ℜ (Complex.I ^ (n - 1) • volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ) :
    Matrix.det (finiteEigenvalueMatA n - μ • finiteEigenvalueMatB n) = 0 := by
  obtain ⟨f, hf_mem, hf_ne⟩ := hev.exists_hasEigenvector
  have hTf :
      (ℜ (Complex.I ^ (n - 1) • volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f = μ • f :=
    Module.End.mem_eigenspace_iff.mp hf_mem
  obtain ⟨φ, hφ_cont, hφ_ae⟩ := exists_continuous_ae_eq_volterraPow hn f
  obtain ⟨ψ, hψ_cont, hψ_ae⟩ := exists_continuous_ae_eq_adjoint_volterraPow hn f
  let g₀ : ℝ → ℂ := fun x ↦
    μ⁻¹ * ((2⁻¹ * Complex.I ^ (n - 1)) * (φ x + (-1 : ℂ) ^ (n - 1) * ψ x))
  have hg₀_cont : Continuous g₀ := by fun_prop
  have hsmul_ae : ((μ • f : Lp ℂ 2 unitIccMeasure) : ℝ → ℂ) =ᵐ[unitIccMeasure]
      fun x ↦ μ * f x := by
    filter_upwards [Lp.coeFn_smul μ f] with x hx; rw [hx, Pi.smul_apply, smul_eq_mul]
  have hTf_ae := coeFn_realPart_I_pow_mul_volterraPow hn f
  rw [hTf] at hTf_ae
  have hf_g₀ : (f : ℝ → ℂ) =ᵐ[unitIccMeasure] g₀ := by
    filter_upwards [hsmul_ae, hTf_ae, hφ_ae, hψ_ae,
      coeFn_volterraL2CLM_pow (𝕜 := ℂ) hn f,
      coeFn_adjoint_volterraL2CLM_pow (𝕜 := ℂ) hn f] with x h1 h2 h3 h4 h5 h6
    have hfwd_eq : fwdVolterraInt f (n - 1) x = φ x := h5.symm.trans h3
    have hbwd_eq : bwdVolterraInt f (n - 1) x = ψ x := h6.symm.trans h4
    have hmul : μ * f x = (2⁻¹ * Complex.I ^ (n - 1)) * (φ x + (-1 : ℂ) ^ (n - 1) * ψ x) := by
      rw [← h1, h2, symmVolterraCombo, hfwd_eq, hbwd_eq]
    simp only [g₀]; rw [← hmul, inv_mul_cancel_left₀ hμ]
  let g : ℝ → ℂ := fun x ↦ μ⁻¹ * symmVolterraCombo n g₀ x
  have hg_cd : ContDiff ℝ n g := contDiff_const.mul (contDiff_symmVolterraCombo hn hg₀_cont)
  have hg₀_eq_g : EqOn g₀ g (Icc (0 : ℝ) 1) := by
    refine eqOn_Icc_of_ae_eq_unitIccMeasure hg₀_cont.continuousOn hg_cd.continuous.continuousOn ?_
    filter_upwards [hf_g₀, hsmul_ae, hTf_ae, ae_restrict_mem measurableSet_Icc]
      with x hfg h1 h2 hxIcc
    have hmul : μ * f x = symmVolterraCombo n g₀ x := by
      rw [← h1, h2, symmVolterraCombo, symmVolterraCombo,
        fwdVolterraInt_congr_ae_unitIcc hf_g₀ (n - 1) hxIcc,
        bwdVolterraInt_congr_ae_unitIcc hf_g₀ (n - 1) hxIcc]
    simp only [g]; rw [← hfg, ← hmul, inv_mul_cancel_left₀ hμ]
  have hf_g : (f : ℝ → ℂ) =ᵐ[unitIccMeasure] g := by
    filter_upwards [hf_g₀, ae_restrict_mem measurableSet_Icc] with x hx hxIcc
    exact hx.trans (hg₀_eq_g hxIcc)
  have hg_ode : ∀ x ∈ Icc (0 : ℝ) 1, iteratedDeriv n g x = 0 := fun x _ ↦ by
    change iteratedDeriv n (μ⁻¹ • symmVolterraCombo n g₀) x = 0
    rw [iteratedDeriv_const_smul_field, iteratedDeriv_symmVolterraCombo_top hn hg₀_cont x,
      smul_zero]
  obtain ⟨c, hc⟩ := exists_poly_coeffs_of_iteratedDeriv_eq_zero n hg_cd hg_ode
  let P : ℝ → ℂ := fun x ↦ ∑ j : Fin n, c j * (x : ℂ) ^ j.val
  have hP_cd : ContDiff ℝ n P :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_ofReal_pow j.val).of_le le_top)
  have hit_g_P : ∀ r ≤ n, ∀ x ∈ Icc (0 : ℝ) 1, iteratedDeriv r g x = iteratedDeriv r P x := by
    intro r hr x hx
    have hclos : x ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hx
    exact (isClosed_eq (hg_cd.continuous_iteratedDeriv r (by exact_mod_cast hr))
      (hP_cd.continuous_iteratedDeriv r (by exact_mod_cast hr))).closure_subset_iff.mpr
      ((Set.EqOn.mono Ioo_subset_Icc_self hc).iteratedDeriv_of_isOpen isOpen_Ioo r) hclos
  have hbc : ∀ k : Fin n,
      Complex.I ^ (n - 1) * fwdVolterraInt P (n - 1 - k.val) 1 =
        2 * μ * iteratedDeriv k.val P 1 := by
    intro k
    have hit1 : iteratedDeriv k.val g 1 = μ⁻¹ * iteratedDeriv k.val (symmVolterraCombo n g₀) 1 := by
      change iteratedDeriv k.val (μ⁻¹ • symmVolterraCombo n g₀) 1 = _
      rw [iteratedDeriv_const_smul_field]; rfl
    rw [iteratedDeriv_symmVolterraCombo_lt hg₀_cont (Nat.le_sub_one_of_lt k.isLt) 1,
      hit_g_P k.val k.isLt.le 1 ⟨zero_le_one, le_rfl⟩] at hit1
    have hae_g₀_P : g₀ =ᵐ[unitIccMeasure] P := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact (hg₀_eq_g hy).trans (hc y hy)
    have hbwd1 : bwdVolterraInt g₀ (n - 1 - k.val) 1 = 0 := by simp [bwdVolterraInt]
    rw [hbwd1, mul_zero, mul_zero, add_zero,
      fwdVolterraInt_congr_ae_unitIcc hae_g₀_P (n - 1 - k.val) ⟨zero_le_one, le_rfl⟩] at hit1
    have hmul := congrArg (fun z : ℂ ↦ 2 * μ * z) hit1
    calc
      Complex.I ^ (n - 1) * fwdVolterraInt P (n - 1 - k.val) 1
          = (μ * μ⁻¹) * (2 * 2⁻¹) *
              (Complex.I ^ (n - 1) * fwdVolterraInt P (n - 1 - k.val) 1) := by
            rw [mul_inv_cancel₀ hμ]; norm_num
      _ = 2 * μ * (μ⁻¹ * ((2⁻¹ * Complex.I ^ (n - 1)) *
            fwdVolterraInt P (n - 1 - k.val) 1)) := by ring
      _ = 2 * μ * iteratedDeriv k.val P 1 := hmul.symm
  let v : Fin n → ℂ := fun j ↦ ((j.val.factorial : ℝ) : ℂ) * c j
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hc0 : c = 0 := by
      ext j
      have hfac : ((j.val.factorial : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      exact (mul_eq_zero.mp (congrFun hv0 j)).resolve_left hfac
    refine hf_ne (Lp.ext ?_)
    filter_upwards [hf_g, Lp.coeFn_zero ℂ 2 unitIccMeasure,
      ae_restrict_mem measurableSet_Icc] with x hx1 hx2 hxIcc
    rw [hx1, hx2, hc x hxIcc]; simp [hc0]
  have hsys : (finiteEigenvalueMatA n - μ • finiteEigenvalueMatB n)ᵀ *ᵥ v = 0 := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
    rw [sub_eq_zero, ← fwdVolterraInt_poly_at_one c k, hbc k,
      show 2 * μ * iteratedDeriv k.val P 1 = μ * (2 * iteratedDeriv k.val P 1) by ring,
      iteratedDeriv_poly_at_one c k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← Matrix.det_transpose]
  exact (exists_ne_zero_mulVec_eq_zero_iff_det_eq_zero _).mp ⟨v, hv_ne, hsys⟩

private lemma hasEigenvalue_of_det_eq_zero {n : ℕ} (hn : 1 ≤ n) {μ : ℂ}
    (hdet : Matrix.det (finiteEigenvalueMatA n - μ • finiteEigenvalueMatB n) = 0) :
    Module.End.HasEigenvalue
      ((ℜ (Complex.I ^ (n - 1) • volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ := by
  rw [← Matrix.det_transpose] at hdet
  obtain ⟨v, hv_ne, hsys⟩ := (exists_ne_zero_mulVec_eq_zero_iff_det_eq_zero _).mpr hdet
  let c : Fin n → ℂ := fun j ↦ v j / ((j.val.factorial : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hv_ne; ext j
    have hfac : ((j.val.factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    exact (div_eq_zero_iff.mp (congrFun hc0 j)).resolve_right hfac
  let P : ℝ → ℂ := fun x ↦ ∑ j : Fin n, c j * (x : ℂ) ^ j.val
  have hP_cont : Continuous P := by fun_prop
  have hP_cd : ContDiff ℝ n P :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_ofReal_pow j.val).of_le le_top)
  have hP_ode : ∀ x : ℝ, iteratedDeriv n P x = 0 := fun x ↦ by
    rw [iteratedDeriv_fun_sum fun j _ ↦
      ((contDiff_const.mul (contDiff_ofReal_pow j.val)).of_le le_top).contDiffAt]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_ofReal_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr j.isLt]; simp
  have hbc : ∀ k : Fin n,
      Complex.I ^ (n - 1) * fwdVolterraInt P (n - 1 - k.val) 1 =
        2 * μ * iteratedDeriv k.val P 1 := by
    intro k
    have hv_eq : ∀ j : Fin n, ((j.val.factorial : ℝ) : ℂ) * c j = v j := fun j ↦
      mul_div_cancel₀ _
        (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    have hsys_k := congrFun hsys k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply] at hsys_k
    have hfwd_k : Complex.I ^ (n - 1) * fwdVolterraInt P (n - 1 - k.val) 1 =
        ∑ j : Fin n, finiteEigenvalueMatA n j k * v j := by
      simpa only [hv_eq] using fwdVolterraInt_poly_at_one c k
    have hderiv_k : 2 * iteratedDeriv k.val P 1 =
        ∑ j : Fin n, finiteEigenvalueMatB n j k * v j := by
      simpa only [hv_eq] using iteratedDeriv_poly_at_one c k
    rw [hfwd_k, show 2 * μ * iteratedDeriv k.val P 1 = μ * (2 * iteratedDeriv k.val P 1) by ring,
      hderiv_k, Finset.mul_sum, ← sub_eq_zero, ← hsys_k]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      (Finset.sum_congr rfl fun j _ ↦ ?_) <;> ring
  let h : ℝ → ℂ := symmVolterraCombo n P - μ • P
  have hh_cd : ContDiff ℝ n h :=
    (contDiff_symmVolterraCombo hn hP_cont).sub (contDiff_const.mul hP_cd)
  have hh_ode : ∀ x : ℝ, iteratedDeriv n h x = 0 := fun x ↦ by
    rw [show h = symmVolterraCombo n P - fun y ↦ μ * P y from rfl,
      iteratedDeriv_sub ((contDiff_symmVolterraCombo hn hP_cont).contDiffAt)
        ((contDiff_const.mul hP_cd).contDiffAt), iteratedDeriv_const_mul_field,
      iteratedDeriv_symmVolterraCombo_top hn hP_cont x, hP_ode x]; simp
  have hh_bc : ∀ k < n, iteratedDeriv k h 1 = 0 := fun k hk ↦ by
    rw [show h = symmVolterraCombo n P - fun y ↦ μ * P y from rfl,
      iteratedDeriv_sub
        (((contDiff_symmVolterraCombo hn hP_cont).of_le (by norm_cast; omega)).contDiffAt)
        (((contDiff_const.mul hP_cd).of_le (by norm_cast; omega)).contDiffAt),
      iteratedDeriv_const_mul_field,
      iteratedDeriv_symmVolterraCombo_lt hP_cont (Nat.le_sub_one_of_lt hk) 1]
    have hbwd1 : bwdVolterraInt P (n - 1 - k) 1 = 0 := by simp [bwdVolterraInt]
    simp only [hbwd1, mul_zero, add_zero, sub_eq_zero]
    linear_combination (2⁻¹ : ℂ) * hbc ⟨k, hk⟩
  have hP_memLp : MemLp P 2 unitIccMeasure :=
    MemLp.of_bound hP_cont.aestronglyMeasurable
      (sSup ((fun x : ℝ ↦ ‖P x‖) '' Icc (0 : ℝ) 1))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          exact le_csSup (isCompact_Icc.bddAbove_image hP_cont.norm.continuousOn)
            (Set.mem_image_of_mem _ hx))
  let f : Lp ℂ 2 unitIccMeasure := hP_memLp.toLp P
  have hf_ae : (f : ℝ → ℂ) =ᵐ[unitIccMeasure] P := hP_memLp.coeFn_toLp
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hP_Ioo0 : EqOn P 0 (Ioo (0 : ℝ) 1) := fun x hx ↦
      eqOn_Icc_of_ae_eq_unitIccMeasure hP_cont.continuousOn (continuousOn_const (c := (0 : ℂ)))
        (hf_ae.symm.trans (hf0 ▸ Lp.coeFn_zero ℂ 2 unitIccMeasure)) (Ioo_subset_Icc_self hx)
    apply hc_ne; ext j
    have h0_at_0 : iteratedDeriv j.val P 0 = 0 := by
      have hclos : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
      exact (isClosed_eq ((hP_cd.of_le (by exact_mod_cast j.isLt.le)).continuous_iteratedDeriv
        j.val le_rfl) continuous_const).closure_subset_iff.mpr
        (fun y hy ↦ by simpa using hP_Ioo0.iteratedDeriv_of_isOpen isOpen_Ioo j.val hy) hclos
    rw [iteratedDeriv_fun_sum fun i _ ↦
      ((contDiff_const.mul (contDiff_ofReal_pow i.val)).of_le le_top).contDiffAt] at h0_at_0
    have hsingle : ∑ i : Fin n, iteratedDeriv j.val (fun x : ℝ ↦ c i * (x : ℂ) ^ i.val) 0 =
        ((j.val.factorial : ℝ) : ℂ) * c j := by
      rw [Finset.sum_eq_single j]
      · rw [iteratedDeriv_const_mul_field, iteratedDeriv_ofReal_pow, Nat.sub_self, pow_zero,
          mul_one, Nat.descFactorial_self]; ring
      · intro i _ hij
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_ofReal_pow]
        rcases Nat.lt_or_gt_of_ne (fun hval ↦ hij (Fin.ext hval)) with hlt | hgt
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
        · rw [Complex.ofReal_zero, zero_pow (Nat.sub_ne_zero_of_lt hgt)]; simp
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hfac : ((j.val.factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    exact (mul_eq_zero.mp (hsingle ▸ h0_at_0)).resolve_left hfac
  have hTf :
      (ℜ (Complex.I ^ (n - 1) • volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) f = μ • f := by
    refine Lp.ext ?_
    filter_upwards [coeFn_realPart_I_pow_mul_volterraPow hn f, Lp.coeFn_smul μ f,
      hf_ae, ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 hxIcc
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    dsimp only [symmVolterraCombo]
    rw [fwdVolterraInt_congr_ae_unitIcc hf_ae (n - 1) hxIcc,
      bwdVolterraInt_congr_ae_unitIcc hf_ae (n - 1) hxIcc]
    exact sub_eq_zero.mp (eq_zero_of_iteratedDeriv_eq_zero_of_iteratedDeriv_one_eq_zero
      n hh_cd hh_ode hh_bc x)
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hTf, hf_ne⟩

private lemma isCompactOperator_pow_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} (hT : IsCompactOperator T) :
    ∀ {n : ℕ}, 1 ≤ n → IsCompactOperator (T ^ n)
  | 0, hn => by omega
  | 1, _ => by simpa using hT
  | n + 2, _ => by rw [pow_succ', ContinuousLinearMap.mul_def]; exact hT.comp_clm (T ^ (n + 1))

private lemma finiteDimensional_iSup_eigenspaces {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) (S : Finset ℂ)
    (hS : ∀ μ ∈ S, FiniteDimensional ℂ (Module.End.eigenspace (T : Module.End ℂ E) μ)) :
    FiniteDimensional ℂ
      ((⨆ μ ∈ (S : Set ℂ), Module.End.eigenspace (T : Module.End ℂ E) μ : Submodule ℂ E)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hbot :
        (⨆ μ ∈ ((∅ : Finset ℂ) : Set ℂ), Module.End.eigenspace (T : Module.End ℂ E) μ) = ⊥ :=
      iSup₂_eq_bot.mpr fun _ h ↦ False.elim (Finset.notMem_empty _ h)
    rw [hbot]
    infer_instance
  | @insert a s ha ih =>
    have hbi :
        (⨆ μ ∈ ((insert a s : Finset ℂ) : Set ℂ), Module.End.eigenspace (T : Module.End ℂ E) μ) =
          Module.End.eigenspace (T : Module.End ℂ E) a ⊔
            ⨆ μ ∈ (s : Set ℂ), Module.End.eigenspace (T : Module.End ℂ E) μ := by
      simp only [Finset.coe_insert, Set.mem_insert_iff, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rw [hbi]
    have := hS a (Finset.mem_insert_self a s)
    have := ih (fun μ hμ ↦ hS μ (Finset.mem_insert_of_mem hμ))
    exact Submodule.finiteDimensional_sup _ _

private lemma hasEigenvalue_zero_realPart_I_pow_mul_volterraPow {n : ℕ} (hn : 1 ≤ n) :
    Module.End.HasEigenvalue
      ((ℜ (Complex.I ^ (n - 1) • volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) 0 := by
  by_contra h0
  let T : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    (ℜ (Complex.I ^ (n - 1) • volterraL2CLM ℂ ^ n) :
      Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)
  have hTc : IsCompactOperator T := isCompactOperator_realPart_coe
    (IsCompactOperator.smul (isCompactOperator_pow_pos (isCompactOperator_volterraL2CLM ℂ) hn)
      (Complex.I ^ (n - 1)))
  have hTs : T.IsSymmetric := (isSelfAdjoint_realPart_coe _).isSymmetric
  have hS_fin := finite_det_sub_smul_eq_zero n
  let F : Finset ℂ := hS_fin.toFinset
  have hsup_eq :
      (⨆ μ : ℂ, Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ) =
        ⨆ μ ∈ (F : Set ℂ), Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ := by
    refine le_antisymm (iSup_le fun μ ↦ ?_) (iSup₂_le fun μ _ ↦ le_iSup _ μ)
    by_cases hev : Module.End.HasEigenvalue (T : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ
    · exact le_iSup₂ (f := fun μ (_ : μ ∈ (F : Set ℂ)) ↦
        Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ) μ
        (hS_fin.mem_toFinset.mpr
          (det_eq_zero_of_hasEigenvalue_ne_zero hn (fun h ↦ h0 (h ▸ hev)) hev))
    · rw [show Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ = ⊥ from
        not_not.mp hev]
      exact bot_le
  have hfd_sup : FiniteDimensional ℂ
      ((⨆ μ : ℂ, Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ :
        Submodule ℂ (Lp ℂ 2 unitIccMeasure))) := by
    rw [hsup_eq]
    refine finiteDimensional_iSup_eigenspaces T F fun μ _ ↦ ?_
    by_cases hμ0 : μ = 0
    · subst hμ0
      rw [show Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) 0 = ⊥ from
        not_not.mp h0]
      infer_instance
    · exact ContinuousLinearMap.finite_dimensional_eigenspace hTc μ hμ0
  have := hfd_sup
  have hclosed : IsClosed
      ((⨆ μ : ℂ, Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ :
        Submodule ℂ (Lp ℂ 2 unitIccMeasure)) : Set (Lp ℂ 2 unitIccMeasure)) :=
    Submodule.isClosed_of_finiteDimensional _
  have hcl_eq := Submodule.orthogonal_orthogonal_eq_closure
    (⨆ μ : ℂ, Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ)
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hTc hTs,
    Submodule.bot_orthogonal_eq_top] at hcl_eq
  have htop :
      (⨆ μ : ℂ, Module.End.eigenspace (T : Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ) = ⊤ := by
    refine SetLike.coe_injective ?_
    have hset := congrArg SetLike.coe hcl_eq.symm
    rwa [Submodule.topologicalClosure_coe, hclosed.closure_eq] at hset
  rw [htop] at hfd_sup
  exact MeasureTheory.not_finiteDimensional_Lp_unitIccMeasure ℂ
    (LinearEquiv.ofTop _ rfl).finiteDimensional

/-- **Lemma `\ref{L:finite}`**: For every $n \ge 1$, the eigenvalues of $\mathrm{Re}(i^{n-1} V^n)$
on $L^2([0, 1]; \mathbb{C})$ are $0$ together with the roots $\mu \in \mathbb{C}$ of
$\det(A - \mu B) = 0$. -/
theorem hasEigenvalue_realPart_I_pow_mul_volterraPow_iff {n : ℕ} (hn : 1 ≤ n) (μ : ℂ) :
    Module.End.HasEigenvalue
      ((ℜ (Complex.I ^ (n - 1) • volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ ↔
      μ = 0 ∨ Matrix.det (finiteEigenvalueMatA n - μ • finiteEigenvalueMatB n) = 0 := by
  refine ⟨fun hev ↦ ?_, fun h ↦ ?_⟩
  · by_cases hμ0 : μ = 0
    · exact Or.inl hμ0
    · exact Or.inr (det_eq_zero_of_hasEigenvalue_ne_zero hn hμ0 hev)
  · rcases h with rfl | hdet
    · exact hasEigenvalue_zero_realPart_I_pow_mul_volterraPow hn
    · exact hasEigenvalue_of_det_eq_zero hn hdet

end LemmaFinite

section TheoremFinite

private lemma realPart_I_smul_coe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) :
    (ℜ (Complex.I • T) : E →L[ℂ] E) = -(ℑ T : E →L[ℂ] E) := by
  rw [realPart_coe_eq, imaginaryPart_coe_eq, adjoint_smul_clm, RCLike.star_def, Complex.conj_I]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [smul_apply, add_apply, sub_apply, neg_apply, smul_add, smul_sub, smul_smul]
  have hc1 : (2⁻¹ : ℂ) * Complex.I = -((2 * Complex.I)⁻¹ : ℂ) := by
    field_simp [Complex.I_ne_zero]; exact Complex.I_sq
  have hc2 : (2⁻¹ : ℂ) * -Complex.I = ((2 * Complex.I)⁻¹ : ℂ) := by
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  rw [hc1, hc2, neg_smul, sub_eq_add_neg, neg_add, neg_neg]

private lemma realPart_neg_one_pow_smul_coe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (m : ℕ) (T : E →L[ℂ] E) :
    (ℜ (((-1 : ℂ) ^ m) • T) : E →L[ℂ] E) = ((-1 : ℂ) ^ m) • (ℜ T : E →L[ℂ] E) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', neg_one_mul, neg_smul, realPart_coe_eq, realPart_coe_eq, map_neg, ← neg_add,
      smul_neg, ← realPart_coe_eq, ih, neg_smul, ← realPart_coe_eq]

private lemma hasEigenvalue_neg_one_pow_smul_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (m : ℕ) (S : E →L[ℂ] E) (μ : ℂ) :
    Module.End.HasEigenvalue (S : Module.End ℂ E) μ ↔
      Module.End.HasEigenvalue ((((-1 : ℂ) ^ m) • S : E →L[ℂ] E) : Module.End ℂ E)
        (((-1 : ℂ) ^ m) * μ) := by
  have hsq : ((-1 : ℂ) ^ m) * ((-1 : ℂ) ^ m) = 1 := by
    rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
  refine ⟨fun hev ↦ ?_, fun hev ↦ ?_⟩
  · obtain ⟨v, hv_mem, hv_ne⟩ := hev.exists_hasEigenvector
    have hSv : S v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
    change (((-1 : ℂ) ^ m) • S) v = (((-1 : ℂ) ^ m) * μ) • v
    rw [smul_apply, hSv, smul_smul]
  · obtain ⟨v, hv_mem, hv_ne⟩ := hev.exists_hasEigenvector
    have hSv : (((-1 : ℂ) ^ m) • S) v = (((-1 : ℂ) ^ m) * μ) • v :=
      Module.End.mem_eigenspace_iff.mp hv_mem
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
    have hmul := congrArg (fun x : E ↦ ((-1 : ℂ) ^ m) • x) hSv
    rw [smul_apply, smul_smul, smul_smul, hsq, one_smul, ← mul_assoc, hsq, one_mul] at hmul
    exact hmul

/-- Determinantal eigenvalue characterization for $\mathrm{Re}(V^{2m+1})$ on
$L^2([0, 1]; \mathbb{C})$. -/
theorem hasEigenvalue_realPart_volterraPow_iff_of_odd {m : ℕ} (μ : ℂ) :
    Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ ^ (2 * m + 1)) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ ↔
      ((-1 : ℂ) ^ m) * μ = 0 ∨
        Matrix.det (finiteEigenvalueMatA (2 * m + 1) -
          (((-1 : ℂ) ^ m) * μ) • finiteEigenvalueMatB (2 * m + 1)) = 0 := by
  have hop :
      (ℜ (Complex.I ^ ((2 * m + 1) - 1) • volterraL2CLM ℂ ^ (2 * m + 1)) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) =
        ((-1 : ℂ) ^ m) • (ℜ (volterraL2CLM ℂ ^ (2 * m + 1)) :
          Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := by
    rw [Nat.add_sub_cancel, pow_mul, Complex.I_sq, realPart_neg_one_pow_smul_coe]
  rw [hasEigenvalue_neg_one_pow_smul_iff m, ← hop]
  exact hasEigenvalue_realPart_I_pow_mul_volterraPow_iff (by omega) (((-1 : ℂ) ^ m) * μ)

/-- Determinantal eigenvalue characterization for $\mathrm{Im}(V^{2(m+1)})$ on
$L^2([0, 1]; \mathbb{C})$. -/
theorem hasEigenvalue_imaginaryPart_volterraPow_iff_of_even_pos {m : ℕ} (μ : ℂ) :
    Module.End.HasEigenvalue
      ((ℑ (volterraL2CLM ℂ ^ (2 * (m + 1))) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ ↔
      ((-1 : ℂ) ^ (m + 1)) * μ = 0 ∨
        Matrix.det (finiteEigenvalueMatA (2 * (m + 1)) -
          (((-1 : ℂ) ^ (m + 1)) * μ) • finiteEigenvalueMatB (2 * (m + 1))) = 0 := by
  have hop :
      (ℜ (Complex.I ^ ((2 * (m + 1)) - 1) • volterraL2CLM ℂ ^ (2 * (m + 1))) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) =
        ((-1 : ℂ) ^ (m + 1)) • (ℑ (volterraL2CLM ℂ ^ (2 * (m + 1))) :
          Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := by
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ, pow_mul, Complex.I_sq, mul_smul,
      realPart_neg_one_pow_smul_coe, realPart_I_smul_coe, smul_neg, ← neg_smul, pow_succ',
      neg_one_mul]
  rw [hasEigenvalue_neg_one_pow_smul_iff (m + 1), ← hop]
  exact hasEigenvalue_realPart_I_pow_mul_volterraPow_iff (by omega) (((-1 : ℂ) ^ (m + 1)) * μ)

private lemma nonZero_eigenvalues_realPart_volterraPow_subset_odd (m : ℕ) :
    {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ ^ (2 * m + 1)) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ} ⊆
      (fun z : ℂ ↦ ((-1 : ℂ) ^ m) * z) ''
        {z : ℂ | Matrix.det (finiteEigenvalueMatA (2 * m + 1) -
          z • finiteEigenvalueMatB (2 * m + 1)) = 0} := by
  intro μ ⟨hμ0, hev⟩
  rcases (hasEigenvalue_realPart_volterraPow_iff_of_odd (m := m) μ).mp hev with h0 | hdet
  · exact absurd h0 (mul_ne_zero (pow_ne_zero m (by norm_num)) hμ0)
  · refine ⟨((-1 : ℂ) ^ m) * μ, hdet, ?_⟩
    dsimp only
    rw [← mul_assoc, ← sq, ← pow_mul, mul_comm m 2, pow_mul]; norm_num

private lemma nonZero_eigenvalues_imaginaryPart_volterraPow_zero_empty :
    {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue
      ((ℑ (volterraL2CLM ℂ ^ 0) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ} = ∅ := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hμ0 hev
  obtain ⟨v, hv_mem, hv_ne⟩ := hev.exists_hasEigenvector
  have hv := Module.End.mem_eigenspace_iff.mp hv_mem
  have him0 : (ℑ (volterraL2CLM ℂ ^ 0) :
      Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) = 0 := by
    rw [pow_zero, imaginaryPart_coe_eq, ContinuousLinearMap.adjoint_one, sub_self, smul_zero]
  rw [him0] at hv
  change (0 : Lp ℂ 2 unitIccMeasure) = μ • v at hv
  exact hv_ne ((smul_eq_zero.mp hv.symm).resolve_left hμ0)

private lemma nonZero_eigenvalues_imaginaryPart_volterraPow_subset_even (m : ℕ) :
    {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue
      ((ℑ (volterraL2CLM ℂ ^ (2 * (m + 1))) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ} ⊆
      (fun z : ℂ ↦ ((-1 : ℂ) ^ (m + 1)) * z) ''
        {z : ℂ | Matrix.det (finiteEigenvalueMatA (2 * (m + 1)) -
          z • finiteEigenvalueMatB (2 * (m + 1))) = 0} := by
  intro μ ⟨hμ0, hev⟩
  rcases (hasEigenvalue_imaginaryPart_volterraPow_iff_of_even_pos (m := m) μ).mp hev with h0 | hdet
  · exact absurd h0 (mul_ne_zero (pow_ne_zero (m + 1) (by norm_num)) hμ0)
  · refine ⟨((-1 : ℂ) ^ (m + 1)) * μ, hdet, ?_⟩
    dsimp only
    rw [← mul_assoc, ← sq, ← pow_mul, mul_comm (m + 1) 2, pow_mul]; norm_num

/-- **Theorem `\ref{T:finite}` (odd case, finiteness)**: If $n$ is odd, then $\mathrm{Re}(V^n)$
has finitely many nonzero eigenvalues. -/
theorem finite_nonZero_eigenvalues_realPart_volterraPow_of_odd {n : ℕ} (hn : Odd n) :
    {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ}.Finite := by
  obtain ⟨m, rfl⟩ := hn
  exact ((finite_det_sub_smul_eq_zero (2 * m + 1)).image _).subset
    (nonZero_eigenvalues_realPart_volterraPow_subset_odd m)

/-- **Theorem `\ref{T:finite}` (odd case, cardinality bound)**: If $n$ is odd, then
$\mathrm{Re}(V^n)$ has at most $n$ nonzero eigenvalues. -/
theorem ncard_nonZero_eigenvalues_realPart_volterraPow_le_of_odd {n : ℕ} (hn : Odd n) :
    {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue
      ((ℜ (volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ}.ncard ≤ n := by
  obtain ⟨m, rfl⟩ := hn
  exact ((Set.ncard_le_ncard (nonZero_eigenvalues_realPart_volterraPow_subset_odd m)
    ((finite_det_sub_smul_eq_zero (2 * m + 1)).image _)).trans
    (Set.ncard_image_le (finite_det_sub_smul_eq_zero (2 * m + 1)))).trans
    (ncard_det_sub_smul_eq_zero_le (2 * m + 1))

/-- **Theorem `\ref{T:finite}` (even case, finiteness)**: If $n$ is even, then $\mathrm{Im}(V^n)$
has finitely many nonzero eigenvalues. -/
theorem finite_nonZero_eigenvalues_imaginaryPart_volterraPow_of_even {n : ℕ} (hn : Even n) :
    {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue
      ((ℑ (volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ}.Finite := by
  rcases n with _ | k
  · rw [nonZero_eigenvalues_imaginaryPart_volterraPow_zero_empty]; exact Set.finite_empty
  · obtain ⟨r, hr⟩ := hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
    rw [show k + 1 = 2 * (m + 1) by omega]
    exact ((finite_det_sub_smul_eq_zero (2 * (m + 1))).image _).subset
      (nonZero_eigenvalues_imaginaryPart_volterraPow_subset_even m)

/-- **Theorem `\ref{T:finite}` (even case, cardinality bound)**: If $n$ is even, then
$\mathrm{Im}(V^n)$ has at most $n$ nonzero eigenvalues. -/
theorem ncard_nonZero_eigenvalues_imaginaryPart_volterraPow_le_of_even {n : ℕ} (hn : Even n) :
    {μ : ℂ | μ ≠ 0 ∧ Module.End.HasEigenvalue
      ((ℑ (volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) :
        Module.End ℂ (Lp ℂ 2 unitIccMeasure)) μ}.ncard ≤ n := by
  rcases n with _ | k
  · rw [nonZero_eigenvalues_imaginaryPart_volterraPow_zero_empty, Set.ncard_empty]
  · obtain ⟨r, hr⟩ := hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
    rw [show k + 1 = 2 * (m + 1) by omega]
    exact ((Set.ncard_le_ncard (nonZero_eigenvalues_imaginaryPart_volterraPow_subset_even m)
      ((finite_det_sub_smul_eq_zero (2 * (m + 1))).image _)).trans
      (Set.ncard_image_le (finite_det_sub_smul_eq_zero (2 * (m + 1))))).trans
      (ncard_det_sub_smul_eq_zero_le (2 * (m + 1)))

end TheoremFinite

end Papers.arxiv_2402_09287
