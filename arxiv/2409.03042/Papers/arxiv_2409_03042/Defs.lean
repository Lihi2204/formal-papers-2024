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

public import PaperLib.Analysis.PrimitiveEquations.HydroPeriodicAlgebra

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Periodic Divergence-Free Sobolev Spaces, Stokes Operator, and Helmholtz Inverse

This module defines the periodic 3D divergence-free Sobolev spaces $\dot{V}_s$ on
$\Omega = [0, L]^3$, the principal Stokes eigenvalue $\lambda_1 = 4\pi^2 / L^2$, the
Helmholtz–Leray orthogonal projection $\mathcal{P}$, the Stokes operator $A$, and the Helmholtz
smoothing inverse $(I + \alpha^2 A)^{-1}$, together with Poincaré and operator bounds from
Section 2.1 of `arXiv:2409.03042v1`.

## Main declarations

* `Papers.«arxiv-2409.03042».lambda1`: principal Stokes eigenvalue $\lambda_1 = 4\pi^2 / L^2$.
* `Papers.«arxiv-2409.03042».VVelField`: periodic zero-mean divergence-free Sobolev space
  $\dot{V}_s$ built on `TauCeti.PDE.Mode3`, with physical velocity synthesis `VVelField.toPhysical`.
* `Papers.«arxiv-2409.03042».normHSq`, `Papers.«arxiv-2409.03042».normVSq`,
  `Papers.«arxiv-2409.03042».normDASq`, `Papers.«arxiv-2409.03042».normDPrimeSq`: squared norms on
  $H = \dot{V}_0$, $V = \dot{V}_1$, $D(A) = \dot{V}_2$, and $D' = \dot{V}_{-2}$.
* `Papers.«arxiv-2409.03042».poincare_H_le_V`, `Papers.«arxiv-2409.03042».poincare_V_le_DA`:
  Poincaré inequalities $\|u\|^2 \le \lambda_1^{-1} \|\nabla u\|^2$ and
  $\|\nabla u\|^2 \le \lambda_1^{-1} \|A u\|^2$.
* `Papers.«arxiv-2409.03042».lerayProjModes`, `Papers.«arxiv-2409.03042».stokesOp`,
  `Papers.«arxiv-2409.03042».helmholtzInv`: Helmholtz–Leray projection, Stokes operator, and
  Helmholtz inverse with bounds `normHSq_helmholtzInv_le` and `normHSq_helmholtzInv_le_DPrime`.

## Source correspondence

* `Section 2.1` (`09-03.tex:206-258`): `lambda1`, `VVelField`, `lerayProjModes`, `stokesOp`,
  `helmholtzInv`, `poincare_H_le_V`, `poincare_V_le_DA`, `normHSq_helmholtzInv_le`,
  `normHSq_helmholtzInv_le_DPrime`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_03042

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators RealInnerProductSpace

/-! ### 1. Domain eigenvalue, periodic wavevectors, and Sobolev spaces $\dot{V}_s$ -/

/-- Principal eigenvalue $\lambda_1 = 4\pi^2 / L^2$ of the Stokes operator on $[0, L]^3$. -/
def lambda1 (L : ℝ) : ℝ :=
  4 * Real.pi ^ 2 / L ^ 2

theorem lambda1_def (L : ℝ) : lambda1 L = 4 * Real.pi ^ 2 / L ^ 2 := rfl

theorem lambda1_pos {L : ℝ} (hL : 0 < L) : 0 < lambda1 L := by
  rw [lambda1_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Wavenumber vector $\omega_k = (2\pi k_0 / L, 2\pi k_1 / L, 2\pi k_2 / L)$ on $[0, L]^3$. -/
def cubeFreq (L : ℝ) (k : TauCeti.PDE.Mode3) (j : Fin 3) : ℝ :=
  TauCeti.PDE.modeFreq L L (L / 2) k j

theorem cubeFreq_eq (L : ℝ) (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    cubeFreq L k j = 2 * Real.pi * (k j : ℝ) / L := by
  rw [cubeFreq]
  fin_cases j
  · simp [TauCeti.PDE.modeFreq_def, TauCeti.PDE.boxPeriod_zero]
  · simp [TauCeti.PDE.modeFreq_def, TauCeti.PDE.boxPeriod_one]
  · change TauCeti.PDE.modeFreq L L (L / 2) k 2 = 2 * Real.pi * (k 2 : ℝ) / L
    rw [TauCeti.PDE.modeFreq_two]; ring

theorem cubeFreq_neg (L : ℝ) (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    cubeFreq L (-k) j = -cubeFreq L k j :=
  TauCeti.PDE.modeFreq_neg k j

/-- Squared wavenumber $|\omega_k|^2 = (2\pi |k| / L)^2$ on $[0, L]^3$. -/
def cubeFreqSq (L : ℝ) (k : TauCeti.PDE.Mode3) : ℝ :=
  TauCeti.PDE.modeFreqSq L L (L / 2) k

theorem cubeFreqSq_eq (L : ℝ) (k : TauCeti.PDE.Mode3) :
    cubeFreqSq L k = ∑ j : Fin 3, cubeFreq L k j ^ 2 := by
  rw [cubeFreqSq, TauCeti.PDE.modeFreqSq_def]
  rfl

@[simp] theorem cubeFreqSq_zero (L : ℝ) : cubeFreqSq L 0 = 0 := by
  simp [cubeFreqSq_eq, cubeFreq_eq]

theorem cubeFreqSq_nonneg (L : ℝ) (k : TauCeti.PDE.Mode3) : 0 ≤ cubeFreqSq L k :=
  TauCeti.PDE.modeFreqSq_nonneg k

theorem cubeFreqSq_neg (L : ℝ) (k : TauCeti.PDE.Mode3) : cubeFreqSq L (-k) = cubeFreqSq L k :=
  TauCeti.PDE.modeFreqSq_neg k

theorem lambda1_le_cubeFreqSq {L : ℝ} (hL : 0 < L) {k : TauCeti.PDE.Mode3} (hk : k ≠ 0) :
    lambda1 L ≤ cubeFreqSq L k := by
  have hex : ∃ j : Fin 3, k j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hk (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have h1 : (1 : ℝ) ≤ (k j₀ : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |k j₀| := Int.one_le_abs hj₀
    have habsR : (1 : ℝ) ≤ |(k j₀ : ℝ)| := by exact_mod_cast habs
    nlinarith [sq_abs (k j₀ : ℝ)]
  have hterm : lambda1 L ≤ cubeFreq L k j₀ ^ 2 := by
    rw [lambda1_def, cubeFreq_eq]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq : (2 * Real.pi * (k j₀ : ℝ) / L) ^ 2 =
        (4 * Real.pi ^ 2 / L ^ 2) * (k j₀ : ℝ) ^ 2 := by ring
    rw [hsq]
    exact le_mul_of_one_le_right (by positivity) h1
  rw [cubeFreqSq_eq]
  exact hterm.trans
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (cubeFreq L k j)) (Finset.mem_univ j₀))

theorem cubeFreqSq_pos {L : ℝ} (hL : 0 < L) {k : TauCeti.PDE.Mode3} (hk : k ≠ 0) :
    0 < cubeFreqSq L k :=
  lt_of_lt_of_le (lambda1_pos hL) (lambda1_le_cubeFreqSq hL hk)

/-- Squared Euclidean norm of a Fourier vector mode $u_k \in \mathbb{C}^3$. -/
def modeVecNormSq (v : Fin 3 → ℂ) : ℝ :=
  ∑ j : Fin 3, ‖v j‖ ^ 2

theorem modeVecNormSq_def (v : Fin 3 → ℂ) : modeVecNormSq v = ∑ j : Fin 3, ‖v j‖ ^ 2 := rfl

theorem modeVecNormSq_nonneg (v : Fin 3 → ℂ) : 0 ≤ modeVecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem modeVecNormSq_zero : modeVecNormSq 0 = 0 := by
  simp [modeVecNormSq_def]

@[simp] theorem modeVecNormSq_neg (v : Fin 3 → ℂ) : modeVecNormSq (-v) = modeVecNormSq v := by
  simp [modeVecNormSq_def]

theorem modeVecNormSq_smul (r : ℝ) (v : Fin 3 → ℂ) :
    modeVecNormSq (r • v) = r ^ 2 * modeVecNormSq v := by
  simp only [modeVecNormSq_def, Pi.smul_apply, Complex.real_smul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]

theorem modeVecNormSq_add_le (v w : Fin 3 → ℂ) :
    modeVecNormSq (v + w) ≤ 2 * modeVecNormSq v + 2 * modeVecNormSq w := by
  simp only [modeVecNormSq_def, Pi.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h := norm_add_le (v j) (w j)
  nlinarith [sq_nonneg (‖v j‖ - ‖w j‖), norm_nonneg (v j + w j)]

/-- Real-valued inner product $\mathrm{Re}(v \cdot \overline{w})$ on $\mathbb{C}^3$. -/
def modeVecInner (v w : Fin 3 → ℂ) : ℝ :=
  ∑ j : Fin 3, (v j * starRingEnd ℂ (w j)).re

theorem modeVecInner_def (v w : Fin 3 → ℂ) :
    modeVecInner v w = ∑ j : Fin 3, (v j * starRingEnd ℂ (w j)).re := rfl

theorem modeVecInner_self (v : Fin 3 → ℂ) : modeVecInner v v = modeVecNormSq v := by
  simp only [modeVecInner_def, modeVecNormSq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem modeVecInner_comm (v w : Fin 3 → ℂ) : modeVecInner v w = modeVecInner w v := by
  simp only [modeVecInner_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : w j * starRingEnd ℂ (v j) = starRingEnd ℂ (v j * starRingEnd ℂ (w j)) := by
    simp [mul_comm]
  rw [h, Complex.conj_re]

theorem abs_modeVecInner_le (v w : Fin 3 → ℂ) :
    |modeVecInner v w| ≤ Real.sqrt (modeVecNormSq v) * Real.sqrt (modeVecNormSq w) := by
  have h1 : |modeVecInner v w| ≤ ∑ j : Fin 3, ‖v j‖ * ‖w j‖ := by
    rw [modeVecInner_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
  have h2 : (∑ j : Fin 3, ‖v j‖ * ‖w j‖) ^ 2 ≤ modeVecNormSq v * modeVecNormSq w :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖v j‖) (fun j ↦ ‖w j‖)
  refine h1.trans ?_
  rw [← Real.sqrt_mul (modeVecNormSq_nonneg v)]
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2)

/-- Periodic zero-mean divergence-free Sobolev space $\dot{V}_s$ on $[0, L]^3$, represented by
Hermitian, zero-mean, divergence-free Fourier mode sequences on `TauCeti.PDE.Mode3`. -/
structure VVelField (L s : ℝ) where
  /-- Fourier coefficient sequence $\hat{u}_k \in \mathbb{C}^3$ for $k \in \mathbb{Z}^3$. -/
  hat : TauCeti.PDE.Mode3 → Fin 3 → ℂ
  /-- Zero spatial mean $\hat{u}_0 = 0$. -/
  zero_mean : hat 0 = 0
  /-- Reality condition $\hat{u}_{-k} = \overline{\hat{u}_k}$. -/
  herm : ∀ k j, hat (-k) j = starRingEnd ℂ (hat k j)
  /-- Incompressibility $\omega_k \cdot \hat{u}_k = 0$. -/
  div_free : ∀ k : TauCeti.PDE.Mode3, ∑ j : Fin 3, (cubeFreq L k j : ℂ) * hat k j = 0
  /-- Finite $\dot{V}_s$ Sobolev energy $\sum_k |\omega_k|^{2s} |\hat{u}_k|^2 < \infty$. -/
  summable_sobolev :
    Summable fun k : TauCeti.PDE.Mode3 ↦ cubeFreqSq L k ^ s * modeVecNormSq (hat k)

@[ext]
theorem VVelField.ext {L s : ℝ} {u v : VVelField L s} (h : ∀ k j, u.hat k j = v.hat k j) :
    u = v := by
  cases u; cases v; congr; ext k j; exact h k j

/-- Physical velocity field $u : \mathbb{R}^3 \to \mathbb{R}^3$ synthesized via
`TauCeti.PDE.fourierEval` on $[0, L]^3$. -/
def VVelField.toPhysical {L s : ℝ} (u : VVelField L s)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j : Fin 3 ↦ TauCeti.PDE.fourierEval L L (L / 2) (fun k ↦ u.hat k j) x

instance instZeroVVelField (L s : ℝ) : Zero (VVelField L s) where
  zero :=
    { hat := 0
      zero_mean := rfl
      herm := fun _ _ ↦ by simp
      div_free := fun _ ↦ by simp
      summable_sobolev := by simp [summable_zero] }

@[simp] theorem VVelField.zero_hat (L s : ℝ) (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    (0 : VVelField L s).hat k j = 0 := rfl

instance instAddVVelField (L s : ℝ) : Add (VVelField L s) where
  add u v :=
    { hat := u.hat + v.hat
      zero_mean := by simp [u.zero_mean, v.zero_mean]
      herm := fun k j ↦ by simp [u.herm k j, v.herm k j]
      div_free := fun k ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, u.div_free k, v.div_free k,
          add_zero]
      summable_sobolev := by
        refine Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (Real.rpow_nonneg (cubeFreqSq_nonneg L k) s) (modeVecNormSq_nonneg _))
          (fun k ↦ ?_) ((u.summable_sobolev.mul_left 2).add (v.summable_sobolev.mul_left 2))
        have h1 := mul_le_mul_of_nonneg_left (modeVecNormSq_add_le (u.hat k) (v.hat k))
          (Real.rpow_nonneg (cubeFreqSq_nonneg L k) s)
        rw [Pi.add_apply]
        linarith }

@[simp] theorem VVelField.add_hat {L s : ℝ} (u v : VVelField L s) (k : TauCeti.PDE.Mode3)
    (j : Fin 3) : (u + v).hat k j = u.hat k j + v.hat k j := rfl

instance instNegVVelField (L s : ℝ) : Neg (VVelField L s) where
  neg u :=
    { hat := -u.hat
      zero_mean := by simp [u.zero_mean]
      herm := fun k j ↦ by simp [u.herm k j]
      div_free := fun k ↦ by
        simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, u.div_free k, neg_zero]
      summable_sobolev := by
        simpa [modeVecNormSq_neg] using u.summable_sobolev }

@[simp] theorem VVelField.neg_hat {L s : ℝ} (u : VVelField L s) (k : TauCeti.PDE.Mode3)
    (j : Fin 3) : (-u).hat k j = -u.hat k j := rfl

instance instSubVVelField (L s : ℝ) : Sub (VVelField L s) where
  sub u v := u + -v

@[simp] theorem VVelField.sub_hat {L s : ℝ} (u v : VVelField L s) (k : TauCeti.PDE.Mode3)
    (j : Fin 3) : (u - v).hat k j = u.hat k j - v.hat k j :=
  sub_eq_add_neg _ _

instance instSMulRealVVelField (L s : ℝ) : SMul ℝ (VVelField L s) where
  smul r u :=
    { hat := r • u.hat
      zero_mean := by simp [u.zero_mean]
      herm := fun k j ↦ by simp [Complex.real_smul, u.herm k j]
      div_free := fun k ↦ by
        simp only [Pi.smul_apply, Complex.real_smul]
        calc ∑ j : Fin 3, (cubeFreq L k j : ℂ) * ((r : ℂ) * u.hat k j)
            = (r : ℂ) * ∑ j : Fin 3, (cubeFreq L k j : ℂ) * u.hat k j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [u.div_free k, mul_zero]
      summable_sobolev := by
        refine (u.summable_sobolev.mul_left (r ^ 2)).congr fun k ↦ ?_
        rw [Pi.smul_apply, modeVecNormSq_smul]
        ring }

@[simp] theorem VVelField.smul_hat {L s : ℝ} (r : ℝ) (u : VVelField L s) (k : TauCeti.PDE.Mode3)
    (j : Fin 3) : (r • u).hat k j = (r : ℂ) * u.hat k j := rfl

instance instAddCommGroupVVelField (L s : ℝ) : AddCommGroup (VVelField L s) where
  add_assoc a b c := by ext k j; exact add_assoc _ _ _
  zero_add a := by ext k j; exact zero_add _
  add_zero a := by ext k j; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext k j; exact neg_add_cancel _
  add_comm a b := by ext k j; exact add_comm _ _

instance instModuleRealVVelField (L s : ℝ) : Module ℝ (VVelField L s) where
  one_smul a := by ext k j; simp
  mul_smul r t a := by ext k j; simp [mul_assoc]
  smul_zero r := by ext k j; simp
  smul_add r a b := by ext k j; simp [mul_add]
  add_smul r t a := by ext k j; simp [add_mul]
  zero_smul a := by ext k j; simp

/-! ### 2. Sobolev inner products, norms, embeddings, and Poincaré inequalities -/

/-- $\dot{H}_s$ inner product
$(u, v)_{\dot{H}_s} = L^3 \sum_k |\omega_k|^{2s}
  \mathrm{Re}(\hat{u}_k \cdot \overline{\hat{v}_k})$. -/
def innerSobolev (L s : ℝ) (u v : VVelField L s) : ℝ :=
  L ^ 3 * ∑' k : TauCeti.PDE.Mode3, cubeFreqSq L k ^ s * modeVecInner (u.hat k) (v.hat k)

/-- Squared $\dot{H}_s$ norm $\|u\|_{\dot{V}_s}^2 = L^3 \sum_k |\omega_k|^{2s} |\hat{u}_k|^2$. -/
def normSobolevSq (L s : ℝ) (u : VVelField L s) : ℝ :=
  L ^ 3 * ∑' k : TauCeti.PDE.Mode3, cubeFreqSq L k ^ s * modeVecNormSq (u.hat k)

theorem normSobolevSq_def (L s : ℝ) (u : VVelField L s) :
    normSobolevSq L s u =
      L ^ 3 * ∑' k : TauCeti.PDE.Mode3, cubeFreqSq L k ^ s * modeVecNormSq (u.hat k) := rfl

theorem innerSobolev_def (L s : ℝ) (u v : VVelField L s) :
    innerSobolev L s u v =
      L ^ 3 * ∑' k : TauCeti.PDE.Mode3, cubeFreqSq L k ^ s * modeVecInner (u.hat k) (v.hat k) := rfl

theorem innerSobolev_self (L s : ℝ) (u : VVelField L s) :
    innerSobolev L s u u = normSobolevSq L s u := by
  simp only [innerSobolev, normSobolevSq, modeVecInner_self]

theorem normSobolevSq_nonneg {L : ℝ} (hL : 0 ≤ L) (s : ℝ) (u : VVelField L s) :
    0 ≤ normSobolevSq L s u := by
  rw [normSobolevSq_def]
  exact mul_nonneg (pow_nonneg hL 3) (tsum_nonneg fun k ↦
    mul_nonneg (Real.rpow_nonneg (cubeFreqSq_nonneg L k) s) (modeVecNormSq_nonneg _))

@[simp] theorem normSobolevSq_zero (L s : ℝ) : normSobolevSq L s (0 : VVelField L s) = 0 := by
  have hz : ∀ k : TauCeti.PDE.Mode3, (0 : VVelField L s).hat k = 0 := fun _ ↦ rfl
  simp [normSobolevSq_def, hz]

theorem summable_innerSobolev {L s : ℝ} (u v : VVelField L s) :
    Summable fun k : TauCeti.PDE.Mode3 ↦ cubeFreqSq L k ^ s * modeVecInner (u.hat k) (v.hat k) := by
  refine Summable.of_norm_bounded ((u.summable_sobolev.add v.summable_sobolev).mul_left (1 / 2))
    fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (cubeFreqSq_nonneg L k) s)]
  have h1 := abs_modeVecInner_le (u.hat k) (v.hat k)
  have h2 : Real.sqrt (modeVecNormSq (u.hat k)) * Real.sqrt (modeVecNormSq (v.hat k)) ≤
      (1 / 2) * (modeVecNormSq (u.hat k) + modeVecNormSq (v.hat k)) := by
    have hsq :=
      sq_nonneg (Real.sqrt (modeVecNormSq (u.hat k)) - Real.sqrt (modeVecNormSq (v.hat k)))
    nlinarith [hsq, Real.sq_sqrt (modeVecNormSq_nonneg (u.hat k)),
      Real.sq_sqrt (modeVecNormSq_nonneg (v.hat k))]
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.rpow_nonneg (cubeFreqSq_nonneg L k) s)
  linarith

theorem innerSobolev_comm (L s : ℝ) (u v : VVelField L s) :
    innerSobolev L s u v = innerSobolev L s v u := by
  simp only [innerSobolev, modeVecInner_comm]

theorem innerSobolev_add_left (L s : ℝ) (u₁ u₂ v : VVelField L s) :
    innerSobolev L s (u₁ + u₂) v = innerSobolev L s u₁ v + innerSobolev L s u₂ v := by
  simp only [innerSobolev, ← mul_add]
  congr 1
  have hpt : ∀ k : TauCeti.PDE.Mode3,
      cubeFreqSq L k ^ s * modeVecInner ((u₁ + u₂).hat k) (v.hat k) =
        cubeFreqSq L k ^ s * modeVecInner (u₁.hat k) (v.hat k) +
          cubeFreqSq L k ^ s * modeVecInner (u₂.hat k) (v.hat k) := fun k ↦ by
    simp only [modeVecInner_def, VVelField.add_hat, add_mul, Complex.add_re, Finset.sum_add_distrib]
    ring
  simp_rw [hpt]
  exact (summable_innerSobolev u₁ v).tsum_add (summable_innerSobolev u₂ v)

theorem innerSobolev_smul_left (L s r : ℝ) (u v : VVelField L s) :
    innerSobolev L s (r • u) v = r * innerSobolev L s u v := by
  simp only [innerSobolev]
  have hpt : ∀ k : TauCeti.PDE.Mode3,
      cubeFreqSq L k ^ s * modeVecInner ((r • u).hat k) (v.hat k) =
        r * (cubeFreqSq L k ^ s * modeVecInner (u.hat k) (v.hat k)) := fun k ↦ by
    simp only [modeVecInner_def, VVelField.smul_hat, mul_assoc, Complex.re_ofReal_mul,
      ← Finset.mul_sum]
    ring
  simp_rw [hpt, tsum_mul_left]
  ring

theorem normSobolevSq_add_eq (L s : ℝ) (u v : VVelField L s) :
    normSobolevSq L s (u + v) =
      normSobolevSq L s u + 2 * innerSobolev L s u v + normSobolevSq L s v := by
  rw [← innerSobolev_self, innerSobolev_add_left]
  have h1 : innerSobolev L s u (u + v) = innerSobolev L s u u + innerSobolev L s u v := by
    rw [innerSobolev_comm, innerSobolev_add_left, innerSobolev_comm L s u v]
  have h2 : innerSobolev L s v (u + v) = innerSobolev L s u v + innerSobolev L s v v := by
    rw [innerSobolev_comm, innerSobolev_add_left, innerSobolev_comm L s v v]
  rw [h1, h2, innerSobolev_self, innerSobolev_self]
  ring

theorem abs_innerSobolev_le {L : ℝ} (hL : 0 ≤ L) (s : ℝ) (u v : VVelField L s) :
    |innerSobolev L s u v| ≤ Real.sqrt (normSobolevSq L s u) * Real.sqrt (normSobolevSq L s v) := by
  set A := normSobolevSq L s u
  set B := innerSobolev L s u v
  set C := normSobolevSq L s v
  have hA : 0 ≤ A := normSobolevSq_nonneg hL s u
  have hC : 0 ≤ C := normSobolevSq_nonneg hL s v
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hnn := normSobolevSq_nonneg hL s (t • u + v)
    rw [normSobolevSq_add_eq, innerSobolev_smul_left, ← innerSobolev_self,
      innerSobolev_smul_left, innerSobolev_comm L s u (t • u), innerSobolev_smul_left,
      innerSobolev_self] at hnn
    dsimp only [A, B, C]
    linarith
  have hdisc : B ^ 2 ≤ A * C := by
    rcases hA.eq_or_lt with hA0 | hApos
    · have hB0 : B = 0 := by
        by_contra hB
        have hq := hquad (-(C + 1) / (2 * B))
        rw [← hA0, mul_zero, zero_add] at hq
        have hs : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hB]
        linarith
      rw [hB0, ← hA0]; norm_num
    · have hq := hquad (-B / A)
      have hs : (-B / A) ^ 2 * A + 2 * (-B / A) * B = -(B ^ 2 / A) := by
        field_simp [hApos.ne']; ring
      rw [hs] at hq
      have hdiv : B ^ 2 / A ≤ C := by linarith
      exact ((div_le_iff₀ hApos).mp hdiv).trans_eq (mul_comm C A)
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hdisc

/-- Squared $H = \dot{V}_0$ norm $\|u\|^2$. -/
def normHSq (L : ℝ) (u : VVelField L 0) : ℝ :=
  normSobolevSq L 0 u

theorem normHSq_def (L : ℝ) (u : VVelField L 0) :
    normHSq L u = normSobolevSq L 0 u := rfl

@[simp] theorem normHSq_zero (L : ℝ) : normHSq L (0 : VVelField L 0) = 0 :=
  normSobolevSq_zero L 0

/-- Squared $V = \dot{V}_1$ norm $\|\nabla u\|^2$. -/
def normVSq (L : ℝ) (u : VVelField L 1) : ℝ :=
  normSobolevSq L 1 u

theorem normVSq_def (L : ℝ) (u : VVelField L 1) :
    normVSq L u = normSobolevSq L 1 u := rfl

@[simp] theorem normVSq_zero (L : ℝ) : normVSq L (0 : VVelField L 1) = 0 :=
  normSobolevSq_zero L 1

/-- Squared $D(A) = \dot{V}_2$ norm $\|A u\|^2$. -/
def normDASq (L : ℝ) (u : VVelField L 2) : ℝ :=
  normSobolevSq L 2 u

theorem normDASq_def (L : ℝ) (u : VVelField L 2) :
    normDASq L u = normSobolevSq L 2 u := rfl

/-- Squared $D' = \dot{V}_{-2}$ norm $\|u\|_{D'}^2$. -/
def normDPrimeSq (L : ℝ) (u : VVelField L (-2)) : ℝ :=
  normSobolevSq L (-2) u

theorem normDPrimeSq_def (L : ℝ) (u : VVelField L (-2)) :
    normDPrimeSq L u = normSobolevSq L (-2) u := rfl

/-- $H = \dot{V}_0$ inner product $(u, v)_{L^2}$. -/
def innerH (L : ℝ) (u v : VVelField L 0) : ℝ :=
  innerSobolev L 0 u v

theorem innerH_def (L : ℝ) (u v : VVelField L 0) :
    innerH L u v = innerSobolev L 0 u v := rfl

@[simp] theorem innerH_zero_left (L : ℝ) (v : VVelField L 0) :
    innerH L (0 : VVelField L 0) v = 0 := by
  simp [innerH_def, innerSobolev_def, modeVecInner_def]

@[simp] theorem innerH_zero_right (L : ℝ) (u : VVelField L 0) :
    innerH L u (0 : VVelField L 0) = 0 := by
  simp [innerH_def, innerSobolev_def, modeVecInner_def]

theorem normHSq_nonneg {L : ℝ} (hL : 0 ≤ L) (u : VVelField L 0) : 0 ≤ normHSq L u :=
  normSobolevSq_nonneg hL 0 u

theorem normVSq_nonneg {L : ℝ} (hL : 0 ≤ L) (u : VVelField L 1) : 0 ≤ normVSq L u :=
  normSobolevSq_nonneg hL 1 u

theorem normDASq_nonneg {L : ℝ} (hL : 0 ≤ L) (u : VVelField L 2) : 0 ≤ normDASq L u :=
  normSobolevSq_nonneg hL 2 u

/-- Continuous inclusion $\dot{V}_{s_1} \hookrightarrow \dot{V}_{s_2}$ for $s_2 \le s_1$. -/
def VVelField.embed {L s₁ s₂ : ℝ} (hL : 0 < L) (hs : s₂ ≤ s₁) (u : VVelField L s₁) :
    VVelField L s₂ where
  hat := u.hat
  zero_mean := u.zero_mean
  herm := u.herm
  div_free := u.div_free
  summable_sobolev := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Real.rpow_nonneg (cubeFreqSq_nonneg L k) s₂) (modeVecNormSq_nonneg _))
      (fun k ↦ ?_) (u.summable_sobolev.mul_left ((lambda1 L) ^ (s₂ - s₁)))
    by_cases hk : k = 0
    · subst hk; simp [u.zero_mean]
    · have hlam : 0 < lambda1 L := lambda1_pos hL
      have hfreq : lambda1 L ≤ cubeFreqSq L k := lambda1_le_cubeFreqSq hL hk
      have hpow : (cubeFreqSq L k) ^ (s₂ - s₁) ≤ (lambda1 L) ^ (s₂ - s₁) :=
        Real.rpow_le_rpow_of_nonpos hlam hfreq (sub_nonpos.mpr hs)
      have hsplit : cubeFreqSq L k ^ s₂ =
          cubeFreqSq L k ^ (s₂ - s₁) * cubeFreqSq L k ^ s₁ := by
        rw [← Real.rpow_add (cubeFreqSq_pos hL hk), sub_add_cancel]
      rw [hsplit]
      calc cubeFreqSq L k ^ (s₂ - s₁) * cubeFreqSq L k ^ s₁ * modeVecNormSq (u.hat k)
          = cubeFreqSq L k ^ (s₂ - s₁) * (cubeFreqSq L k ^ s₁ * modeVecNormSq (u.hat k)) := by ring
        _ ≤ (lambda1 L) ^ (s₂ - s₁) * (cubeFreqSq L k ^ s₁ * modeVecNormSq (u.hat k)) :=
            mul_le_mul_of_nonneg_right hpow
              (mul_nonneg (Real.rpow_nonneg (cubeFreqSq_nonneg L k) s₁) (modeVecNormSq_nonneg _))

@[simp] theorem VVelField.embed_hat {L s₁ s₂ : ℝ} (hL : 0 < L) (hs : s₂ ≤ s₁)
    (u : VVelField L s₁) (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    (u.embed hL hs).hat k j = u.hat k j := rfl

/-- Poincaré inequality $\|u\|^2 \le \lambda_1^{-1} \|\nabla u\|^2$ for $u \in V = \dot{V}_1$
(`09-03.tex:238`). -/
theorem poincare_H_le_V {L : ℝ} (hL : 0 < L) (u : VVelField L 1) :
    normHSq L (u.embed hL zero_le_one) ≤ (lambda1 L)⁻¹ * normVSq L u := by
  rw [normHSq, normVSq, normSobolevSq_def, normSobolevSq_def]
  have hL3 : 0 ≤ L ^ 3 := pow_nonneg hL.le 3
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hsum := ((u.embed hL zero_le_one).summable_sobolev).tsum_le_tsum (fun k ↦ ?_)
    (u.summable_sobolev.mul_left (lambda1 L)⁻¹)
  · calc L ^ 3 * ∑' k, cubeFreqSq L k ^ (0 : ℝ) * modeVecNormSq ((u.embed hL zero_le_one).hat k)
        ≤ L ^ 3 * ∑' k, (lambda1 L)⁻¹ * (cubeFreqSq L k ^ (1 : ℝ) * modeVecNormSq (u.hat k)) :=
          mul_le_mul_of_nonneg_left hsum hL3
      _ = (lambda1 L)⁻¹ * (L ^ 3 * ∑' k, cubeFreqSq L k ^ (1 : ℝ) * modeVecNormSq (u.hat k)) := by
          rw [tsum_mul_left]; ring
  · by_cases hk : k = 0
    · subst hk
      have hz : (u.embed hL zero_le_one).hat 0 = 0 := (u.embed hL zero_le_one).zero_mean
      simp [hz]
    · simp only [Real.rpow_zero, one_mul, Real.rpow_one]
      have hle := lambda1_le_cubeFreqSq hL hk
      have h1 : 1 ≤ (lambda1 L)⁻¹ * cubeFreqSq L k := by
        rw [inv_mul_eq_div, le_div_iff₀ hlam]
        linarith
      calc modeVecNormSq (u.hat k) = 1 * modeVecNormSq (u.hat k) := (one_mul _).symm
        _ ≤ ((lambda1 L)⁻¹ * cubeFreqSq L k) * modeVecNormSq (u.hat k) :=
            mul_le_mul_of_nonneg_right h1 (modeVecNormSq_nonneg _)
        _ = (lambda1 L)⁻¹ * (cubeFreqSq L k * modeVecNormSq (u.hat k)) := by ring

/-- Second-order Poincaré inequality $\|\nabla u\|^2 \le \lambda_1^{-1} \|A u\|^2$ for
$u \in D(A) = \dot{V}_2$ (`09-03.tex:238`). -/
theorem poincare_V_le_DA {L : ℝ} (hL : 0 < L) (u : VVelField L 2) :
    normVSq L (u.embed hL one_le_two) ≤ (lambda1 L)⁻¹ * normDASq L u := by
  rw [normVSq, normDASq, normSobolevSq_def, normSobolevSq_def]
  have hL3 : 0 ≤ L ^ 3 := pow_nonneg hL.le 3
  have hlam : 0 < lambda1 L := lambda1_pos hL
  have hsum := ((u.embed hL one_le_two).summable_sobolev).tsum_le_tsum (fun k ↦ ?_)
    (u.summable_sobolev.mul_left (lambda1 L)⁻¹)
  · calc L ^ 3 * ∑' k, cubeFreqSq L k ^ (1 : ℝ) * modeVecNormSq ((u.embed hL one_le_two).hat k)
        ≤ L ^ 3 * ∑' k, (lambda1 L)⁻¹ * (cubeFreqSq L k ^ (2 : ℝ) * modeVecNormSq (u.hat k)) :=
          mul_le_mul_of_nonneg_left hsum hL3
      _ = (lambda1 L)⁻¹ * (L ^ 3 * ∑' k, cubeFreqSq L k ^ (2 : ℝ) * modeVecNormSq (u.hat k)) := by
          rw [tsum_mul_left]; ring
  · by_cases hk : k = 0
    · subst hk
      have hz : (u.embed hL one_le_two).hat 0 = 0 := (u.embed hL one_le_two).zero_mean
      simp [hz]
    · simp only [Real.rpow_one, Real.rpow_two]
      have hle := lambda1_le_cubeFreqSq hL hk
      have h1 : 1 ≤ (lambda1 L)⁻¹ * cubeFreqSq L k := by
        rw [inv_mul_eq_div, le_div_iff₀ hlam]
        linarith
      calc cubeFreqSq L k * modeVecNormSq (u.hat k)
          = (1 * cubeFreqSq L k) * modeVecNormSq (u.hat k) := by ring
        _ ≤ (((lambda1 L)⁻¹ * cubeFreqSq L k) * cubeFreqSq L k) * modeVecNormSq (u.hat k) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (cubeFreqSq_nonneg L k)) (modeVecNormSq_nonneg _)
        _ = (lambda1 L)⁻¹ * (cubeFreqSq L k ^ 2 * modeVecNormSq (u.hat k)) := by ring

/-! ### 3. Helmholtz–Leray projection, Stokes operator, and Helmholtz inverse -/

/-- Helmholtz–Leray orthogonal projection $\mathcal{P}$ on Fourier modes (`09-03.tex:223`). -/
def lerayProjModes (u : TauCeti.PDE.Mode3 → Fin 3 → ℂ) (k : TauCeti.PDE.Mode3) (j : Fin 3) : ℂ :=
  if k = 0 then 0
  else u k j -
    ((∑ l : Fin 3, u k l * (k l : ℂ)) / ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ)) * (k j : ℂ)

theorem lerayProjModes_def (u : TauCeti.PDE.Mode3 → Fin 3 → ℂ) (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    lerayProjModes u k j =
      if k = 0 then 0
      else u k j -
        ((∑ l : Fin 3, u k l * (k l : ℂ)) / ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ)) * (k j : ℂ) :=
  rfl

@[simp] theorem lerayProjModes_zero (u : TauCeti.PDE.Mode3 → Fin 3 → ℂ) (j : Fin 3) :
    lerayProjModes u 0 j = 0 := by
  simp [lerayProjModes]

@[simp] theorem lerayProjModes_zero_seq :
    lerayProjModes 0 = 0 := by
  ext k j; simp [lerayProjModes]

theorem lerayProjModes_div_free (L : ℝ) (u : TauCeti.PDE.Mode3 → Fin 3 → ℂ)
    (k : TauCeti.PDE.Mode3) :
    ∑ j : Fin 3, (cubeFreq L k j : ℂ) * lerayProjModes u k j = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hex : ∃ l : Fin 3, k l ≠ 0 := by
      by_contra hall; push Not at hall; exact hk (funext hall)
    obtain ⟨l₀, hl₀⟩ := hex
    have hpos : 0 < ∑ l : Fin 3, (k l : ℝ) ^ 2 := by
      refine lt_of_lt_of_le ?_
        (Finset.single_le_sum (fun l _ ↦ sq_nonneg (k l : ℝ)) (Finset.mem_univ l₀))
      have hne : (k l₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl₀
      exact sq_pos_of_ne_zero hne
    have hneC : ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hpos.ne'
    simp only [lerayProjModes, hk, ↓reduceIte, cubeFreq_eq]
    have hfac : ∀ j : Fin 3,
        ((2 * Real.pi * (k j : ℝ) / L : ℝ) : ℂ) =
          ((2 * Real.pi / L : ℝ) : ℂ) * (k j : ℂ) := fun j ↦ by
      push_cast; ring
    simp_rw [hfac, mul_assoc, ← Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib]
    have hsum2 : ∑ j : Fin 3, (k j : ℂ) *
        (((∑ l : Fin 3, u k l * (k l : ℂ)) / ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ)) * (k j : ℂ)) =
        ∑ j : Fin 3, (k j : ℂ) * u k j := by
      calc ∑ j : Fin 3, (k j : ℂ) *
            (((∑ l : Fin 3, u k l * (k l : ℂ)) /
              ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ)) * (k j : ℂ))
          = ((∑ l : Fin 3, u k l * (k l : ℂ)) /
              ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ)) *
              ∑ j : Fin 3, (k j : ℂ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ((∑ l : Fin 3, u k l * (k l : ℂ)) /
              ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ)) *
              ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ) := by
            push_cast; rfl
        _ = ∑ l : Fin 3, u k l * (k l : ℂ) := div_mul_cancel₀ _ hneC
        _ = ∑ j : Fin 3, (k j : ℂ) * u k j := by
            refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hsum2, sub_self]

theorem lerayProjModes_of_div_free {L : ℝ} (hL : 0 < L) {u : TauCeti.PDE.Mode3 → Fin 3 → ℂ}
    (hu0 : u 0 = 0)
    (hdiv : ∀ k : TauCeti.PDE.Mode3, ∑ j : Fin 3, (cubeFreq L k j : ℂ) * u k j = 0)
    (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    lerayProjModes u k j = u k j := by
  by_cases hk : k = 0
  · subst hk; simp [hu0]
  · simp only [lerayProjModes, hk, ↓reduceIte]
    have hdot : ∑ l : Fin 3, u k l * (k l : ℂ) = 0 := by
      have h1 := hdiv k
      simp_rw [cubeFreq_eq] at h1
      have hfac : ∀ l : Fin 3,
          ((2 * Real.pi * (k l : ℝ) / L : ℝ) * u k l) =
            ((2 * Real.pi / L : ℝ) : ℂ) * (u k l * (k l : ℂ)) := fun l ↦ by
        push_cast; ring
      simp_rw [hfac, ← Finset.mul_sum] at h1
      have hpi : ((2 * Real.pi / L : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        have := Real.pi_pos
        positivity
      exact (mul_eq_zero.mp h1).resolve_left hpi
    simp [hdot]

/-- Stokes operator $A : \dot{V}_2 \to \dot{V}_0$ (`09-03.tex:225-228`). -/
def stokesOp (L : ℝ) : VVelField L 2 →ₗ[ℝ] VVelField L 0 where
  toFun u :=
    { hat := fun k j ↦ (cubeFreqSq L k : ℂ) * u.hat k j
      zero_mean := by ext j; simp [u.zero_mean]
      herm := fun k j ↦ by simp [cubeFreqSq_neg, u.herm k j]
      div_free := fun k ↦ by
        calc ∑ j : Fin 3, (cubeFreq L k j : ℂ) * ((cubeFreqSq L k : ℂ) * u.hat k j)
            = (cubeFreqSq L k : ℂ) * ∑ j : Fin 3, (cubeFreq L k j : ℂ) * u.hat k j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [u.div_free k, mul_zero]
      summable_sobolev := by
        refine u.summable_sobolev.congr fun k ↦ ?_
        simp only [Real.rpow_zero, one_mul, Real.rpow_two, modeVecNormSq_def, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cubeFreqSq_nonneg L k), mul_pow,
          ← Finset.mul_sum] }
  map_add' u v := by ext k j; simp [mul_add]
  map_smul' r u := by ext k j; simp; ring

@[simp] theorem stokesOp_hat (L : ℝ) (u : VVelField L 2) (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    (stokesOp L u).hat k j = (cubeFreqSq L k : ℂ) * u.hat k j := rfl

theorem normHSq_stokesOp (L : ℝ) (u : VVelField L 2) :
    normHSq L (stokesOp L u) = normDASq L u := by
  simp only [normHSq, normDASq, normSobolevSq_def, stokesOp_hat, Real.rpow_zero, one_mul,
    Real.rpow_two, modeVecNormSq_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    ← Finset.mul_sum]
  congr 1; refine tsum_congr fun k ↦ ?_; rw [sq_abs]

theorem innerH_stokesOp_eq_innerV {L : ℝ} (hL : 0 < L) (u : VVelField L 2) (v : VVelField L 1) :
    innerH L (stokesOp L u) (v.embed hL zero_le_one) =
      innerSobolev L 1 (u.embed hL one_le_two) v := by
  simp only [innerH, innerSobolev, stokesOp_hat, VVelField.embed_hat, Real.rpow_zero, one_mul,
    Real.rpow_one, modeVecInner_def]
  congr 1; refine tsum_congr fun k ↦ ?_
  have h : ∀ j : Fin 3,
      (((cubeFreqSq L k : ℂ) * u.hat k j) * starRingEnd ℂ (v.hat k j)).re =
      cubeFreqSq L k * (u.hat k j * starRingEnd ℂ (v.hat k j)).re := fun j ↦ by
    rw [mul_assoc, Complex.re_ofReal_mul]
  simp_rw [h, ← Finset.mul_sum]

theorem innerH_stokesOp_stokesOp (L : ℝ) (u v : VVelField L 2) :
    innerH L (stokesOp L u) (stokesOp L v) = innerSobolev L 2 u v := by
  simp only [innerH, innerSobolev, stokesOp_hat, Real.rpow_zero, one_mul, Real.rpow_two,
    modeVecInner_def]
  congr 1; refine tsum_congr fun k ↦ ?_
  have h : ∀ j : Fin 3,
      (((cubeFreqSq L k : ℂ) * u.hat k j) *
        starRingEnd ℂ ((cubeFreqSq L k : ℂ) * v.hat k j)).re =
      cubeFreqSq L k ^ 2 * (u.hat k j * starRingEnd ℂ (v.hat k j)).re := fun j ↦ by
    have hconj : starRingEnd ℂ ((cubeFreqSq L k : ℂ) * v.hat k j) =
        (cubeFreqSq L k : ℂ) * starRingEnd ℂ (v.hat k j) := by simp
    rw [hconj]
    have hmul : ((cubeFreqSq L k : ℂ) * u.hat k j) *
        ((cubeFreqSq L k : ℂ) * starRingEnd ℂ (v.hat k j)) =
        ((cubeFreqSq L k ^ 2 : ℝ) : ℂ) * (u.hat k j * starRingEnd ℂ (v.hat k j)) := by
      push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]
  simp_rw [h, ← Finset.mul_sum]

/-- Helmholtz smoothing inverse $(I + \alpha^2 A)^{-1} : \dot{V}_0 \to \dot{V}_2$
(`09-03.tex:253`). -/
def helmholtzInv {L α : ℝ} (hα : α ≠ 0) : VVelField L 0 →ₗ[ℝ] VVelField L 2 where
  toFun u :=
    { hat := fun k j ↦ ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * u.hat k j
      zero_mean := by ext j; simp [u.zero_mean]
      herm := fun k j ↦ by simp [cubeFreqSq_neg, u.herm k j]
      div_free := fun k ↦ by
        calc ∑ j : Fin 3, (cubeFreq L k j : ℂ) *
              (((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * u.hat k j)
            = ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ *
                ∑ j : Fin 3, (cubeFreq L k j : ℂ) * u.hat k j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [u.div_free k, mul_zero]
      summable_sobolev := by
        refine Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (Real.rpow_nonneg (cubeFreqSq_nonneg L k) 2) (modeVecNormSq_nonneg _))
          (fun k ↦ ?_) (u.summable_sobolev.mul_left (α⁻¹ ^ 4))
        by_cases hk : k = 0
        · subst hk; simp [u.zero_mean]
        · have hfreq : 0 ≤ cubeFreqSq L k := cubeFreqSq_nonneg L k
          have hden : 0 < 1 + α ^ 2 * cubeFreqSq L k := by positivity
          have hnorm : modeVecNormSq
              (fun j ↦ ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * u.hat k j) =
              (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (u.hat k) := by
            simp only [modeVecNormSq_def, norm_mul, norm_inv, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos hden, mul_pow, ← Finset.mul_sum]
          rw [hnorm, Real.rpow_two, Real.rpow_zero, one_mul]
          have hbd : cubeFreqSq L k ≤ α⁻¹ ^ 2 * (1 + α ^ 2 * cubeFreqSq L k) := by
            have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
            calc cubeFreqSq L k = α⁻¹ ^ 2 * (α ^ 2 * cubeFreqSq L k) := by
                  field_simp [hα2]
              _ ≤ α⁻¹ ^ 2 * (1 + α ^ 2 * cubeFreqSq L k) := by
                  gcongr; linarith
          have hbd2 : cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ≤ α⁻¹ ^ 2 := by
            rw [← div_eq_mul_inv, div_le_iff₀ hden]
            exact hbd
          have hsq : cubeFreqSq L k ^ 2 * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 ≤ α⁻¹ ^ 4 := by
            calc cubeFreqSq L k ^ 2 * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2
                = (cubeFreqSq L k * (1 + α ^ 2 * cubeFreqSq L k)⁻¹) ^ 2 := by ring
              _ ≤ (α⁻¹ ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hbd2 2
              _ = α⁻¹ ^ 4 := by ring
          calc cubeFreqSq L k ^ 2 * ((1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (u.hat k))
              = (cubeFreqSq L k ^ 2 * (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2) *
                  modeVecNormSq (u.hat k) := by ring
            _ ≤ α⁻¹ ^ 4 * modeVecNormSq (u.hat k) :=
                mul_le_mul_of_nonneg_right hsq (modeVecNormSq_nonneg _) }
  map_add' u v := by ext k j; simp [mul_add]
  map_smul' r u := by ext k j; simp; ring

@[simp] theorem helmholtzInv_hat {L α : ℝ} (hα : α ≠ 0) (u : VVelField L 0)
    (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    (helmholtzInv hα u).hat k j =
      ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * u.hat k j := rfl

theorem helmholtzInv_right_inv {L α : ℝ} (hL : 0 < L) (hα : α ≠ 0) (u : VVelField L 0) :
    ((helmholtzInv hα u).embed hL zero_le_two) + α ^ 2 • stokesOp L (helmholtzInv hα u) = u := by
  ext k j
  simp only [VVelField.add_hat, VVelField.embed_hat, VVelField.smul_hat, stokesOp_hat,
    helmholtzInv_hat]
  have hden : 0 < 1 + α ^ 2 * cubeFreqSq L k := by
    have := cubeFreqSq_nonneg L k; positivity
  have hne : ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
  calc ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * u.hat k j +
        ((α ^ 2 : ℝ) : ℂ) * ((cubeFreqSq L k : ℂ) *
          (((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹ * u.hat k j))
      = (((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ) *
          ((1 + α ^ 2 * cubeFreqSq L k : ℝ) : ℂ)⁻¹) * u.hat k j := by push_cast; ring
    _ = u.hat k j := by rw [mul_inv_cancel₀ hne, one_mul]

/-- First Helmholtz inverse estimate $\|(I + \alpha^2 A)^{-1} u\|^2 \le \|u\|^2$
(`09-03.tex:257`). -/
theorem normHSq_helmholtzInv_le {L α : ℝ} (hL : 0 < L) (hα : α ≠ 0) (u : VVelField L 0) :
    normHSq L ((helmholtzInv hα u).embed hL zero_le_two) ≤ normHSq L u := by
  rw [normHSq, normHSq, normSobolevSq_def, normSobolevSq_def]
  have hsum := ((helmholtzInv hα u).embed hL zero_le_two).summable_sobolev.tsum_le_tsum
    (fun k ↦ ?_) u.summable_sobolev
  · exact mul_le_mul_of_nonneg_left hsum (pow_nonneg hL.le 3)
  · simp only [Real.rpow_zero, one_mul]
    have hden : 1 ≤ 1 + α ^ 2 * cubeFreqSq L k := by
      have := cubeFreqSq_nonneg L k; linarith [mul_nonneg (sq_nonneg α) this]
    have hinv : (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 ≤ 1 := by
      have h1 : (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
      nlinarith [inv_nonneg.mpr (zero_le_one.trans hden)]
    have hnorm : modeVecNormSq (((helmholtzInv hα u).embed hL zero_le_two).hat k) =
        (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (u.hat k) := by
      simp only [modeVecNormSq_def, VVelField.embed_hat, helmholtzInv_hat, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hden), mul_pow,
        ← Finset.mul_sum]
    rw [hnorm]
    exact mul_le_of_le_one_left (modeVecNormSq_nonneg _) hinv

/-- Second Helmholtz inverse estimate $\|(I + \alpha^2 A)^{-1} u\|^2 \le \alpha^{-4} \|u\|_{D'}^2$
(`09-03.tex:257`). -/
theorem normHSq_helmholtzInv_le_DPrime {L α : ℝ} (hL : 0 < L) (hα : α ≠ 0) (u : VVelField L 0) :
    normHSq L ((helmholtzInv hα u).embed hL zero_le_two) ≤
      α⁻¹ ^ 4 * normDPrimeSq L (u.embed hL (by norm_num : (-2 : ℝ) ≤ 0)) := by
  rw [normHSq, normDPrimeSq, normSobolevSq_def, normSobolevSq_def]
  have hsum := ((helmholtzInv hα u).embed hL zero_le_two).summable_sobolev.tsum_le_tsum
    (fun k ↦ ?_) ((u.embed hL (by norm_num : (-2 : ℝ) ≤ 0)).summable_sobolev.mul_left (α⁻¹ ^ 4))
  · calc L ^ 3 * ∑' k, cubeFreqSq L k ^ (0 : ℝ) *
          modeVecNormSq (((helmholtzInv hα u).embed hL zero_le_two).hat k)
        ≤ L ^ 3 * ∑' k, α⁻¹ ^ 4 * (cubeFreqSq L k ^ (-2 : ℝ) * modeVecNormSq (u.hat k)) :=
          mul_le_mul_of_nonneg_left hsum (pow_nonneg hL.le 3)
      _ = α⁻¹ ^ 4 * (L ^ 3 * ∑' k, cubeFreqSq L k ^ (-2 : ℝ) * modeVecNormSq (u.hat k)) := by
          rw [tsum_mul_left]; ring
  · by_cases hk : k = 0
    · subst hk
      have hz : ((helmholtzInv hα u).embed hL zero_le_two).hat 0 = 0 :=
        ((helmholtzInv hα u).embed hL zero_le_two).zero_mean
      simp [hz]
    · simp only [Real.rpow_zero, one_mul]
      have hfreq : 0 < cubeFreqSq L k := cubeFreqSq_pos hL hk
      have hden : 0 < 1 + α ^ 2 * cubeFreqSq L k := by positivity
      have hnorm : modeVecNormSq (((helmholtzInv hα u).embed hL zero_le_two).hat k) =
          (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (u.hat k) := by
        simp only [modeVecNormSq_def, VVelField.embed_hat, helmholtzInv_hat, norm_mul, norm_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden, mul_pow, ← Finset.mul_sum]
      rw [hnorm]
      have hle1 : α ^ 2 * cubeFreqSq L k ≤ 1 + α ^ 2 * cubeFreqSq L k := by linarith
      have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
      have hinv : (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ≤ α⁻¹ ^ 2 * (cubeFreqSq L k)⁻¹ := by
        have hpos : 0 < α ^ 2 * cubeFreqSq L k := mul_pos hα2 hfreq
        calc (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ≤ (α ^ 2 * cubeFreqSq L k)⁻¹ :=
              inv_anti₀ hpos hle1
          _ = α⁻¹ ^ 2 * (cubeFreqSq L k)⁻¹ := by rw [mul_inv, inv_pow]
      have hrpow : cubeFreqSq L k ^ (-2 : ℝ) = (cubeFreqSq L k)⁻¹ ^ 2 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hfreq.le,
          Real.rpow_natCast, inv_pow]
      rw [hrpow]
      have hsq : (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 ≤ α⁻¹ ^ 4 * (cubeFreqSq L k)⁻¹ ^ 2 := by
        calc (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2
            ≤ (α⁻¹ ^ 2 * (cubeFreqSq L k)⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
          _ = α⁻¹ ^ 4 * (cubeFreqSq L k)⁻¹ ^ 2 := by ring
      calc (1 + α ^ 2 * cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (u.hat k)
          ≤ (α⁻¹ ^ 4 * (cubeFreqSq L k)⁻¹ ^ 2) * modeVecNormSq (u.hat k) :=
            mul_le_mul_of_nonneg_right hsq (modeVecNormSq_nonneg _)
        _ = α⁻¹ ^ 4 * ((cubeFreqSq L k)⁻¹ ^ 2 * modeVecNormSq (u.hat k)) := by ring

end Papers.arxiv_2409_03042
