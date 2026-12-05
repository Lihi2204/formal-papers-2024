module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyan Ma, Lipeng Zhu, Rui Zhang, "Movable
   Antenna Enhanced Wireless Sensing Via Antenna Position Optimization", arXiv:2405.01215 (v1),
   https://arxiv.org/abs/2405.01215. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.InformationTheory.FisherInformation.Multivariate.GaussianMean
public import Papers.arxiv_2405_01215.MusicSpectrum

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FinCases

/-!
# Slepian–Bangs Fisher Information Matrices and Cramér–Rao Bounds for 1D and 2D MA Sensing

Closed-form Slepian–Bangs Fisher information matrices, Schur-complement inverse diagonal entries,
first-order locally unbiased Cramér–Rao MSE bounds, and 1D/2D multi-antenna CRB attainment
for movable-antenna AoA estimation, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.01215».cscgMean1D`, `cscgSnapshotMeasure1D`, `cscgMean2D`,
  `cscgSnapshotMeasure2D`, `cscgPhaseAmpDeriv`, `cscgMeanDeriv1D`, `cscgScoreOp1D`,
  `cscgMeanDeriv2D`, `cscgScoreOp2D`, `fisherMatrix_cscgScoreOp1D_eq`,
  `posDef_fisherMatrix_cscgScoreOp1D`, `inv_fisherMatrix_cscgScoreOp1D_zero_zero`,
  `fisherMatrix_cscgScoreOp2D_eq`, `posDef_fisherMatrix_cscgScoreOp2D`,
  `inv_fisherMatrix_cscgScoreOp2D_zero_zero`, `inv_fisherMatrix_cscgScoreOp2D_one_one`,
  `cramerRao_aoa1D`, `cramerRao_aoa2D_u`, `cramerRao_aoa2D_v`,
  `exists_aoa1D_estimator_attaining_crb1D`, `exists_aoa2D_estimator_attaining_crb2D`.

## Source correspondence

* Wenyan Ma, Lipeng Zhu, and Rui Zhang, `arXiv:2405.01215v1` (`manuscript.tex`): Section II-B
  (`145–153`, `\eqref{CRB1D}`) and Section III-B (`230–236`, `\eqref{CRBr}`).
-/

public section
namespace Papers.arxiv_2405_01215
open Filter MeasureTheory ProbabilityTheory Matrix InformationTheory
open scoped Topology InnerProductSpace

/-! ### Parameterized 1D and 2D Multi-Snapshot CSCG Families -/

/-- Stacked real mean vector for the 1D LoS model at `θ = (u, Re β, Im β) : Fin 3 → ℝ`. -/
noncomputable def cscgMean1D {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (x : Fin N → ℝ) (θ : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin N × Fin T × Bool) := cscgMeanVec (losChannel1D lam ⟨θ 1, θ 2⟩ x (θ 0)) s
theorem cscgMean1D_def {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (x : Fin N → ℝ) (θ : Fin 3 → ℝ) :
    cscgMean1D lam s x θ = cscgMeanVec (losChannel1D lam ⟨θ 1, θ 2⟩ x (θ 0)) s := by rfl
@[simp] theorem cscgMean1D_apply {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (x : Fin N → ℝ) (θ : Fin 3
    → ℝ) (p : Fin N × Fin T × Bool) : cscgMean1D lam s x θ p = cscgMeanVec (losChannel1D lam ⟨θ 1,
      θ 2⟩ x (θ 0)) s p := by rfl
/-- Parameterized 1D multi-snapshot CSCG observation law at `θ = (u, Re β, Im β)`. -/
@[expose] noncomputable def cscgSnapshotMeasure1D {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (σ : ℝ)
    (x : Fin N → ℝ) (θ : Fin 3 → ℝ) : Measure (Matrix (Fin N) (Fin T) ℂ) := (multivariateGaussian
      (cscgMean1D lam s x θ) (((σ / Real.sqrt 2) ^ 2) • 1)).map (complexMatrixMeasurableEquiv N T)
theorem cscgSnapshotMeasure1D_def {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (σ : ℝ) (x : Fin N → ℝ) (θ :
    Fin 3 → ℝ) : cscgSnapshotMeasure1D lam s σ x θ = (multivariateGaussian (cscgMean1D lam s x θ)
      (((σ / Real.sqrt 2) ^ 2) • 1)).map (complexMatrixMeasurableEquiv N T) := by rfl
@[simp] theorem cscgSnapshotMeasure1D_apply {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (σ : ℝ) (x : Fin N
    → ℝ) (θ : Fin 3 → ℝ) : cscgSnapshotMeasure1D lam s σ x θ = cscgSnapshotMeasure (losChannel1D
      lam ⟨θ 1, θ 2⟩ x (θ 0)) s σ := by
  rw [cscgSnapshotMeasure1D_def, cscgMean1D_def, cscgSnapshotMeasure_def]
/-- Bridge: `cscgSnapshotMeasure1D` at `![u, β.re, β.im]` equals `cscgSnapshotMeasure`. -/
theorem cscgSnapshotMeasure1D_mk {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (σ : ℝ) (x : Fin N → ℝ) (u :
    ℝ) (β : ℂ) : cscgSnapshotMeasure1D lam s σ x ![u, β.re, β.im] = cscgSnapshotMeasure
      (losChannel1D lam β x u) s σ := by simp
/-- Stacked real mean vector for the 2D LoS model at `θ = (u, v, Re β, Im β) : Fin 4 → ℝ`. -/
noncomputable def cscgMean2D {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (r : Fin N → EuclideanSpace ℝ
    (Fin 2)) (θ : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin N × Fin T × Bool) := cscgMeanVec (losChannel2D
      lam ⟨θ 2, θ 3⟩ r ![θ 0, θ 1]) s
theorem cscgMean2D_def {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (r : Fin N → EuclideanSpace ℝ (Fin 2))
    (θ : Fin 4 → ℝ) : cscgMean2D lam s r θ = cscgMeanVec (losChannel2D lam ⟨θ 2, θ 3⟩ r ![θ 0,
      θ 1]) s := by rfl
@[simp] theorem cscgMean2D_apply {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (r : Fin N → EuclideanSpace ℝ
    (Fin 2)) (θ : Fin 4 → ℝ) (p : Fin N × Fin T × Bool) : cscgMean2D lam s r θ p = cscgMeanVec
      (losChannel2D lam ⟨θ 2, θ 3⟩ r ![θ 0, θ 1]) s p := by rfl
/-- Parameterized 2D multi-snapshot CSCG observation law at `θ = (u, v, Re β, Im β)`. -/
@[expose] noncomputable def cscgSnapshotMeasure2D {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (σ : ℝ)
    (r : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin 4 → ℝ) : Measure (Matrix (Fin N) (Fin T) ℂ) :=
  (multivariateGaussian (cscgMean2D lam s r θ) (((σ / Real.sqrt 2) ^ 2) • 1)).map
    (complexMatrixMeasurableEquiv N T)
theorem cscgSnapshotMeasure2D_def {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (σ : ℝ) (r : Fin N →
    EuclideanSpace ℝ (Fin 2)) (θ : Fin 4 → ℝ) : cscgSnapshotMeasure2D lam s σ r θ =
      (multivariateGaussian (cscgMean2D lam s r θ) (((σ / Real.sqrt 2) ^ 2) • 1)).map
        (complexMatrixMeasurableEquiv N T) := by rfl
@[simp] theorem cscgSnapshotMeasure2D_apply {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (σ : ℝ) (r : Fin N
    → EuclideanSpace ℝ (Fin 2)) (θ : Fin 4 → ℝ) : cscgSnapshotMeasure2D lam s σ r θ =
      cscgSnapshotMeasure (losChannel2D lam ⟨θ 2, θ 3⟩ r ![θ 0, θ 1]) s σ := by
  rw [cscgSnapshotMeasure2D_def, cscgMean2D_def, cscgSnapshotMeasure_def]
/-- Bridge: `cscgSnapshotMeasure2D` at `![u, v, β.re, β.im]` equals `cscgSnapshotMeasure`. -/
theorem cscgSnapshotMeasure2D_mk {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (σ : ℝ) (r : Fin N →
    EuclideanSpace ℝ (Fin 2)) (u v : ℝ) (β : ℂ) : cscgSnapshotMeasure2D lam s σ r ![u, v, β.re,
      β.im] = cscgSnapshotMeasure (losChannel2D lam β r ![u, v]) s σ := by simp

/-! ### Phase–Amplitude Fréchet Derivative and Slepian–Bangs Inner-Product Algebra -/

/-- Continuous linear Fréchet derivative of a phase–amplitude stacked CSCG mean vector. -/
noncomputable def cscgPhaseAmpDeriv {ι : Type*} {N T : ℕ} (φ : Fin N → ((ι → ℝ) →L[ℝ] ℝ))
    (bRe bIm : (ι → ℝ) →L[ℝ] ℝ) (s : Fin T → ℂ) (θ : ι → ℝ) : (ι → ℝ) →L[ℝ]
    EuclideanSpace ℝ (Fin N × Fin T × Bool) := (EuclideanSpace.equiv (Fin N × Fin T × Bool)
      ℝ).symm.toContinuousLinearMap.comp <| ContinuousLinearMap.pi fun ⟨n, t, b⟩ ↦
      let αt := Complex.exp (Complex.I * ↑(φ n θ)) * s t; let w₃ := Complex.I * (⟨bRe θ, bIm θ⟩
      : ℂ) * αt; if b then αt.im • bRe + (Complex.I * αt).im • bIm + w₃.im • φ n else αt.re •
      bRe + (Complex.I * αt).re • bIm + w₃.re • φ n
theorem cscgPhaseAmpDeriv_def {ι : Type*} {N T : ℕ} (φ : Fin N → ((ι → ℝ) →L[ℝ] ℝ))
    (bRe bIm : (ι → ℝ) →L[ℝ] ℝ) (s : Fin T → ℂ) (θ : ι → ℝ) : cscgPhaseAmpDeriv φ bRe bIm s θ =
      (EuclideanSpace.equiv (Fin N × Fin T × Bool) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun ⟨n, t, b⟩ ↦ let αt := Complex.exp (Complex.I * ↑(φ n θ)) * s t
          let w₃ := Complex.I * (⟨bRe θ, bIm θ⟩ : ℂ) * αt; if b then αt.im • bRe + (Complex.I *
          αt).im • bIm + w₃.im • φ n else αt.re • bRe + (Complex.I * αt).re • bIm +
          w₃.re • φ n) := by rfl
@[simp] theorem cscgPhaseAmpDeriv_apply {ι : Type*} {N T : ℕ} (φ : Fin N → ((ι → ℝ) →L[ℝ] ℝ))
    (bRe bIm : (ι → ℝ) →L[ℝ] ℝ) (s : Fin T → ℂ) (θ v : ι → ℝ) (p : Fin N × Fin T × Bool) :
    cscgPhaseAmpDeriv φ bRe bIm s θ v p = let z := ((⟨bRe v, bIm v⟩ : ℂ) + Complex.I * (⟨bRe θ,
      bIm θ⟩ : ℂ) * ↑(φ p.1 v)) * Complex.exp (Complex.I * ↑(φ p.1 θ)) * s p.2.1; if p.2.2 then
      z.im else z.re := by
  rcases p with ⟨n, t, b⟩; let αt := Complex.exp (Complex.I * ↑(φ n θ)) * s t; let w₃ := Complex.I
    * (⟨bRe θ, bIm θ⟩ : ℂ) * αt; cases b <;> [change (αt.re • bRe + (Complex.I * αt).re • bIm +
    w₃.re • φ n) v = _; change (αt.im • bRe + (Complex.I * αt).im • bIm + w₃.im • φ n) v = _] <;>
    simp [αt, w₃] <;> ring
private lemma exp_I_mul_ofReal_eq_mk (r : ℝ) : Complex.exp (Complex.I * ↑r) = (⟨Real.cos r,
    Real.sin r⟩ : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
private lemma hasFDerivAt_phaseAmpMean {ι : Type*} [Finite ι] {N T : ℕ} (φ : Fin N → ((ι → ℝ) →L[ℝ]
    ℝ)) (bRe bIm : (ι → ℝ) →L[ℝ] ℝ) (s : Fin T → ℂ) (θ : ι → ℝ) : HasFDerivAt (fun η : ι → ℝ ↦
      cscgMeanVec (fun n ↦ (⟨bRe η, bIm η⟩ : ℂ) * Complex.exp (Complex.I * ↑(φ n η))) s)
      (cscgPhaseAmpDeriv φ bRe bIm s θ) θ := by
  have : Fintype ι := Fintype.ofFinite ι
  have hmean_eq : (fun η : ι → ℝ ↦ cscgMeanVec (fun n ↦ (⟨bRe η, bIm η⟩ : ℂ) *
      Complex.exp (Complex.I * ↑(φ n η))) s) = fun η ↦ (EuclideanSpace.equiv _ ℝ).symm fun p ↦
      if p.2.2 then ((⟨bRe η, bIm η⟩ : ℂ) * Complex.exp (Complex.I * ↑(φ p.1 η)) * s p.2.1).im
      else ((⟨bRe η, bIm η⟩ : ℂ) * Complex.exp (Complex.I * ↑(φ p.1 η)) * s p.2.1).re := by
    ext η ⟨n, t, b⟩; simp [cscgMeanVec_apply]
  rw [hmean_eq, cscgPhaseAmpDeriv_def]
  refine (EuclideanSpace.equiv _ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp θ <|
    hasFDerivAt_pi.mpr fun ⟨n, t, b⟩ ↦ ?_
  have hc := (Real.hasDerivAt_cos (φ n θ)).comp_hasFDerivAt θ (φ n).hasFDerivAt
  have hs := (Real.hasDerivAt_sin (φ n θ)).comp_hasFDerivAt θ (φ n).hasFDerivAt
  have huRe := (bRe.hasFDerivAt (x := θ).mul hc).sub (bIm.hasFDerivAt (x := θ).mul hs)
  have huIm := (bRe.hasFDerivAt (x := θ).mul hs).add (bIm.hasFDerivAt (x := θ).mul hc)
  let c₁ : ℝ := if b then (s t).im else (s t).re; let c₂ : ℝ := if b then (s t).re else -(s t).im
  rw [show (fun η : ι → ℝ ↦ if b then ((⟨bRe η, bIm η⟩ : ℂ) * Complex.exp (Complex.I * ↑(φ n η))
      * s t).im else ((⟨bRe η, bIm η⟩ : ℂ) * Complex.exp (Complex.I * ↑(φ n η)) * s t).re) = fun η
      ↦ (bRe η * Real.cos (φ n η) - bIm η * Real.sin (φ n η)) * c₁ + (bRe η * Real.sin (φ n η) +
      bIm η * Real.cos (φ n η)) * c₂ by ext η; rw [exp_I_mul_ofReal_eq_mk]; cases b <;>
        [exact (by dsimp [c₁, c₂]; rw [Complex.mul_re, Complex.mul_re, Complex.mul_im]; ring);
         exact (by dsimp [c₁, c₂]; rw [Complex.mul_im, Complex.mul_re, Complex.mul_im])]]
  refine ((huRe.mul_const c₁).add (huIm.mul_const c₂)).congr_fderiv ?_; ext v; dsimp only [c₁, c₂]
  rw [exp_I_mul_ofReal_eq_mk (φ n θ)]; cases b <;> simp only [Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, add_apply, smul_apply, FunLike.coe_sub, Pi.sub_apply, smul_eq_mul,
    Function.comp_apply, ↓reduceIte, Bool.false_eq_true] <;> ring
private lemma norm_sq_complex_mk (a b : ℝ) : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
private lemma inner_cscgPhaseAmpDeriv {ι : Type*} {N T : ℕ} (φ : Fin N → ((ι → ℝ) →L[ℝ] ℝ))
    (bRe bIm : (ι → ℝ) →L[ℝ] ℝ) (s : Fin T → ℂ) (θ v w : ι → ℝ) : ⟪cscgPhaseAmpDeriv φ bRe bIm s
    θ v, cscgPhaseAmpDeriv φ bRe bIm s θ w⟫_ℝ = (∑ t : Fin T, ‖s t‖ ^ 2) * ((N : ℝ) * (bRe v * bRe w
    + bIm v * bIm w) + (-bIm θ * bRe w + bRe θ * bIm w) * (∑ n : Fin N, φ n v) + (-bIm θ * bRe v +
    bRe θ * bIm v) * (∑ n : Fin N, φ n w) + (bRe θ ^ 2 + bIm θ ^ 2) * (∑ n : Fin N, φ n v * φ n
    w)) := by
  have ht (n : Fin N) (t : Fin T) : ∑ b : Bool, ⟪cscgPhaseAmpDeriv φ bRe bIm s θ v (n, t, b),
      cscgPhaseAmpDeriv φ bRe bIm s θ w (n, t, b)⟫_ℝ = ‖s t‖ ^ 2 * ((bRe v - bIm θ * φ n v) *
        (bRe w - bIm θ * φ n w) + (bIm v + bRe θ * φ n v) * (bIm w + bRe θ * φ n w)) := by
    rw [Fintype.sum_bool]; simp only [RCLike.inner_apply, conj_trivial, cscgPhaseAmpDeriv_apply,
      ↓reduceIte, Bool.false_eq_true]; set βn := Complex.exp (Complex.I * ↑(φ n θ)) * s t
    set av : ℂ := (⟨bRe v, bIm v⟩ : ℂ) + Complex.I * (⟨bRe θ, bIm θ⟩ : ℂ) * ↑(φ n v)
    set aw : ℂ := (⟨bRe w, bIm w⟩ : ℂ) + Complex.I * (⟨bRe θ, bIm θ⟩ : ℂ) * ↑(φ n w)
    have hβ : star βn * βn = ((‖s t‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.star_def, mul_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖βn‖ = ‖s t‖ by dsimp [βn]; rw [norm_mul,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]]
    rw [show (aw * Complex.exp (Complex.I * ↑(φ n θ)) * s t).im * (av * Complex.exp (Complex.I *
        ↑(φ n θ)) * s t).im + (aw * Complex.exp (Complex.I * ↑(φ n θ)) * s t).re * (av *
        Complex.exp (Complex.I * ↑(φ n θ)) * s t).re = (star (av * βn) * (aw * βn)).re by
        dsimp [βn]; simp [mul_assoc, Complex.mul_re]; ring, star_mul, show star βn * star av *
      (aw * βn) = (star βn * βn) * (star av * aw) by ring, hβ, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]; simp only [av, aw, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [PiLp.inner_apply, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, ht,
    ← Finset.sum_mul, ← Finset.mul_sum]; congr 1
  simp_rw [show ∀ n : Fin N, (bRe v - bIm θ * φ n v) * (bRe w - bIm θ * φ n w) + (bIm v + bRe θ
      * φ n v) * (bIm w + bRe θ * φ n w) = ((bRe v * bRe w + bIm v * bIm w) + (-bIm θ * bRe w +
      bRe θ * bIm w) * φ n v) + ((-bIm θ * bRe v + bRe θ * bIm v) * φ n w + (bRe θ ^ 2 + bIm θ ^ 2)
      * (φ n v * φ n w)) from fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
/-! ### 1D and 2D Fréchet Derivatives, Score Operators, and Slepian–Bangs Fisher Matrices -/

/-- Continuous linear Fréchet derivative of `cscgMean1D lam s x` at `θ : Fin 3 → ℝ`. -/
noncomputable def cscgMeanDeriv1D {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (x : Fin N → ℝ)
    (θ : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin T × Bool) :=
  cscgPhaseAmpDeriv (fun n ↦ (2 * Real.pi / lam * x n) • .proj 0) (.proj 1) (.proj 2) s θ
theorem cscgMeanDeriv1D_def {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (x : Fin N → ℝ) (θ : Fin 3 → ℝ) :
    cscgMeanDeriv1D lam s x θ = cscgPhaseAmpDeriv (fun n ↦ (2 * Real.pi / lam * x n) • .proj 0)
      (.proj 1) (.proj 2) s θ := by rfl
@[simp] theorem cscgMeanDeriv1D_apply {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (x : Fin N → ℝ)
    (θ v : Fin 3 → ℝ) (p : Fin N × Fin T × Bool) : cscgMeanDeriv1D lam s x θ v p =
      let z := ((⟨v 1, v 2⟩ : ℂ) + Complex.I * ⟨θ 1, θ 2⟩ * ↑(2 * Real.pi / lam * x p.1 * v 0)) *
        steeringVec1D lam x (θ 0) p.1 * s p.2.1; if p.2.2 then z.im else z.re := by
  rw [cscgMeanDeriv1D_def, cscgPhaseAmpDeriv_apply]; simp [steeringVec1D_apply]
/-- Fréchet differentiability of the 1D stacked CSCG mean `cscgMean1D lam s x` at every `θ`. -/
theorem hasFDerivAt_cscgMean1D {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (x : Fin N → ℝ) (θ : Fin 3 → ℝ)
    : HasFDerivAt (cscgMean1D lam s x) (cscgMeanDeriv1D lam s x θ) θ := by
  let φ : Fin N → ((Fin 3 → ℝ) →L[ℝ] ℝ) := fun n ↦ (2 * Real.pi / lam * x n) • .proj 0
  rw [show cscgMean1D lam s x = fun η : Fin 3 → ℝ ↦ cscgMeanVec (fun n ↦ (⟨η 1, η 2⟩ : ℂ) *
      Complex.exp (Complex.I * ↑(φ n η))) s by ext η p; simp [φ, cscgMean1D_def, losChannel1D_def,
      steeringVec1D_apply], cscgMeanDeriv1D_def]; exact hasFDerivAt_phaseAmpMean φ (.proj 1)
      (.proj 2) s θ
/-- Continuous linear quadratic-mean score operator for `cscgSnapshotMeasure1D` at `θ`. -/
noncomputable def cscgScoreOp1D {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) {σ : ℝ} (hσ : 0 < σ)
    (x : Fin N → ℝ) (θ : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] Lp ℝ 2 (cscgSnapshotMeasure1D lam s σ x θ)
    := mapMeasurableEquivScoreOp (fun η ↦ multivariateGaussian (cscgMean1D lam s x η)
      (((σ / Real.sqrt 2) ^ 2) • 1)) θ (complexMatrixMeasurableEquiv N T) (gaussianMeanScoreOp
      (cscgMean1D lam s x) (cscgMeanDeriv1D lam s x θ) θ (div_pos hσ (Real.sqrt_pos.mpr
        zero_lt_two)))
theorem cscgScoreOp1D_def {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) {σ : ℝ} (hσ : 0 < σ) (x : Fin N → ℝ)
    (θ : Fin 3 → ℝ) : cscgScoreOp1D lam s hσ x θ = mapMeasurableEquivScoreOp (fun η ↦
      multivariateGaussian (cscgMean1D lam s x η) (((σ / Real.sqrt 2) ^ 2) • 1)) θ
      (complexMatrixMeasurableEquiv N T) (gaussianMeanScoreOp (cscgMean1D lam s x) (cscgMeanDeriv1D
      lam s x θ) θ (div_pos hσ (Real.sqrt_pos.mpr zero_lt_two))) := by rfl
@[simp] theorem cscgScoreOp1D_apply {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) {σ : ℝ} (hσ : 0 < σ) (x :
    Fin N → ℝ) (θ v : Fin 3 → ℝ) : cscgScoreOp1D lam s hσ x θ v = Lp.compMeasurePreserving
      (complexMatrixMeasurableEquiv N T).symm ((complexMatrixMeasurableEquiv N
      T).measurePreserving_symm (multivariateGaussian (cscgMean1D lam s x θ) (((σ / Real.sqrt 2) ^
      2) • 1))) (gaussianMeanScoreOp (cscgMean1D lam s x) (cscgMeanDeriv1D lam s x θ) θ (div_pos hσ
      (Real.sqrt_pos.mpr zero_lt_two)) v) := mapMeasurableEquivScoreOp_apply _ θ _ _ v
/-- Quadratic-mean linear score differentiability of `cscgSnapshotMeasure1D` at `θ`. -/
theorem hasLinearScoreOpAt_cscgSnapshotMeasure1D {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) {σ : ℝ}
    (hσ : 0 < σ) (x : Fin N → ℝ) (θ : Fin 3 → ℝ) : HasLinearScoreOpAt (cscgSnapshotMeasure1D lam
      s σ x) θ (cscgScoreOp1D lam s hσ x θ) := (hasLinearScoreOpAt_multivariateGaussian_smul_one
        (div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)) (hasFDerivAt_cscgMean1D lam s x
        θ)).map_measurableEquiv (complexMatrixMeasurableEquiv N T)
private lemma fisherMatrix_phaseAmp_entry {ι : Type*} [Fintype ι] [DecidableEq ι] {N T : ℕ}
    {σ P : ℝ} {s : Fin T → ℂ} (hσ : 0 < σ) (hT : 0 < T) (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / T = P)
    (μ : (ι → ℝ) → EuclideanSpace ℝ (Fin N × Fin T × Bool)) (φ : Fin N → ((ι → ℝ) →L[ℝ] ℝ))
    (bRe bIm : (ι → ℝ) →L[ℝ] ℝ) (θ : ι → ℝ) (i j : ι) : fisherMatrix (mapMeasurableEquivScoreOp
      (fun η ↦ multivariateGaussian (μ η) (((σ / Real.sqrt 2) ^ 2) • 1)) θ
      (complexMatrixMeasurableEquiv N T) (gaussianMeanScoreOp μ (cscgPhaseAmpDeriv φ bRe bIm s θ)
      θ (div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)))) i j = (2 * (T : ℝ) * P / σ ^ 2) * ((N : ℝ) *
        (bRe (Pi.single i 1) * bRe (Pi.single j 1) + bIm (Pi.single i 1) * bIm (Pi.single j 1)) +
        (-bIm θ * bRe (Pi.single j 1) + bRe θ * bIm (Pi.single j 1)) * (∑ n : Fin N, φ n
        (Pi.single i 1)) + (-bIm θ * bRe (Pi.single i 1) + bRe θ * bIm (Pi.single i 1)) * (∑ n :
        Fin N, φ n (Pi.single j 1)) + (bRe θ ^ 2 + bIm θ ^ 2) * (∑ n : Fin N, φ n (Pi.single i 1) *
        φ n (Pi.single j 1))) := by
  have hτ : ((σ / Real.sqrt 2) ^ 2)⁻¹ * (∑ t : Fin T, ‖s t‖ ^ 2) = 2 * (T : ℝ) * P / σ ^ 2 := by
    rw [show ∑ t : Fin T, ‖s t‖ ^ 2 = (T : ℝ) * P by rw [← hP, mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr hT.ne')], div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hσ.ne']
  rw [fisherMatrix_mapMeasurableEquivScoreOp, fisherMatrix_gaussianMeanScoreOp,
    inner_cscgPhaseAmpDeriv, ← mul_assoc, hτ]
/-- Closed-form `3 × 3` Slepian–Bangs Fisher information matrix for the 1D CSCG array model. -/
theorem fisherMatrix_cscgScoreOp1D_eq {N T : ℕ} {lam σ P : ℝ} {s : Fin T → ℂ} (hσ : 0 < σ)
    (hT : 0 < T) (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) = P) (x : Fin N → ℝ) (θ : Fin 3 → ℝ) :
    fisherMatrix (cscgScoreOp1D lam s hσ x θ) = let κ := 2 * (T : ℝ) * P / σ ^ 2; let ω := 2 *
      Real.pi / lam; let β : ℂ := ⟨θ 1, θ 2⟩; !![κ * ω ^ 2 * ‖β‖ ^ 2 * ∑ n : Fin N, x n ^ 2, -κ *
      ω * β.im * ∑ n : Fin N, x n, κ * ω * β.re * ∑ n : Fin N, x n; -κ * ω * β.im * ∑ n : Fin N,
      x n, κ * (N : ℝ), 0; κ * ω * β.re * ∑ n : Fin N, x n, 0, κ * (N : ℝ)] := by
  let φ : Fin N → ((Fin 3 → ℝ) →L[ℝ] ℝ) := fun n ↦ (2 * Real.pi / lam * x n) • .proj 0
  have hmap := fisherMatrix_phaseAmp_entry hσ hT hP (cscgMean1D lam s x) φ (.proj 1) (.proj 2) θ
  change fisherMatrix (mapMeasurableEquivScoreOp _ θ _ _) = _; ext i j
  rw [show cscgMeanDeriv1D lam s x θ = cscgPhaseAmpDeriv φ (.proj 1) (.proj 2) s θ from rfl] at *
  have hs1 (z : Fin 3 → ℝ) : ∑ n, φ n z = 2 * Real.pi / lam * z 0 * ∑ n, x n := by
    simp_rw [show ∀ n, φ n z = 2 * Real.pi / lam * z 0 * x n from fun n ↦ by simp [φ]; ring,
      ← Finset.mul_sum]
  have hs2 (z w : Fin 3 → ℝ) : ∑ n, φ n z * φ n w = (2 * Real.pi / lam) ^ 2 * z 0 * w 0 * ∑ n,
      x n ^ 2 := by
    simp_rw [show ∀ n, φ n z * φ n w = (2 * Real.pi / lam) ^ 2 * z 0 * w 0 * x n ^ 2 from fun n ↦ by
      simp [φ]; ring, ← Finset.mul_sum]
  rw [hmap i j]; simp_rw [hs1, hs2]; fin_cases i <;> fin_cases j <;> simp [norm_sq_complex_mk]
  <;> ring
/-- Continuous linear Fréchet derivative of `cscgMean2D lam s r` at `θ : Fin 4 → ℝ`. -/
noncomputable def cscgMeanDeriv2D {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (r : Fin N → EuclideanSpace
    ℝ (Fin 2)) (θ : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin T × Bool) :=
  cscgPhaseAmpDeriv (fun n ↦ (2 * Real.pi / lam * xCoord r n) • .proj 0 + (2 * Real.pi / lam *
    yCoord r n) • .proj 1) (.proj 2) (.proj 3) s θ
theorem cscgMeanDeriv2D_def {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (r : Fin N → EuclideanSpace ℝ
    (Fin 2)) (θ : Fin 4 → ℝ) : cscgMeanDeriv2D lam s r θ = cscgPhaseAmpDeriv (fun n ↦ (2 * Real.pi
      / lam * xCoord r n) • .proj 0 + (2 * Real.pi / lam * yCoord r n) • .proj 1) (.proj 2)
      (.proj 3) s θ := by rfl
@[simp] theorem cscgMeanDeriv2D_apply {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (r : Fin N →
    EuclideanSpace ℝ (Fin 2)) (θ v : Fin 4 → ℝ) (p : Fin N × Fin T × Bool) : cscgMeanDeriv2D lam
    s r θ v p = let dφ := 2 * Real.pi / lam * (xCoord r p.1 * v 0 + yCoord r p.1 * v 1)
      let z := ((⟨v 2, v 3⟩ : ℂ) + Complex.I * ⟨θ 2, θ 3⟩ * ↑dφ) *
        steeringVec2D lam r ![θ 0, θ 1] p.1 * s p.2.1; if p.2.2 then z.im else z.re := by
  rw [cscgMeanDeriv2D_def, cscgPhaseAmpDeriv_apply]
  have h1 : Complex.exp (Complex.I * ↑(2 * Real.pi / lam * xCoord r p.1 * θ 0 + 2 * Real.pi / lam
      * yCoord r p.1 * θ 1)) = steeringVec2D lam r ![θ 0, θ 1] p.1 := by
    rw [steeringVec2D_apply, propDistDiff2D_apply]; congr 2; simp; ring
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, h1]
  rw [show 2 * Real.pi / lam * xCoord r p.1 * v 0 + 2 * Real.pi / lam * yCoord r p.1 * v 1 =
      2 * Real.pi / lam * (xCoord r p.1 * v 0 + yCoord r p.1 * v 1) by ring]
/-- Fréchet differentiability of the 2D stacked CSCG mean `cscgMean2D lam s r` at every `θ`. -/
theorem hasFDerivAt_cscgMean2D {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) (r : Fin N → EuclideanSpace ℝ
    (Fin 2)) (θ : Fin 4 → ℝ) : HasFDerivAt (cscgMean2D lam s r) (cscgMeanDeriv2D lam s r θ) θ := by
  let φ : Fin N → ((Fin 4 → ℝ) →L[ℝ] ℝ) := fun n ↦ (2 * Real.pi / lam * xCoord r n) • .proj 0 +
    (2 * Real.pi / lam * yCoord r n) • .proj 1
  have hmean : cscgMean2D lam s r = fun η : Fin 4 → ℝ ↦
      cscgMeanVec (fun n ↦ (⟨η 2, η 3⟩ : ℂ) * Complex.exp (Complex.I * ↑(φ n η))) s := by
    funext η; rw [cscgMean2D_def]; congr 1; funext n
    rw [losChannel2D_apply, steeringVec2D_apply, propDistDiff2D_apply]; congr 2; simp [φ]; ring
  rw [hmean, cscgMeanDeriv2D_def]; exact hasFDerivAt_phaseAmpMean φ (.proj 2) (.proj 3) s θ
/-- Continuous linear quadratic-mean score operator for `cscgSnapshotMeasure2D` at `θ`. -/
noncomputable def cscgScoreOp2D {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) {σ : ℝ} (hσ : 0 < σ) (r : Fin
    N → EuclideanSpace ℝ (Fin 2)) (θ : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] Lp ℝ 2
      (cscgSnapshotMeasure2D lam s σ r θ) := mapMeasurableEquivScoreOp (fun η ↦ multivariateGaussian
        (cscgMean2D lam s r η) (((σ / Real.sqrt 2) ^ 2) • 1)) θ (complexMatrixMeasurableEquiv N T)
        (gaussianMeanScoreOp (cscgMean2D lam s r) (cscgMeanDeriv2D lam s r θ) θ (div_pos hσ
          (Real.sqrt_pos.mpr zero_lt_two)))
theorem cscgScoreOp2D_def {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) {σ : ℝ} (hσ : 0 < σ) (r : Fin N →
    EuclideanSpace ℝ (Fin 2)) (θ : Fin 4 → ℝ) : cscgScoreOp2D lam s hσ r θ =
      mapMeasurableEquivScoreOp (fun η ↦ multivariateGaussian (cscgMean2D lam s r η)
        (((σ / Real.sqrt 2) ^ 2) • 1)) θ (complexMatrixMeasurableEquiv N T) (gaussianMeanScoreOp
        (cscgMean2D lam s r) (cscgMeanDeriv2D lam s r θ) θ (div_pos hσ (Real.sqrt_pos.mpr
        zero_lt_two))) := by rfl
@[simp] theorem cscgScoreOp2D_apply {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) {σ : ℝ} (hσ : 0 < σ) (r :
    Fin N → EuclideanSpace ℝ (Fin 2)) (θ v : Fin 4 → ℝ) : cscgScoreOp2D lam s hσ r θ v =
      Lp.compMeasurePreserving (complexMatrixMeasurableEquiv N T).symm
        ((complexMatrixMeasurableEquiv N T).measurePreserving_symm (multivariateGaussian
          (cscgMean2D lam s r θ) (((σ / Real.sqrt 2) ^ 2) • 1))) (gaussianMeanScoreOp (cscgMean2D
          lam s r) (cscgMeanDeriv2D lam s r θ) θ (div_pos hσ (Real.sqrt_pos.mpr zero_lt_two)) v) :=
  mapMeasurableEquivScoreOp_apply _ θ _ _ v
/-- Quadratic-mean linear score differentiability of `cscgSnapshotMeasure2D` at `θ`. -/
theorem hasLinearScoreOpAt_cscgSnapshotMeasure2D {N T : ℕ} (lam : ℝ) (s : Fin T → ℂ) {σ : ℝ}
    (hσ : 0 < σ) (r : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin 4 → ℝ) : HasLinearScoreOpAt
      (cscgSnapshotMeasure2D lam s σ r) θ (cscgScoreOp2D lam s hσ r θ) :=
  (hasLinearScoreOpAt_multivariateGaussian_smul_one (div_pos hσ (Real.sqrt_pos.mpr zero_lt_two))
    (hasFDerivAt_cscgMean2D lam s r θ)).map_measurableEquiv (complexMatrixMeasurableEquiv N T)
/-- Closed-form `4 × 4` Slepian–Bangs Fisher information matrix for the 2D CSCG array model. -/
theorem fisherMatrix_cscgScoreOp2D_eq {N T : ℕ} {lam σ P : ℝ} {s : Fin T → ℂ} (hσ : 0 < σ)
    (hT : 0 < T) (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) = P) (r : Fin N → EuclideanSpace ℝ
      (Fin 2)) (θ : Fin 4 → ℝ) : fisherMatrix (cscgScoreOp2D lam s hσ r θ) = let κ := 2 * (T : ℝ)
      * P / σ ^ 2; let ω := 2 * Real.pi / lam; let β : ℂ := ⟨θ 2, θ 3⟩
      !![κ * ω ^ 2 * ‖β‖ ^ 2 * ∑ n : Fin N, xCoord r n ^ 2, κ * ω ^ 2 * ‖β‖ ^ 2 * ∑ n : Fin N,
          xCoord r n * yCoord r n, -κ * ω * β.im * ∑ n : Fin N, xCoord r n, κ * ω * β.re * ∑ n :
          Fin N, xCoord r n; κ * ω ^ 2 * ‖β‖ ^ 2 * ∑ n : Fin N, xCoord r n * yCoord r n, κ * ω ^ 2
          * ‖β‖ ^ 2 * ∑ n : Fin N, yCoord r n ^ 2, -κ * ω * β.im * ∑ n : Fin N, yCoord r n, κ * ω
          * β.re * ∑ n : Fin N, yCoord r n; -κ * ω * β.im * ∑ n : Fin N, xCoord r n, -κ * ω *
          β.im * ∑ n : Fin N, yCoord r n, κ * (N : ℝ), 0; κ * ω * β.re * ∑ n : Fin N, xCoord r n,
          κ * ω * β.re * ∑ n : Fin N, yCoord r n, 0, κ * (N : ℝ)] := by
  let φ : Fin N → ((Fin 4 → ℝ) →L[ℝ] ℝ) := fun n ↦ (2 * Real.pi / lam * xCoord r n) • .proj 0 +
    (2 * Real.pi / lam * yCoord r n) • .proj 1
  have hmap := fisherMatrix_phaseAmp_entry hσ hT hP (cscgMean2D lam s r) φ (.proj 2) (.proj 3) θ
  change fisherMatrix (mapMeasurableEquivScoreOp _ θ _ _) = _; ext i j
  rw [show cscgMeanDeriv2D lam s r θ = cscgPhaseAmpDeriv φ (.proj 2) (.proj 3) s θ from rfl] at *
  have hs1 (z : Fin 4 → ℝ) : ∑ n, φ n z = 2 * Real.pi / lam * (z 0 * (∑ n, xCoord r n) + z 1 *
      (∑ n, yCoord r n)) := by
    simp_rw [show ∀ n, φ n z = 2 * Real.pi / lam * z 0 * xCoord r n + 2 * Real.pi / lam * z 1 *
      yCoord r n from fun n ↦ by simp [φ]; ring, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hs2 (z w : Fin 4 → ℝ) : ∑ n, φ n z * φ n w = (2 * Real.pi / lam) ^ 2 * (z 0 * w 0 * (∑ n,
      xCoord r n ^ 2) + (z 0 * w 1 + z 1 * w 0) * (∑ n, xCoord r n * yCoord r n) + z 1 * w 1 *
      (∑ n, yCoord r n ^ 2)) := by
    simp_rw [show ∀ n, φ n z * φ n w = ((2 * Real.pi / lam) ^ 2 * z 0 * w 0) * xCoord r n ^ 2 +
      (((2 * Real.pi / lam) ^ 2 * (z 0 * w 1 + z 1 * w 0)) * (xCoord r n * yCoord r n) + ((2 *
      Real.pi / lam) ^ 2 * z 1 * w 1) * yCoord r n ^ 2) from fun n ↦ by simp [φ]; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hmap i j]; simp_rw [hs1, hs2]; fin_cases i <;> fin_cases j <;> simp [norm_sq_complex_mk]
  <;> ring

/-! ### Positive Definiteness, Schur-Complement Inverses, and Cramér–Rao Bounds -/
private lemma pos_nat_of_sampleVariance_pos {N : ℕ} {x : Fin N → ℝ} (hx : 0 < sampleVariance x) :
    0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN <;> [simp [sampleVariance_of_isEmpty] at hx; exact hN]
private lemma sum_eq_card_mul_sampleMean {N : ℕ} (x : Fin N → ℝ) :
    ∑ n : Fin N, x n = (N : ℝ) * sampleMean x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  rw [sampleMean_apply, Fintype.card_fin, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')]
private lemma sum_sq_eq_card_mul_sampleVariance_add {N : ℕ} (x : Fin N → ℝ) :
    ∑ n : Fin N, x n ^ 2 = (N : ℝ) * (sampleVariance x + sampleMean x ^ 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  have hvar := sampleVariance_eq_mean_sq_sub_sq x; rw [Fintype.card_fin] at hvar
  exact ((div_eq_iff (Nat.cast_ne_zero.mpr hN.ne')).mp (by linarith)).trans (mul_comm _ _)
private lemma sum_mul_eq_card_mul_sampleCovariance_add {N : ℕ} (x y : Fin N → ℝ) :
    ∑ n : Fin N, x n * y n = (N : ℝ) * (sampleCovariance x y + sampleMean x * sampleMean y) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  have hcov := sampleCovariance_eq_mean_mul_sub_mul x y; rw [Fintype.card_fin] at hcov
  exact ((div_eq_iff (Nat.cast_ne_zero.mpr hN.ne')).mp (by linarith)).trans (mul_comm _ _)
private lemma inv_diag_of_mulVec_single {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℝ}
    (hJ : J.PosDef) {i : n} {w : n → ℝ} (hw : J *ᵥ w = Pi.single i 1) : J⁻¹ i i = w i := by
  have hcol : J⁻¹ *ᵥ Pi.single i 1 = w := by rw [← hw, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul J ((Matrix.isUnit_iff_isUnit_det J).mp hJ.isUnit), Matrix.one_mulVec]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hcol i
/-- Exact sum-of-squares completion of the 1D Fisher quadratic form `v ⬝ᵥ (J *ᵥ v)`. -/
theorem dotProduct_mulVec_fisherMatrix_cscgScoreOp1D {N T : ℕ} {lam σ P : ℝ} {s : Fin T → ℂ}
    (hσ : 0 < σ) (hT : 0 < T) (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) = P) (x : Fin N → ℝ)
    (θ v : Fin 3 → ℝ) : v ⬝ᵥ (fisherMatrix (cscgScoreOp1D lam s hσ x θ) *ᵥ v) =
      let κ := 2 * (T : ℝ) * P / σ ^ 2; let ω := 2 * Real.pi / lam; let β : ℂ := ⟨θ 1, θ 2⟩
      κ * (N : ℝ) * (ω ^ 2 * ‖β‖ ^ 2 * sampleVariance x * v 0 ^ 2 +
        (v 1 - ω * β.im * sampleMean x * v 0) ^ 2 + (v 2 + ω * β.re * sampleMean x * v 0) ^ 2) := by
  rw [fisherMatrix_cscgScoreOp1D_eq hσ hT hP x θ, sum_sq_eq_card_mul_sampleVariance_add x,
    sum_eq_card_mul_sampleMean x]; simp only [norm_sq_complex_mk, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.isValue]; ring
/-- Strict positive definiteness of the 1D Fisher matrix when `0 < sampleVariance x` and `β ≠ 0`. -/
theorem posDef_fisherMatrix_cscgScoreOp1D {N T : ℕ} {lam σ P : ℝ} {s : Fin T → ℂ} (hσ : 0 < σ)
    (hlam : 0 < lam) (hT : 0 < T) (hP_pos : 0 < P) (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) = P)
    {x : Fin N → ℝ} {θ : Fin 3 → ℝ} (hβ : (⟨θ 1, θ 2⟩ : ℂ) ≠ 0) (hx : 0 < sampleVariance x) :
    (fisherMatrix (cscgScoreOp1D lam s hσ x θ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, and_iff_right (isHermitian_fisherMatrix _)]
  intro v hv; rw [star_trivial, dotProduct_mulVec_fisherMatrix_cscgScoreOp1D hσ hT hP x θ v]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (pos_nat_of_sampleVariance_pos hx)
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hω : 0 < 2 * Real.pi / lam := by have := Real.pi_pos; positivity
  refine mul_pos (by positivity) ?_; by_cases hv0 : v 0 = 0
  · rw [hv0]; simp only [mul_zero, zero_pow two_ne_zero, sub_zero, add_zero, zero_add]
    by_cases hv1 : v 1 = 0
    · have hv2 : v 2 ≠ 0 := fun h2 ↦ hv (by ext i; fin_cases i <;> assumption); positivity
    · positivity
  · have h1 := mul_pos (mul_pos (mul_pos (sq_pos_of_pos hω) (sq_pos_of_pos (norm_pos_iff.mpr hβ)))
      hx) (sq_pos_of_ne_zero hv0)
    nlinarith [sq_nonneg (v 1 - 2 * Real.pi / lam * θ 2 * sampleMean x * v 0),
      sq_nonneg (v 2 + 2 * Real.pi / lam * θ 1 * sampleMean x * v 0)]
/-- Exact `(0, 0)` inverse entry `(fisherMatrix S)⁻¹ 0 0 = crb1D` for the 1D CSCG Fisher matrix. -/
theorem inv_fisherMatrix_cscgScoreOp1D_zero_zero {N T : ℕ} {lam σ P : ℝ} {s : Fin T → ℂ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hT : 0 < T) (hP_pos : 0 < P) (hP : (∑ t : Fin T, ‖s t‖ ^ 2) /
    (T : ℝ) = P) {x : Fin N → ℝ} {θ : Fin 3 → ℝ} (hβ : (⟨θ 1, θ 2⟩ : ℂ) ≠ 0)
    (hx : 0 < sampleVariance x) : (fisherMatrix (cscgScoreOp1D lam s hσ x θ))⁻¹ 0 0 =
      crb1D σ lam P T ⟨θ 1, θ 2⟩ x := by
  have hPos := posDef_fisherMatrix_cscgScoreOp1D hσ hlam hT hP_pos hP hβ hx
  set κ := 2 * (T : ℝ) * P / σ ^ 2; set ω := 2 * Real.pi / lam; set B := θ 1 ^ 2 + θ 2 ^ 2
  set Vx := sampleVariance x; set μ := sampleMean x; set D := κ * (N : ℝ) * ω ^ 2 * B * Vx
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (pos_nat_of_sampleVariance_pos hx)
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have hπ := Real.pi_pos
  have hB_eq : ‖(⟨θ 1, θ 2⟩ : ℂ)‖ ^ 2 = B := norm_sq_complex_mk (θ 1) (θ 2)
  have hB_pos : 0 < B := hB_eq ▸ sq_pos_of_pos (norm_pos_iff.mpr hβ)
  have hD_ne : D ≠ 0 := by dsimp [D, κ, ω]; positivity
  let u : Fin 3 → ℝ := ![1, ω * θ 2 * μ, -ω * θ 1 * μ]
  have hJu : fisherMatrix (cscgScoreOp1D lam s hσ x θ) *ᵥ (D⁻¹ • u) = Pi.single 0 1 := by
    rw [Matrix.mulVec_smul, fisherMatrix_cscgScoreOp1D_eq hσ hT hP x θ,
      sum_sq_eq_card_mul_sampleVariance_add x, sum_eq_card_mul_sampleMean x]
    ext k; fin_cases k <;> simp only [u, norm_sq_complex_mk, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    · rw [show (κ * ω ^ 2 * B * ((N : ℝ) * (Vx + μ ^ 2)) * 1 + -κ * ω * θ 2 * ((N : ℝ) * μ) *
        (ω * θ 2 * μ) + κ * ω * θ 1 * ((N : ℝ) * μ) * (-ω * θ 1 * μ)) = D by dsimp [D, B]; ring]
      exact inv_mul_cancel₀ hD_ne
    all_goals dsimp [κ, ω, μ]; ring
  rw [inv_diag_of_mulVec_single hPos hJu]; simp only [u, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, mul_one, crb1D_def, crbPrefactor_def, hB_eq]; dsimp [D, κ, ω, Vx]
  field_simp [hσ.ne', hlam.ne', hT'.ne', hP_pos.ne', hN.ne', hB_pos.ne', hx.ne', hπ.ne']; ring
/-- Exact sum-of-squares completion of the 2D Fisher quadratic form `v ⬝ᵥ (J *ᵥ v)`. -/
theorem dotProduct_mulVec_fisherMatrix_cscgScoreOp2D {N T : ℕ} {lam σ P : ℝ} {s : Fin T → ℂ}
    (hσ : 0 < σ) (hT : 0 < T) (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) = P) (r : Fin N →
    EuclideanSpace ℝ (Fin 2)) (θ v : Fin 4 → ℝ) (hy : sampleVariance (yCoord r) ≠ 0) :
    v ⬝ᵥ (fisherMatrix (cscgScoreOp2D lam s hσ r θ) *ᵥ v) = let κ := 2 * (T : ℝ) * P / σ ^ 2
      let ω := 2 * Real.pi / lam; let β : ℂ := ⟨θ 2, θ 3⟩; let x := xCoord r; let y := yCoord r
      let m := sampleMean x * v 0 + sampleMean y * v 1; κ * (N : ℝ) * (ω ^ 2 * ‖β‖ ^ 2 *
        (condSampleVar x y * v 0 ^ 2 + sampleVariance y * (v 1 + sampleCovariance x y /
        sampleVariance y * v 0) ^ 2) + (v 2 - ω * β.im * m) ^ 2 + (v 3 + ω * β.re * m) ^ 2) := by
  rw [fisherMatrix_cscgScoreOp2D_eq hσ hT hP r θ, sum_sq_eq_card_mul_sampleVariance_add (xCoord r),
    sum_sq_eq_card_mul_sampleVariance_add (yCoord r), sum_mul_eq_card_mul_sampleCovariance_add
    (xCoord r) (yCoord r), sum_eq_card_mul_sampleMean (xCoord r), sum_eq_card_mul_sampleMean
    (yCoord r)]; simp only [norm_sq_complex_mk, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue, condSampleVar_def]
  by_cases hlam0 : lam = 0 <;> [simp [hlam0]; field_simp [hy, hσ.ne', hlam0]] <;> ring
/-- Positive definiteness of the 2D Fisher matrix when `0 < condSampleVar`, `0 < Vy`, `β ≠ 0`. -/
theorem posDef_fisherMatrix_cscgScoreOp2D {N T : ℕ} {lam σ P : ℝ} {s : Fin T → ℂ} (hσ : 0 < σ)
    (hlam : 0 < lam) (hT : 0 < T) (hP_pos : 0 < P) (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) = P)
    {r : Fin N → EuclideanSpace ℝ (Fin 2)} {θ : Fin 4 → ℝ} (hβ : (⟨θ 2, θ 3⟩ : ℂ) ≠ 0) (hcond :
    0 < condSampleVar (xCoord r) (yCoord r)) (hy : 0 < sampleVariance (yCoord r)) :
    (fisherMatrix (cscgScoreOp2D lam s hσ r θ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, and_iff_right (isHermitian_fisherMatrix _)]
  intro v hv; rw [star_trivial, dotProduct_mulVec_fisherMatrix_cscgScoreOp2D hσ hT hP r θ v hy.ne']
  dsimp only; have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (pos_nat_of_sampleVariance_pos hy)
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have hωβ : 0 < (2 * Real.pi / lam) ^ 2 *
    ‖(⟨θ 2, θ 3⟩ : ℂ)‖ ^ 2 := by have := Real.pi_pos; have := norm_pos_iff.mpr hβ; positivity
  refine mul_pos (by positivity) ?_; set m := sampleMean (xCoord r) * v 0 + sampleMean (yCoord r)
    * v 1; set q1 := v 1 + sampleCovariance (xCoord r) (yCoord r) / sampleVariance (yCoord r) * v 0
  set q2 := v 2 - 2 * Real.pi / lam * θ 3 * m; set q3 := v 3 + 2 * Real.pi / lam * θ 2 * m
  by_cases hv0 : v 0 = 0
  · by_cases hv1 : v 1 = 0
    · rw [hv0, show q1 = 0 by simp [q1, hv0, hv1], show q2 = v 2 by simp [q2, m, hv0, hv1],
        show q3 = v 3 by simp [q3, m, hv0, hv1]]; simp only [zero_pow two_ne_zero, mul_zero,
        add_zero, zero_add]; by_cases hv2 : v 2 = 0
      · have hv3 : v 3 ≠ 0 := fun h3 ↦ hv (by ext i; fin_cases i <;> assumption); positivity
      · positivity
    · nlinarith [mul_pos hωβ (add_pos_of_nonneg_of_pos (mul_nonneg hcond.le (sq_nonneg (v 0)))
        (mul_pos hy (sq_pos_of_ne_zero (show q1 ≠ 0 by simpa [q1, hv0] using hv1)))),
        sq_nonneg q2, sq_nonneg q3]
  · nlinarith [mul_pos hωβ (add_pos_of_pos_of_nonneg (mul_pos hcond (sq_pos_of_ne_zero hv0))
      (mul_nonneg hy.le (sq_nonneg q1))), sq_nonneg q2, sq_nonneg q3]
private lemma det_sampleVar_pos_of_condSampleVar {N : ℕ} {x y : Fin N → ℝ} (hcond : 0 <
    condSampleVar x y) (hy : 0 < sampleVariance y) : 0 < sampleVariance x * sampleVariance y -
    sampleCovariance x y ^ 2 := by
  rw [condSampleVar_def] at hcond; have hmul := mul_pos hcond hy
  rw [sub_mul, div_mul_cancel₀ _ hy.ne'] at hmul; exact hmul
private lemma crb_div_condSampleVar_eq {p a b c : ℝ} (hb : b ≠ 0) (hd : a * b - c ^ 2 ≠ 0) :
    b / (p⁻¹ * (a * b - c ^ 2)) = p / (a - c ^ 2 / b) := by
  have hsub : a - c ^ 2 / b ≠ 0 := fun h0 ↦ hd (by field_simp [hb] at h0; linarith)
  by_cases hp : p = 0 <;> [simp [hp]; field_simp [hb, hd, hsub, hp]]
private lemma inv_fisherMatrix_cscgScoreOp2D_diag_entries {N T : ℕ} {lam σ P : ℝ} {s : Fin T → ℂ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hT : 0 < T) (hP_pos : 0 < P) (hP : (∑ t : Fin T, ‖s t‖ ^ 2) /
    (T : ℝ) = P) {r : Fin N → EuclideanSpace ℝ (Fin 2)} {θ : Fin 4 → ℝ} (hβ : (⟨θ 2, θ 3⟩ : ℂ) ≠
    0) (hcond : 0 < condSampleVar (xCoord r) (yCoord r)) (hy : 0 < sampleVariance (yCoord r)) :
    (fisherMatrix (cscgScoreOp2D lam s hσ r θ))⁻¹ 0 0 = crb2DU σ lam P T ⟨θ 2, θ 3⟩ r ∧
      (sampleVariance (xCoord r) ≠ 0 → (fisherMatrix (cscgScoreOp2D lam s hσ r θ))⁻¹ 1 1 = crb2DV
      σ lam P T ⟨θ 2, θ 3⟩ r) := by
  have hPos := posDef_fisherMatrix_cscgScoreOp2D hσ hlam hT hP_pos hP hβ hcond hy
  have hdet := det_sampleVar_pos_of_condSampleVar hcond hy; set κ := 2 * (T : ℝ) * P / σ ^ 2
  set ω := 2 * Real.pi / lam; set B := θ 2 ^ 2 + θ 3 ^ 2; set Vx := sampleVariance (xCoord r)
  set Vy := sampleVariance (yCoord r); set Cxy := sampleCovariance (xCoord r) (yCoord r)
  set detV := Vx * Vy - Cxy ^ 2; set μx := sampleMean (xCoord r); set μy := sampleMean (yCoord r)
  set D := κ * (N : ℝ) * ω ^ 2 * B * detV
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (pos_nat_of_sampleVariance_pos hy)
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT; have hπ := Real.pi_pos
  have hB_eq : ‖(⟨θ 2, θ 3⟩ : ℂ)‖ ^ 2 = B := norm_sq_complex_mk (θ 2) (θ 3)
  have hB_pos : 0 < B := hB_eq ▸ sq_pos_of_pos (norm_pos_iff.mpr hβ)
  have hD_ne : D ≠ 0 := by dsimp [D, κ, ω]; positivity
  have hpref : κ * (N : ℝ) * ω ^ 2 * B = (crbPrefactor σ lam P T N ⟨θ 2, θ 3⟩)⁻¹ := by
    rw [crbPrefactor_def, hB_eq]; dsimp [κ, ω]
    field_simp [hσ.ne', hlam.ne', hT'.ne', hP_pos.ne', hN.ne', hB_pos.ne', hπ.ne']; ring
  have hJu (flag : Bool) (a b : ℝ) (hdiag : (if flag then Vx * a + Cxy * b else Cxy * a + Vy * b) =
      detV) (hzero : (if flag then Cxy * a + Vy * b else Vx * a + Cxy * b) = 0) :
      (fisherMatrix (cscgScoreOp2D lam s hσ r θ))⁻¹ (if flag then 0 else 1)
      (if flag then 0 else 1) = D⁻¹ * (if flag then a else b) := by
    let m := a * (ω * μx) + b * (ω * μy)
    have hinv := inv_diag_of_mulVec_single (i := if flag then (0 : Fin 4) else 1) hPos
      (w := D⁻¹ • ![a, b, θ 3 * m, -θ 2 * m]) <| by
        rw [Matrix.mulVec_smul, fisherMatrix_cscgScoreOp2D_eq hσ hT hP r θ,
          sum_sq_eq_card_mul_sampleVariance_add (xCoord r), sum_sq_eq_card_mul_sampleVariance_add
          (yCoord r), sum_mul_eq_card_mul_sampleCovariance_add (xCoord r) (yCoord r),
          sum_eq_card_mul_sampleMean (xCoord r), sum_eq_card_mul_sampleMean (yCoord r)]
        have hx0 : D⁻¹ * (κ * ω ^ 2 * B * ((N : ℝ) * (Vx + μx ^ 2)) * a + κ * ω ^ 2 * B * ((N :
            ℝ) * (Cxy + μx * μy)) * b + -κ * ω * θ 3 * ((N : ℝ) * μx) * (θ 3 * m) + κ * ω * θ 2 *
            ((N : ℝ) * μx) * (-θ 2 * m)) = D⁻¹ * (κ * (N : ℝ) * ω ^ 2 * B * (Vx * a + Cxy * b)) :=
          by dsimp [B, m]; ring
        have hy0 : D⁻¹ * (κ * ω ^ 2 * B * ((N : ℝ) * (Cxy + μx * μy)) * a + κ * ω ^ 2 * B * ((N :
            ℝ) * (Vy + μy ^ 2)) * b + -κ * ω * θ 3 * ((N : ℝ) * μy) * (θ 3 * m) + κ * ω * θ 2 *
            ((N : ℝ) * μy) * (-θ 2 * m)) = D⁻¹ * (κ * (N : ℝ) * ω ^ 2 * B * (Cxy * a + Vy * b)) :=
          by dsimp [B, m]; ring
        ext k; cases flag <;> simp only [↓reduceIte, Bool.false_eq_true] at hdiag hzero ⊢ <;>
          fin_cases k <;> simp only [hB_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
            Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
            Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
          dsimp only [κ, ω, μx, μy, Vx, Vy, Cxy] at hx0 hy0 ⊢ <;> first
            | rw [hx0, hzero, mul_zero, mul_zero] | rw [hy0, hzero, mul_zero, mul_zero]
            | (rw [hx0, hdiag]; exact inv_mul_cancel₀ hD_ne)
            | (rw [hy0, hdiag]; exact inv_mul_cancel₀ hD_ne)
            | (dsimp only [B, m, ω, μx, μy]; simp only [sampleMean_apply]; ring)
    cases flag <;> simpa [Pi.smul_apply, smul_eq_mul] using hinv
  refine ⟨?_, fun hVx ↦ ?_⟩
  · have hJu0 := hJu true Vy (-Cxy) (by dsimp [detV]; ring) (by simp only [↓reduceIte]; ring)
    have hD0 : D⁻¹ * Vy = Vy / ((crbPrefactor σ lam P T N ⟨θ 2, θ 3⟩)⁻¹ * detV) := by
      dsimp only [D]; rw [hpref, inv_mul_eq_div]
    simp only [↓reduceIte] at hJu0; rw [hJu0, crb2DU_def, condSampleVar_def, hD0]
    exact crb_div_condSampleVar_eq hy.ne' hdet.ne'
  · have hJu1 := hJu false (-Cxy) Vx (by dsimp [detV]; ring) (by simp; ring)
    have hD1 : D⁻¹ * Vx = Vx / ((crbPrefactor σ lam P T N ⟨θ 2, θ 3⟩)⁻¹ * (Vy * Vx - Cxy ^ 2))
        := by dsimp only [D]; rw [hpref, inv_mul_eq_div]; congr 2; dsimp [detV]; ring
    simp only [Bool.false_eq_true, ↓reduceIte] at hJu1; rw [hJu1, crb2DV_def, condSampleVar_def,
      sampleCovariance_comm (yCoord r) (xCoord r), hD1]
    exact crb_div_condSampleVar_eq hVx (by dsimp [Vx, Vy, Cxy] at hdet ⊢; linarith [hdet])
/-- Exact `(0, 0)` inverse entry `(fisherMatrix S)⁻¹ 0 0 = crb2DU` for horizontal 2D AoA `u`. -/
theorem inv_fisherMatrix_cscgScoreOp2D_zero_zero {N T : ℕ} {lam σ P : ℝ} {s : Fin T → ℂ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hT : 0 < T) (hP_pos : 0 < P) (hP : (∑ t : Fin T, ‖s t‖ ^ 2) /
    (T : ℝ) = P) {r : Fin N → EuclideanSpace ℝ (Fin 2)} {θ : Fin 4 → ℝ} (hβ : (⟨θ 2, θ 3⟩ : ℂ) ≠
    0) (hcond : 0 < condSampleVar (xCoord r) (yCoord r)) (hy : 0 < sampleVariance (yCoord r)) :
    (fisherMatrix (cscgScoreOp2D lam s hσ r θ))⁻¹ 0 0 = crb2DU σ lam P T ⟨θ 2, θ 3⟩ r :=
  (inv_fisherMatrix_cscgScoreOp2D_diag_entries hσ hlam hT hP_pos hP hβ hcond hy).1
private lemma condSampleVar_swap_pos {N : ℕ} {x y : Fin N → ℝ} (hcond : 0 < condSampleVar y x)
    (hx : 0 < sampleVariance x) : 0 < condSampleVar x y ∧ 0 < sampleVariance y := by
  have hdet := det_sampleVar_pos_of_condSampleVar hcond hx; rw [sampleCovariance_comm y x] at hdet
  have hy : 0 < sampleVariance y := lt_of_le_of_ne (sampleVariance_nonneg y) fun hy0 ↦ by
    rw [← hy0] at hdet; nlinarith [sq_nonneg (sampleCovariance x y)]
  exact ⟨by rw [condSampleVar_def]; exact sub_pos.mpr ((div_lt_iff₀ hy).mpr (by linarith)), hy⟩
/-- Exact `(1, 1)` inverse entry `(fisherMatrix S)⁻¹ 1 1 = crb2DV` for vertical 2D AoA `v`. -/
theorem inv_fisherMatrix_cscgScoreOp2D_one_one {N T : ℕ} {lam σ P : ℝ} {s : Fin T → ℂ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hT : 0 < T) (hP_pos : 0 < P) (hP : (∑ t : Fin T, ‖s t‖ ^ 2) /
    (T : ℝ) = P) {r : Fin N → EuclideanSpace ℝ (Fin 2)} {θ : Fin 4 → ℝ} (hβ : (⟨θ 2, θ 3⟩ : ℂ) ≠
    0) (hcond : 0 < condSampleVar (yCoord r) (xCoord r)) (hx : 0 < sampleVariance (xCoord r)) :
    (fisherMatrix (cscgScoreOp2D lam s hσ r θ))⁻¹ 1 1 = crb2DV σ lam P T ⟨θ 2, θ 3⟩ r := by
  rcases condSampleVar_swap_pos hcond hx with ⟨hcond_xy, hy⟩
  exact (inv_fisherMatrix_cscgScoreOp2D_diag_entries hσ hlam hT hP_pos hP hβ hcond_xy hy).2 hx.ne'
private lemma cramerRao_firstOrder_coord {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : (ι → ℝ) → Measure Ω} {θ : ι → ℝ} {S : (ι → ℝ) →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) (hPos : (fisherMatrix S).PosDef) (i : ι) {T : Ω → ℝ}
    (hT_meas : Measurable T) (hT_lp : ∀ᶠ η in 𝓝 θ, MemLp T 2 (P η)) (hT_cont : ContinuousAt
    (fun η ↦ ∫ ω, T ω ^ 2 ∂(P η)) θ) (hmean : ∫ ω, T ω ∂(P θ) = θ i) (hfderiv : HasFDerivAt
    (fun η ↦ ∫ ω, T ω ∂(P η)) (.proj (R := ℝ) i) θ) {B : ℝ} (hB : (fisherMatrix S)⁻¹ i i = B) :
    B ≤ ∫ ω, (T ω - θ i) ^ 2 ∂(P θ) := by
  rw [← hB]; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, hmean] using
    hP.cramerRao_unbiased (κ := Unit) hPos (T := fun ω _ ↦ T ω) (fun _ ↦ hT_meas) (fun _ ↦ hT_lp)
      (fun _ ↦ hT_cont) (g := fun η _ ↦ ∫ ω, T ω ∂(P η)) (G := fun _ ↦ .proj (R := ℝ) i)
      (fun _ ↦ hfderiv) (fun _ ↦ EventuallyEq.rfl) (fun _ ↦ 1)
/-- 1D spatial-AoA Cramér–Rao MSE bound under first-order local unbiasedness. -/
theorem cramerRao_aoa1D {N T : ℕ} {lam σ P : ℝ} {s : Fin T → ℂ} {x : Fin N → ℝ} {u : ℝ} {β : ℂ}
    {uHat : Matrix (Fin N) (Fin T) ℂ → ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hT : 0 < T) (hP_pos : 0 <
    P) (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) = P) (hβ : β ≠ 0) (hx : 0 < sampleVariance x)
    (huHat_meas : Measurable uHat) (huHat_lp : ∀ᶠ η in 𝓝 (![u, β.re, β.im] : Fin 3 → ℝ), MemLp
    uHat 2 (cscgSnapshotMeasure1D lam s σ x η)) (huHat_cont : ContinuousAt (fun η ↦ ∫ Y, uHat Y ^ 2
    ∂(cscgSnapshotMeasure1D lam s σ x η)) ![u, β.re, β.im]) (huHat_mean : ∫ Y, uHat Y
    ∂(cscgSnapshotMeasure (losChannel1D lam β x u) s σ) = u) (huHat_fderiv : HasFDerivAt (fun η ↦
    ∫ Y, uHat Y ∂(cscgSnapshotMeasure1D lam s σ x η)) (.proj (R := ℝ) 0) ![u, β.re, β.im]) :
    crb1D σ lam P T β x ≤ ∫ Y, (uHat Y - u) ^ 2 ∂(cscgSnapshotMeasure (losChannel1D lam β x u) s σ)
    := by
  simpa [cscgSnapshotMeasure1D_mk] using cramerRao_firstOrder_coord
    (hasLinearScoreOpAt_cscgSnapshotMeasure1D lam s hσ x ![u, β.re, β.im])
    (posDef_fisherMatrix_cscgScoreOp1D hσ hlam hT hP_pos hP (by simpa using hβ) hx) 0 huHat_meas
    huHat_lp huHat_cont (by simpa using huHat_mean) huHat_fderiv (by
      simpa using inv_fisherMatrix_cscgScoreOp1D_zero_zero hσ hlam hT hP_pos hP
        (θ := ![u, β.re, β.im]) (by simpa using hβ) hx)
/-- 2D horizontal AoA Cramér–Rao MSE bound (`crb2DU`) under first-order local unbiasedness. -/
theorem cramerRao_aoa2D_u {N T : ℕ} {lam σ P : ℝ} {s : Fin T → ℂ} {r : Fin N → EuclideanSpace ℝ
    (Fin 2)} {u v : ℝ} {β : ℂ} {uHat : Matrix (Fin N) (Fin T) ℂ → ℝ} (hσ : 0 < σ) (hlam : 0 <
    lam) (hT : 0 < T) (hP_pos : 0 < P) (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) = P) (hβ : β ≠ 0)
    (hcond : 0 < condSampleVar (xCoord r) (yCoord r)) (hy : 0 < sampleVariance (yCoord r))
    (huHat_meas : Measurable uHat) (huHat_lp : ∀ᶠ η in 𝓝 (![u, v, β.re, β.im] : Fin 4 → ℝ), MemLp
    uHat 2 (cscgSnapshotMeasure2D lam s σ r η)) (huHat_cont : ContinuousAt (fun η ↦ ∫ Y, uHat Y ^ 2
    ∂(cscgSnapshotMeasure2D lam s σ r η)) ![u, v, β.re, β.im]) (huHat_mean : ∫ Y, uHat Y
    ∂(cscgSnapshotMeasure (losChannel2D lam β r ![u, v]) s σ) = u) (huHat_fderiv : HasFDerivAt
    (fun η ↦ ∫ Y, uHat Y ∂(cscgSnapshotMeasure2D lam s σ r η)) (.proj (R := ℝ) 0)
    ![u, v, β.re, β.im]) : crb2DU σ lam P T β r ≤ ∫ Y, (uHat Y - u) ^ 2 ∂(cscgSnapshotMeasure
    (losChannel2D lam β r ![u, v]) s σ) := by
  simpa [cscgSnapshotMeasure2D_mk] using cramerRao_firstOrder_coord
    (hasLinearScoreOpAt_cscgSnapshotMeasure2D lam s hσ r ![u, v, β.re, β.im])
    (posDef_fisherMatrix_cscgScoreOp2D hσ hlam hT hP_pos hP (by simpa using hβ) hcond hy) 0
    huHat_meas huHat_lp huHat_cont (by simpa using huHat_mean) huHat_fderiv (by
      simpa using inv_fisherMatrix_cscgScoreOp2D_zero_zero hσ hlam hT hP_pos hP
        (θ := ![u, v, β.re, β.im]) (by simpa using hβ) hcond hy)
/-- 2D vertical AoA Cramér–Rao MSE bound (`crb2DV`) under first-order local unbiasedness. -/
theorem cramerRao_aoa2D_v {N T : ℕ} {lam σ P : ℝ} {s : Fin T → ℂ} {r : Fin N → EuclideanSpace ℝ
    (Fin 2)} {u v : ℝ} {β : ℂ} {vHat : Matrix (Fin N) (Fin T) ℂ → ℝ} (hσ : 0 < σ) (hlam : 0 <
    lam) (hT : 0 < T) (hP_pos : 0 < P) (hP : (∑ t : Fin T, ‖s t‖ ^ 2) / (T : ℝ) = P) (hβ : β ≠ 0)
    (hcond : 0 < condSampleVar (yCoord r) (xCoord r)) (hx : 0 < sampleVariance (xCoord r))
    (hvHat_meas : Measurable vHat) (hvHat_lp : ∀ᶠ η in 𝓝 (![u, v, β.re, β.im] : Fin 4 → ℝ), MemLp
    vHat 2 (cscgSnapshotMeasure2D lam s σ r η)) (hvHat_cont : ContinuousAt (fun η ↦ ∫ Y, vHat Y ^ 2
    ∂(cscgSnapshotMeasure2D lam s σ r η)) ![u, v, β.re, β.im]) (hvHat_mean : ∫ Y, vHat Y
    ∂(cscgSnapshotMeasure (losChannel2D lam β r ![u, v]) s σ) = v) (hvHat_fderiv : HasFDerivAt
    (fun η ↦ ∫ Y, vHat Y ∂(cscgSnapshotMeasure2D lam s σ r η)) (.proj (R := ℝ) 1)
    ![u, v, β.re, β.im]) : crb2DV σ lam P T β r ≤ ∫ Y, (vHat Y - v) ^ 2 ∂(cscgSnapshotMeasure
    (losChannel2D lam β r ![u, v]) s σ) := by
  rcases condSampleVar_swap_pos hcond hx with ⟨hcond_xy, hy⟩; simpa [cscgSnapshotMeasure2D_mk]
    using cramerRao_firstOrder_coord (hasLinearScoreOpAt_cscgSnapshotMeasure2D lam s hσ r ![u, v,
      β.re, β.im]) (posDef_fisherMatrix_cscgScoreOp2D hσ hlam hT hP_pos hP (by simpa using hβ)
      hcond_xy hy) 1 hvHat_meas hvHat_lp hvHat_cont (by simpa using hvHat_mean) hvHat_fderiv (by
      simpa using inv_fisherMatrix_cscgScoreOp2D_one_one hσ hlam hT hP_pos hP
        (θ := ![u, v, β.re, β.im]) (by simpa using hβ) hcond hx)

/-! ### Intended-Domain Cramér–Rao Attainment and Joint Non-Vacuity Witness -/
/-- Intended-domain CRB attainment on a non-degenerate 2-antenna 1D array (`N = 2, T = 1`,
`x = ![0, 1]`, `lam = 2`, `σ = 1`, `P = 1`, `s = ![1]`, `β = 1`, `u = 0`). -/
theorem exists_aoa1D_estimator_attaining_crb1D :
    ∃ (lam σ P : ℝ) (s : Fin 1 → ℂ) (x : Fin 2 → ℝ) (u : ℝ) (β : ℂ) (uHat : Matrix (Fin 2)
      (Fin 1) ℂ → ℝ), 0 < σ ∧ 0 < lam ∧ 0 < P ∧ (∑ t : Fin 1, ‖s t‖ ^ 2) / ((1 : ℕ) : ℝ) = P ∧
      β ≠ 0 ∧ 0 < sampleVariance x ∧ Measurable uHat ∧ (∀ᶠ η in 𝓝 (![u, β.re, β.im] : Fin 3 → ℝ),
      MemLp uHat 2 (cscgSnapshotMeasure1D lam s σ x η)) ∧ ContinuousAt (fun η ↦ ∫ Y, uHat Y ^ 2
      ∂(cscgSnapshotMeasure1D lam s σ x η)) ![u, β.re, β.im] ∧ ∫ Y, uHat Y ∂(cscgSnapshotMeasure
      (losChannel1D lam β x u) s σ) = u ∧ HasFDerivAt (fun η ↦ ∫ Y, uHat Y ∂(cscgSnapshotMeasure1D
      lam s σ x η)) (.proj (R := ℝ) 0) ![u, β.re, β.im] ∧ ∫ Y, (uHat Y - u) ^ 2
      ∂(cscgSnapshotMeasure (losChannel1D lam β x u) s σ) = crb1D σ lam P 1 β x := by
  let x : Fin 2 → ℝ := ![0, 1]; let s : Fin 1 → ℂ := ![1]; let e := complexMatrixMeasurableEquiv 2 1
  let p₁ : Fin 2 × Fin 1 × Bool := (1, 0, true); let p₀ : Fin 2 × Fin 1 × Bool := (0, 0, true)
  let w : EuclideanSpace ℝ (Fin 2 × Fin 1 × Bool) := Real.pi⁻¹ • (EuclideanSpace.single p₁ 1 -
    EuclideanSpace.single p₀ 1); let L := innerSL ℝ w; let uHat : Matrix (Fin 2) (Fin 1) ℂ → ℝ :=
    fun Y ↦ L ((complexMatrixCLE 2 1).symm Y)
  have huHat_meas : Measurable uHat :=
    L.continuous.measurable.comp (complexMatrixCLE 2 1).symm.continuous.measurable
  have hL_eval (z : EuclideanSpace ℝ (Fin 2 × Fin 1 × Bool)) : L z = Real.pi⁻¹ * (z p₁ - z p₀) := by
    simp only [L, w, innerSL_apply_apply, inner_smul_left, inner_sub_left,
      EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]; rfl
  have hx_var : sampleVariance x = 1 / 4 := by
    rw [sampleVariance_eq_mean_sq_sub_sq, sampleMean_apply]; simp [x, Fin.sum_univ_two]; norm_num
  let μg : (Fin 3 → ℝ) → Measure (EuclideanSpace ℝ (Fin 2 × Fin 1 × Bool)) := fun η ↦
    multivariateGaussian (cscgMean1D 2 s x η) ((((1 : ℝ) / Real.sqrt 2) ^ 2) • 1)
  have huL : uHat ∘ e = L := by ext y; simp [uHat, e]
  have hmem_all (η : Fin 3 → ℝ) : MemLp uHat 2 (cscgSnapshotMeasure1D 2 s 1 x η) := by
    rw [cscgSnapshotMeasure1D_def]; exact (memLp_map_measure_iff huHat_meas.aestronglyMeasurable
      e.measurable.aemeasurable).mpr (huL.symm ▸ L.comp_memLp' IsGaussian.memLp_two_id)
  have hm_L (η : Fin 3 → ℝ) : ∫ Y, uHat Y ∂(cscgSnapshotMeasure1D 2 s 1 x η) = L (cscgMean1D 2 s x
      η) := by
    rw [cscgSnapshotMeasure1D_def, integral_map (μ := μg η) e.measurable.aemeasurable
      huHat_meas.aestronglyMeasurable, show (fun y ↦ uHat (e y)) = fun y ↦ L y from huL]
    exact (L.integral_comp_comm ((IsGaussian.memLp_two_id (μ := μg η)).integrable
      one_le_two)).trans (congrArg L integral_id_multivariateGaussian)
  have hvar_eq (η : Fin 3 → ℝ) : ∫ Y, (uHat Y - ∫ Z, uHat Z ∂(cscgSnapshotMeasure1D 2 s 1 x η)) ^ 2
      ∂(cscgSnapshotMeasure1D 2 s 1 x η) = Real.pi⁻¹ ^ 2 := by
    set m := cscgMean1D 2 s x η; rw [hm_L η, cscgSnapshotMeasure1D_def, integral_map (μ := μg η)
      e.measurable.aemeasurable ((huHat_meas.sub_const (L m)).pow_const 2).aestronglyMeasurable]
    have hcb := covarianceBilin_apply (μ := μg η) (IsGaussian.memLp_two_id (μ := μg η)) w w
    rw [covarianceBilin_multivariateGaussian (Matrix.PosDef.one.posSemidef.smul (sq_nonneg _)),
      show (∫ z, id z ∂μg η) = m from integral_id_multivariateGaussian] at hcb
    simp_rw [show ∀ y, (uHat (e y) - L m) ^ 2 = ⟪w, y - m⟫_ℝ * ⟪w, y - m⟫_ℝ from fun y ↦ by
      rw [show uHat (e y) = L y by simp [uHat, e], ← L.map_sub, ← sq]; rfl]
    rw [← hcb, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      show ((1 : ℝ) / Real.sqrt 2) ^ 2 = (2⁻¹ : ℝ) by norm_num,
      show w.ofLp ⬝ᵥ w.ofLp = 2 * Real.pi⁻¹ ^ 2 by
        rw [← star_trivial w.ofLp, ← EuclideanSpace.inner_eq_star_dotProduct, ← innerSL_apply_apply]
        change L w = _; rw [hL_eval]; simp [w, show p₁ ≠ p₀ by decide, show p₀ ≠ p₁ by decide]
        ring]; ring
  let θ₀ : Fin 3 → ℝ := ![0, (1 : ℂ).re, (1 : ℂ).im]
  have hmk₀ := cscgSnapshotMeasure1D_mk 2 s 1 x 0 1
  have hm0 : ∫ Y, uHat Y ∂(cscgSnapshotMeasure1D 2 s 1 x θ₀) = 0 := by
    rw [hm_L θ₀, hL_eval]; simp [p₁, p₀, θ₀, x, s, losChannel1D_apply, steeringVec1D_apply]
  refine ⟨2, 1, 1, s, x, 0, 1, uHat, zero_lt_one, zero_lt_two, zero_lt_one, by simp [s],
    one_ne_zero, by rw [hx_var]; norm_num, huHat_meas, Eventually.of_forall hmem_all, ?_,
    by rwa [← hmk₀], ?_, ?_⟩
  · have hsq : (fun η : Fin 3 → ℝ ↦ ∫ Y, uHat Y ^ 2 ∂(cscgSnapshotMeasure1D 2 s 1 x η)) = fun η ↦
        Real.pi⁻¹ ^ 2 + (L (cscgMean1D 2 s x η)) ^ 2 := by
      ext η; set μ := cscgSnapshotMeasure1D 2 s 1 x η; set c := ∫ Z, uHat Z ∂μ
      have : IsProbabilityMeasure μ := by
        rw [show μ = cscgSnapshotMeasure _ s 1 from cscgSnapshotMeasure1D_apply ..]; infer_instance
      have hu2 := (hmem_all η).integrable_sq; have hv := hvar_eq η
      have hu1 := ((hmem_all η).integrable one_le_two).const_mul (2 * c)
      have hsplit : ∫ Y, ((uHat Y ^ 2 - 2 * c * uHat Y) + c ^ 2) ∂μ =
          (∫ Y, (uHat Y ^ 2 - 2 * c * uHat Y) ∂μ) + ∫ _, c ^ 2 ∂μ :=
        integral_add (hu2.sub hu1) (integrable_const _)
      rw [show (fun Y ↦ (uHat Y - c) ^ 2) = fun Y ↦ (uHat Y ^ 2 - 2 * c * uHat Y) + c ^ 2 by
          ext Y; ring, hsplit, integral_sub hu2 hu1, integral_const_mul (2 * c) uHat,
        integral_const, probReal_univ, one_smul] at hv
      rw [← hm_L η]; linarith [hv]
    rw [hsq]; exact continuousAt_const.add
      ((L.continuous.continuousAt.comp (hasFDerivAt_cscgMean1D 2 s x θ₀).continuousAt).pow 2)
  · rw [funext hm_L]; exact (L.hasFDerivAt.comp θ₀ (hasFDerivAt_cscgMean1D 2 s x θ₀)).congr_fderiv
      (by ext v; change L (cscgMeanDeriv1D 2 s x θ₀ v) = v 0; rw [hL_eval]; simp [p₁, p₀, θ₀, x, s,
        steeringVec1D_apply])
  · have hv0 := hvar_eq θ₀; rw [hm0, hmk₀] at hv0; rw [hv0, crb1D_def, crbPrefactor_def, hx_var]
    simp only [norm_one, one_pow, Nat.cast_one, Nat.cast_ofNat]; field_simp [Real.pi_ne_zero]; ring
private lemma linearEstimator_cscg2D_facts (s : Fin 1 → ℂ)
    (r : Fin 4 → EuclideanSpace ℝ (Fin 2)) (p₁ p₀ : Fin 4 × Fin 1 × Bool) (hne : p₁ ≠ p₀) :
    let w : EuclideanSpace ℝ (Fin 4 × Fin 1 × Bool) :=
      (2 * Real.pi)⁻¹ • (EuclideanSpace.single p₁ 1 - EuclideanSpace.single p₀ 1)
    let L := innerSL ℝ w
    let est : Matrix (Fin 4) (Fin 1) ℂ → ℝ := fun Y ↦ L ((complexMatrixCLE 4 1).symm Y)
    Measurable est ∧
      (∀ η : Fin 4 → ℝ, MemLp est 2 (cscgSnapshotMeasure2D 2 s 1 r η)) ∧
      (∀ η : Fin 4 → ℝ, ∫ Y, est Y ∂(cscgSnapshotMeasure2D 2 s 1 r η) =
        L (cscgMean2D 2 s r η)) ∧
      (∀ θ₀ : Fin 4 → ℝ, ContinuousAt
        (fun η ↦ ∫ Y, est Y ^ 2 ∂(cscgSnapshotMeasure2D 2 s 1 r η)) θ₀) ∧
      (∀ η : Fin 4 → ℝ, ∫ Y, (est Y - L (cscgMean2D 2 s r η)) ^ 2
        ∂(cscgSnapshotMeasure2D 2 s 1 r η) = (4 * Real.pi ^ 2)⁻¹) := by
  intro w L est; let e := complexMatrixMeasurableEquiv 4 1
  have hest_meas : Measurable est :=
    L.continuous.measurable.comp (complexMatrixCLE 4 1).symm.continuous.measurable
  have hL_eval (z : EuclideanSpace ℝ (Fin 4 × Fin 1 × Bool)) :
      L z = (2 * Real.pi)⁻¹ * (z p₁ - z p₀) := by
    simp only [L, w, innerSL_apply_apply, inner_smul_left, inner_sub_left,
      EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]; rfl
  let μg : (Fin 4 → ℝ) → Measure (EuclideanSpace ℝ (Fin 4 × Fin 1 × Bool)) := fun η ↦
    multivariateGaussian (cscgMean2D 2 s r η) ((((1 : ℝ) / Real.sqrt 2) ^ 2) • 1)
  have hestL : est ∘ e = L := by ext y; simp [est, e]
  have hmem_all (η : Fin 4 → ℝ) : MemLp est 2 (cscgSnapshotMeasure2D 2 s 1 r η) := by
    rw [cscgSnapshotMeasure2D_def]; exact (memLp_map_measure_iff hest_meas.aestronglyMeasurable
      e.measurable.aemeasurable).mpr (hestL.symm ▸ L.comp_memLp' IsGaussian.memLp_two_id)
  have hm_L (η : Fin 4 → ℝ) : ∫ Y, est Y ∂(cscgSnapshotMeasure2D 2 s 1 r η) =
      L (cscgMean2D 2 s r η) := by
    rw [cscgSnapshotMeasure2D_def, integral_map (μ := μg η) e.measurable.aemeasurable
      hest_meas.aestronglyMeasurable, show (fun y ↦ est (e y)) = fun y ↦ L y from hestL]
    exact (L.integral_comp_comm ((IsGaussian.memLp_two_id (μ := μg η)).integrable
      one_le_two)).trans (congrArg L integral_id_multivariateGaussian)
  have hvar_eq (η : Fin 4 → ℝ) : ∫ Y, (est Y - L (cscgMean2D 2 s r η)) ^ 2
      ∂(cscgSnapshotMeasure2D 2 s 1 r η) = (4 * Real.pi ^ 2)⁻¹ := by
    set m := cscgMean2D 2 s r η; rw [cscgSnapshotMeasure2D_def, integral_map (μ := μg η)
      e.measurable.aemeasurable ((hest_meas.sub_const (L m)).pow_const 2).aestronglyMeasurable]
    have hcb := covarianceBilin_apply (μ := μg η) (IsGaussian.memLp_two_id (μ := μg η)) w w
    rw [covarianceBilin_multivariateGaussian (Matrix.PosDef.one.posSemidef.smul (sq_nonneg _)),
      show (∫ z, id z ∂μg η) = m from integral_id_multivariateGaussian] at hcb
    simp_rw [show ∀ y, (est (e y) - L m) ^ 2 = ⟪w, y - m⟫_ℝ * ⟪w, y - m⟫_ℝ from fun y ↦ by
      rw [show est (e y) = L y by simp [est, e], ← L.map_sub, ← sq]; rfl]
    rw [← hcb, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      show ((1 : ℝ) / Real.sqrt 2) ^ 2 = (2⁻¹ : ℝ) by norm_num,
      show w.ofLp ⬝ᵥ w.ofLp = 2 * (2 * Real.pi)⁻¹ ^ 2 by
        rw [← star_trivial w.ofLp, ← EuclideanSpace.inner_eq_star_dotProduct, ← innerSL_apply_apply]
        change L w = _; rw [hL_eval]; simp [w, hne, hne.symm]; ring]
    ring
  refine ⟨hest_meas, hmem_all, hm_L, fun θ₀ ↦ ?_, hvar_eq⟩
  have hsq : (fun η : Fin 4 → ℝ ↦ ∫ Y, est Y ^ 2 ∂(cscgSnapshotMeasure2D 2 s 1 r η)) = fun η ↦
      (4 * Real.pi ^ 2)⁻¹ + (L (cscgMean2D 2 s r η)) ^ 2 := by
    ext η; set μ := cscgSnapshotMeasure2D 2 s 1 r η; set c := L (cscgMean2D 2 s r η)
    have : IsProbabilityMeasure μ := by
      rw [show μ = cscgSnapshotMeasure _ s 1 from cscgSnapshotMeasure2D_apply ..]; infer_instance
    have hu2 := (hmem_all η).integrable_sq; have hv := hvar_eq η
    have hu1 := ((hmem_all η).integrable one_le_two).const_mul (2 * c)
    have hsplit : ∫ Y, ((est Y ^ 2 - 2 * c * est Y) + c ^ 2) ∂μ =
        (∫ Y, (est Y ^ 2 - 2 * c * est Y) ∂μ) + ∫ _, c ^ 2 ∂μ :=
      integral_add (hu2.sub hu1) (integrable_const _)
    rw [show (fun Y ↦ (est Y - c) ^ 2) = fun Y ↦ (est Y ^ 2 - 2 * c * est Y) + c ^ 2 by
        ext Y; ring, hsplit, integral_sub hu2 hu1, integral_const_mul (2 * c) est,
      integral_const, probReal_univ, one_smul, hm_L η] at hv
    linarith [hv]
  rw [hsq]; exact continuousAt_const.add
    ((L.continuous.continuousAt.comp (hasFDerivAt_cscgMean2D 2 s r θ₀).continuousAt).pow 2)
/-- Intended-domain 2D CRB attainment on a 4-antenna symmetric circular array (`N = 4, T = 1`,
`r = circularGroupPoint 1 0`, `lam = 2`, `σ = 1`, `P = 1`, `s = ![1]`, `β = 1`, `u = v = 0`). -/
theorem exists_aoa2D_estimator_attaining_crb2D :
    ∃ (lam σ P : ℝ) (s : Fin 1 → ℂ) (r : Fin 4 → EuclideanSpace ℝ (Fin 2)) (u v : ℝ) (β : ℂ)
      (uHat vHat : Matrix (Fin 4) (Fin 1) ℂ → ℝ),
      0 < σ ∧ 0 < lam ∧ 0 < P ∧ (∑ t : Fin 1, ‖s t‖ ^ 2) / ((1 : ℕ) : ℝ) = P ∧ β ≠ 0 ∧
      0 < condSampleVar (xCoord r) (yCoord r) ∧ 0 < sampleVariance (yCoord r) ∧
      0 < condSampleVar (yCoord r) (xCoord r) ∧ 0 < sampleVariance (xCoord r) ∧
      Measurable uHat ∧ (∀ᶠ η in 𝓝 (![u, v, β.re, β.im] : Fin 4 → ℝ),
        MemLp uHat 2 (cscgSnapshotMeasure2D lam s σ r η)) ∧
      ContinuousAt (fun η ↦ ∫ Y, uHat Y ^ 2 ∂(cscgSnapshotMeasure2D lam s σ r η))
        ![u, v, β.re, β.im] ∧
      ∫ Y, uHat Y ∂(cscgSnapshotMeasure (losChannel2D lam β r ![u, v]) s σ) = u ∧
      HasFDerivAt (fun η ↦ ∫ Y, uHat Y ∂(cscgSnapshotMeasure2D lam s σ r η)) (.proj (R := ℝ) 0)
        ![u, v, β.re, β.im] ∧
      Measurable vHat ∧ (∀ᶠ η in 𝓝 (![u, v, β.re, β.im] : Fin 4 → ℝ),
        MemLp vHat 2 (cscgSnapshotMeasure2D lam s σ r η)) ∧
      ContinuousAt (fun η ↦ ∫ Y, vHat Y ^ 2 ∂(cscgSnapshotMeasure2D lam s σ r η))
        ![u, v, β.re, β.im] ∧
      ∫ Y, vHat Y ∂(cscgSnapshotMeasure (losChannel2D lam β r ![u, v]) s σ) = v ∧
      HasFDerivAt (fun η ↦ ∫ Y, vHat Y ∂(cscgSnapshotMeasure2D lam s σ r η)) (.proj (R := ℝ) 1)
        ![u, v, β.re, β.im] ∧
      ∫ Y, (uHat Y - u) ^ 2 ∂(cscgSnapshotMeasure (losChannel2D lam β r ![u, v]) s σ) =
        crb2DU σ lam P 1 β r ∧
      ∫ Y, (vHat Y - v) ^ 2 ∂(cscgSnapshotMeasure (losChannel2D lam β r ![u, v]) s σ) =
        crb2DV σ lam P 1 β r := by
  let s : Fin 1 → ℂ := ![1]; let r : Fin 4 → EuclideanSpace ℝ (Fin 2) := circularGroupPoint 1 0
  let p0 : Fin 4 × Fin 1 × Bool := (0, 0, true); let p2 : Fin 4 × Fin 1 × Bool := (2, 0, true)
  let p1 : Fin 4 × Fin 1 × Bool := (1, 0, true); let p3 : Fin 4 × Fin 1 × Bool := (3, 0, true)
  let wu : EuclideanSpace ℝ (Fin 4 × Fin 1 × Bool) :=
    (2 * Real.pi)⁻¹ • (EuclideanSpace.single p0 1 - EuclideanSpace.single p2 1)
  let wv : EuclideanSpace ℝ (Fin 4 × Fin 1 × Bool) :=
    (2 * Real.pi)⁻¹ • (EuclideanSpace.single p1 1 - EuclideanSpace.single p3 1)
  let Lu := innerSL ℝ wu; let Lv := innerSL ℝ wv
  let uHat : Matrix (Fin 4) (Fin 1) ℂ → ℝ := fun Y ↦ Lu ((complexMatrixCLE 4 1).symm Y)
  let vHat : Matrix (Fin 4) (Fin 1) ℂ → ℝ := fun Y ↦ Lv ((complexMatrixCLE 4 1).symm Y)
  obtain ⟨hu_meas, hu_mem, hu_m, hu_cont, hu_var⟩ :=
    linearEstimator_cscg2D_facts s r p0 p2 (by decide)
  obtain ⟨hv_meas, hv_mem, hv_m, hv_cont, hv_var⟩ :=
    linearEstimator_cscg2D_facts s r p1 p3 (by decide)
  have hr0 : xCoord r = ![1, 0, -1, 0] := by
    ext n; rw [xCoord_apply]; fin_cases n
    · simp [r]
    · simp [r]
    · simpa [r] using (circularGroupPoint_two 1 0).1
    · simpa [r] using (circularGroupPoint_three 1 0).1
  have hr1 : yCoord r = ![0, 1, 0, -1] := by
    ext n; rw [yCoord_apply]; fin_cases n
    · simp [r]
    · simp [r]
    · simpa [r] using (circularGroupPoint_two 1 0).2
    · simpa [r] using (circularGroupPoint_three 1 0).2
  have hmx : sampleMean (xCoord r) = 0 := by rw [hr0, sampleMean_apply]; simp [Fin.sum_univ_four]
  have hmy : sampleMean (yCoord r) = 0 := by rw [hr1, sampleMean_apply]; simp [Fin.sum_univ_four]
  have hvx : sampleVariance (xCoord r) = 1 / 2 := by
    rw [sampleVariance_eq_mean_sq_sub_sq, hmx, hr0]; simp [Fin.sum_univ_four]; norm_num
  have hvy : sampleVariance (yCoord r) = 1 / 2 := by
    rw [sampleVariance_eq_mean_sq_sub_sq, hmy, hr1]; simp [Fin.sum_univ_four]; norm_num
  have hcov : sampleCovariance (xCoord r) (yCoord r) = 0 := by
    rw [sampleCovariance_eq_mean_mul_sub_mul, hmx, hmy, hr0, hr1]; simp [Fin.sum_univ_four]
  have hcond_xy : condSampleVar (xCoord r) (yCoord r) = 1 / 2 := by
    rw [condSampleVar_def, hvx, hcov]; norm_num
  have hcond_yx : condSampleVar (yCoord r) (xCoord r) = 1 / 2 := by
    rw [condSampleVar_def, hvy, sampleCovariance_comm, hcov]; norm_num
  have hLu_eval (z : EuclideanSpace ℝ (Fin 4 × Fin 1 × Bool)) :
      Lu z = (2 * Real.pi)⁻¹ * (z p0 - z p2) := by
    simp only [Lu, wu, innerSL_apply_apply, inner_smul_left, inner_sub_left,
      EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]; rfl
  have hLv_eval (z : EuclideanSpace ℝ (Fin 4 × Fin 1 × Bool)) :
      Lv z = (2 * Real.pi)⁻¹ * (z p1 - z p3) := by
    simp only [Lv, wv, innerSL_apply_apply, inner_smul_left, inner_sub_left,
      EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]; rfl
  let θ₀ : Fin 4 → ℝ := ![0, 0, (1 : ℂ).re, (1 : ℂ).im]
  have hmk₀ := cscgSnapshotMeasure2D_mk 2 s 1 r 0 0 1
  have hLu0 : Lu (cscgMean2D 2 s r θ₀) = 0 := by
    rw [hLu_eval]; simp [p0, p2, θ₀, s]
  have hLv0 : Lv (cscgMean2D 2 s r θ₀) = 0 := by
    rw [hLv_eval]; simp [p1, p3, θ₀, s]
  refine ⟨2, 1, 1, s, r, 0, 0, 1, uHat, vHat, zero_lt_one, zero_lt_two, zero_lt_one, by simp [s],
    one_ne_zero, by rw [hcond_xy]; norm_num, by rw [hvy]; norm_num, by rw [hcond_yx]; norm_num,
    by rw [hvx]; norm_num, hu_meas, Eventually.of_forall hu_mem, hu_cont θ₀,
    by rw [← hmk₀, hu_m θ₀, hLu0], ?_, hv_meas, Eventually.of_forall hv_mem, hv_cont θ₀,
    by rw [← hmk₀, hv_m θ₀, hLv0], ?_, ?_, ?_⟩
  · rw [funext hu_m]; exact (Lu.hasFDerivAt.comp θ₀ (hasFDerivAt_cscgMean2D 2 s r θ₀)).congr_fderiv
      (by ext dz; change Lu (cscgMeanDeriv2D 2 s r θ₀ dz) = dz 0; rw [hLu_eval]
          simp only [cscgMeanDeriv2D_apply, p0, p2, θ₀, s, steeringVec2D_apply,
            propDistDiff2D_apply]
          change (2 * Real.pi)⁻¹ * (((_ : ℂ) * _ * _).im - ((_ : ℂ) * _ * _).im) = dz 0
          rw [← xCoord_apply r 0, ← yCoord_apply r 0, ← xCoord_apply r 2, ← yCoord_apply r 2,
            hr0, hr1]
          simp; field_simp [Real.pi_ne_zero]; ring)
  · rw [funext hv_m]; exact (Lv.hasFDerivAt.comp θ₀ (hasFDerivAt_cscgMean2D 2 s r θ₀)).congr_fderiv
      (by ext dz; change Lv (cscgMeanDeriv2D 2 s r θ₀ dz) = dz 1; rw [hLv_eval]
          simp only [cscgMeanDeriv2D_apply, p1, p3, θ₀, s, steeringVec2D_apply,
            propDistDiff2D_apply]
          change (2 * Real.pi)⁻¹ * (((_ : ℂ) * _ * _).im - ((_ : ℂ) * _ * _).im) = dz 1
          rw [← xCoord_apply r 1, ← yCoord_apply r 1, ← xCoord_apply r 3, ← yCoord_apply r 3,
            hr0, hr1]
          simp; field_simp [Real.pi_ne_zero]; ring)
  · have hv0 := hu_var θ₀; rw [hLu0, hmk₀] at hv0
    rw [hv0, crb2DU_def, crbPrefactor_def, hcond_xy]
    simp only [norm_one, one_pow, Nat.cast_one, Nat.cast_ofNat]; ring
  · have hv1 := hv_var θ₀; rw [hLv0, hmk₀] at hv1
    rw [hv1, crb2DV_def, crbPrefactor_def, hcond_yx]
    simp only [norm_one, one_pow, Nat.cast_one, Nat.cast_ofNat]; ring
end Papers.arxiv_2405_01215
