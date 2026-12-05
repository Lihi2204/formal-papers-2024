module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Covington, Nan Chen, Stephen
   Wiggins, Evelyn Lunasin, "Probabilistic Eddy Identification with Uncertainty Quantification",
   arXiv:2405.12342, https://arxiv.org/abs/2405.12342. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2405_12342.OkuboWeiss

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Periodic Fourier Stochastic Ocean Model, Vorticity Reconstruction, and Ornstein–Uhlenbeck Modes

This module formalizes the periodic planar Fourier stochastic ocean model, spectral stream-function
and velocity/vorticity reconstructions, stationary complex Ornstein–Uhlenbeck (OU) equilibrium
statistics, and exact parameter calibration on `EuclideanSpace ℝ (Fin 2)` inside
`Papers.arxiv_2405_12342`.

## Main declarations

* `Papers.arxiv_2405_12342.fourierBasisMode`,
  `Papers.arxiv_2405_12342.fourierBasisMode_periodic`,
  `Papers.arxiv_2405_12342.norm_fourierBasisMode`,
  `Papers.arxiv_2405_12342.fourierBasisMode_neg`
* `Papers.arxiv_2405_12342.IsHermitianSpectrum`, `Papers.arxiv_2405_12342.spectralStreamFin`,
  `Papers.arxiv_2405_12342.spectralStreamTsum`,
  `Papers.arxiv_2405_12342.im_spectralStreamFin_eq_zero`,
  `Papers.arxiv_2405_12342.im_spectralStreamTsum_eq_zero`,
  `Papers.arxiv_2405_12342.fourierModeBox`, `Papers.arxiv_2405_12342.neg_mem_fourierModeBox`,
  `Papers.arxiv_2405_12342.card_fourierModeBox`,
  `Papers.arxiv_2405_12342.card_fourierModeBox_eleven`
* `Papers.arxiv_2405_12342.spectralEigenvectorU`,
  `Papers.arxiv_2405_12342.spectralEigenvectorV`,
  `Papers.arxiv_2405_12342.spectralEigenvector_orthogonality`,
  `Papers.arxiv_2405_12342.spectralVelFin`, `Papers.arxiv_2405_12342.contDiff_spectralVelFin`,
  `Papers.arxiv_2405_12342.isClassicalDivergenceFreeOn_spectralVelFin`,
  `Papers.arxiv_2405_12342.spectralVelFin_eq_streamPartials`,
  `Papers.arxiv_2405_12342.spectralVorticitySeriesFin`,
  `Papers.arxiv_2405_12342.scalarCurl2D_spectralVelFin`,
  `Papers.arxiv_2405_12342.scalarCurl2D_neg_spectralVelFin`,
  `Papers.arxiv_2405_12342.spectralVorticity_sign_counterexample`,
  `Papers.arxiv_2405_12342.okuboWeiss_neg_spectralVelFin`
* `Papers.arxiv_2405_12342.ouEquilibriumMean`, `Papers.arxiv_2405_12342.ouEquilibriumVar`,
  `Papers.arxiv_2405_12342.ouDecorrelationTime`, `Papers.arxiv_2405_12342.ouTwoTimeSpace`,
  `Papers.arxiv_2405_12342.ouTwoTimeMeasure`, `Papers.arxiv_2405_12342.uHat0`,
  `Papers.arxiv_2405_12342.uHatT`,
  `Papers.arxiv_2405_12342.integral_uHatT_eq_ouEquilibriumMean`,
  `Papers.arxiv_2405_12342.integral_norm_uHatT_sub_sq_eq_ouEquilibriumVar`,
  `Papers.arxiv_2405_12342.unconjugated_ouDecorrelationTime_discrepancy`,
  `Papers.arxiv_2405_12342.integrableOn_Ioi_ouAutocorrelation`,
  `Papers.arxiv_2405_12342.integral_Ioi_ouAutocorrelation_eq_ouDecorrelationTime`,
  `Papers.arxiv_2405_12342.ouParameterCalibration_roundTrip`

## Source correspondence

* Source file: `draft_PhysicaD.tex` (`arXiv:2405.12342`).
* Appendix B (, `\eqref{eqn:vel}`, line 415):
  `spectralVelFin_eq_streamPartials`.
* Appendix C (, lines 479–524, `\eqref{eqn:ocean_velocity}`,
  `\eqref{eqn:ocean_vorticity}`, `\eqref{eqn:ouprocess}`, `\eqref{eqn:eqstats}`):
  `fourierBasisMode`, `IsHermitianSpectrum`, `spectralStreamFin`, `spectralStreamTsum`,
  `spectralVelFin`, `spectralVorticitySeriesFin`, `ouEquilibriumMean`, `ouEquilibriumVar`,
  `ouDecorrelationTime`, `ouTwoTimeMeasure`,
  `integral_Ioi_ouAutocorrelation_eq_ouDecorrelationTime`, `ouParameterCalibration_roundTrip`.
* Appendix F (, lines 645–649): `fourierModeBox`,
  `card_fourierModeBox`, `card_fourierModeBox_eleven`.

## Formalization Notes

1. **Stream-function / vorticity sign in Appendix C (lines 484–495,
   `\eqref{eqn:ocean_velocity}`–`\eqref{eqn:ocean_vorticity}`)**: `\eqref{eqn:ocean_velocity}` uses
   $r_k = (2\pi i k_2 / x_{\mathrm{max}}, -2\pi i k_1 / x_{\mathrm{max}})^\mathsf{T}$, giving
   $(-\partial_y \psi, \partial_x \psi)$ (as in `\eqref{eqn:vel}`) rather than line 484's
   $(\partial_y \psi, -\partial_x \psi)$, and its `TauCeti.PDE.scalarCurl2D` vorticity is the
   negative of `\eqref{eqn:ocean_vorticity}` (`scalarCurl2D_spectralVelFin`,
   `scalarCurl2D_neg_spectralVelFin`, `spectralVorticity_sign_counterexample`), while `okuboWeiss`
   is invariant (`okuboWeiss_neg_spectralVelFin`).
2. **Missing conjugation in the decorrelation integral (Appendix C, line 515)**: for circularly
   symmetric complex Gaussian OU modes, the unconjugated expectation vanishes identically so line
   515 integrates to $0 \ne 1 / (a_{\mathbf{k}} - i \phi_{\mathbf{k}})$
   (`unconjugated_ouDecorrelationTime_discrepancy`), whereas conjugating the $t = 0$
   factor yields $T_{\mathrm{corr}} = 1 / (a_{\mathbf{k}} - i \phi_{\mathbf{k}})$
   (`integral_Ioi_ouAutocorrelation_eq_ouDecorrelationTime`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_12342

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

/-! ### 1. Periodic Planar Fourier Basis, Hermitian Spectra, and Truncated Mode Lattices -/

section FourierMode
variable (xMax : ℝ) (k : ℤ × ℤ) (x : EuclideanSpace ℝ (Fin 2))
/-- Planar Fourier mode $e_k(x) = \exp(-(2 \pi i / x_{\mathrm{max}})(k_1 x_0 + k_2 x_1))$. -/
def fourierBasisMode : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I / xMax) * ((k.1 : ℂ) * (x 0 : ℂ) + (k.2 : ℂ) * (x 1 : ℂ)))
theorem fourierBasisMode_def : fourierBasisMode xMax k x = Complex.exp
    (-(2 * Real.pi * Complex.I / xMax) * ((k.1 : ℂ) * (x 0 : ℂ) + (k.2 : ℂ) * (x 1 : ℂ))) := by rfl
private def fourierPhase : ℝ := -(2 * Real.pi / xMax) * ((k.1 : ℝ) * x 0 + (k.2 : ℝ) * x 1)
private lemma fourierBasisMode_eq_exp_fourierPhase_mul_I :
    fourierBasisMode xMax k x = Complex.exp ((fourierPhase xMax k x : ℂ) * Complex.I) := by
  rw [fourierBasisMode_def, fourierPhase]; congr 1; push_cast; simp only [div_eq_mul_inv]; ring
/-- Every planar Fourier basis mode has unit complex modulus everywhere. -/
@[simp, grind =] theorem norm_fourierBasisMode : ‖fourierBasisMode xMax k x‖ = 1 := by
  rw [fourierBasisMode_eq_exp_fourierPhase_mul_I]; exact Complex.norm_exp_ofReal_mul_I _
/-- Negating the wave vector conjugates the planar Fourier basis mode. -/
@[simp, grind =] theorem fourierBasisMode_neg :
    fourierBasisMode xMax (-k) x = starRingEnd ℂ (fourierBasisMode xMax k x) := by
  rw [fourierBasisMode_eq_exp_fourierPhase_mul_I, fourierBasisMode_eq_exp_fourierPhase_mul_I,
    ← Complex.exp_conj]; congr 1
  simp only [fourierPhase, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, map_mul,
    Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
end FourierMode
@[simp, grind =] theorem fourierBasisMode_zero_right (xMax : ℝ) (k : ℤ × ℤ) :
    fourierBasisMode xMax k 0 = 1 := by simp [fourierBasisMode_def]
/-- **Spatial lattice periodicity of `fourierBasisMode`** on $[0, x_{\mathrm{max}})^2$. -/
theorem fourierBasisMode_periodic {xMax : ℝ} (hx : xMax ≠ 0) (k : ℤ × ℤ) (m₁ m₂ : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fourierBasisMode xMax k (x + planarVec (m₁ * xMax) (m₂ * xMax)) =
      fourierBasisMode xMax k x := by
  have hxC : (xMax : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  rw [fourierBasisMode_def, fourierBasisMode_def,
    show (x + planarVec ((m₁ : ℝ) * xMax) ((m₂ : ℝ) * xMax)) 0 = x 0 + m₁ * xMax by simp,
    show (x + planarVec ((m₁ : ℝ) * xMax) ((m₂ : ℝ) * xMax)) 1 = x 1 + m₂ * xMax by simp]
  have hexp : -(2 * (Real.pi : ℂ) * Complex.I / (xMax : ℂ)) *
        ((k.1 : ℂ) * ↑(x 0 + (m₁ : ℝ) * xMax) + (k.2 : ℂ) * ↑(x 1 + (m₂ : ℝ) * xMax)) =
      -(2 * (Real.pi : ℂ) * Complex.I / (xMax : ℂ)) *
          ((k.1 : ℂ) * (x 0 : ℂ) + (k.2 : ℂ) * (x 1 : ℂ)) +
        ((-(k.1 * m₁ + k.2 * m₂) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [hxC]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Reality (Hermitian conjugate-symmetry) condition $\hat{u}_{-k} = \overline{\hat{u}_k}$. -/
def IsHermitianSpectrum (uHat : ℤ × ℤ → ℂ) : Prop := ∀ k : ℤ × ℤ, uHat (-k) = starRingEnd ℂ (uHat k)
theorem isHermitianSpectrum_def (uHat : ℤ × ℤ → ℂ) :
    IsHermitianSpectrum uHat = ∀ k : ℤ × ℤ, uHat (-k) = starRingEnd ℂ (uHat k) := by rfl
@[simp, grind =] theorem isHermitianSpectrum_iff {uHat : ℤ × ℤ → ℂ} :
    IsHermitianSpectrum uHat ↔ ∀ k : ℤ × ℤ, uHat (-k) = starRingEnd ℂ (uHat k) := by rfl
private lemma im_sum_eq_zero_of_conj_neg {S : Finset (ℤ × ℤ)} (hS : ∀ k ∈ S, -k ∈ S)
    {g : ℤ × ℤ → ℂ} (hg : ∀ k ∈ S, g (-k) = starRingEnd ℂ (g k)) : (∑ k ∈ S, g k).im = 0 := by
  apply Complex.conj_eq_iff_im.mp; rw [map_sum]; symm
  exact Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ hS k hk) (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun k hk ↦ ⟨-k, hS k hk, neg_neg k⟩) (fun k hk ↦ by simpa using hg (-k) (hS k hk))

/-- Truncated periodic Fourier stream function $\psi_S(x) = \sum_{k \in S} \hat{u}_k e_k(x)$. -/
def spectralStreamFin (S : Finset (ℤ × ℤ)) (xMax : ℝ) (uHat : ℤ × ℤ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ := ∑ k ∈ S, uHat k * fourierBasisMode xMax k x
theorem spectralStreamFin_def (S : Finset (ℤ × ℤ)) (xMax : ℝ) (uHat : ℤ × ℤ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    spectralStreamFin S xMax uHat x = ∑ k ∈ S, uHat k * fourierBasisMode xMax k x := by rfl
/-- Full-lattice Fourier stream function $\psi(x) = \sum_{k \in \mathbb{Z}^2} \hat{u}_k e_k(x)$. -/
def spectralStreamTsum (xMax : ℝ) (uHat : ℤ × ℤ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑' k : ℤ × ℤ, uHat k * fourierBasisMode xMax k x
theorem spectralStreamTsum_def (xMax : ℝ) (uHat : ℤ × ℤ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    spectralStreamTsum xMax uHat x = ∑' k : ℤ × ℤ, uHat k * fourierBasisMode xMax k x := by rfl
/-- Summability of the Fourier stream series at $x$ is equivalent to summability of `uHat`. -/
theorem summable_mul_fourierBasisMode_iff (xMax : ℝ) (uHat : ℤ × ℤ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Summable (fun k : ℤ × ℤ ↦ uHat k * fourierBasisMode xMax k x) ↔ Summable uHat := by
  rw [← summable_norm_iff, ← summable_norm_iff (f := uHat)]
  simp_rw [norm_mul, norm_fourierBasisMode, mul_one]

/-- **Reality of `spectralStreamFin`** under Hermitian symmetry on a negation-invariant $S$. -/
theorem im_spectralStreamFin_eq_zero {S : Finset (ℤ × ℤ)} {xMax : ℝ} {uHat : ℤ × ℤ → ℂ}
    (hu : IsHermitianSpectrum uHat) (hS : ∀ k ∈ S, -k ∈ S) (x : EuclideanSpace ℝ (Fin 2)) :
    (spectralStreamFin S xMax uHat x).im = 0 := by
  rw [spectralStreamFin_def]
  exact im_sum_eq_zero_of_conj_neg hS fun k _ ↦ by rw [hu k, fourierBasisMode_neg, map_mul]
/-- **Reality of `spectralStreamTsum`** for any summable Hermitian Fourier spectrum `uHat`. -/
theorem im_spectralStreamTsum_eq_zero {xMax : ℝ} {uHat : ℤ × ℤ → ℂ}
    (hu : IsHermitianSpectrum uHat) (hsum : Summable uHat) (x : EuclideanSpace ℝ (Fin 2)) :
    (spectralStreamTsum xMax uHat x).im = 0 := by
  have hf := ((summable_mul_fourierBasisMode_iff xMax uHat x).mpr hsum).hasSum
  have hconj : HasSum (fun k : ℤ × ℤ ↦ starRingEnd ℂ (uHat k * fourierBasisMode xMax k x))
      (starRingEnd ℂ (spectralStreamTsum xMax uHat x)) := by
    rw [spectralStreamTsum_def]; exact Complex.conjCLE.toContinuousLinearMap.hasSum hf
  have hneg : HasSum (fun k : ℤ × ℤ ↦ uHat (-k) * fourierBasisMode xMax (-k) x)
      (spectralStreamTsum xMax uHat x) := by
    rw [spectralStreamTsum_def]; exact (Equiv.neg (ℤ × ℤ)).hasSum_iff.mpr hf
  have hfun : (fun k : ℤ × ℤ ↦ starRingEnd ℂ (uHat k * fourierBasisMode xMax k x)) =
      fun k : ℤ × ℤ ↦ uHat (-k) * fourierBasisMode xMax (-k) x := by
    ext k; rw [hu k, fourierBasisMode_neg, map_mul]
  rw [hfun] at hconj; exact Complex.conj_eq_iff_im.mp (hconj.unique hneg)

/-- Symmetric punctured planar wave-number box $([-N, N] \times [-N, N]) \setminus \{(0, 0)\}$. -/
def fourierModeBox (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).erase (0, 0)
theorem fourierModeBox_def (N : ℕ) : fourierModeBox N =
    (Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).erase (0, 0) := by rfl
@[simp, grind =] theorem mem_fourierModeBox_iff {N : ℕ} {k : ℤ × ℤ} : k ∈ fourierModeBox N ↔
    k ≠ (0, 0) ∧ (-(N : ℤ) ≤ k.1 ∧ k.1 ≤ (N : ℤ)) ∧ (-(N : ℤ) ≤ k.2 ∧ k.2 ≤ (N : ℤ)) := by
  simp [fourierModeBox_def, Finset.mem_erase, Finset.mem_product, Finset.mem_Icc]
/-- The zero wave number $(0, 0)$ is excluded from `fourierModeBox N`. -/
theorem zero_notMem_fourierModeBox (N : ℕ) : (0, 0) ∉ fourierModeBox N := by simp
/-- The punctured wave-number box `fourierModeBox N` is closed under negation $k \mapsto -k$. -/
theorem neg_mem_fourierModeBox {N : ℕ} {k : ℤ × ℤ} (hk : k ∈ fourierModeBox N) :
    -k ∈ fourierModeBox N := by
  rw [mem_fourierModeBox_iff] at hk ⊢; rcases hk with ⟨hne, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
  refine ⟨fun h0 ↦ hne (neg_eq_zero.mp h0), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Prod.fst_neg, Prod.snd_neg] <;> omega
/-- Negation symmetry equivalence for membership in `fourierModeBox N`. -/
@[grind =] theorem neg_mem_fourierModeBox_iff {N : ℕ} {k : ℤ × ℤ} :
    -k ∈ fourierModeBox N ↔ k ∈ fourierModeBox N :=
  ⟨fun h ↦ neg_neg k ▸ neg_mem_fourierModeBox h, neg_mem_fourierModeBox⟩
/-- **General mode count**: $|([-N, N]^2) \setminus \{(0, 0)\}| = (2 N + 1)^2 - 1$. -/
theorem card_fourierModeBox (N : ℕ) : (fourierModeBox N).card = (2 * N + 1) ^ 2 - 1 := by
  have hmem : ((0 : ℤ), (0 : ℤ)) ∈
      Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp
  have hicc : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
  rw [fourierModeBox_def, Finset.card_erase_of_mem hmem, Finset.card_product, hicc, sq]
/-- **Twin-experiment mode count**: `fourierModeBox 11` has $23^2 - 1 = 528$ active modes. -/
theorem card_fourierModeBox_eleven : (fourierModeBox 11).card = 528 := by
  rw [card_fourierModeBox]; norm_num

/-! ### 2. Spectral Velocity and Vorticity Reconstructions and Sign Analysis -/

/-- First component $r_{k, 0} = 2 \pi i k_2 / x_{\mathrm{max}}$ of $r_k$. -/
def spectralEigenvectorU (xMax : ℝ) (k : ℤ × ℤ) : ℂ := 2 * Real.pi * Complex.I * (k.2 : ℂ) / xMax
/-- Second component $r_{k, 1} = -2 \pi i k_1 / x_{\mathrm{max}}$ of $r_k$. -/
def spectralEigenvectorV (xMax : ℝ) (k : ℤ × ℤ) : ℂ := -(2 * Real.pi * Complex.I * (k.1 : ℂ) / xMax)
theorem spectralEigenvectorU_def (xMax : ℝ) (k : ℤ × ℤ) :
    spectralEigenvectorU xMax k = 2 * Real.pi * Complex.I * (k.2 : ℂ) / xMax := by rfl
theorem spectralEigenvectorV_def (xMax : ℝ) (k : ℤ × ℤ) :
    spectralEigenvectorV xMax k = -(2 * Real.pi * Complex.I * (k.1 : ℂ) / xMax) := by rfl
@[simp, grind =] theorem spectralEigenvectorU_neg (xMax : ℝ) (k : ℤ × ℤ) :
    spectralEigenvectorU xMax (-k) = starRingEnd ℂ (spectralEigenvectorU xMax k) := by
  simp only [spectralEigenvectorU_def, Prod.snd_neg, Int.cast_neg, div_eq_mul_inv, map_mul,
    map_inv₀, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]; ring
@[simp, grind =] theorem spectralEigenvectorV_neg (xMax : ℝ) (k : ℤ × ℤ) :
    spectralEigenvectorV xMax (-k) = starRingEnd ℂ (spectralEigenvectorV xMax k) := by
  simp only [spectralEigenvectorV_def, Prod.fst_neg, Int.cast_neg, div_eq_mul_inv, map_mul,
    map_neg, map_inv₀, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]; ring

/-- **Wave-vector orthogonality of $r_k$**: $k_1 r_{k, 0} + k_2 r_{k, 1} = 0$. -/
@[simp, grind =] theorem spectralEigenvector_orthogonality (xMax : ℝ) (k : ℤ × ℤ) :
    (k.1 : ℂ) * spectralEigenvectorU xMax k + (k.2 : ℂ) * spectralEigenvectorV xMax k = 0 := by
  simp only [spectralEigenvectorU_def, spectralEigenvectorV_def, div_eq_mul_inv]; ring

section SpectralSeriesDefs
variable (S : Finset (ℤ × ℤ)) (xMax : ℝ) (uHat : ℤ × ℤ → ℂ) (x : EuclideanSpace ℝ (Fin 2))

/-- Complex first velocity sum $\sum_{k \in S} \hat{u}_k e_k(x) r_{k, 0}$. -/
def spectralVelComplexU : ℂ :=
  ∑ k ∈ S, uHat k * fourierBasisMode xMax k x * spectralEigenvectorU xMax k
/-- Complex second velocity sum $\sum_{k \in S} \hat{u}_k e_k(x) r_{k, 1}$. -/
def spectralVelComplexV : ℂ :=
  ∑ k ∈ S, uHat k * fourierBasisMode xMax k x * spectralEigenvectorV xMax k
theorem spectralVelComplexU_def : spectralVelComplexU S xMax uHat x =
    ∑ k ∈ S, uHat k * fourierBasisMode xMax k x * spectralEigenvectorU xMax k := by rfl
theorem spectralVelComplexV_def : spectralVelComplexV S xMax uHat x =
    ∑ k ∈ S, uHat k * fourierBasisMode xMax k x * spectralEigenvectorV xMax k := by rfl

/-- Real planar velocity field reconstructed from finite Fourier modes weighted by $r_k$. -/
def spectralVelFin : EuclideanSpace ℝ (Fin 2) :=
  planarVec (spectralVelComplexU S xMax uHat x).re (spectralVelComplexV S xMax uHat x).re
theorem spectralVelFin_def : spectralVelFin S xMax uHat x =
    planarVec (spectralVelComplexU S xMax uHat x).re (spectralVelComplexV S xMax uHat x).re := by
  rfl
@[simp, grind =] theorem spectralVelFin_apply_zero :
    spectralVelFin S xMax uHat x 0 = (spectralVelComplexU S xMax uHat x).re := by
  simp [spectralVelFin_def]
@[simp, grind =] theorem spectralVelFin_apply_one :
    spectralVelFin S xMax uHat x 1 = (spectralVelComplexV S xMax uHat x).re := by
  simp [spectralVelFin_def]
end SpectralSeriesDefs

/-- Under Hermitian symmetry on a negation-invariant $S$, `spectralVelComplexU` is real-valued. -/
theorem im_spectralVelComplexU_eq_zero {S : Finset (ℤ × ℤ)} {xMax : ℝ} {uHat : ℤ × ℤ → ℂ}
    (hu : IsHermitianSpectrum uHat) (hS : ∀ k ∈ S, -k ∈ S) (x : EuclideanSpace ℝ (Fin 2)) :
    (spectralVelComplexU S xMax uHat x).im = 0 := by
  rw [spectralVelComplexU_def]; exact im_sum_eq_zero_of_conj_neg hS fun k _ ↦ by
    rw [hu k, fourierBasisMode_neg, spectralEigenvectorU_neg, map_mul, map_mul]
/-- Under Hermitian symmetry on a negation-invariant $S$, `spectralVelComplexV` is real-valued. -/
theorem im_spectralVelComplexV_eq_zero {S : Finset (ℤ × ℤ)} {xMax : ℝ} {uHat : ℤ × ℤ → ℂ}
    (hu : IsHermitianSpectrum uHat) (hS : ∀ k ∈ S, -k ∈ S) (x : EuclideanSpace ℝ (Fin 2)) :
    (spectralVelComplexV S xMax uHat x).im = 0 := by
  rw [spectralVelComplexV_def]; exact im_sum_eq_zero_of_conj_neg hS fun k _ ↦ by
    rw [hu k, fourierBasisMode_neg, spectralEigenvectorV_neg, map_mul, map_mul]
/-- Lattice periodicity of `spectralVelFin` on $[0, x_{\mathrm{max}})^2$. -/
theorem spectralVelFin_periodic (S : Finset (ℤ × ℤ)) {xMax : ℝ} (hx : xMax ≠ 0)
    (uHat : ℤ × ℤ → ℂ) (m₁ m₂ : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    spectralVelFin S xMax uHat (x + planarVec (m₁ * xMax) (m₂ * xMax)) =
      spectralVelFin S xMax uHat x := by
  simp_rw [spectralVelFin_def, spectralVelComplexU_def, spectralVelComplexV_def,
    fourierBasisMode_periodic hx _ m₁ m₂ x]
/-- Under Hermitian symmetry on a negation-invariant $S$, casting `spectralVelFin` components to
$\mathbb{C}$ recovers the complex Fourier sums directly. -/
theorem coe_spectralVelFin_eq_complexSum {S : Finset (ℤ × ℤ)} {xMax : ℝ} {uHat : ℤ × ℤ → ℂ}
    (hu : IsHermitianSpectrum uHat) (hS : ∀ k ∈ S, -k ∈ S) (x : EuclideanSpace ℝ (Fin 2)) :
    ((spectralVelFin S xMax uHat x 0 : ℂ) = spectralVelComplexU S xMax uHat x) ∧
    ((spectralVelFin S xMax uHat x 1 : ℂ) = spectralVelComplexV S xMax uHat x) :=
  ⟨by simpa [im_spectralVelComplexU_eq_zero hu hS x] using
      Complex.re_add_im (spectralVelComplexU S xMax uHat x),
   by simpa [im_spectralVelComplexV_eq_zero hu hS x] using
      Complex.re_add_im (spectralVelComplexV S xMax uHat x)⟩

private def fourierLinearCLM (xMax : ℝ) (k : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (spectralEigenvectorV xMax k) •
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) +
    (-spectralEigenvectorU xMax k) •
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
private lemma fourierBasisMode_eq_exp_fourierLinearCLM (xMax : ℝ) (k : ℤ × ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fourierBasisMode xMax k x = Complex.exp (fourierLinearCLM xMax k x) := by
  have hlin : fourierLinearCLM xMax k x =
      spectralEigenvectorV xMax k * (x 0 : ℂ) + (-spectralEigenvectorU xMax k) * (x 1 : ℂ) := by
    simp [fourierLinearCLM]
  rw [fourierBasisMode_def, hlin, spectralEigenvectorU_def, spectralEigenvectorV_def]
  congr 1; simp only [div_eq_mul_inv]; ring
private lemma fourierLinearCLM_planarBasisX (xMax : ℝ) (k : ℤ × ℤ) :
    fourierLinearCLM xMax k planarBasisX = spectralEigenvectorV xMax k := by simp [fourierLinearCLM]
private lemma fourierLinearCLM_planarBasisY (xMax : ℝ) (k : ℤ × ℤ) :
    fourierLinearCLM xMax k planarBasisY = -spectralEigenvectorU xMax k := by
  simp [fourierLinearCLM]
private lemma contDiff_fourierBasisMode (xMax : ℝ) (k : ℤ × ℤ) :
    ContDiff ℝ ⊤ (fourierBasisMode xMax k) := by
  rw [funext (fourierBasisMode_eq_exp_fourierLinearCLM xMax k)]
  exact (fourierLinearCLM xMax k).contDiff.cexp

private lemma hasFDerivAt_weightedFourierSum (S : Finset (ℤ × ℤ)) (xMax : ℝ) (w : ℤ × ℤ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (∑ k ∈ S, w k * fourierBasisMode xMax k y).re)
      (Complex.reCLM.comp (∑ k ∈ S, (w k * fourierBasisMode xMax k x) • fourierLinearCLM xMax k))
      x := by
  refine Complex.reCLM.hasFDerivAt.comp x (HasFDerivAt.fun_sum fun k _ ↦ ?_)
  have hexp : HasFDerivAt (fourierBasisMode xMax k)
      (fourierBasisMode xMax k x • fourierLinearCLM xMax k) x := by
    rw [funext (fourierBasisMode_eq_exp_fourierLinearCLM xMax k)]
    simpa [fourierBasisMode_eq_exp_fourierLinearCLM xMax k x] using
      ((fourierLinearCLM xMax k).hasFDerivAt (x := x)).cexp
  simpa [mul_smul] using hexp.const_mul (w k)
private lemma eval_weightedFourierCLM_X (S : Finset (ℤ × ℤ)) (xMax : ℝ) (w : ℤ × ℤ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (Complex.reCLM.comp (∑ k ∈ S, (w k * fourierBasisMode xMax k x) • fourierLinearCLM xMax k))
      planarBasisX =
      (∑ k ∈ S, (w k * fourierBasisMode xMax k x) * spectralEigenvectorV xMax k).re := by
  simp [fourierLinearCLM_planarBasisX]
private lemma eval_weightedFourierCLM_Y (S : Finset (ℤ × ℤ)) (xMax : ℝ) (w : ℤ × ℤ → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (Complex.reCLM.comp (∑ k ∈ S, (w k * fourierBasisMode xMax k x) • fourierLinearCLM xMax k))
      planarBasisY =
      -(∑ k ∈ S, (w k * fourierBasisMode xMax k x) * spectralEigenvectorU xMax k).re := by
  rw [← Complex.neg_re, ← Finset.sum_neg_distrib]; simp [fourierLinearCLM_planarBasisY]
private lemma hasFDerivAt_weightedFourierSum_right (S : Finset (ℤ × ℤ)) (xMax : ℝ)
    (uHat c : ℤ × ℤ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y ↦ (∑ k ∈ S, uHat k * fourierBasisMode xMax k y * c k).re)
      (Complex.reCLM.comp
        (∑ k ∈ S, ((uHat k * c k) * fourierBasisMode xMax k x) • fourierLinearCLM xMax k)) x := by
  have heq : (fun y ↦ (∑ k ∈ S, uHat k * fourierBasisMode xMax k y * c k).re) =
      fun y ↦ (∑ k ∈ S, (uHat k * c k) * fourierBasisMode xMax k y).re := by
    ext y; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]; exact hasFDerivAt_weightedFourierSum S xMax (fun k ↦ uHat k * c k) x

section SpectralCalculus
variable (S : Finset (ℤ × ℤ)) (xMax : ℝ) (uHat : ℤ × ℤ → ℂ)

/-- Every finite-mode Fourier velocity field `spectralVelFin S xMax uHat` is $C^\infty$-smooth. -/
theorem contDiff_spectralVelFin : ContDiff ℝ ⊤ (spectralVelFin S xMax uHat) := by
  rw [funext (spectralVelFin_def S xMax uHat)]
  exact contDiff_planarVec
    (Complex.reCLM.contDiff.comp (ContDiff.sum fun k _ ↦
      (contDiff_const.mul (contDiff_fourierBasisMode xMax k)).mul contDiff_const))
    (Complex.reCLM.contDiff.comp (ContDiff.sum fun k _ ↦
      (contDiff_const.mul (contDiff_fourierBasisMode xMax k)).mul contDiff_const))

section PointwiseSpectralCalculus
variable (x : EuclideanSpace ℝ (Fin 2))

/-- **Exact stream-function gradient representation**: letting $\psi(x) = \mathrm{Re}(\psi_S(x))$,
$u_S(x) = (-\partial_y \psi(x), \partial_x \psi(x))$. -/
theorem spectralVelFin_eq_streamPartials : spectralVelFin S xMax uHat x =
    planarVec (-(fderiv ℝ (fun y ↦ (spectralStreamFin S xMax uHat y).re) x planarBasisY))
      (fderiv ℝ (fun y ↦ (spectralStreamFin S xMax uHat y).re) x planarBasisX) := by
  have hd := (hasFDerivAt_weightedFourierSum S xMax uHat x).fderiv
  have hstream : (fun y ↦ (spectralStreamFin S xMax uHat y).re) =
      fun y ↦ (∑ k ∈ S, uHat k * fourierBasisMode xMax k y).re := funext fun y ↦ by
    rw [spectralStreamFin_def]
  rw [hstream, hd, eval_weightedFourierCLM_Y, eval_weightedFourierCLM_X, neg_neg,
    spectralVelFin_def, spectralVelComplexU_def, spectralVelComplexV_def]
/-- The opposite sign convention $(\partial_y \psi(x), -\partial_x \psi(x))$ equals $-u_S(x)$. -/
theorem streamPartials_prose_eq_neg_spectralVelFin :
    planarVec (fderiv ℝ (fun y ↦ (spectralStreamFin S xMax uHat y).re) x planarBasisY)
      (-(fderiv ℝ (fun y ↦ (spectralStreamFin S xMax uHat y).re) x planarBasisX)) =
      -spectralVelFin S xMax uHat x := by
  rw [spectralVelFin_eq_streamPartials, neg_planarVec, neg_neg]
/-- **Streamline tangency**: $D\psi(x)(u_S(x)) = 0$ everywhere. -/
theorem fderiv_spectralStreamFin_apply_spectralVelFin_eq_zero :
    fderiv ℝ (fun y ↦ (spectralStreamFin S xMax uHat y).re) x (spectralVelFin S xMax uHat x) =
      0 := by
  rw [spectralVelFin_eq_streamPartials, planarVec_eq_smul_add_smul, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]; ring

private lemma velPartials_spectralVelFin :
    velPartialUX (spectralVelFin S xMax uHat) x =
      (∑ k ∈ S, uHat k * fourierBasisMode xMax k x *
        spectralEigenvectorU xMax k * spectralEigenvectorV xMax k).re ∧
    velPartialUY (spectralVelFin S xMax uHat) x =
      -(∑ k ∈ S, uHat k * fourierBasisMode xMax k x * spectralEigenvectorU xMax k ^ 2).re ∧
    velPartialVX (spectralVelFin S xMax uHat) x =
      (∑ k ∈ S, uHat k * fourierBasisMode xMax k x * spectralEigenvectorV xMax k ^ 2).re ∧
    velPartialVY (spectralVelFin S xMax uHat) x =
      -(∑ k ∈ S, uHat k * fourierBasisMode xMax k x *
        spectralEigenvectorV xMax k * spectralEigenvectorU xMax k).re := by
  have hu := hasFDerivAt_weightedFourierSum_right S xMax uHat (spectralEigenvectorU xMax) x
  have hv := hasFDerivAt_weightedFourierSum_right S xMax uHat (spectralEigenvectorV xMax) x
  rw [← funext fun y ↦ congrArg Complex.re (spectralVelComplexU_def S xMax uHat y)] at hu
  rw [← funext fun y ↦ congrArg Complex.re (spectralVelComplexV_def S xMax uHat y)] at hv
  obtain ⟨hux, huy, hvx, hvy⟩ := velPartials_of_hasFDerivAt_planarVec hu hv
  rw [← funext (spectralVelFin_def S xMax uHat)] at hux huy hvx hvy
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hux, eval_weightedFourierCLM_X]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [huy, eval_weightedFourierCLM_Y]; congr 2; exact Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [hvx, eval_weightedFourierCLM_X]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [hvy, eval_weightedFourierCLM_Y]; congr 2; exact Finset.sum_congr rfl fun k _ ↦ by ring
/-- Pointwise divergence of `spectralVelFin S xMax uHat` vanishes identically on $\mathbb{R}^2$. -/
@[grind =] theorem pointwiseDiv_spectralVelFin :
    TauCeti.PDE.pointwiseDiv (spectralVelFin S xMax uHat) x = 0 := by
  obtain ⟨hux, _, _, hvy⟩ := velPartials_spectralVelFin S xMax uHat x
  rw [TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, ← planarBasisX_def, ← planarBasisY_def,
    ← velPartialUX_def, ← velPartialVY_def, hux, hvy]
  rw [show ∑ k ∈ S, uHat k * fourierBasisMode xMax k x *
      spectralEigenvectorV xMax k * spectralEigenvectorU xMax k =
    ∑ k ∈ S, uHat k * fourierBasisMode xMax k x *
      spectralEigenvectorU xMax k * spectralEigenvectorV xMax k from
    Finset.sum_congr rfl fun k _ ↦ by ring, add_neg_cancel]
/-- Literal positive-sign Fourier vorticity series $\omega_{\mathrm{lit}, S}(x)$. -/
def spectralVorticitySeriesFin : ℝ :=
  (∑ k ∈ S, uHat k * fourierBasisMode xMax k x *
    ((2 * Real.pi / xMax) ^ 2 * ((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2))).re
theorem spectralVorticitySeriesFin_def : spectralVorticitySeriesFin S xMax uHat x =
    (∑ k ∈ S, uHat k * fourierBasisMode xMax k x *
      ((2 * Real.pi / xMax) ^ 2 * ((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2))).re := by rfl

/-- **Repaired vorticity identity**: $\nabla \times u_S(x) = -\omega_{\mathrm{lit}, S}(x)$. -/
theorem scalarCurl2D_spectralVelFin :
    TauCeti.PDE.scalarCurl2D (spectralVelFin S xMax uHat) x =
      -spectralVorticitySeriesFin S xMax uHat x := by
  obtain ⟨_, huy, hvx, _⟩ := velPartials_spectralVelFin S xMax uHat x
  rw [TauCeti.PDE.scalarCurl2D_def, ← planarBasisX_def, ← planarBasisY_def, ← velPartialVX_def,
    ← velPartialUY_def, hvx, huy, sub_neg_eq_add, spectralVorticitySeriesFin_def,
    ← Complex.add_re, ← Finset.sum_add_distrib, ← Complex.neg_re, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [spectralEigenvectorU_def, spectralEigenvectorV_def, div_eq_mul_inv]
  calc uHat k * fourierBasisMode xMax k x *
          (-(2 * (Real.pi : ℂ) * Complex.I * (k.1 : ℂ) * (xMax : ℂ)⁻¹)) ^ 2 +
        uHat k * fourierBasisMode xMax k x *
          (2 * (Real.pi : ℂ) * Complex.I * (k.2 : ℂ) * (xMax : ℂ)⁻¹) ^ 2
      = uHat k * fourierBasisMode xMax k x *
          ((2 * (Real.pi : ℂ) * (xMax : ℂ)⁻¹) ^ 2 * ((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2) *
            Complex.I ^ 2) := by ring
    _ = -(uHat k * fourierBasisMode xMax k x *
          ((2 * (Real.pi : ℂ) * (xMax : ℂ)⁻¹) ^ 2 * ((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2))) := by
        rw [Complex.I_sq]; ring
/-- **Repaired spectral vorticity identity for $-u_S$**. -/
theorem scalarCurl2D_neg_spectralVelFin :
    TauCeti.PDE.scalarCurl2D (-spectralVelFin S xMax uHat) x =
      spectralVorticitySeriesFin S xMax uHat x := by
  rw [TauCeti.PDE.scalarCurl2D_neg, scalarCurl2D_spectralVelFin, neg_neg]
/-- **Okubo–Weiss invariance under the velocity sign flip**. -/
@[grind =] theorem okuboWeiss_neg_spectralVelFin :
    okuboWeiss (-spectralVelFin S xMax uHat) x = okuboWeiss (spectralVelFin S xMax uHat) x :=
  okuboWeiss_neg (spectralVelFin S xMax uHat) x
end PointwiseSpectralCalculus

/-- **Spectral incompressibility**: `spectralVelFin` is classically divergence-free. -/
theorem isClassicalDivergenceFreeOn_spectralVelFin :
    TauCeti.PDE.IsClassicalDivergenceFreeOn univ (spectralVelFin S xMax uHat) :=
  TauCeti.PDE.isClassicalDivergenceFreeOn_iff.mpr
    ⟨((contDiff_spectralVelFin S xMax uHat).differentiable (by simp)).differentiableOn,
      fun y _ ↦ pointwiseDiv_spectralVelFin S xMax uHat y⟩
end SpectralCalculus

/-- **Spectral vorticity sign counterexample** on `fourierModeBox 1` with $x_{\mathrm{max}} = 400$
and Hermitian cosine spectrum $\hat{u}_k = \tfrac{1}{2} \mathbf{1}_{k \in \{(1, 0), (-1, 0)\}}$. -/
theorem spectralVorticity_sign_counterexample :
    let uHat : ℤ × ℤ → ℂ := fun k ↦ if k = (1, 0) ∨ k = (-1, 0) then (1 / 2 : ℂ) else 0
    IsHermitianSpectrum uHat ∧ uHat (0, 0) = 0 ∧
    TauCeti.PDE.scalarCurl2D (spectralVelFin (fourierModeBox 1) 400 uHat) 0 ≠
      spectralVorticitySeriesFin (fourierModeBox 1) 400 uHat 0 := by
  intro uHat
  have hu : IsHermitianSpectrum uHat := fun k ↦ by
    have hiff : (-k = (1, 0) ∨ -k = (-1, 0)) ↔ (k = (1, 0) ∨ k = (-1, 0)) :=
      ⟨by rintro (h | h) <;> [exact Or.inr (neg_eq_iff_eq_neg.mp h);
          exact Or.inl (neg_eq_iff_eq_neg.mp h)],
       by rintro (rfl | rfl) <;> simp⟩
    simp only [uHat, hiff]; split_ifs
    · rw [map_div₀, map_one, map_ofNat]
    · simp
  refine ⟨hu, by simp [uHat], ?_⟩; rw [scalarCurl2D_spectralVelFin]
  have hpair : ({((1 : ℤ), (0 : ℤ)), ((-1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)) ⊆ fourierModeBox 1 := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [mem_fourierModeBox_iff]
  have heval : spectralVorticitySeriesFin (fourierModeBox 1) 400 uHat 0 =
      (2 * Real.pi / 400) ^ 2 := by
    rw [spectralVorticitySeriesFin_def]
    have hsum : (∑ k ∈ fourierModeBox 1, uHat k * fourierBasisMode 400 k 0 *
        ((2 * (Real.pi : ℂ) / (400 : ℝ)) ^ 2 * ((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2))) =
      ∑ k ∈ ({((1 : ℤ), (0 : ℤ)), ((-1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)),
        uHat k * fourierBasisMode 400 k 0 *
          ((2 * (Real.pi : ℂ) / (400 : ℝ)) ^ 2 * ((k.1 : ℂ) ^ 2 + (k.2 : ℂ) ^ 2)) := by
      symm; refine Finset.sum_subset hpair fun k _ hnot ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [uHat, hnot.1, hnot.2]
    rw [hsum, Finset.sum_pair (by decide), show uHat (1, 0) = 1 / 2 by simp [uHat],
      show uHat (-1, 0) = 1 / 2 by simp [uHat], fourierBasisMode_zero_right,
      fourierBasisMode_zero_right]
    have hcast : (1 / 2 : ℂ) * 1 *
          ((2 * (Real.pi : ℂ) / (400 : ℝ)) ^ 2 * (((1 : ℤ) : ℂ) ^ 2 + ((0 : ℤ) : ℂ) ^ 2)) +
        (1 / 2 : ℂ) * 1 *
          ((2 * (Real.pi : ℂ) / (400 : ℝ)) ^ 2 * (((-1 : ℤ) : ℂ) ^ 2 + ((0 : ℤ) : ℂ) ^ 2)) =
        (((2 * Real.pi / 400) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.ofReal_re]
  rw [heval]; linarith [show 0 < (2 * Real.pi / 400) ^ 2 by positivity]

/-! ### 3. Stationary Complex Ornstein–Uhlenbeck Statistics and Parameter Calibration -/

/-- Equilibrium mean $\mu_{\mathrm{eq}} = f / (a - i \phi)$ of a complex OU Fourier mode. -/
def ouEquilibriumMean (a φ : ℝ) (f : ℂ) : ℂ := f / ((a : ℂ) - (φ : ℂ) * Complex.I)
/-- Equilibrium variance $V_{\mathrm{eq}} = \sigma^2 / (2 a)$ of a complex OU Fourier mode. -/
def ouEquilibriumVar (a σ : ℝ) : ℝ := σ ^ 2 / (2 * a)
/-- Complex decorrelation time $T_{\mathrm{corr}} = 1 / (a - i \phi)$ of a complex OU mode. -/
def ouDecorrelationTime (a φ : ℝ) : ℂ := 1 / ((a : ℂ) - (φ : ℂ) * Complex.I)
theorem ouEquilibriumMean_def (a φ : ℝ) (f : ℂ) :
    ouEquilibriumMean a φ f = f / ((a : ℂ) - (φ : ℂ) * Complex.I) := by rfl
theorem ouEquilibriumVar_def (a σ : ℝ) : ouEquilibriumVar a σ = σ ^ 2 / (2 * a) := by rfl
theorem ouDecorrelationTime_def (a φ : ℝ) :
    ouDecorrelationTime a φ = 1 / ((a : ℂ) - (φ : ℂ) * Complex.I) := by rfl
/-- When $a \ne 0$, the complex damping denominator $a - i \phi$ is nonzero. -/
theorem ouDampingDenom_ne_zero {a : ℝ} (ha : a ≠ 0) (φ : ℝ) :
    (a : ℂ) - (φ : ℂ) * Complex.I ≠ 0 := fun h ↦ ha (by simpa using congrArg Complex.re h)
/-- When $a \ne 0$, `ouDecorrelationTime a φ` is nonzero. -/
theorem ouDecorrelationTime_ne_zero {a : ℝ} (ha : a ≠ 0) (φ : ℝ) : ouDecorrelationTime a φ ≠ 0 := by
  rw [ouDecorrelationTime_def]; exact one_div_ne_zero (ouDampingDenom_ne_zero ha φ)
/-- For $0 < a$ and $0 < \sigma$, `ouEquilibriumVar a σ` is strictly positive. -/
theorem ouEquilibriumVar_pos {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) : 0 < ouEquilibriumVar a σ := by
  rw [ouEquilibriumVar_def]; positivity
/-- Factorization `ouEquilibriumMean a φ f = f * ouDecorrelationTime a φ`. -/
theorem ouEquilibriumMean_eq_mul_ouDecorrelationTime (a φ : ℝ) (f : ℂ) :
    ouEquilibriumMean a φ f = f * ouDecorrelationTime a φ := by
  simp [ouEquilibriumMean_def, ouDecorrelationTime_def, div_eq_mul_inv]
/-- **Conjugate-mode symmetry of the OU equilibrium statistics** under $a' = a$, $\phi' = -\phi$,
$f' = \overline{f}$, and $\sigma' = \sigma$. -/
theorem ouEquilibriumStats_conj_mode {a a' φ φ' σ σ' : ℝ} {f f' : ℂ}
    (ha : a' = a) (hφ : φ' = -φ) (hf : f' = starRingEnd ℂ f) (hσ : σ' = σ) :
    ouEquilibriumMean a' φ' f' = starRingEnd ℂ (ouEquilibriumMean a φ f) ∧
    ouEquilibriumVar a' σ' = ouEquilibriumVar a σ ∧
    ouDecorrelationTime a' φ' = starRingEnd ℂ (ouDecorrelationTime a φ) := by
  subst a' φ' f' σ'
  have hden : ((a : ℂ) - ((-φ : ℝ) : ℂ) * Complex.I) =
      starRingEnd ℂ ((a : ℂ) - (φ : ℂ) * Complex.I) := by
    simp only [Complex.ofReal_neg, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  exact ⟨by rw [ouEquilibriumMean_def, ouEquilibriumMean_def, hden, ← map_div₀], rfl,
    by rw [ouDecorrelationTime_def, ouDecorrelationTime_def, hden, map_div₀, map_one]⟩

/-- Four-dimensional real sample space `((ℝ × ℝ) × (ℝ × ℝ))` for the two-time complex OU law. -/
abbrev ouTwoTimeSpace : Type := (ℝ × ℝ) × (ℝ × ℝ)
/-- Product circularly symmetric Gaussian probability measure on `ouTwoTimeSpace` with
per-coordinate variance $\sigma^2 / (4 a)$. -/
def ouTwoTimeMeasure (a σ : ℝ) : Measure ouTwoTimeSpace :=
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2 / (4 * a))
  ((gaussianReal 0 v).prod (gaussianReal 0 v)).prod ((gaussianReal 0 v).prod (gaussianReal 0 v))
theorem ouTwoTimeMeasure_def (a σ : ℝ) : ouTwoTimeMeasure a σ =
    let v : ℝ≥0 := Real.toNNReal (σ ^ 2 / (4 * a))
    ((gaussianReal 0 v).prod (gaussianReal 0 v)).prod
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) := by rfl
instance instIsProbabilityMeasureOUTwoTimeMeasure (a σ : ℝ) :
    IsProbabilityMeasure (ouTwoTimeMeasure a σ) := by rw [ouTwoTimeMeasure_def]; infer_instance
/-- Stationary complex OU mode random variable at $t = 0$. -/
def uHat0 (a φ : ℝ) (f : ℂ) (ω : ouTwoTimeSpace) : ℂ :=
  ouEquilibriumMean a φ f + ((ω.1.1 : ℂ) + (ω.1.2 : ℂ) * Complex.I)
/-- Stationary complex OU mode random variable at lag $t \ge 0$. -/
def uHatT (a φ : ℝ) (f : ℂ) (t : ℝ) (ω : ouTwoTimeSpace) : ℂ :=
  ouEquilibriumMean a φ f +
    Complex.exp ((-(a : ℂ) + (φ : ℂ) * Complex.I) * (t : ℂ)) *
      ((ω.1.1 : ℂ) + (ω.1.2 : ℂ) * Complex.I) +
    (Real.sqrt (1 - Real.exp (-2 * a * t)) : ℂ) * ((ω.2.1 : ℂ) + (ω.2.2 : ℂ) * Complex.I)
theorem uHat0_def (a φ : ℝ) (f : ℂ) (ω : ouTwoTimeSpace) :
    uHat0 a φ f ω = ouEquilibriumMean a φ f + ((ω.1.1 : ℂ) + (ω.1.2 : ℂ) * Complex.I) := by rfl
theorem uHatT_def (a φ : ℝ) (f : ℂ) (t : ℝ) (ω : ouTwoTimeSpace) : uHatT a φ f t ω =
    ouEquilibriumMean a φ f +
      Complex.exp ((-(a : ℂ) + (φ : ℂ) * Complex.I) * (t : ℂ)) *
        ((ω.1.1 : ℂ) + (ω.1.2 : ℂ) * Complex.I) +
      (Real.sqrt (1 - Real.exp (-2 * a * t)) : ℂ) *
        ((ω.2.1 : ℂ) + (ω.2.2 : ℂ) * Complex.I) := by rfl
@[simp, grind =] theorem uHatT_zero (a φ : ℝ) (f : ℂ) (ω : ouTwoTimeSpace) :
    uHatT a φ f 0 ω = uHat0 a φ f ω := by simp [uHatT_def, uHat0_def]

private def complexGaussCoord (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
private abbrev gaussPairMeasure (v : ℝ≥0) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 v).prod (gaussianReal 0 v)
private abbrev ouProdMeasure (v : ℝ≥0) : Measure ouTwoTimeSpace :=
  (gaussPairMeasure v).prod (gaussPairMeasure v)
private lemma memLp_complexGaussCoord_two (v : ℝ≥0) :
    MemLp complexGaussCoord 2 (gaussPairMeasure v) :=
  (Complex.ofRealCLM.comp_memLp' ((memLp_id_gaussianReal (μ := 0) (v := v) 2).comp_fst _)).add
    ((Complex.ofRealCLM.comp_memLp'
      ((memLp_id_gaussianReal (μ := 0) (v := v) 2).comp_snd _)).mul_const Complex.I)
private lemma memLp_conj_complexGaussCoord_two (v : ℝ≥0) :
    MemLp (fun p : ℝ × ℝ ↦ starRingEnd ℂ (complexGaussCoord p)) 2 (gaussPairMeasure v) :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_complexGaussCoord_two v)
private lemma memLp_ouCoord_fst (v : ℝ≥0) :
    MemLp (fun ω : ouTwoTimeSpace ↦ complexGaussCoord ω.1) 2 (ouProdMeasure v) :=
  (memLp_complexGaussCoord_two v).comp_fst _
private lemma memLp_ouCoord_snd (v : ℝ≥0) :
    MemLp (fun ω : ouTwoTimeSpace ↦ complexGaussCoord ω.2) 2 (ouProdMeasure v) :=
  (memLp_complexGaussCoord_two v).comp_snd _
private lemma integral_ofReal_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, (x : ℂ) ∂gaussianReal 0 v = 0 := by
  simpa using integral_complex_ofReal (μ := gaussianReal 0 v) (f := fun x : ℝ ↦ x)

private lemma integral_complexGaussCoord (v : ℝ≥0) :
    ∫ p, complexGaussCoord p ∂gaussPairMeasure v = 0 := by
  have h1 : Integrable (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) (gaussPairMeasure v) :=
    (Complex.ofRealCLM.comp_memLp'
      ((memLp_id_gaussianReal (μ := 0) (v := v) 2).comp_fst _)).integrable one_le_two
  have h2 : Integrable (fun p : ℝ × ℝ ↦ (p.2 : ℂ) * Complex.I) (gaussPairMeasure v) :=
    ((Complex.ofRealCLM.comp_memLp'
      ((memLp_id_gaussianReal (μ := 0) (v := v) 2).comp_snd _)).mul_const
      Complex.I).integrable one_le_two
  change ∫ p, ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∂gaussPairMeasure v = 0
  rw [integral_add h1 h2, integral_mul_const, integral_fun_fst (fun x : ℝ ↦ (x : ℂ)),
    integral_fun_snd (fun y : ℝ ↦ (y : ℂ)), integral_ofReal_gaussianReal_zero]; simp
private lemma integrable_sq_coords_gaussPair (v : ℝ≥0) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (gaussPairMeasure v) ∧
    Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (gaussPairMeasure v) :=
  ⟨((memLp_id_gaussianReal (μ := 0) (v := v) 2).comp_fst _).integrable_sq,
   ((memLp_id_gaussianReal (μ := 0) (v := v) 2).comp_snd _).integrable_sq⟩
private lemma integral_norm_complexGaussCoord_sq (v : ℝ≥0) :
    ∫ p, ‖complexGaussCoord p‖ ^ 2 ∂gaussPairMeasure v = 2 * (v : ℝ) := by
  simp_rw [show ∀ p : ℝ × ℝ, ‖complexGaussCoord p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 from fun p ↦ by
    rw [complexGaussCoord, Complex.sq_norm, Complex.normSq_add_mul_I]]
  obtain ⟨hs1, hs2⟩ := integrable_sq_coords_gaussPair v
  rw [integral_add hs1 hs2, integral_fun_fst (fun x : ℝ ↦ x ^ 2),
    integral_fun_snd (fun y : ℝ ↦ y ^ 2)]
  simp only [probReal_univ, one_smul, TauCeti.Probability.integral_sq_gaussianReal, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]; ring
private lemma integral_conj_mul_complexGaussCoord (v : ℝ≥0) :
    ∫ p, starRingEnd ℂ (complexGaussCoord p) * complexGaussCoord p ∂gaussPairMeasure v =
      (2 * (v : ℝ) : ℂ) := by
  simp_rw [show ∀ p : ℝ × ℝ, starRingEnd ℂ (complexGaussCoord p) * complexGaussCoord p =
      ((‖complexGaussCoord p‖ ^ 2 : ℝ) : ℂ) from fun p ↦ by
    rw [Complex.conj_mul']; exact (Complex.ofReal_pow ‖complexGaussCoord p‖ 2).symm]
  rw [integral_complex_ofReal, integral_norm_complexGaussCoord_sq]; push_cast; rfl
private lemma integral_sq_complexGaussCoord (v : ℝ≥0) :
    ∫ p, complexGaussCoord p * complexGaussCoord p ∂gaussPairMeasure v = 0 := by
  simp_rw [show ∀ p : ℝ × ℝ, complexGaussCoord p * complexGaussCoord p =
      (((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ) + (2 * Complex.I) * ((p.1 : ℂ) * (p.2 : ℂ))) from fun p ↦ by
    simp only [complexGaussCoord]; push_cast; ring_nf; rw [Complex.I_sq]; ring]
  obtain ⟨hs1, hs2⟩ := integrable_sq_coords_gaussPair v
  have hdiff : Integrable (fun p : ℝ × ℝ ↦ ((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ)) (gaussPairMeasure v) :=
    Complex.ofRealCLM.integrable_comp (hs1.sub hs2)
  have hx : Integrable (fun x : ℝ ↦ (x : ℂ)) (gaussianReal 0 v) :=
    (Complex.ofRealCLM.comp_memLp' (memLp_id_gaussianReal (μ := 0) (v := v) 2)).integrable
      one_le_two
  have hprod : Integrable (fun p : ℝ × ℝ ↦ (2 * Complex.I) * ((p.1 : ℂ) * (p.2 : ℂ)))
      (gaussPairMeasure v) := (hx.mul_prod hx).const_mul (2 * Complex.I)
  rw [integral_add hdiff hprod, integral_complex_ofReal, integral_sub hs1 hs2,
    integral_fun_fst (fun x : ℝ ↦ x ^ 2), integral_fun_snd (fun y : ℝ ↦ y ^ 2),
    integral_const_mul, integral_prod_mul (fun x : ℝ ↦ (x : ℂ)) (fun y : ℝ ↦ (y : ℂ)),
    integral_ofReal_gaussianReal_zero]; simp [TauCeti.Probability.integral_sq_gaussianReal]

/-- Integrability of `uHatT` under `ouTwoTimeMeasure a σ`. -/
theorem integrable_uHatT (a φ : ℝ) (f : ℂ) (σ t : ℝ) :
    Integrable (uHatT a φ f t) (ouTwoTimeMeasure a σ) := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2 / (4 * a))
  rw [ouTwoTimeMeasure_def, funext (uHatT_def a φ f t)]
  exact ((integrable_const (ouEquilibriumMean a φ f)).add
    (((memLp_ouCoord_fst v).integrable one_le_two).const_mul _)).add
    (((memLp_ouCoord_snd v).integrable one_le_two).const_mul _)
/-- **Stationary OU mean identity**: $\mathbb{E}[\hat{u}_t] = f / (a - i \phi)$. -/
theorem integral_uHatT_eq_ouEquilibriumMean (a φ : ℝ) (f : ℂ) (σ t : ℝ) :
    ∫ ω, uHatT a φ f t ω ∂ouTwoTimeMeasure a σ = ouEquilibriumMean a φ f := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2 / (4 * a))
  have hz1 : Integrable (fun ω : ouTwoTimeSpace ↦ complexGaussCoord ω.1) (ouProdMeasure v) :=
    (memLp_ouCoord_fst v).integrable one_le_two
  have hz2 : Integrable (fun ω : ouTwoTimeSpace ↦ complexGaussCoord ω.2) (ouProdMeasure v) :=
    (memLp_ouCoord_snd v).integrable one_le_two
  let c₁ : ℂ := Complex.exp ((-(a : ℂ) + (φ : ℂ) * Complex.I) * (t : ℂ))
  let c₂ : ℂ := (Real.sqrt (1 - Real.exp (-2 * a * t)) : ℂ)
  rw [ouTwoTimeMeasure_def, funext (uHatT_def a φ f t)]
  change ∫ ω, ouEquilibriumMean a φ f + c₁ * complexGaussCoord ω.1 + c₂ * complexGaussCoord ω.2
      ∂ouProdMeasure v = _
  rw [integral_add ((integrable_const _).fun_add (hz1.const_mul c₁)) (hz2.const_mul c₂),
    integral_add (integrable_const _) (hz1.const_mul c₁), integral_const, integral_const_mul,
    integral_const_mul, integral_fun_fst complexGaussCoord, integral_fun_snd complexGaussCoord,
    integral_complexGaussCoord]; simp
/-- At $t = 0$, $\mathbb{E}[\hat{u}_0] = \mathrm{ouEquilibriumMean}\,a\,\phi\,f$. -/
theorem integral_uHat0_eq_ouEquilibriumMean (a φ : ℝ) (f : ℂ) (σ : ℝ) :
    ∫ ω, uHat0 a φ f ω ∂ouTwoTimeMeasure a σ = ouEquilibriumMean a φ f := by
  simpa using integral_uHatT_eq_ouEquilibriumMean a φ f σ 0

/-- **Stationary OU equilibrium variance identity**: for $0 < a$, $0 < \sigma$, and $0 \le t$,
$\mathbb{E}[\|\hat{u}_t - \mu_{\mathrm{eq}}\|^2] = \sigma^2 / (2 a)$. -/
theorem integral_norm_uHatT_sub_sq_eq_ouEquilibriumVar {a : ℝ} (ha : 0 < a) (φ : ℝ) (f : ℂ)
    {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ‖uHatT a φ f t ω - ouEquilibriumMean a φ f‖ ^ 2 ∂ouTwoTimeMeasure a σ =
      ouEquilibriumVar a σ := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2 / (4 * a))
  have hv_coe : (v : ℝ) = σ ^ 2 / (4 * a) := Real.coe_toNNReal _ (by positivity)
  let c₁ : ℂ := Complex.exp ((-(a : ℂ) + (φ : ℂ) * Complex.I) * (t : ℂ))
  let β : ℝ := Real.sqrt (1 - Real.exp (-2 * a * t))
  have hc₁_sq : ‖c₁‖ ^ 2 = Real.exp (-2 * a * t) := by
    rw [Complex.norm_exp, show ((-(a : ℂ) + (φ : ℂ) * Complex.I) * (t : ℂ)).re = -a * t by simp,
      ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hβ_sq : β ^ 2 = 1 - Real.exp (-2 * a * t) :=
    Real.sq_sqrt (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
  simp_rw [show ∀ ω : ouTwoTimeSpace, ‖uHatT a φ f t ω - ouEquilibriumMean a φ f‖ ^ 2 =
      (‖c₁‖ ^ 2 * ‖complexGaussCoord ω.1‖ ^ 2 + β ^ 2 * ‖complexGaussCoord ω.2‖ ^ 2) +
        2 * ((starRingEnd ℂ c₁ * starRingEnd ℂ (complexGaussCoord ω.1)) *
          ((β : ℂ) * complexGaussCoord ω.2)).re from fun ω ↦ by
    rw [show uHatT a φ f t ω - ouEquilibriumMean a φ f =
        c₁ * complexGaussCoord ω.1 + (β : ℂ) * complexGaussCoord ω.2 by
      simp only [uHatT_def, complexGaussCoord, c₁, β]; ring]
    set w₁ : ℂ := c₁ * complexGaussCoord ω.1; set w₂ : ℂ := (β : ℂ) * complexGaussCoord ω.2
    rw [show ‖c₁‖ ^ 2 * ‖complexGaussCoord ω.1‖ ^ 2 = ‖w₁‖ ^ 2 by rw [norm_mul, mul_pow],
      show β ^ 2 * ‖complexGaussCoord ω.2‖ ^ 2 = ‖w₂‖ ^ 2 by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      w₁, w₂, map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring]
  have hm1 := memLp_ouCoord_fst v; have hm2 := memLp_ouCoord_snd v
  have hint1 : Integrable (fun ω : ouTwoTimeSpace ↦ ‖c₁‖ ^ 2 * ‖complexGaussCoord ω.1‖ ^ 2)
      (ouProdMeasure v) := (hm1.integrable_norm_pow (by norm_num)).const_mul _
  have hint2 : Integrable (fun ω : ouTwoTimeSpace ↦ β ^ 2 * ‖complexGaussCoord ω.2‖ ^ 2)
      (ouProdMeasure v) := (hm2.integrable_norm_pow (by norm_num)).const_mul _
  have hmc1 := Complex.conjCLE.toContinuousLinearMap.comp_memLp' hm1
  have hcross_c : Integrable (fun ω : ouTwoTimeSpace ↦
      (starRingEnd ℂ c₁ * starRingEnd ℂ (complexGaussCoord ω.1)) *
        ((β : ℂ) * complexGaussCoord ω.2)) (ouProdMeasure v) :=
    (hmc1.const_mul (starRingEnd ℂ c₁)).integrable_mul (hm2.const_mul (β : ℂ))
  have hint3 : Integrable (fun ω : ouTwoTimeSpace ↦
      2 * ((starRingEnd ℂ c₁ * starRingEnd ℂ (complexGaussCoord ω.1)) *
        ((β : ℂ) * complexGaussCoord ω.2)).re) (ouProdMeasure v) :=
    (Complex.reCLM.integrable_comp hcross_c).const_mul 2
  have hre_int : (∫ ω : ouTwoTimeSpace,
      ((starRingEnd ℂ c₁ * starRingEnd ℂ (complexGaussCoord ω.1)) *
        ((β : ℂ) * complexGaussCoord ω.2)).re ∂ouProdMeasure v) =
    (∫ ω : ouTwoTimeSpace, (starRingEnd ℂ c₁ * starRingEnd ℂ (complexGaussCoord ω.1)) *
      ((β : ℂ) * complexGaussCoord ω.2) ∂ouProdMeasure v).re :=
    Complex.reCLM.integral_comp_comm hcross_c
  rw [ouTwoTimeMeasure_def]
  change ∫ ω, ‖c₁‖ ^ 2 * ‖complexGaussCoord ω.1‖ ^ 2 + β ^ 2 * ‖complexGaussCoord ω.2‖ ^ 2 +
      2 * ((starRingEnd ℂ c₁ * starRingEnd ℂ (complexGaussCoord ω.1)) *
        ((β : ℂ) * complexGaussCoord ω.2)).re ∂ouProdMeasure v = _
  rw [integral_add (hint1.fun_add hint2) hint3, integral_add hint1 hint2, integral_const_mul,
    integral_const_mul, integral_const_mul, hre_int,
    integral_prod_mul (fun p₁ : ℝ × ℝ ↦ starRingEnd ℂ c₁ * starRingEnd ℂ (complexGaussCoord p₁))
      (fun p₂ : ℝ × ℝ ↦ (β : ℂ) * complexGaussCoord p₂),
    integral_const_mul (β : ℂ), integral_complexGaussCoord, mul_zero, mul_zero, Complex.zero_re,
    mul_zero, add_zero, integral_fun_fst (fun p : ℝ × ℝ ↦ ‖complexGaussCoord p‖ ^ 2),
    integral_fun_snd (fun p : ℝ × ℝ ↦ ‖complexGaussCoord p‖ ^ 2)]
  simp only [probReal_univ, one_smul, integral_norm_complexGaussCoord_sq,
    hc₁_sq, hβ_sq, hv_coe, ouEquilibriumVar_def]; field_simp [ha.ne']; ring

private lemma integral_ouBilinearSplit (v : ℝ≥0) (c₁ c₂ : ℂ) {g : ℝ × ℝ → ℂ}
    (hg : MemLp g 2 (gaussPairMeasure v)) :
    ∫ ω : ouTwoTimeSpace,
      (c₁ * (g ω.1 * complexGaussCoord ω.1) + g ω.1 * (c₂ * complexGaussCoord ω.2))
      ∂ouProdMeasure v = c₁ * ∫ p, g p * complexGaussCoord p ∂gaussPairMeasure v := by
  have hg1 : MemLp (fun ω : ouTwoTimeSpace ↦ g ω.1) 2 (ouProdMeasure v) := hg.comp_fst _
  have hi1 : Integrable (fun ω : ouTwoTimeSpace ↦ c₁ * (g ω.1 * complexGaussCoord ω.1))
      (ouProdMeasure v) := (hg1.integrable_mul (memLp_ouCoord_fst v)).const_mul c₁
  have hi2 : Integrable (fun ω : ouTwoTimeSpace ↦ g ω.1 * (c₂ * complexGaussCoord ω.2))
      (ouProdMeasure v) := hg1.integrable_mul ((memLp_ouCoord_snd v).const_mul c₂)
  rw [integral_add hi1 hi2, integral_const_mul,
    integral_fun_fst (fun p : ℝ × ℝ ↦ g p * complexGaussCoord p),
    integral_prod_mul g (fun p₂ : ℝ × ℝ ↦ c₂ * complexGaussCoord p₂),
    integral_const_mul c₂, integral_complexGaussCoord, mul_zero, mul_zero, add_zero,
    probReal_univ, Complex.real_smul, Complex.ofReal_one, one_mul]
/-- **Vanishing of the unconjugated two-time OU expectation** at every lag $t \in \mathbb{R}$. -/
theorem integral_unconjugated_ouAutocorrelation_eq_zero (a φ : ℝ) (f : ℂ) (σ t : ℝ) :
    ∫ ω, (uHat0 a φ f ω - ouEquilibriumMean a φ f) *
      (uHatT a φ f t ω - ouEquilibriumMean a φ f) ∂ouTwoTimeMeasure a σ = 0 := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2 / (4 * a))
  let c₁ : ℂ := Complex.exp ((-(a : ℂ) + (φ : ℂ) * Complex.I) * (t : ℂ))
  let c₂ : ℂ := (Real.sqrt (1 - Real.exp (-2 * a * t)) : ℂ)
  simp_rw [show ∀ ω : ouTwoTimeSpace,
      (uHat0 a φ f ω - ouEquilibriumMean a φ f) * (uHatT a φ f t ω - ouEquilibriumMean a φ f) =
        c₁ * (complexGaussCoord ω.1 * complexGaussCoord ω.1) +
          complexGaussCoord ω.1 * (c₂ * complexGaussCoord ω.2) from fun ω ↦ by
    simp only [uHat0_def, uHatT_def, complexGaussCoord, c₁, c₂]; ring]
  rw [ouTwoTimeMeasure_def]
  change ∫ ω : ouTwoTimeSpace, (c₁ * (complexGaussCoord ω.1 * complexGaussCoord ω.1) +
      complexGaussCoord ω.1 * (c₂ * complexGaussCoord ω.2)) ∂ouProdMeasure v = 0
  rw [integral_ouBilinearSplit v c₁ c₂ (memLp_complexGaussCoord_two v),
    integral_sq_complexGaussCoord, mul_zero]
/-- The unconjugated decorrelation integral over $(0, \infty)$ evaluates identically to $0$. -/
theorem integral_Ioi_unconjugated_ouAutocorrelation_eq_zero (a φ : ℝ) (f : ℂ) (σ : ℝ) :
    ∫ t in Ioi (0 : ℝ), (∫ ω, (uHat0 a φ f ω - ouEquilibriumMean a φ f) *
      (uHatT a φ f t ω - ouEquilibriumMean a φ f) ∂ouTwoTimeMeasure a σ) /
        (ouEquilibriumVar a σ : ℂ) = 0 := by
  simp_rw [integral_unconjugated_ouAutocorrelation_eq_zero, zero_div, integral_zero]
/-- **Unconjugated decorrelation-time discrepancy** for $0 < a$ and $0 < \sigma$. -/
theorem unconjugated_ouDecorrelationTime_discrepancy {a : ℝ} (ha : 0 < a) (φ : ℝ) (f : ℂ)
    {σ : ℝ} (hσ : 0 < σ) :
    0 < ouEquilibriumVar a σ ∧
    (∫ t in Ioi (0 : ℝ), (∫ ω, (uHat0 a φ f ω - ouEquilibriumMean a φ f) *
      (uHatT a φ f t ω - ouEquilibriumMean a φ f) ∂ouTwoTimeMeasure a σ) /
        (ouEquilibriumVar a σ : ℂ)) = 0 ∧
    (0 : ℂ) ≠ ouDecorrelationTime a φ :=
  ⟨ouEquilibriumVar_pos ha hσ, integral_Ioi_unconjugated_ouAutocorrelation_eq_zero a φ f σ,
    (ouDecorrelationTime_ne_zero ha.ne' φ).symm⟩

/-- **Exact conjugated two-time OU covariance** for $0 < a$ and $0 < \sigma$. -/
theorem integral_conjugated_ouAutocorrelation {a : ℝ} (ha : 0 < a) (φ : ℝ) (f : ℂ)
    {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    ∫ ω, starRingEnd ℂ (uHat0 a φ f ω - ouEquilibriumMean a φ f) *
      (uHatT a φ f t ω - ouEquilibriumMean a φ f) ∂ouTwoTimeMeasure a σ =
        Complex.exp ((-(a : ℂ) + (φ : ℂ) * Complex.I) * (t : ℂ)) *
          (ouEquilibriumVar a σ : ℂ) := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2 / (4 * a))
  have hv_coe : (v : ℝ) = σ ^ 2 / (4 * a) := Real.coe_toNNReal _ (by positivity)
  let c₁ : ℂ := Complex.exp ((-(a : ℂ) + (φ : ℂ) * Complex.I) * (t : ℂ))
  let c₂ : ℂ := (Real.sqrt (1 - Real.exp (-2 * a * t)) : ℂ)
  simp_rw [show ∀ ω : ouTwoTimeSpace,
      starRingEnd ℂ (uHat0 a φ f ω - ouEquilibriumMean a φ f) *
          (uHatT a φ f t ω - ouEquilibriumMean a φ f) =
        c₁ * (starRingEnd ℂ (complexGaussCoord ω.1) * complexGaussCoord ω.1) +
          starRingEnd ℂ (complexGaussCoord ω.1) * (c₂ * complexGaussCoord ω.2) from fun ω ↦ by
    simp only [uHat0_def, uHatT_def, complexGaussCoord, c₁, c₂, add_sub_cancel_left]; ring]
  rw [ouTwoTimeMeasure_def]
  change ∫ ω : ouTwoTimeSpace,
      (c₁ * (starRingEnd ℂ (complexGaussCoord ω.1) * complexGaussCoord ω.1) +
        starRingEnd ℂ (complexGaussCoord ω.1) * (c₂ * complexGaussCoord ω.2)) ∂ouProdMeasure v = _
  rw [integral_ouBilinearSplit v c₁ c₂ (memLp_conj_complexGaussCoord_two v),
    integral_conj_mul_complexGaussCoord, hv_coe, ouEquilibriumVar_def]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  push_cast; field_simp [haC]; ring
private lemma normalized_ouAutocorrelation_eq_cexp {a : ℝ} (ha : 0 < a) (φ : ℝ) (f : ℂ)
    {σ : ℝ} (hσ : 0 < σ) :
    (fun t : ℝ ↦ (∫ ω, starRingEnd ℂ (uHat0 a φ f ω - ouEquilibriumMean a φ f) *
      (uHatT a φ f t ω - ouEquilibriumMean a φ f) ∂ouTwoTimeMeasure a σ) /
        (ouEquilibriumVar a σ : ℂ)) =
      fun t : ℝ ↦ Complex.exp ((-(a : ℂ) + (φ : ℂ) * Complex.I) * (t : ℂ)) := by
  have hvar_ne : (ouEquilibriumVar a σ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ouEquilibriumVar_pos ha hσ).ne'
  ext t; rw [integral_conjugated_ouAutocorrelation ha φ f hσ t, mul_div_cancel_right₀ _ hvar_ne]
private lemma integrableOn_Ioi_cexp_ou {a : ℝ} (ha : 0 < a) (φ : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp ((-(a : ℂ) + (φ : ℂ) * Complex.I) * (t : ℂ))) (Ioi 0) := by
  refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 ha)
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Complex.norm_exp, show ((-(a : ℂ) + (φ : ℂ) * Complex.I) * (t : ℂ)).re = -a * t by simp]
/-- Integrability on $(0, \infty)$ of the normalized conjugated OU autocorrelation function. -/
theorem integrableOn_Ioi_ouAutocorrelation {a : ℝ} (ha : 0 < a) (φ : ℝ) (f : ℂ)
    {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ (∫ ω, starRingEnd ℂ (uHat0 a φ f ω - ouEquilibriumMean a φ f) *
      (uHatT a φ f t ω - ouEquilibriumMean a φ f) ∂ouTwoTimeMeasure a σ) /
        (ouEquilibriumVar a σ : ℂ)) (Ioi (0 : ℝ)) := by
  rw [normalized_ouAutocorrelation_eq_cexp ha φ f hσ]; exact integrableOn_Ioi_cexp_ou ha φ

/-- **Repaired conjugated decorrelation-time integral theorem**: for $0 < a$ and $0 < \sigma$,
integrating the normalized conjugated autocorrelation over $(0, \infty)$ yields
`ouDecorrelationTime a φ` $= 1 / (a - i \phi)$. -/
theorem integral_Ioi_ouAutocorrelation_eq_ouDecorrelationTime {a : ℝ} (ha : 0 < a) (φ : ℝ)
    (f : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in Ioi (0 : ℝ), (∫ ω, starRingEnd ℂ (uHat0 a φ f ω - ouEquilibriumMean a φ f) *
      (uHatT a φ f t ω - ouEquilibriumMean a φ f) ∂ouTwoTimeMeasure a σ) /
        (ouEquilibriumVar a σ : ℂ) = ouDecorrelationTime a φ := by
  rw [normalized_ouAutocorrelation_eq_cexp ha φ f hσ]
  set c : ℂ := -(a : ℂ) + (φ : ℂ) * Complex.I
  have hc_neg : -c = (a : ℂ) - (φ : ℂ) * Complex.I := by simp [c]; ring
  have hc_ne : c ≠ 0 := fun h0 ↦ ouDampingDenom_ne_zero ha.ne' φ (by rw [← hc_neg, h0, neg_zero])
  let F : ℝ → ℂ := fun t ↦ c⁻¹ * Complex.exp (c * (t : ℂ))
  have hderiv : ∀ t : ℝ, HasDerivAt F (Complex.exp (c * (t : ℂ))) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
      simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    refine (hlin.cexp.const_mul c⁻¹).congr_deriv ?_
    calc c⁻¹ * (Complex.exp (c * (t : ℂ)) * c) = (c⁻¹ * c) * Complex.exp (c * (t : ℂ)) := by ring
      _ = Complex.exp (c * (t : ℂ)) := by rw [inv_mul_cancel₀ hc_ne, one_mul]
  have hf'_int := integrableOn_Ioi_cexp_ou ha φ
  have htend := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t _ ↦ hderiv t) hf'_int
    (hf'_int.const_mul c⁻¹)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hf'_int htend]
  simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub,
    ouDecorrelationTime_def, ← hc_neg, one_div, inv_neg]

/-! ### 4. Parameter Calibration Inversion and Round-Trip Equivalence -/

/-- Calibrated damping rate $a = \mathrm{Re}(1 / T_{\mathrm{corr}})$. -/
def ouCalibratedDamping (tCorr : ℂ) : ℝ := (1 / tCorr).re
/-- Calibrated phase speed $\phi = -\mathrm{Im}(1 / T_{\mathrm{corr}})$. -/
def ouCalibratedPhase (tCorr : ℂ) : ℝ := -(1 / tCorr).im
/-- Calibrated forcing $f = \mu_{\mathrm{eq}} / T_{\mathrm{corr}}$. -/
def ouCalibratedForcing (μEq tCorr : ℂ) : ℂ := μEq / tCorr
/-- Calibrated noise $\sigma = \sqrt{2 V_{\mathrm{eq}} \mathrm{Re}(1 / T_{\mathrm{corr}})}$. -/
def ouCalibratedNoise (vEq : ℝ) (tCorr : ℂ) : ℝ := Real.sqrt (2 * vEq * (1 / tCorr).re)
theorem ouCalibratedDamping_def (tCorr : ℂ) : ouCalibratedDamping tCorr = (1 / tCorr).re := by rfl
theorem ouCalibratedPhase_def (tCorr : ℂ) : ouCalibratedPhase tCorr = -(1 / tCorr).im := by rfl
theorem ouCalibratedForcing_def (μEq tCorr : ℂ) :
    ouCalibratedForcing μEq tCorr = μEq / tCorr := by rfl
theorem ouCalibratedNoise_def (vEq : ℝ) (tCorr : ℂ) :
    ouCalibratedNoise vEq tCorr = Real.sqrt (2 * vEq * (1 / tCorr).re) := by rfl

/-- Inversion of the damping parameter: $\mathrm{Re}(1 / T_{\mathrm{corr}}) = a$. -/
@[grind =] theorem re_one_div_ouDecorrelationTime (a φ : ℝ) :
    (1 / ouDecorrelationTime a φ).re = a := by rw [ouDecorrelationTime_def, one_div_one_div]; simp
/-- Inversion of the phase speed parameter: $-\mathrm{Im}(1 / T_{\mathrm{corr}}) = \phi$. -/
@[grind =] theorem neg_im_one_div_ouDecorrelationTime (a φ : ℝ) :
    -(1 / ouDecorrelationTime a φ).im = φ := by rw [ouDecorrelationTime_def, one_div_one_div]; simp
/-- Inversion of the complex forcing parameter when $0 < a$:
$\mu_{\mathrm{eq}} / T_{\mathrm{corr}} = f$. -/
theorem ouEquilibriumMean_div_ouDecorrelationTime {a : ℝ} (ha : 0 < a) (φ : ℝ) (f : ℂ) :
    ouEquilibriumMean a φ f / ouDecorrelationTime a φ = f := by
  rw [ouEquilibriumMean_eq_mul_ouDecorrelationTime]
  exact mul_div_cancel_right₀ f (ouDecorrelationTime_ne_zero ha.ne' φ)
/-- Inversion of the noise amplitude parameter when $0 < a$ and $0 < \sigma$:
$\sqrt{2 V_{\mathrm{eq}} \mathrm{Re}(1 / T_{\mathrm{corr}})} = \sigma$. -/
theorem sqrt_two_mul_ouEquilibriumVar_mul_re_one_div_ouDecorrelationTime
    {a : ℝ} (ha : 0 < a) (φ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt (2 * ouEquilibriumVar a σ * (1 / ouDecorrelationTime a φ).re) = σ := by
  rw [re_one_div_ouDecorrelationTime, ouEquilibriumVar_def]
  rw [show 2 * (σ ^ 2 / (2 * a)) * a = σ ^ 2 by field_simp [ha.ne'], Real.sqrt_sq hσ.le]

/-- **Converse parameter calibration round-trip.** For any $\mu_{\mathrm{eq}} \in \mathbb{C}$,
$V_{\mathrm{eq}} > 0$, and $T_{\mathrm{corr}} \in \mathbb{C}$ with
$\mathrm{Re}(1 / T_{\mathrm{corr}}) > 0$, the calibrated parameters satisfy $a > 0$, $\sigma > 0$,
and reproduce $(\mu_{\mathrm{eq}}, V_{\mathrm{eq}}, T_{\mathrm{corr}})$ exactly. -/
theorem ouParameterCalibration_roundTrip (μEq : ℂ) {vEq : ℝ} (hv : 0 < vEq) {tCorr : ℂ}
    (ht : 0 < (1 / tCorr).re) :
    let a := ouCalibratedDamping tCorr; let φ := ouCalibratedPhase tCorr
    let f := ouCalibratedForcing μEq tCorr; let σ := ouCalibratedNoise vEq tCorr
    0 < a ∧ 0 < σ ∧ ouEquilibriumMean a φ f = μEq ∧ ouEquilibriumVar a σ = vEq ∧
    ouDecorrelationTime a φ = tCorr := by
  intro a φ f σ; have ha : 0 < a := ht
  have hprod_pos : 0 < 2 * vEq * (1 / tCorr).re := by positivity
  have ht_ne : tCorr ≠ 0 := fun h0 ↦ by simp [h0] at ht
  have hdenom : (a : ℂ) - (φ : ℂ) * Complex.I = 1 / tCorr := by
    simp only [a, φ, ouCalibratedDamping_def, ouCalibratedPhase_def, Complex.ofReal_neg]
    calc ((1 / tCorr).re : ℂ) - -((1 / tCorr).im : ℂ) * Complex.I
        = ((1 / tCorr).re : ℂ) + ((1 / tCorr).im : ℂ) * Complex.I := by ring
      _ = 1 / tCorr := Complex.re_add_im (1 / tCorr)
  refine ⟨ha, Real.sqrt_pos.mpr hprod_pos, ?_, ?_, ?_⟩
  · rw [ouEquilibriumMean_def, hdenom, show f = μEq / tCorr by rfl]; field_simp [ht_ne]
  · rw [ouEquilibriumVar_def, show σ = Real.sqrt (2 * vEq * (1 / tCorr).re) by rfl,
      Real.sq_sqrt hprod_pos.le, show (1 / tCorr).re = a by rfl]; field_simp [ha.ne']
  · rw [ouDecorrelationTime_def, hdenom, one_div_one_div]

end Papers.arxiv_2405_12342

end
