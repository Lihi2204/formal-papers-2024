module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mikhail Moklyachuk, "Prediction
   problem for continuous time stochastic processes with periodically correlated increments
   observed with noise", arXiv:2401.08642v1, https://arxiv.org/abs/2401.08642. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08642.ComponentProjection
public import Papers.arxiv_2401_08642.OperatorFactorization

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spectral Factorization Method for Prediction and Algebraic MSE Formula

Formalizes the spectral factorization prediction theorem and mean-square error evaluation
(Section 4, Part B) of Maksym Luz and Mikhail Moklyachuk, *Prediction problem for continuous time
stochastic processes with periodically correlated increments observed with noise*,
`arXiv:2401.08642v1` (`main.tex`, L1079–1177 and L1374–1389), on
the shared sequence Hilbert space `HVec ι` under standard Lean axioms.

## Main declarations

- **Factored coefficient operators & residual series**: `rTauCoeff`, `cTauOneCoeff`, `cTauGVec`,
  `cTauGCoeff`, `phiTransposeAction`, `phiTildeAction`, `vecSeriesMinusOne`, `factoredR0F`,
  `factoredR0G`, `hTildeTau`, `hTildeTau_eq_factoredR0F`,
  `cTauGVec_eq_tsum_conjOp_phiTildeAction`, `mseIntegrand_eq_factoredR0`.
- **Two-sided Fourier & Parseval API**: `twoSidedSeq`, `twoSidedSeq_def`, `twoSidedSeq_ofNat`,
  `twoSidedSeq_negSucc`, `summable_twoSidedSeq`, `tsum_exp_twoSidedSeq`,
  `continuous_twoSided_fourier`, `parseval_twoSided_norm_sq`, `parseval_twoSided_inner_re`,
  `summable_rTau_and_cTauOne`, `causalTranspose_trigSeries_eq`, `summable_norm_thetaBarAction`,
  `trigSeries_thetaBarAction`, `pInvAction_eq_thetaBarAction_rTau`,
  `summable_zAction_and_cTauGCoeff`, `conjOp_causal_g_trigSeries_eq`,
  `summable_norm_pBlockFactored`, `tsum_pBlockFactored_pInvAction_eq_self`.
- **Factored spectral characteristics & integral MSE bridge**: `norm_tAction_le`,
  `pInvAction_sub_tAction`, `summable_norm_pInvAction_rTau`, `summable_norm_pInvAction_tAction`,
  `summable_norm_pInvAction_sub_tAction`, `trigSeries_pInvAction_sub_tAction`,
  `optimalSpectralCharB_eq_sub_rTau_and_factored`, `optimalSpectralCharA_eq_factored`,
  `optimalSpectralChar_eq_factored_and_sub_hTilde`, `factoredIntegralMse`,
  `repairedAlgebraicMse`, `predictionMSE_eq_factoredIntegralMse`.

The factored algebraic MSE identity (`factoredIntegralMse_eq_repairedAlgebraicMse`), Theorem 4.1
(`theorem_4_1_factored_prediction`), and the `HVec (Fin 2)` counterexample for the printed Eq.
(25) expression live in `FactoredSpectralMSE.lean`.

## Source correspondence

Cites `main.tex` (`arXiv:2401.08642v1`):
`\label{simple_spectr A_e_n_c}` (L1081–1140); `\label{simple_poh A_e_n_c}` (L1142–1155);
factored minimax residual vectors (L1374–1389).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open Complex Filter InnerProductSpace MeasureTheory Set
open scoped ComplexConjugate

/-! ### 1. Factored Coefficient Sequences and Residual Spectral Vectors -/

/-- Coefficient `(θ_τᵀ D^τ A)_m = ∑' p, θ(p)ᵀ b(p + m)`. -/
def rTauCoeff {ι : Type*} (θ : ℕ → HOp ι) (b : ℕ → HVec ι) (m : ℕ) : HVec ι :=
  ∑' p : ℕ, transposeOp (θ p) (b (p + m))

theorem rTauCoeff_def {ι : Type*} (θ : ℕ → HOp ι) (b : ℕ → HVec ι) (m : ℕ) :
    rTauCoeff θ b m = ∑' p : ℕ, transposeOp (θ p) (b (p + m)) := by rfl

/-- Coefficient `(θ_τᵀ \widetilde{B}_τ)_m = ∑' p, θ(m + p)ᵀ b(p)`. -/
def cTauOneCoeff {ι : Type*} (θ : ℕ → HOp ι) (b : ℕ → HVec ι) (m : ℕ) : HVec ι :=
  ∑' p : ℕ, transposeOp (θ (m + p)) (b p)

theorem cTauOneCoeff_def {ι : Type*} (θ : ℕ → HOp ι) (b : ℕ → HVec ι) (m : ℕ) :
    cTauOneCoeff θ b m = ∑' p : ℕ, transposeOp (θ (m + p)) (b p) := by rfl

/-- Intermediate noise vector `c_{τ,g}(m) = ∑' k, \overline{g(m + k)} a^τ_k`. -/
def cTauGVec {ι : Type*} (φ : ℕ → HOp ι) (a_tau : ℕ → HVec ι) (m : ℕ) : HVec ι :=
  ∑' k : ℕ, conjOp (gFourierCoeff φ (m + k : ℤ)) (a_tau k)

theorem cTauGVec_def {ι : Type*} (φ : ℕ → HOp ι) (a_tau : ℕ → HVec ι) (m : ℕ) :
    cTauGVec φ a_tau m = ∑' k : ℕ, conjOp (gFourierCoeff φ (m + k : ℤ)) (a_tau k) := by rfl

/-- Coefficient `(\overline{ψ}_τ C_{τ,g})_m = ∑' k, \overline{ψ(k)} c_{τ,g}(k + m)`. -/
def cTauGCoeff {ι : Type*} (ψ φ : ℕ → HOp ι) (a_tau : ℕ → HVec ι) (m : ℕ) : HVec ι :=
  ∑' k : ℕ, conjOp (ψ k) (cTauGVec φ a_tau (k + m))

theorem cTauGCoeff_def {ι : Type*} (ψ φ : ℕ → HOp ι) (a_tau : ℕ → HVec ι) (m : ℕ) :
    cTauGCoeff ψ φ a_tau m = ∑' k : ℕ, conjOp (ψ k) (cTauGVec φ a_tau (k + m)) := by rfl

/-- Action `(Φᵀ a)_n = ∑' k, φ(k)ᵀ a(k + n)`. -/
def phiTransposeAction {ι : Type*} (φ : ℕ → HOp ι) (a : ℕ → HVec ι) (n : ℕ) : HVec ι :=
  ∑' k : ℕ, transposeOp (φ k) (a (k + n))

theorem phiTransposeAction_def {ι : Type*} (φ : ℕ → HOp ι) (a : ℕ → HVec ι) (n : ℕ) :
    phiTransposeAction φ a n = ∑' k : ℕ, transposeOp (φ k) (a (k + n)) := by rfl

/-- Action `(\widetilde{Φ} a)_m = ∑' k, φ(m + k)ᵀ a(k)`. -/
def phiTildeAction {ι : Type*} (φ : ℕ → HOp ι) (a : ℕ → HVec ι) (m : ℕ) : HVec ι :=
  ∑' k : ℕ, transposeOp (φ (m + k)) (a k)

theorem phiTildeAction_def {ι : Type*} (φ : ℕ → HOp ι) (a : ℕ → HVec ι) (m : ℕ) :
    phiTildeAction φ a m = ∑' k : ℕ, transposeOp (φ (m + k)) (a k) := by rfl

/-- Strictly negative-frequency trigonometric series `∑' m : ℕ, e^{-i x (m + 1)} • v (m + 1)`. -/
def vecSeriesMinusOne {ι : Type*} (v : ℕ → HVec ι) (x : ℝ) : HVec ι :=
  ∑' m : ℕ, cexp (-I * x * (m + 1 : ℕ)) • v (m + 1)

theorem vecSeriesMinusOne_def {ι : Type*} (v : ℕ → HVec ι) (x : ℝ) :
    vecSeriesMinusOne v x = ∑' m : ℕ, cexp (-I * x * (m + 1 : ℕ)) • v (m + 1) := by rfl

/-- Signal-component factored residual vector
`r^0_{τ,f}(e^{-ix}) = r_τ(e^{ix}) + C_{τ,g}(e^{-ix})`. -/
def factoredR0F {ι : Type*} (θ ψ φ : ℕ → HOp ι) (b a_tau : ℕ → HVec ι) (x : ℝ) : HVec ι :=
  trigSeries (rTauCoeff θ b) x + vecSeriesMinusOne (cTauGCoeff ψ φ a_tau) x

theorem factoredR0F_def {ι : Type*} (θ ψ φ : ℕ → HOp ι) (b a_tau : ℕ → HVec ι) (x : ℝ) :
    factoredR0F θ ψ φ b a_tau x =
      trigSeries (rTauCoeff θ b) x + vecSeriesMinusOne (cTauGCoeff ψ φ a_tau) x := by rfl

/-- Noise-component factored residual vector
`r^0_{τ,g}(e^{-ix}) = (1 - e^{-ixτ})^d r^0_{τ,f}(e^{-ix}) - Θ_τ(e^{-ix})ᵀ A(e^{ix})`. -/
def factoredR0G {ι : Type*} (d τ : ℕ) (θ ψ φ : ℕ → HOp ι) (b a a_tau : ℕ → HVec ι)
    (x : ℝ) : HVec ι :=
  (1 - cexp (-I * x * τ)) ^ d • factoredR0F θ ψ φ b a_tau x -
    transposeOp (causalSeries θ x) (trigSeries a x)

theorem factoredR0G_def {ι : Type*} (d τ : ℕ) (θ ψ φ : ℕ → HOp ι) (b a a_tau : ℕ → HVec ι)
    (x : ℝ) :
    factoredR0G d τ θ ψ φ b a a_tau x =
      (1 - cexp (-I * x * τ)) ^ d • factoredR0F θ ψ φ b a_tau x -
        transposeOp (causalSeries θ x) (trigSeries a x) := by rfl

/-- Factored residual spectral characteristic `\widetilde{h}_τ(x)`. -/
def hTildeTau {ι : Type*} (d τ : ℕ) (ψ θ φ : ℕ → HOp ι) (b a_tau : ℕ → HVec ι) (x : ℝ) :
    HVec ι :=
  incFactor d τ x • transposeOp (causalSeries ψ x)
    (trigSeries (rTauCoeff θ b) x + vecSeriesMinusOne (cTauGCoeff ψ φ a_tau) x)

theorem hTildeTau_def {ι : Type*} (d τ : ℕ) (ψ θ φ : ℕ → HOp ι) (b a_tau : ℕ → HVec ι)
    (x : ℝ) :
    hTildeTau d τ ψ θ φ b a_tau x =
      incFactor d τ x • transposeOp (causalSeries ψ x)
        (trigSeries (rTauCoeff θ b) x + vecSeriesMinusOne (cTauGCoeff ψ φ a_tau) x) := by rfl

/-- `hTildeTau` expressed via `factoredR0F`. -/
theorem hTildeTau_eq_factoredR0F {ι : Type*} (d τ : ℕ) (ψ θ φ : ℕ → HOp ι)
    (b a_tau : ℕ → HVec ι) (x : ℝ) :
    hTildeTau d τ ψ θ φ b a_tau x =
      incFactor d τ x • transposeOp (causalSeries ψ x) (factoredR0F θ ψ φ b a_tau x) := by rfl

/-- Four-integral factored mean-square error representation. -/
def factoredIntegralMse {ι : Type*} (d τ : ℕ) (a a_tau : ℕ → HVec ι) (f g : ℝ → HOp ι)
    (hTilde : ℝ → HVec ι) : ℝ :=
  ((2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
    (spectralPairing (g x) (trigSeries a x) (trigSeries a x)).re) +
  ((2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
    (spectralPairing (combinedDensity d f g x) (hTilde x) (hTilde x)).re) -
  ((2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
    (((I * x) ^ d / (1 - cexp (-I * x * τ)) ^ d) *
      spectralPairing (g x) (hTilde x) (trigSeries a_tau x)).re) -
  ((2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
    (((-I * x) ^ d / (1 - cexp (I * x * τ)) ^ d) *
      spectralPairing (g x) (trigSeries a_tau x) (hTilde x)).re)

theorem factoredIntegralMse_def {ι : Type*} (d τ : ℕ) (a a_tau : ℕ → HVec ι) (f g : ℝ → HOp ι)
    (hTilde : ℝ → HVec ι) :
    factoredIntegralMse d τ a a_tau f g hTilde =
      ((2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
        (spectralPairing (g x) (trigSeries a x) (trigSeries a x)).re) +
      ((2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
        (spectralPairing (combinedDensity d f g x) (hTilde x) (hTilde x)).re) -
      ((2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
        (((I * x) ^ d / (1 - cexp (-I * x * τ)) ^ d) *
          spectralPairing (g x) (hTilde x) (trigSeries a_tau x)).re) -
      ((2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
        (((-I * x) ^ d / (1 - cexp (I * x * τ)) ^ d) *
          spectralPairing (g x) (trigSeries a_tau x) (hTilde x)).re) := by rfl

/-- Exact repaired algebraic mean-square error formula derived from Parseval's identity. -/
def repairedAlgebraicMse {ι : Type*} (ψ φ θ : ℕ → HOp ι) (a b a_tau : ℕ → HVec ι) : ℝ :=
  (∑' n : ℕ, ‖phiTransposeAction φ a n‖ ^ 2) + (∑' m : ℕ, ‖phiTildeAction φ a (m + 1)‖ ^ 2) +
  (∑' m : ℕ, ‖rTauCoeff θ b m‖ ^ 2) - (∑' m : ℕ, ‖cTauGCoeff ψ φ a_tau (m + 1)‖ ^ 2) -
  2 * (∑' m : ℕ, inner ℂ (zAction ψ φ a_tau m) (rTauCoeff θ b m)).re

theorem repairedAlgebraicMse_def {ι : Type*} (ψ φ θ : ℕ → HOp ι) (a b a_tau : ℕ → HVec ι) :
    repairedAlgebraicMse ψ φ θ a b a_tau =
      (∑' n : ℕ, ‖phiTransposeAction φ a n‖ ^ 2) + (∑' m : ℕ, ‖phiTildeAction φ a (m + 1)‖ ^ 2) +
      (∑' m : ℕ, ‖rTauCoeff θ b m‖ ^ 2) - (∑' m : ℕ, ‖cTauGCoeff ψ φ a_tau (m + 1)‖ ^ 2) -
      2 * (∑' m : ℕ, inner ℂ (zAction ψ φ a_tau m) (rTauCoeff θ b m)).re := by rfl

/-! ### 2. Private Two-Sided Fourier and Parseval Helpers -/

section ParsevalHelpers

private abbrev Iocπ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
private abbrev uIocπ : Measure ℝ := volume.restrict (Set.uIoc (-Real.pi) Real.pi)

private lemma pi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

private lemma inner_re_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) :
    (inner ℂ v v).re = ‖v‖ ^ 2 := by
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]

private lemma norm_exp_mul_I_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : ℝ) (k : ℤ) (u : E) : ‖cexp (I * x * k) • u‖ = ‖u‖ := by
  rw [norm_smul, show I * (x : ℂ) * (k : ℂ) = ((x * k : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I, one_mul]

private lemma norm_exp_nat_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : ℝ) (k : ℕ) (u : E) : ‖cexp (I * x * k) • u‖ = ‖u‖ := by
  simpa using norm_exp_mul_I_smul x (k : ℤ) u

private lemma norm_exp_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : ℝ) (k : ℕ) (u : E) : ‖cexp (-I * x * k) • u‖ = ‖u‖ := by
  simpa using norm_exp_mul_I_smul x (-(k : ℤ)) u

private lemma smul_tsum_eq {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) {f : α → E} (hf : Summable f) : c • ∑' a, f a = ∑' a, c • f a :=
  (c • ContinuousLinearMap.id ℂ E).map_tsum hf

private lemma tsum_apply_clm {α ι : Type*} {A : α → HOp ι} (hA : Summable A) (x : HVec ι) :
    (∑' a, A a) x = ∑' a, A a x :=
  (ContinuousLinearMap.apply ℂ (HVec ι) x).map_tsum hA

private lemma norm_op_op_vec_le {ι : Type*} (A B : HOp ι) (v : HVec ι) :
    ‖A (B v)‖ ≤ ‖A‖ * ‖B‖ * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm A (B v)).trans <| by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm B v) (norm_nonneg _)

private lemma summable_sq_norm {α E : Type*} [NormedAddCommGroup E] {u : α → E}
    (hu : Summable fun a ↦ ‖u a‖) : Summable fun a ↦ ‖u a‖ ^ 2 :=
  ((hu.mul_of_nonneg hu (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).comp_injective
    (i := fun a ↦ (a, a)) fun _ _ h ↦ (Prod.ext_iff.mp h).1).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun _ ↦ by dsimp only [Function.comp_apply]; rw [sq]

private lemma summable_inner_diag {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v : α → E} (hu : Summable fun a ↦ ‖u a‖) (hv : Summable fun a ↦ ‖v a‖) :
    Summable fun a ↦ inner ℂ (u a) (v a) :=
  ((hu.mul_of_nonneg hv (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).comp_injective
    (i := fun a ↦ (a, a)) fun _ _ h ↦ (Prod.ext_iff.mp h).1).of_norm_bounded
    fun _ ↦ norm_inner_le_norm (𝕜 := ℂ) _ _

private lemma prod_tsum_facts {α β E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : α → β → E} {g : α × β → ℝ} (hg : Summable g) (hfg : ∀ p, ‖f p.1 p.2‖ ≤ g p) :
    (Summable fun p : α × β ↦ f p.1 p.2) ∧ (∀ a, Summable (f a)) ∧ (∀ b, Summable fun a ↦ f a b) ∧
      Summable fun a ↦ ‖∑' b, f a b‖ := by
  have hfs : Summable fun p : α × β ↦ f p.1 p.2 := hg.of_norm_bounded hfg
  have hrg : ∀ a, Summable fun b ↦ g (a, b) := fun a ↦
    hg.comp_injective (i := Prod.mk a) fun _ _ h ↦ (Prod.ext_iff.mp h).2
  refine ⟨hfs, fun a ↦ hfs.comp_injective (i := Prod.mk a) fun _ _ h ↦ (Prod.ext_iff.mp h).2,
    fun b ↦ hfs.comp_injective (i := fun a ↦ (a, b)) fun _ _ h ↦ (Prod.ext_iff.mp h).1,
    ((hg.hasSum.prod_fiberwise fun a ↦ (hrg a).hasSum).summable).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun a ↦ ?_⟩
  have hfn := (hrg a).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun b ↦ hfg (a, b)
  exact (norm_tsum_le_tsum_norm hfn).trans
    (Summable.tsum_le_tsum (fun b ↦ hfg (a, b)) hfn (hrg a))

private lemma tsum_shift_nat {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (f : ℕ → E)
    (m : ℕ) (h0 : ∀ r < m, f r = 0) : ∑' r : ℕ, f r = ∑' s : ℕ, f (s + m) := by
  have hi : Function.Injective (fun s : ℕ ↦ s + m) := fun _ _ h ↦ by dsimp at h; omega
  rw [← hi.tsum_eq]
  intro r hr
  simp only [Function.mem_support, ne_eq] at hr
  have hge : m ≤ r := by by_contra hlt; exact hr (h0 r (lt_of_not_ge hlt))
  exact ⟨r - m, by dsimp; omega⟩

private lemma integral_exp_mul_I_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [CompleteSpace E] (k : ℤ) (u : E) :
    (2 * Real.pi : ℂ)⁻¹ • ∫ x in (-Real.pi)..Real.pi, cexp (I * x * k) • u =
      if k = 0 then u else 0 := by
  rw [intervalIntegral.integral_smul_const, integral_cexp_int_mul]
  split_ifs with hk
  · rw [smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_smul]
  · simp

private lemma integral_tsum_exp_mul_I_smul {α E : Type*} [Countable α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [CompleteSpace E] (k : α → ℤ) (c : α → E) (hc : Summable fun a ↦ ‖c a‖) :
    (2 * Real.pi : ℂ)⁻¹ • ∫ x in (-Real.pi)..Real.pi,
      ∑' a : α, cexp (I * x * k a) • c a =
      ∑' a : α, if k a = 0 then c a else 0 := by
  rw [intervalIntegral.integral_of_le pi_le]
  have hnorm : Summable fun a : α ↦
      ∫ x in Ioc (-Real.pi) Real.pi, ‖cexp (I * x * k a) • c a‖ := by
    rw [show (fun a : α ↦ ∫ x in Ioc (-Real.pi) Real.pi, ‖cexp (I * x * k a) • c a‖) =
      fun a ↦ (2 * Real.pi) * ‖c a‖ from funext fun a ↦ by
        simp_rw [norm_exp_mul_I_smul, setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioc_of_le pi_le]; ring_nf]
    exact hc.mul_left (2 * Real.pi)
  have hsi : Summable fun a : α ↦ ∫ x in Ioc (-Real.pi) Real.pi, cexp (I * x * k a) • c a :=
    hnorm.of_norm_bounded fun _ ↦ norm_integral_le_integral_norm _
  rw [← integral_tsum_of_summable_integral_norm
    (fun _ ↦ Continuous.integrableOn_Ioc (by fun_prop)) hnorm, smul_tsum_eq _ hsi]
  exact tsum_congr fun a ↦ by
    rw [← intervalIntegral.integral_of_le pi_le]
    exact integral_exp_mul_I_smul (k a) (c a)

private lemma tsum_inner_tsum {α β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {u : α → E} {v : β → E}
    (hu : Summable fun a ↦ ‖u a‖) (hv : Summable fun b ↦ ‖v b‖) :
    inner ℂ (∑' a, u a) (∑' b, v b) = ∑' p : α × β, inner ℂ (u p.1) (v p.2) := by
  have hf := prod_tsum_facts (f := fun a b ↦ inner ℂ (u a) (v b))
    (hu.mul_of_nonneg hv (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
    fun p ↦ norm_inner_le_norm (𝕜 := ℂ) (u p.1) (v p.2)
  rw [hf.1.tsum_prod' hf.2.1]
  have hl : ∀ y : E, inner ℂ (∑' a, u a) y = ∑' a, inner ℂ (u a) y := fun y ↦ by
    calc inner ℂ (∑' a, u a) y
        = starRingEnd ℂ (inner ℂ y (∑' a, u a)) := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ (∑' a, inner ℂ y (u a)) := by
          rw [show inner ℂ y (∑' a, u a) = ∑' a, inner ℂ y (u a) from by
            simpa only [innerSL_apply_apply] using (innerSL ℂ y).map_tsum hu.of_norm]
      _ = ∑' a, starRingEnd ℂ (inner ℂ y (u a)) := RCLike.conjCLE.map_tsum
      _ = ∑' a, inner ℂ (u a) y := tsum_congr fun _ ↦ inner_conj_symm _ _
  rw [hl (∑' b, v b)]
  exact tsum_congr fun a ↦ by
    simpa only [innerSL_apply_apply] using (innerSL ℂ (u a)).map_tsum hv.of_norm

private lemma tsum_op_apply_tsum_vec {α β ι : Type*} {A : α → HOp ι} {v : β → HVec ι}
    (hA : Summable fun a ↦ ‖A a‖) (hv : Summable fun b ↦ ‖v b‖) :
    (∑' a, A a) (∑' b, v b) = ∑' p : α × β, A p.1 (v p.2) := by
  have hf := prod_tsum_facts (f := fun a b ↦ A a (v b))
    (hA.mul_of_nonneg hv (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
    fun p ↦ ContinuousLinearMap.le_opNorm (A p.1) (v p.2)
  rw [hf.1.tsum_prod' hf.2.1, tsum_apply_clm hA.of_norm]
  exact tsum_congr fun a ↦ (A a).map_tsum hv.of_norm

private lemma parseval_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {c d : ℤ → E} (hc : Summable fun n : ℤ ↦ ‖c n‖)
    (hd : Summable fun n : ℤ ↦ ‖d n‖) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
      inner ℂ (∑' n : ℤ, cexp (I * x * n) • c n) (∑' m : ℤ, cexp (I * x * m) • d m) =
      ∑' n : ℤ, inner ℂ (c n) (d n) := by
  have hfun : (fun x : ℝ ↦ inner ℂ (∑' n : ℤ, cexp (I * x * n) • c n)
      (∑' m : ℤ, cexp (I * x * m) • d m)) = fun x : ℝ ↦
      ∑' p : ℤ × ℤ, cexp (I * x * ((p.2 - p.1 : ℤ) : ℂ)) * inner ℂ (c p.1) (d p.2) :=
    funext fun x ↦ by
      rw [tsum_inner_tsum (by simpa [norm_exp_mul_I_smul] using hc)
        (by simpa [norm_exp_mul_I_smul] using hd)]
      refine tsum_congr fun p ↦ ?_
      rw [inner_smul_left, inner_smul_right]
      have hst : starRingEnd ℂ (cexp (I * x * p.1)) = cexp (-I * x * p.1) := by
        rw [← exp_conj]; congr 1; simp [conj_I]
      change starRingEnd ℂ (cexp (I * x * p.1)) *
          (cexp (I * x * p.2) * inner ℂ (c p.1) (d p.2)) = _
      rw [hst, ← mul_assoc, ← exp_add]; congr 2; push_cast; ring
  have hnorm : Summable fun p : ℤ × ℤ ↦ ‖inner ℂ (c p.1) (d p.2)‖ :=
    (hc.mul_of_nonneg hd (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun p ↦ norm_inner_le_norm (𝕜 := ℂ) (c p.1) (d p.2)
  have hint := integral_tsum_exp_mul_I_smul (fun p : ℤ × ℤ ↦ p.2 - p.1)
    (fun p : ℤ × ℤ ↦ inner ℂ (c p.1) (d p.2)) hnorm
  simp only [smul_eq_mul] at hint
  rw [hfun, hint, show (fun p : ℤ × ℤ ↦ if p.2 - p.1 = 0 then inner ℂ (c p.1) (d p.2) else 0) =
    fun p : ℤ × ℤ ↦ if p.2 = p.1 then inner ℂ (c p.1) (d p.2) else 0 by
      funext p; simp [sub_eq_zero]]
  have hinj : Function.Injective (fun n : ℤ ↦ (n, n)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  rw [← hinj.tsum_eq]
  · exact tsum_congr fun _ ↦ by simp
  · rintro ⟨a, b⟩ hab
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hab
    exact ⟨a, Prod.ext rfl hab.1.symm⟩

private lemma parseval_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {c : ℤ → E} (hc : Summable fun n : ℤ ↦ ‖c n‖) :
    (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
      ‖∑' n : ℤ, cexp (I * x * n) • c n‖ ^ 2 = ∑' n : ℤ, ‖c n‖ ^ 2 := by
  have hpc := congrArg Complex.re (parseval_inner hc hc)
  have hlhs : ((2 * Real.pi : ℂ)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
      inner ℂ (∑' n : ℤ, cexp (I * x * n) • c n) (∑' m : ℤ, cexp (I * x * m) • c m)).re =
      (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
        ‖∑' n : ℤ, cexp (I * x * n) • c n‖ ^ 2 := by
    rw [show (fun x : ℝ ↦ inner ℂ (∑' n : ℤ, cexp (I * x * n) • c n)
        (∑' m : ℤ, cexp (I * x * m) • c m)) =
      fun x : ℝ ↦ ((‖∑' n : ℤ, cexp (I * x * n) • c n‖ ^ 2 : ℝ) : ℂ) from funext fun x ↦ by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl,
      intervalIntegral.integral_ofReal,
      show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      re_ofReal_mul, ofReal_re]
  have hrhs : (∑' n : ℤ, inner ℂ (c n) (c n)).re = ∑' n : ℤ, ‖c n‖ ^ 2 := by
    rw [← reCLM_apply, reCLM.map_tsum (summable_inner_diag hc hc)]
    exact tsum_congr fun n ↦ by rw [reCLM_apply, inner_re_self]
  linarith [hpc, hlhs, hrhs]

private lemma sub_cexp_ne_zero {τ : ℕ} {x : ℝ} (h : cexp (I * x * τ) ≠ 1) :
    (1 : ℂ) - cexp (I * x * τ) ≠ 0 :=
  sub_ne_zero.mpr h.symm

private lemma sub_cexp_neg_ne_zero {τ : ℕ} {x : ℝ} (h : cexp (I * x * τ) ≠ 1) :
    (1 : ℂ) - cexp (-I * x * τ) ≠ 0 := by
  rw [show (1 : ℂ) - cexp (-I * x * τ) = starRingEnd ℂ ((1 : ℂ) - cexp (I * x * τ)) by
    simp [← exp_conj]]
  exact star_ne_zero.mpr (sub_cexp_ne_zero h)

end ParsevalHelpers

/-- Adjoint sandwich identity `spectralPairing M (Aᵀ u) (Aᵀ v) = spectralPairing (A M A†) u v`. -/
theorem spectralPairing_transposeOp_both {ι : Type*} (M A : HOp ι) (u v : HVec ι) :
    spectralPairing M (transposeOp A u) (transposeOp A v) =
      spectralPairing (A ∘L M ∘L A.adjoint) u v := by
  rw [spectralPairing_def, spectralPairing_def, transposeOp_apply, transposeOp_apply,
    conjVec_conjVec, ContinuousLinearMap.adjoint_inner_left]
  simp [ContinuousLinearMap.comp_apply]

/-- Quadratic identity `(spectralPairing (A ∘L A†) u u).re = ‖Aᵀ u‖ ^ 2`. -/
theorem spectralPairing_comp_adjoint_self_re {ι : Type*} (A : HOp ι) (u : HVec ι) :
    (spectralPairing (A ∘L A.adjoint) u u).re = ‖transposeOp A u‖ ^ 2 := by
  rw [spectralPairing_eq_vecPairing, vecPairing_comp_adjoint_conjVec, inner_re_self]

/-! ### 3. Factored Spectral Characteristics and Mean-Square Error Theorem -/

section Theorem41

variable {ι : Type*} {d τ : ℕ} {ψ θ φ : ℕ → HOp ι} {a b a_tau : ℕ → HVec ι}
  {f g pInv : ℝ → HOp ι} {hTau : ℝ → HVec ι}

/-- `Φ`-factorization `c_{τ,g}(m) = ∑' l, \overline{φ(l)} (\widetilde{Φ} a^τ)_{l + m}`. -/
theorem cTauGVec_eq_tsum_conjOp_phiTildeAction (hφ : Summable fun l ↦ ‖φ l‖)
    (ha : Summable fun k ↦ ‖a_tau k‖) (m : ℕ) :
    cTauGVec φ a_tau m = ∑' l : ℕ, conjOp (φ l) (phiTildeAction φ a_tau (l + m)) := by
  have hF := prod_tsum_facts
    ((ha.mul_of_nonneg hφ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_right
      (∑' r, ‖φ r‖))
    (f := fun k l ↦ conjOp (φ l) (transposeOp (φ (l + m + k)) (a_tau k))) fun ⟨k, l⟩ ↦
      (norm_op_op_vec_le _ _ _).trans <| by
        simp only [norm_conjOp, norm_transposeOp]
        rw [show ‖φ l‖ * ‖φ (l + m + k)‖ * ‖a_tau k‖ =
          ‖a_tau k‖ * ‖φ l‖ * ‖φ (l + m + k)‖ by ring]
        exact mul_le_mul_of_nonneg_left (hφ.le_tsum _ fun _ _ ↦ norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [cTauGVec_def, show (fun k : ℕ ↦ conjOp (gFourierCoeff φ (m + k : ℤ)) (a_tau k)) =
      fun k : ℕ ↦ ∑' l, conjOp (φ l) (transposeOp (φ (l + m + k)) (a_tau k)) from
      funext fun k ↦ by
        have hgs := summable_gFourierCoeff_term hφ (m + k : ℤ)
        rw [gFourierCoeff_def, conjOp_tsum hgs, tsum_apply_clm (summable_conjOp hgs)]
        refine tsum_congr fun l ↦ ?_
        have h0 : 0 ≤ ((m + k : ℤ) + l) := by omega
        rw [show Int.toNat ((m + k : ℤ) + l) = l + m + k by omega]
        simp only [h0, ↓reduceIte, conjOp_comp, ContinuousLinearMap.comp_apply, transposeOp_def],
    (Summable.tsum_comm' (f := fun k l ↦ conjOp (φ l) (transposeOp (φ (l + m + k)) (a_tau k)))
      hF.1 hF.2.1 hF.2.2.1).symm]
  exact tsum_congr fun l ↦ ((conjOp (φ l)).map_tsum ((ha.mul_left (∑' r, ‖φ r‖)).of_norm_bounded
    fun k ↦ (ContinuousLinearMap.le_opNorm _ _).trans (by
      rw [norm_transposeOp]
      exact mul_le_mul_of_nonneg_right
        (hφ.le_tsum _ fun _ _ ↦ norm_nonneg _) (norm_nonneg _)))).symm

/-- Pointwise quadratic error decomposition in terms of `factoredR0F` and `factoredR0G`. -/
theorem mseIntegrand_eq_factoredR0 {x : ℝ} (hψ : Summable fun k ↦ ‖ψ k‖)
    (hθ : Summable fun k ↦ ‖θ k‖)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hx : x ≠ 0)
    (hh : incFactor d τ x • trigSeries b x - hTau x = hTildeTau d τ ψ θ φ b a_tau x) :
    mseIntegrand d τ f g (trigSeries b) (trigSeries a) hTau x =
      incWeight d τ x *
        (spectralPairing (causalSeries ψ x ∘L f x ∘L (causalSeries ψ x).adjoint)
          (factoredR0F θ ψ φ b a_tau x) (factoredR0F θ ψ φ b a_tau x)).re +
      (spectralPairing (causalSeries ψ x ∘L g x ∘L (causalSeries ψ x).adjoint)
        (factoredR0G d τ θ ψ φ b a a_tau x) (factoredR0G d τ θ ψ φ b a a_tau x)).re := by
  have h1 : incFactor d τ x • trigSeries b x - hTau x =
      incFactor d τ x • transposeOp (causalSeries ψ x) (factoredR0F θ ψ φ b a_tau x) := by
    rw [hh, hTildeTau_eq_factoredR0F]
  have hA : trigSeries a x =
      transposeOp (causalSeries ψ x) (transposeOp (causalSeries θ x) (trigSeries a x)) := by
    change trigSeries a x =
      (transposeOp (causalSeries ψ x) ∘L transposeOp (causalSeries θ x)) (trigSeries a x)
    rw [← transposeOp_comp, causalSeries_comp_eq_one hθ hψ hθψ x, transposeOp_one]
    simp
  have hix : (I * x) ^ d * incFactor d τ x = (1 - cexp (-I * x * τ)) ^ d := by
    rw [incFactor_def, mul_div_cancel₀ _ (pow_ne_zero d (by simp [hx]))]
  have h2 : (I * x) ^ d • (incFactor d τ x • trigSeries b x - hTau x) - trigSeries a x =
      transposeOp (causalSeries ψ x) (factoredR0G d τ θ ψ φ b a a_tau x) := by
    rw [h1, smul_smul, hix, ← map_smul]
    conv_lhs => rhs; rw [hA]
    rw [← map_sub, factoredR0G_def]
  rw [mseIntegrand_def, h2, h1, add_re, spectralPairing_smul_left, spectralPairing_smul_right,
    ← mul_assoc, incFactor_mul_star_self, re_ofReal_mul, spectralPairing_transposeOp_both,
    spectralPairing_transposeOp_both]

/-- Two-sided `ℤ`-indexed vector sequence built from `u` on `n ≥ 0` and `v (m + 1)` on `-(m + 1)`.
-/
def twoSidedSeq (u v : ℕ → HVec ι) : ℤ → HVec ι := Int.rec u (fun m ↦ v (m + 1))

theorem twoSidedSeq_def (u v : ℕ → HVec ι) :
    twoSidedSeq u v = Int.rec u (fun m ↦ v (m + 1)) := by rfl

/-- Evaluation of `twoSidedSeq u v` at nonnegative integer indices. -/
theorem twoSidedSeq_ofNat (u v : ℕ → HVec ι) (n : ℕ) :
    twoSidedSeq u v (n : ℤ) = u n := by rfl

/-- Evaluation of `twoSidedSeq u v` at negative integer indices `Int.negSucc m`. -/
theorem twoSidedSeq_negSucc (u v : ℕ → HVec ι) (m : ℕ) :
    twoSidedSeq u v (Int.negSucc m) = v (m + 1) := by rfl

/-- `ℓ¹`-summability of `twoSidedSeq u v` from `ℓ¹`-summability of `u` and shifted `v`. -/
theorem summable_twoSidedSeq {u v : ℕ → HVec ι}
    (hu : Summable fun n ↦ ‖u n‖) (hv : Summable fun m ↦ ‖v (m + 1)‖) :
    Summable fun n : ℤ ↦ ‖twoSidedSeq u v n‖ :=
  Summable.of_nat_of_neg_add_one hu (hv.congr fun m ↦ by
    rw [show -(↑m + 1 : ℤ) = Int.negSucc m from (Int.negSucc_eq m).symm, twoSidedSeq_negSucc])

/-- Splitting the two-sided trigonometric series of `twoSidedSeq u v` into `trigSeries u` and
`vecSeriesMinusOne v`. -/
theorem tsum_exp_twoSidedSeq {u v : ℕ → HVec ι}
    (hu : Summable fun n ↦ ‖u n‖) (hv : Summable fun m ↦ ‖v (m + 1)‖) (x : ℝ) :
    ∑' n : ℤ, cexp (I * x * n) • twoSidedSeq u v n =
      trigSeries u x + vecSeriesMinusOne v x := by
  have heq : (fun n : ℤ ↦ cexp (I * x * n) • twoSidedSeq u v n) =
      Int.rec (fun n : ℕ ↦ cexp (I * x * n) • u n)
        (fun m : ℕ ↦ cexp (-I * x * (m + 1 : ℕ)) • v (m + 1)) := by
    funext n
    cases n with
    | ofNat _ => rfl
    | negSucc m =>
      rw [twoSidedSeq_negSucc]; congr 1; congr 1; simp only [Int.negSucc_eq]; push_cast; ring
  rw [heq, tsum_int_rec (hu.of_norm_bounded fun n ↦ (norm_exp_nat_smul x n _).le)
    (hv.of_norm_bounded fun m ↦ (norm_exp_neg_smul x (m + 1) _).le), trigSeries_def,
    vecSeriesMinusOne_def]

/-- Continuity of the two-sided trigonometric series of `twoSidedSeq u v`. -/
theorem continuous_twoSided_fourier {u v : ℕ → HVec ι}
    (hu : Summable fun n ↦ ‖u n‖) (hv : Summable fun m ↦ ‖v (m + 1)‖) :
    Continuous fun x : ℝ ↦ ∑' n : ℤ, cexp (I * x * n) • twoSidedSeq u v n :=
  continuous_tsum (fun _ ↦ by fun_prop) (summable_twoSidedSeq hu hv)
    fun n x ↦ (norm_exp_mul_I_smul x n _).le

/-- Two-sided Parseval `L²`-norm identity for `twoSidedSeq u v`. -/
theorem parseval_twoSided_norm_sq {u v : ℕ → HVec ι}
    (hu : Summable fun n ↦ ‖u n‖) (hv : Summable fun m ↦ ‖v (m + 1)‖) :
    (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
      ‖∑' n : ℤ, cexp (I * x * n) • twoSidedSeq u v n‖ ^ 2 =
      (∑' n : ℕ, ‖u n‖ ^ 2) + (∑' m : ℕ, ‖v (m + 1)‖ ^ 2) := by
  rw [parseval_norm_sq (summable_twoSidedSeq hu hv),
    show (fun n : ℤ ↦ ‖twoSidedSeq u v n‖ ^ 2) =
      Int.rec (fun n : ℕ ↦ ‖u n‖ ^ 2) (fun m : ℕ ↦ ‖v (m + 1)‖ ^ 2) from
      by funext n; cases n <;> rfl,
    tsum_int_rec (summable_sq_norm hu) (summable_sq_norm hv)]

/-- Two-sided Parseval real inner-product identity sharing negative-frequency coefficients `v`. -/
theorem parseval_twoSided_inner_re {u₁ u₂ v : ℕ → HVec ι}
    (hu₁ : Summable fun n ↦ ‖u₁ n‖) (hu₂ : Summable fun n ↦ ‖u₂ n‖)
    (hv : Summable fun m ↦ ‖v (m + 1)‖) :
    (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
      (inner ℂ (∑' n : ℤ, cexp (I * x * n) • twoSidedSeq u₁ v n)
        (∑' m : ℤ, cexp (I * x * m) • twoSidedSeq u₂ v m)).re =
      (∑' m : ℕ, inner ℂ (u₁ m) (u₂ m)).re + (∑' m : ℕ, ‖v (m + 1)‖ ^ 2) := by
  have hpi := congrArg Complex.re (parseval_inner (summable_twoSidedSeq hu₁ hv)
    (summable_twoSidedSeq hu₂ hv))
  have hc : Continuous fun x : ℝ ↦
      inner ℂ (∑' n : ℤ, cexp (I * x * n) • twoSidedSeq u₁ v n)
        (∑' m : ℤ, cexp (I * x * m) • twoSidedSeq u₂ v m) :=
    continuous_inner.comp ((continuous_twoSided_fourier hu₁ hv).prodMk
      (continuous_twoSided_fourier hu₂ hv))
  have hlhs : ((2 * Real.pi : ℂ)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
      inner ℂ (∑' n : ℤ, cexp (I * x * n) • twoSidedSeq u₁ v n)
        (∑' m : ℤ, cexp (I * x * m) • twoSidedSeq u₂ v m)).re =
      (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi,
        (inner ℂ (∑' n : ℤ, cexp (I * x * n) • twoSidedSeq u₁ v n)
          (∑' m : ℤ, cexp (I * x * m) • twoSidedSeq u₂ v m)).re := by
    rw [show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      re_ofReal_mul]
    exact congrArg ((2 * Real.pi)⁻¹ * ·)
      (intervalIntegral.intervalIntegral_re (hc.intervalIntegrable (-Real.pi) Real.pi)).symm
  have hneg := summable_inner_diag hv hv
  have hsplit : (∑' n : ℤ, inner ℂ (twoSidedSeq u₁ v n) (twoSidedSeq u₂ v n)).re =
      (∑' m : ℕ, inner ℂ (u₁ m) (u₂ m)).re + (∑' m : ℕ, ‖v (m + 1)‖ ^ 2) := by
    rw [show (fun n : ℤ ↦ inner ℂ (twoSidedSeq u₁ v n) (twoSidedSeq u₂ v n)) =
      Int.rec (fun m : ℕ ↦ inner ℂ (u₁ m) (u₂ m)) (fun m : ℕ ↦ inner ℂ (v (m + 1)) (v (m + 1)))
      from by funext n; cases n <;> rfl, tsum_int_rec (summable_inner_diag hu₁ hu₂) hneg, add_re]
    congr 1
    rw [← reCLM_apply, reCLM.map_tsum hneg]
    exact tsum_congr fun _ ↦ by rw [reCLM_apply, inner_re_self]
  linarith [hpi, hlhs, hsplit]

private def intNatProdEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun q := match q.1 with | Int.ofNat k => (q.2, q.2 + k) | Int.negSucc m => (m + 1 + q.2, q.2)
  invFun p := ((p.2 : ℤ) - p.1, min p.1 p.2)
  left_inv q := by
    rcases q with ⟨k | m, r⟩
    · simp only [Int.ofNat_eq_natCast, Nat.cast_add, add_sub_cancel_left,
        min_eq_left (Nat.le_add_right r k)]
    · simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one]; exact Prod.ext (by omega) (by omega)
  right_inv p := by
    rcases p with ⟨p, q⟩; by_cases h : p ≤ q
    · have hsub : (q : ℤ) - p = Int.ofNat (q - p) := by rw [Int.ofNat_eq_natCast]; omega
      dsimp only; rw [hsub]; dsimp only
      rw [min_eq_left h]; exact Prod.ext rfl (by omega)
    · have hsub : (q : ℤ) - p = Int.negSucc (p - q - 1) := by rw [Int.negSucc_eq]; omega
      dsimp only; rw [hsub]; dsimp only
      rw [min_eq_right (le_of_not_ge h)]; exact Prod.ext (by omega) rfl

private lemma intNatProdEquiv_ofNat (k r : ℕ) :
    intNatProdEquiv (Int.ofNat k, r) = (r, r + k) := rfl

private lemma intNatProdEquiv_negSucc (m r : ℕ) :
    intNatProdEquiv (Int.negSucc m, r) = (m + 1 + r, r) := rfl

/-- `ℓ¹`-summability of `rTauCoeff C v` and shifted `cTauOneCoeff C v`. -/
theorem summable_rTau_and_cTauOne {C : ℕ → HOp ι} {v : ℕ → HVec ι}
    (hC : Summable fun k ↦ ‖C k‖) (hv : Summable fun j ↦ ‖v j‖) :
    (Summable fun n ↦ ‖rTauCoeff C v n‖) ∧ (Summable fun m ↦ ‖cTauOneCoeff C v (m + 1)‖) := by
  have hf := prod_tsum_facts ((hC.mul_of_nonneg hv (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _)).comp_injective intNatProdEquiv.injective)
    (f := fun (n : ℤ) (r : ℕ) ↦ transposeOp (C (intNatProdEquiv (n, r)).1)
      (v (intNatProdEquiv (n, r)).2)) fun _ ↦ (ContinuousLinearMap.le_opNorm _ _).trans (by simp)
  exact ⟨(hf.2.2.2.comp_injective Int.ofNat_injective).congr fun _ ↦ rfl,
    (hf.2.2.2.comp_injective (i := Int.negSucc) fun _ _ h ↦ by injection h).congr fun _ ↦ rfl⟩

/-- Two-sided Fourier expansion of `transposeOp (causalSeries C x) (trigSeries v x)`. -/
theorem causalTranspose_trigSeries_eq {C : ℕ → HOp ι} {v : ℕ → HVec ι}
    (hC : Summable fun k ↦ ‖C k‖) (hv : Summable fun j ↦ ‖v j‖) (x : ℝ) :
    transposeOp (causalSeries C x) (trigSeries v x) =
      ∑' n : ℤ, cexp (I * x * n) • twoSidedSeq (rTauCoeff C v) (cTauOneCoeff C v) n := by
  have hA : Summable fun p : ℕ ↦ ‖cexp (-I * x * p) • transposeOp (C p)‖ :=
    hC.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by rw [norm_exp_neg_smul]; simp
  have hV : Summable fun q : ℕ ↦ ‖cexp (I * x * q) • v q‖ :=
    hv.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun q ↦ (norm_exp_nat_smul x q (v q)).le
  rw [transposeOp_causalSeries hC x, trigSeries_def, tsum_op_apply_tsum_vec hA hV,
    ← intNatProdEquiv.tsum_eq]
  have hp := (hC.mul_of_nonneg hv (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).comp_injective
    intNatProdEquiv.injective
  let F : ℤ → ℕ → HVec ι := fun n r ↦ cexp (I * x * n) •
    transposeOp (C (intNatProdEquiv (n, r)).1) (v (intNatProdEquiv (n, r)).2)
  have hG : ∀ q : ℤ × ℕ,
      (cexp (-I * x * (intNatProdEquiv q).1) • transposeOp (C (intNatProdEquiv q).1))
      (cexp (I * x * (intNatProdEquiv q).2) • v (intNatProdEquiv q).2) = F q.1 q.2 :=
    fun ⟨n, r⟩ ↦ by
      dsimp only [F]; rw [smul_apply, map_smul, smul_smul, ← exp_add]
      congr 2; cases n with
      | ofNat k => rw [intNatProdEquiv_ofNat]; simp only [Int.ofNat_eq_natCast]; push_cast; ring
      | negSucc m => rw [intNatProdEquiv_negSucc]; simp only [Int.negSucc_eq]; push_cast; ring
  have hf := prod_tsum_facts hp (f := F) fun ⟨_, _⟩ ↦ by
    dsimp only [F]; rw [norm_exp_mul_I_smul]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by simp)
  have hf0 := prod_tsum_facts hp (f := fun (n : ℤ) (r : ℕ) ↦
      transposeOp (C (intNatProdEquiv (n, r)).1) (v (intNatProdEquiv (n, r)).2))
    fun _ ↦ (ContinuousLinearMap.le_opNorm _ _).trans (by simp)
  simp_rw [hG]; rw [hf.1.tsum_prod' hf.2.1]; refine tsum_congr fun n ↦ ?_
  dsimp only [F]; rw [← smul_tsum_eq _ (hf0.2.1 n)]; cases n <;> rfl

/-- `ℓ¹`-summability of `thetaBarAction θ v` when `θ` and `v` are `ℓ¹`-summable. -/
theorem summable_norm_thetaBarAction {v : ℕ → HVec ι} (hθ : Summable fun k ↦ ‖θ k‖)
    (hv : Summable fun r ↦ ‖v r‖) :
    Summable fun l : ℕ ↦ ‖thetaBarAction θ v l‖ := by
  let e : (Σ l : ℕ, Fin (l + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.1 - s.2.1, s.2.1), invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.2, by omega⟩⟩
      left_inv := fun ⟨l, ⟨r, hr⟩⟩ ↦ Sigma.ext (by dsimp; omega)
        ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by dsimp; omega) rfl }
  have hprod : Summable fun s : Σ l : ℕ, Fin (l + 1) ↦ ‖θ (e s).1‖ * ‖v (e s).2‖ :=
    (hθ.mul_of_nonneg hv (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).comp_injective
      e.injective
  refine (hprod.sigma' fun _ ↦ (hasSum_fintype _).summable).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun l ↦ ?_
  rw [thetaBarAction_def, ← Fin.sum_univ_eq_sum_range, tsum_fintype]
  exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun ⟨r, hr⟩ _ ↦
    (ContinuousLinearMap.le_opNorm _ _).trans (by simp [e])

/-- Trigonometric series of `thetaBarAction θ v` equals
`conjOp (causalSeries θ x) (trigSeries v x)`. -/
theorem trigSeries_thetaBarAction {v : ℕ → HVec ι} (hθ : Summable fun k ↦ ‖θ k‖)
    (hv : Summable fun r ↦ ‖v r‖) (x : ℝ) :
    trigSeries (thetaBarAction θ v) x = conjOp (causalSeries θ x) (trigSeries v x) := by
  let e : (Σ l : ℕ, Fin (l + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.1 - s.2.1, s.2.1), invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.2, by omega⟩⟩
      left_inv := fun ⟨l, ⟨r, hr⟩⟩ ↦ Sigma.ext (by dsimp; omega)
        ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by dsimp; omega) rfl }
  have hA : Summable fun k : ℕ ↦ ‖cexp (I * x * k) • conjOp (θ k)‖ :=
    hθ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by rw [norm_exp_nat_smul]; simp
  have hV : Summable fun r : ℕ ↦ ‖cexp (I * x * r) • v r‖ :=
    hv.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ (norm_exp_nat_smul x r (v r)).le
  rw [conjOp_causalSeries hθ x, trigSeries_def, trigSeries_def, tsum_op_apply_tsum_vec hA hV,
    ← e.tsum_eq]
  have hGs : Summable fun s : Σ l : ℕ, Fin (l + 1) ↦
      (cexp (I * x * (e s).1) • conjOp (θ (e s).1)) (cexp (I * x * (e s).2) • v (e s).2) :=
    ((hθ.mul_of_nonneg hv (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).comp_injective
      e.injective).of_norm_bounded fun s ↦ by
        rw [smul_apply, map_smul, smul_smul, ← exp_add,
          show I * (x : ℂ) * ((e s).1 : ℂ) + I * (x : ℂ) * ((e s).2 : ℂ) =
            I * (x : ℂ) * (((e s).1 + (e s).2 : ℕ) : ℂ) by push_cast; ring,
          norm_exp_nat_smul]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (by simp)
  rw [hGs.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]; refine tsum_congr fun l ↦ ?_
  rw [tsum_fintype, thetaBarAction_def, ← Fin.sum_univ_eq_sum_range, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ⟨r, hr⟩ _ ↦ ?_
  have he1 : (e ⟨l, ⟨r, hr⟩⟩).1 = l - r := rfl
  have he2 : (e ⟨l, ⟨r, hr⟩⟩).2 = r := rfl
  rw [he1, he2, smul_apply, map_smul, smul_smul, ← exp_add]; congr 1; congr 1
  have hadd : ((l - r : ℕ) : ℂ) + (r : ℂ) = (l : ℂ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega)
  rw [show I * (x : ℂ) * ((l - r : ℕ) : ℂ) + I * (x : ℂ) * (r : ℂ) =
    I * (x : ℂ) * (((l - r : ℕ) : ℂ) + (r : ℂ)) by ring, hadd]

/-- Factorization `pInvAction θ b l = thetaBarAction θ (rTauCoeff θ b) l`. -/
theorem pInvAction_eq_thetaBarAction_rTau (hθ : Summable fun k ↦ ‖θ k‖)
    (hb : Summable fun j ↦ ‖b j‖) (l : ℕ) :
    pInvAction θ b l = thetaBarAction θ (rTauCoeff θ b) l := by
  have hts : ∀ r : ℕ, Summable fun j : ℕ ↦ transposeOp (thetaBlock θ j r) (b j) := fun r ↦
    (hb.mul_left (∑' n, ‖θ n‖)).of_norm_bounded fun j ↦
      (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [norm_transposeOp, thetaBlock_def, ← psiBlock_def]
        exact mul_le_mul_of_nonneg_right (norm_psiBlock_le hθ j r) (norm_nonneg _))
  rw [pInvAction_def, show (fun j : ℕ ↦ pInvBlockFactored θ l j (b j)) = fun j ↦
      ∑ r ∈ Finset.range (l + 1), conjOp (thetaBlock θ l r) (transposeOp (thetaBlock θ j r) (b j))
      from funext fun j ↦ by
        rw [pInvBlockFactored_eq_sum_left, FunLike.coe_sum, Finset.sum_apply]; rfl,
    Summable.tsum_finsetSum fun r _ ↦ (conjOp (thetaBlock θ l r)).summable (hts r),
    thetaBarAction_def]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hr
  rw [thetaBlock_of_le hr, ← (conjOp (θ (l - r))).map_tsum (hts r)]; congr 1
  rw [rTauCoeff_def, tsum_shift_nat _ r fun j hj ↦ by simp [thetaBlock_of_lt hj]]
  exact tsum_congr fun _ ↦ by simp

private def zShiftEquiv : ℤ × (ℕ × ℕ) ≃ ℤ × (ℕ × ℕ) where
  toFun q := ((q.2.1 + q.2.2 : ℤ) - q.1, q.2)
  invFun q := ((q.2.1 + q.2.2 : ℤ) - q.1, q.2)
  left_inv q := by rcases q with ⟨t, l, j⟩; exact Prod.ext (by dsimp; omega) rfl
  right_inv q := by rcases q with ⟨r, l, j⟩; exact Prod.ext (by dsimp; omega) rfl

private def zProdEquiv : ℤ × (ℕ × ℕ) ≃ (ℕ × ℤ) × ℕ where
  toFun q := ((q.2.1, (q.2.1 + q.2.2 : ℤ) - q.1), q.2.2)
  invFun p := ((p.1.1 + p.2 : ℤ) - p.1.2, (p.1.1, p.2))
  left_inv q := by rcases q with ⟨t, l, j⟩; exact Prod.ext (by dsimp; omega) rfl
  right_inv p := by rcases p with ⟨⟨l, r⟩, j⟩; exact Prod.ext (Prod.ext rfl (by dsimp; omega)) rfl

private lemma norm_zTerm_le (ψ φ : ℕ → HOp ι) (a_tau : ℕ → HVec ι) (q : ℤ × (ℕ × ℕ)) :
    ‖conjOp (ψ q.2.1) (conjOp (gFourierCoeff φ ((q.2.1 + q.2.2 : ℤ) - q.1)) (a_tau q.2.2))‖ ≤
      ‖gFourierCoeff φ ((q.2.1 + q.2.2 : ℤ) - q.1)‖ * (‖ψ q.2.1‖ * ‖a_tau q.2.2‖) :=
  (norm_op_op_vec_le _ _ _).trans <| by simp only [norm_conjOp]; exact le_of_eq (by ring)

/-- `ℓ¹`-summability and two-sided index formula for `zAction ψ φ a_tau` and
`cTauGCoeff ψ φ a_tau`. -/
theorem summable_zAction_and_cTauGCoeff (hψ : Summable fun k ↦ ‖ψ k‖)
    (hφ : Summable fun m ↦ ‖φ m‖) (ha : Summable fun j ↦ ‖a_tau j‖) :
    (Summable fun k ↦ ‖zAction ψ φ a_tau k‖) ∧ (Summable fun m ↦ ‖cTauGCoeff ψ φ a_tau (m + 1)‖) ∧
    (∀ t : ℤ, twoSidedSeq (zAction ψ φ a_tau) (cTauGCoeff ψ φ a_tau) t =
      ∑' p : ℕ × ℕ,
        conjOp (ψ p.1) (conjOp (gFourierCoeff φ ((p.1 + p.2 : ℤ) - t)) (a_tau p.2))) := by
  have hg := summable_norm_gFourierCoeff hφ
  have hf := prod_tsum_facts ((hg.mul_of_nonneg (hψ.mul_of_nonneg ha (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _)) (fun _ ↦ norm_nonneg _)
    (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).comp_injective zShiftEquiv.injective)
    (f := fun (t : ℤ) (p : ℕ × ℕ) ↦
      conjOp (ψ p.1) (conjOp (gFourierCoeff φ ((p.1 + p.2 : ℤ) - t)) (a_tau p.2)))
    (norm_zTerm_le ψ φ a_tau)
  have hterm : ∀ t : ℤ, twoSidedSeq (zAction ψ φ a_tau) (cTauGCoeff ψ φ a_tau) t =
      ∑' p : ℕ × ℕ,
        conjOp (ψ p.1) (conjOp (gFourierCoeff φ ((p.1 + p.2 : ℤ) - t)) (a_tau p.2)) := by
    intro t; have hps := hf.2.1 t
    have h1 : ∀ l : ℕ, Summable fun j : ℕ ↦
        conjOp (ψ l) (conjOp (gFourierCoeff φ ((l + j : ℤ) - t)) (a_tau j)) := fun l ↦
      hps.comp_injective (i := Prod.mk l) fun _ _ h ↦ (Prod.ext_iff.mp h).2
    have h2 : ∀ j : ℕ, Summable fun l : ℕ ↦
        conjOp (ψ l) (conjOp (gFourierCoeff φ ((l + j : ℤ) - t)) (a_tau j)) := fun j ↦
      hps.comp_injective (i := fun l ↦ (l, j)) fun _ _ h ↦ (Prod.ext_iff.mp h).1
    cases t with
    | ofNat k =>
      dsimp only [twoSidedSeq]
      rw [zAction_def, hps.tsum_prod' h1, ← hps.tsum_comm' h1 h2]
      refine tsum_congr fun j ↦ ?_
      have hzs : Summable fun l : ℕ ↦
          conjOp (ψ l) ∘L conjOp (gFourierCoeff φ ((l + j : ℤ) - k)) :=
        (hψ.mul_right (∑' r : ℤ, ‖gFourierCoeff φ r‖)).of_norm_bounded fun l ↦
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
            rw [norm_conjOp, norm_conjOp]
            exact mul_le_mul_of_nonneg_left
              (hg.le_tsum _ fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
      rw [zBlock_def, tsum_apply_clm hzs]; rfl
    | negSucc m =>
      dsimp only [twoSidedSeq]
      rw [cTauGCoeff_def, hps.tsum_prod' h1]; refine tsum_congr fun l ↦ ?_
      have hcs : Summable fun j : ℕ ↦
          conjOp (gFourierCoeff φ ((l + (m + 1) : ℕ) + j : ℤ)) (a_tau j) :=
        (ha.mul_left (∑' r : ℤ, ‖gFourierCoeff φ r‖)).of_norm_bounded fun j ↦
          (ContinuousLinearMap.le_opNorm _ _).trans (by
            rw [norm_conjOp]
            exact mul_le_mul_of_nonneg_right
              (hg.le_tsum _ fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
      rw [cTauGVec_def, (conjOp (ψ l)).map_tsum hcs]
      exact tsum_congr fun _ ↦ by
        congr 2; simp only [Int.negSucc_eq]; push_cast; ring
  exact ⟨(hf.2.2.2.comp_injective Int.ofNat_injective).congr fun k ↦ by
      dsimp only [Function.comp_apply]; rw [← hterm (Int.ofNat k)]; rfl,
    (hf.2.2.2.comp_injective (i := Int.negSucc) fun _ _ h ↦ by injection h).congr fun m ↦ by
      dsimp only [Function.comp_apply]; rw [← hterm (Int.negSucc m)]; rfl, hterm⟩

/-- Two-sided Fourier expansion of `\overline{Ψ(e^{-ix})} \overline{g(x)} A_τ(e^{ix})`. -/
theorem conjOp_causal_g_trigSeries_eq (hψ : Summable fun k ↦ ‖ψ k‖)
    (hφ : Summable fun m ↦ ‖φ m‖) (ha : Summable fun j ↦ ‖a_tau j‖) (x : ℝ) :
    conjOp (causalSeries ψ x)
      (conjOp (causalSeries φ x ∘L (causalSeries φ x).adjoint) (trigSeries a_tau x)) =
      ∑' n : ℤ, cexp (I * x * n) •
        twoSidedSeq (zAction ψ φ a_tau) (cTauGCoeff ψ φ a_tau) n := by
  have hg := summable_norm_gFourierCoeff hφ
  have hzg := summable_zAction_and_cTauGCoeff hψ hφ ha
  have hgc : conjOp (causalSeries φ x ∘L (causalSeries φ x).adjoint) =
      ∑' r : ℤ, cexp (-I * x * r) • conjOp (gFourierCoeff φ r) := by
    rw [causalSeries_comp_adjoint_eq hφ x, conjOp_tsum
      (hg.of_norm_bounded fun r ↦ (norm_exp_mul_I_smul x r _).le)]
    exact tsum_congr fun _ ↦ by
      rw [conjOp_smul, RCLike.star_def, ← exp_conj]; congr 2; simp [conj_I]
  have hA1 : Summable fun l : ℕ ↦ ‖cexp (I * x * l) • conjOp (ψ l)‖ :=
    hψ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun l ↦ by rw [norm_exp_nat_smul]; simp
  have hA2 : Summable fun r : ℤ ↦ ‖cexp (-I * x * r) • conjOp (gFourierCoeff φ r)‖ :=
    hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ by
      simpa [norm_conjOp] using (norm_exp_mul_I_smul x (-r) (conjOp (gFourierCoeff φ r))).le
  have hV : Summable fun j : ℕ ↦ ‖cexp (I * x * j) • a_tau j‖ :=
    ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ (norm_exp_nat_smul x j (a_tau j)).le
  have hcn : Summable fun p : ℕ × ℤ ↦
      ‖(cexp (I * x * p.1) • conjOp (ψ p.1)) ∘L
        (cexp (-I * x * p.2) • conjOp (gFourierCoeff φ p.2))‖ :=
    (hA1.mul_of_nonneg hA2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun _ ↦ ContinuousLinearMap.opNorm_comp_le _ _
  change (conjOp (causalSeries ψ x) ∘L
    conjOp (causalSeries φ x ∘L (causalSeries φ x).adjoint)) (trigSeries a_tau x) = _
  rw [conjOp_causalSeries hψ x, hgc, show (∑' l, _) ∘L (∑' r, _) = ∑' p : ℕ × ℤ, _ ∘L _ from
    tsum_mul_tsum_of_summable_norm hA1 hA2, trigSeries_def, tsum_op_apply_tsum_vec hcn hV,
    ← zProdEquiv.tsum_eq]
  let F : ℤ → (ℕ × ℕ) → HVec ι := fun t p ↦ cexp (I * x * t) •
    conjOp (ψ p.1) (conjOp (gFourierCoeff φ ((p.1 + p.2 : ℤ) - t)) (a_tau p.2))
  have ht2 : ∀ q : ℤ × (ℕ × ℕ),
      ((cexp (I * x * (zProdEquiv q).1.1) • conjOp (ψ (zProdEquiv q).1.1)) ∘L
        (cexp (-I * x * (zProdEquiv q).1.2) • conjOp (gFourierCoeff φ (zProdEquiv q).1.2)))
        (cexp (I * x * (zProdEquiv q).2) • a_tau (zProdEquiv q).2) = F q.1 q.2 :=
    fun ⟨t, l, j⟩ ↦ by
      dsimp only [F]
      change ((cexp (I * x * l) • conjOp (ψ l)) ∘L
        (cexp (-I * x * ((l + j : ℤ) - t : ℤ)) • conjOp (gFourierCoeff φ ((l + j : ℤ) - t))))
        (cexp (I * x * j) • a_tau j) = _
      simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_smul, ← exp_add]
      congr 2; push_cast; ring
  have hne := (hg.mul_of_nonneg (hψ.mul_of_nonneg ha (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _)) (fun _ ↦ norm_nonneg _)
    (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).comp_injective zShiftEquiv.injective
  have hf := prod_tsum_facts hne (f := F) fun q ↦ by
    dsimp only [F]; rw [norm_exp_mul_I_smul]; exact norm_zTerm_le ψ φ a_tau q
  have hf0 := prod_tsum_facts hne (f := fun (t : ℤ) (p : ℕ × ℕ) ↦
      conjOp (ψ p.1) (conjOp (gFourierCoeff φ ((p.1 + p.2 : ℤ) - t)) (a_tau p.2)))
    (norm_zTerm_le ψ φ a_tau)
  simp_rw [ht2]; rw [hf.1.tsum_prod' hf.2.1]
  exact tsum_congr fun t ↦ by dsimp only [F]; rw [hzg.2.2 t, ← smul_tsum_eq _ (hf0.2.1 t)]

private lemma invInc_eq_inc_mul_invWeight {x : ℝ} (hx : x ≠ 0) (hexp : cexp (I * x * τ) ≠ 1) :
    invIncFactor d τ x = incFactor d τ x * ((incWeight d τ x)⁻¹ : ℂ) := by
  have h1 : (I * (x : ℂ)) * (-I * x) = (x : ℂ) ^ 2 := by
    calc (I * (x : ℂ)) * (-I * x) = -(I * I) * ((x : ℂ) * x) := by ring
      _ = (x : ℂ) ^ 2 := by simp [sq]
  have hpowI : (I * (x : ℂ)) ^ d * (-I * x) ^ d = ((x ^ (2 * d) : ℝ) : ℂ) := by
    rw [← mul_pow, h1, ← pow_mul, ← ofReal_pow]
  have hpowE : ((1 : ℂ) - cexp (I * x * τ)) ^ d * (1 - cexp (-I * x * τ)) ^ d =
      ((‖(1 : ℂ) - cexp (I * x * τ)‖ ^ (2 * d) : ℝ) : ℂ) := by
    rw [← mul_pow, mul_sub_cexp_conj, ← pow_mul, mul_comm 2 d, ← ofReal_pow]
  have hcexp_neg : ((1 : ℂ) - cexp (-(I * x * τ))) ^ d ≠ 0 := by
    simpa [neg_mul] using pow_ne_zero d (sub_cexp_neg_ne_zero hexp)
  rw [incFactor_def, invIncFactor_def, incWeight_def, ofReal_div, inv_div, ← hpowE, ← hpowI]
  field_simp [pow_ne_zero d (by simp [hx] : I * (x : ℂ) ≠ 0),
    pow_ne_zero d (by simp [hx] : -I * (x : ℂ) ≠ 0),
    pow_ne_zero d (sub_cexp_ne_zero hexp), pow_ne_zero d (sub_cexp_neg_ne_zero hexp), hcexp_neg]

private lemma invInc_transpose_pInv_apply {F0 F0Inv : HOp ι} {x : ℝ}
    (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hx : x ≠ 0) (hexp : cexp (I * x * τ) ≠ 1)
    (hfact : (incWeight d τ x : ℂ) • F0 = causalSeries θ x ∘L (causalSeries θ x).adjoint)
    (hinv : F0 ∘L F0Inv = 1) (v : HVec ι) :
    invIncFactor d τ x • transposeOp F0Inv v =
      incFactor d τ x • transposeOp (causalSeries ψ x) (conjOp (causalSeries ψ x) v) := by
  have h := inv_incWeight_smul_inv_eq_adjoint_comp hψ hθ hψθ hθψ hx hexp hfact hinv
  rw [invInc_eq_inc_mul_invWeight hx hexp, mul_smul]
  congr 1
  change (((incWeight d τ x)⁻¹ : ℂ) • transposeOp F0Inv) v = _
  rw [← transposeOp_smul, h, transposeOp_comp, transposeOp_adjoint]
  rfl

/-- Factored noise-component optimal spectral characteristic `optimalSpectralCharA`. -/
theorem optimalSpectralCharA_eq_factored {x : ℝ} (hψ : Summable fun k ↦ ‖ψ k‖)
    (hθ : Summable fun k ↦ ‖θ k‖) (hφ : Summable fun m ↦ ‖φ m‖) (ha : Summable fun j ↦ ‖a_tau j‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hg : g x = causalSeries φ x ∘L (causalSeries φ x).adjoint)
    (hx : x ≠ 0) (hexp : cexp (I * x * τ) ≠ 1)
    (hfact : (incWeight d τ x : ℂ) • combinedDensity d f g x =
      causalSeries θ x ∘L (causalSeries θ x).adjoint)
    (hinv : combinedDensity d f g x ∘L pInv x = 1) :
    optimalSpectralCharA d τ g pInv (trigSeries a_tau)
        (trigSeries (pInvAction θ (tAction ψ φ a_tau))) x =
      incFactor d τ x • transposeOp (causalSeries ψ x)
        (vecSeriesMinusOne (cTauGCoeff ψ φ a_tau) x) := by
  have hzg := summable_zAction_and_cTauGCoeff hψ hφ ha
  rw [optimalSpectralCharA_def, invInc_transpose_pInv_apply hψ hθ hψθ hθψ hx hexp hfact hinv,
    hg, (isSelfAdjoint_comp_adjoint (causalSeries φ x)).2, map_sub,
    conjOp_causal_g_trigSeries_eq hψ hφ ha x, tsum_exp_twoSidedSeq hzg.1 hzg.2.1 x,
    show pInvAction θ (tAction ψ φ a_tau) = thetaBarAction θ (zAction ψ φ a_tau) from
      funext fun l ↦ pInvAction_tAction_eq_thetaBarAction_zAction hψ hθ hφ ha hψθ l,
    trigSeries_thetaBarAction hθ hzg.1 x,
    show conjOp (causalSeries ψ x) (conjOp (causalSeries θ x)
      (trigSeries (zAction ψ φ a_tau) x)) = trigSeries (zAction ψ φ a_tau) x from by
      change (conjOp (causalSeries ψ x) ∘L conjOp (causalSeries θ x)) _ = _
      rw [← conjOp_comp, causalSeries_comp_eq_one hψ hθ hψθ x, conjOp_one]; simp,
    add_sub_cancel_left]

/-- Factored signal-component optimal spectral characteristic `optimalSpectralCharB` in both
subtraction and strictly negative-frequency forms. -/
theorem optimalSpectralCharB_eq_sub_rTau_and_factored {x : ℝ} (hψ : Summable fun k ↦ ‖ψ k‖)
    (hθ : Summable fun k ↦ ‖θ k‖) (hb : Summable fun j ↦ ‖b j‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hx : x ≠ 0) (hexp : cexp (I * x * τ) ≠ 1)
    (hfact : (incWeight d τ x : ℂ) • combinedDensity d f g x =
      causalSeries θ x ∘L (causalSeries θ x).adjoint)
    (hinv : combinedDensity d f g x ∘L pInv x = 1) :
    optimalSpectralCharB d τ pInv (trigSeries b) (trigSeries (pInvAction θ b)) x =
      incFactor d τ x • (trigSeries b x -
        transposeOp (causalSeries ψ x) (trigSeries (rTauCoeff θ b) x)) ∧
    optimalSpectralCharB d τ pInv (trigSeries b) (trigSeries (pInvAction θ b)) x =
      incFactor d τ x • transposeOp (causalSeries ψ x)
        (vecSeriesMinusOne (cTauOneCoeff θ b) x) := by
  have hrc := summable_rTau_and_cTauOne hθ hb
  have h1 : optimalSpectralCharB d τ pInv (trigSeries b) (trigSeries (pInvAction θ b)) x =
      incFactor d τ x • (trigSeries b x -
        transposeOp (causalSeries ψ x) (trigSeries (rTauCoeff θ b) x)) := by
    rw [optimalSpectralCharB_def, invInc_transpose_pInv_apply hψ hθ hψθ hθψ hx hexp hfact hinv,
      show pInvAction θ b = thetaBarAction θ (rTauCoeff θ b) from
        funext fun l ↦ pInvAction_eq_thetaBarAction_rTau hθ hb l,
      trigSeries_thetaBarAction hθ hrc.1 x,
      show conjOp (causalSeries ψ x) (conjOp (causalSeries θ x)
        (trigSeries (rTauCoeff θ b) x)) = trigSeries (rTauCoeff θ b) x from by
        change (conjOp (causalSeries ψ x) ∘L conjOp (causalSeries θ x)) _ = _
        rw [← conjOp_comp, causalSeries_comp_eq_one hψ hθ hψθ x, conjOp_one]; simp,
      smul_sub]
  refine ⟨h1, ?_⟩
  rw [h1]
  have hB : trigSeries b x = transposeOp (causalSeries ψ x)
      (trigSeries (rTauCoeff θ b) x + vecSeriesMinusOne (cTauOneCoeff θ b) x) := by
    rw [← tsum_exp_twoSidedSeq hrc.1 hrc.2 x, ← causalTranspose_trigSeries_eq hθ hb x]
    change trigSeries b x =
      (transposeOp (causalSeries ψ x) ∘L transposeOp (causalSeries θ x)) (trigSeries b x)
    rw [← transposeOp_comp, causalSeries_comp_eq_one hθ hψ hθψ x, transposeOp_one]; simp
  rw [hB, map_add, add_sub_cancel_left]

/-- Uniform `ℓ∞` norm bound on `tAction ψ φ a_tau`. -/
theorem norm_tAction_le (hψ : Summable fun k ↦ ‖ψ k‖) (hφ : Summable fun m ↦ ‖φ m‖)
    (ha : Summable fun m ↦ ‖a_tau m‖) (j : ℕ) :
    ‖tAction ψ φ a_tau j‖ ≤
      ((∑' n, ‖ψ n‖) * ((∑' n, ‖ψ n‖) * (∑' r : ℤ, ‖gFourierCoeff φ r‖))) *
        (∑' m, ‖a_tau m‖) := by
  let Ct : ℝ := (∑' n, ‖ψ n‖) * ((∑' n, ‖ψ n‖) * (∑' r : ℤ, ‖gFourierCoeff φ r‖))
  have hbd : ∀ m : ℕ, ‖tBlockFactored ψ φ j m (a_tau m)‖ ≤ Ct * ‖a_tau m‖ := fun m ↦
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_tBlockFactored_le hψ hφ j m) (norm_nonneg _))
  have hsn : Summable fun m : ℕ ↦ ‖tBlockFactored ψ φ j m (a_tau m)‖ :=
    (ha.mul_left Ct).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  rw [tAction_def]
  exact (norm_tsum_le_tsum_norm hsn).trans
    ((Summable.tsum_le_tsum hbd hsn (ha.mul_left Ct)).trans_eq tsum_mul_left)

/-- Sequence-wise linearity `pInvAction θ (b - tAction ψ φ a_tau) = pInvAction θ b - ...`. -/
theorem pInvAction_sub_tAction (hψ : Summable fun k ↦ ‖ψ k‖) (hθ : Summable fun k ↦ ‖θ k‖)
    (hφ : Summable fun m ↦ ‖φ m‖) (hb : Summable fun j ↦ ‖b j‖)
    (ha : Summable fun j ↦ ‖a_tau j‖) (l : ℕ) :
    pInvAction θ (fun j ↦ b j - tAction ψ φ a_tau j) l =
      pInvAction θ b l - pInvAction θ (tAction ψ φ a_tau) l := by
  let Ct : ℝ := (∑' n, ‖ψ n‖) * ((∑' n, ‖ψ n‖) * (∑' r : ℤ, ‖gFourierCoeff φ r‖))
  have hp := summable_norm_pInvBlockFactored hθ l
  have hsb : Summable fun j : ℕ ↦ pInvBlockFactored θ l j (b j) :=
    (hp.mul_right (∑' m, ‖b m‖)).of_norm_bounded fun j ↦
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
        (hb.le_tsum j fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
  have hst : Summable fun j : ℕ ↦ pInvBlockFactored θ l j (tAction ψ φ a_tau j) :=
    (hp.mul_right (Ct * ∑' m, ‖a_tau m‖)).of_norm_bounded fun j ↦
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
        (norm_tAction_le hψ hφ ha j) (norm_nonneg _))
  rw [pInvAction_def, pInvAction_def, pInvAction_def]
  simp_rw [map_sub]
  exact hsb.tsum_sub hst

/-- `ℓ¹`-summability of `pInvAction θ b` from `ℓ¹`-summability of `θ` and `b`. -/
theorem summable_norm_pInvAction_rTau (hθ : Summable fun k ↦ ‖θ k‖)
    (hb : Summable fun j ↦ ‖b j‖) :
    Summable fun l : ℕ ↦ ‖pInvAction θ b l‖ := by
  simp_rw [pInvAction_eq_thetaBarAction_rTau hθ hb]
  exact summable_norm_thetaBarAction hθ (summable_rTau_and_cTauOne hθ hb).1

/-- `ℓ¹`-summability of `pInvAction θ (tAction ψ φ a_tau)`. -/
theorem summable_norm_pInvAction_tAction (hψ : Summable fun k ↦ ‖ψ k‖)
    (hθ : Summable fun k ↦ ‖θ k‖) (hφ : Summable fun m ↦ ‖φ m‖) (ha : Summable fun j ↦ ‖a_tau j‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0) :
    Summable fun l : ℕ ↦ ‖pInvAction θ (tAction ψ φ a_tau) l‖ := by
  simp_rw [pInvAction_tAction_eq_thetaBarAction_zAction hψ hθ hφ ha hψθ]
  exact summable_norm_thetaBarAction hθ (summable_zAction_and_cTauGCoeff hψ hφ ha).1

/-- `ℓ¹`-summability of `pInvAction θ (fun j ↦ b j - tAction ψ φ a_tau j)`. -/
theorem summable_norm_pInvAction_sub_tAction (hψ : Summable fun k ↦ ‖ψ k‖)
    (hθ : Summable fun k ↦ ‖θ k‖) (hφ : Summable fun m ↦ ‖φ m‖) (hb : Summable fun j ↦ ‖b j‖)
    (ha : Summable fun j ↦ ‖a_tau j‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0) :
    Summable fun l : ℕ ↦ ‖pInvAction θ (fun j ↦ b j - tAction ψ φ a_tau j) l‖ := by
  have h1 := summable_norm_pInvAction_rTau hθ hb
  have h2 := summable_norm_pInvAction_tAction hψ hθ hφ ha hψθ
  refine (h1.add h2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun l ↦ ?_
  rw [pInvAction_sub_tAction hψ hθ hφ hb ha l]
  exact norm_sub_le _ _

/-- Linearity of `trigSeries (pInvAction θ ·)` on `b - tAction ψ φ a_tau`. -/
theorem trigSeries_pInvAction_sub_tAction (hψ : Summable fun k ↦ ‖ψ k‖)
    (hθ : Summable fun k ↦ ‖θ k‖) (hφ : Summable fun m ↦ ‖φ m‖) (hb : Summable fun j ↦ ‖b j‖)
    (ha : Summable fun j ↦ ‖a_tau j‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (x : ℝ) :
    trigSeries (pInvAction θ (fun j ↦ b j - tAction ψ φ a_tau j)) x =
      trigSeries (pInvAction θ b) x - trigSeries (pInvAction θ (tAction ψ φ a_tau)) x := by
  have h1 := summable_norm_pInvAction_rTau hθ hb
  have h2 := summable_norm_pInvAction_tAction hψ hθ hφ ha hψθ
  have hs1 : Summable fun l : ℕ ↦ cexp (I * x * l) • pInvAction θ b l :=
    Summable.of_norm <| h1.congr fun l ↦ (norm_exp_nat_smul x l _).symm
  have hs2 : Summable fun l : ℕ ↦ cexp (I * x * l) • pInvAction θ (tAction ψ φ a_tau) l :=
    Summable.of_norm <| h2.congr fun l ↦ (norm_exp_nat_smul x l _).symm
  have hterm : (fun l : ℕ ↦ cexp (I * x * l) •
      pInvAction θ (fun j ↦ b j - tAction ψ φ a_tau j) l) = fun l : ℕ ↦
      cexp (I * x * l) • pInvAction θ b l -
        cexp (I * x * l) • pInvAction θ (tAction ψ φ a_tau) l :=
    funext fun l ↦ by rw [pInvAction_sub_tAction hψ hθ hφ hb ha l, smul_sub]
  rw [trigSeries_def, trigSeries_def, trigSeries_def, hterm]
  exact hs1.tsum_sub hs2

/-- Row-wise operator-norm summability of `pBlockFactored ψ l`. -/
theorem summable_norm_pBlockFactored (hψ : Summable fun k ↦ ‖ψ k‖) (l : ℕ) :
    Summable fun j : ℕ ↦ ‖pBlockFactored ψ l j‖ := by
  have hr_col : Summable fun r : ℕ ↦ ‖psiBlock ψ r l‖ := by
    let emb : ℕ → ℕ := fun s ↦ s + l
    have hi : Function.Injective emb := fun _ _ h ↦ by dsimp [emb] at h; omega
    refine (hi.summable_iff fun k hk ↦ ?_).mp (hψ.congr fun s ↦ by simp [emb])
    have hlt : k < l := by by_contra hge; exact hk ⟨k - l, by dsimp [emb]; omega⟩
    simp [psiBlock_of_lt hlt]
  let g : ℕ × ℕ → ℝ := fun p ↦ ‖psiBlock ψ p.1 l‖ * ‖psiBlock ψ p.1 p.2‖
  have hf_sum : Summable g := by
    rw [summable_prod_of_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)]
    refine ⟨fun r ↦ summable_of_ne_finset_zero (s := Finset.range (r + 1)) fun j hj ↦ ?_, ?_⟩
    · rw [Finset.mem_range, not_lt] at hj; dsimp only [g]; simp [psiBlock_of_lt hj]
    · refine (hr_col.mul_right (∑' t, ‖ψ t‖)).of_nonneg_of_le
        (fun r ↦ tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun r ↦ ?_
      rw [tsum_eq_sum (s := Finset.range (r + 1)) fun j hj ↦ by
        rw [Finset.mem_range, not_lt] at hj; dsimp only [g]; simp [psiBlock_of_lt hj]]
      dsimp only [g]
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hsub : ∑ j ∈ Finset.range (r + 1), ‖psiBlock ψ r j‖ =
          ∑ t ∈ Finset.range (r + 1), ‖ψ t‖ := by
        refine Finset.sum_bij (fun j _ ↦ r - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_range] at hj₁ hj₂; omega
        · intro t ht; rw [Finset.mem_range] at ht
          exact ⟨r - t, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_range, Nat.lt_succ_iff] at hj; rw [psiBlock_of_le hj]
      rw [hsub]
      exact hψ.sum_le_tsum (Finset.range (r + 1)) fun _ _ ↦ norm_nonneg _
  have hprod := prod_tsum_facts (hf_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective)
    (f := fun j r ↦ transposeOp (psiBlock ψ r l) ∘L conjOp (psiBlock ψ r j)) fun ⟨j, r⟩ ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simp [g, Equiv.prodComm])
  simpa only [pBlockFactored_def] using hprod.2.2.2

/-- Left-inverse block action `∑' m, pBlockFactored ψ l m (pInvAction θ u m) = u l` for every
uniformly bounded sequence `u : ℕ → HVec ι`. -/
theorem tsum_pBlockFactored_pInvAction_eq_self (hψ : Summable fun k ↦ ‖ψ k‖)
    (hθ : Summable fun k ↦ ‖θ k‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    {u : ℕ → HVec ι} {C : ℝ} (hC : 0 ≤ C) (hu : ∀ j, ‖u j‖ ≤ C) (l : ℕ) :
    ∑' m : ℕ, pBlockFactored ψ l m (pInvAction θ u m) = u l := by
  have hp_row := summable_norm_pBlockFactored hψ l
  have hθ_col : ∀ r : ℕ, (∑' j : ℕ, ‖thetaBlock θ j r‖) = ∑' s : ℕ, ‖θ s‖ := fun r ↦ by
    rw [tsum_shift_nat _ r fun j hj ↦ by rw [thetaBlock_of_lt hj]; simp]
    exact tsum_congr fun s ↦ by rw [thetaBlock_of_le (Nat.le_add_left r s), Nat.add_sub_cancel]
  have hpInv_row_bd : ∀ m : ℕ, (∑' j : ℕ, ‖pInvBlockFactored θ m j‖) ≤ (∑' s, ‖θ s‖) ^ 2 := by
    intro m
    have hsj := summable_norm_pInvBlockFactored hθ m
    have hsum_bd : ∀ j : ℕ, ‖pInvBlockFactored θ m j‖ ≤
        ∑ r ∈ Finset.range (m + 1), ‖thetaBlock θ m r‖ * ‖thetaBlock θ j r‖ := fun j ↦ by
      rw [pInvBlockFactored_eq_sum_left]
      exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _ _ ↦
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simp)
    have hcol_sum : ∀ r ∈ Finset.range (m + 1),
        Summable fun j : ℕ ↦ ‖thetaBlock θ m r‖ * ‖thetaBlock θ j r‖ := fun r _ ↦ by
      let emb : ℕ → ℕ := fun s ↦ s + r
      have hi : Function.Injective emb := fun _ _ h ↦ by dsimp [emb] at h; omega
      have hsc : Summable fun j : ℕ ↦ ‖thetaBlock θ j r‖ :=
        (hi.summable_iff fun k hk ↦ by
          have hlt : k < r := by by_contra hge; exact hk ⟨k - r, by dsimp [emb]; omega⟩
          simp [thetaBlock_of_lt hlt]).mp (hθ.congr fun s ↦ by simp [emb])
      exact hsc.mul_left _
    have hts := Summable.tsum_le_tsum hsum_bd hsj (summable_sum hcol_sum)
    rw [Summable.tsum_finsetSum hcol_sum] at hts
    refine hts.trans ?_
    have hle1 : ∑ r ∈ Finset.range (m + 1), (∑' j : ℕ, ‖thetaBlock θ m r‖ * ‖thetaBlock θ j r‖) =
        (∑ r ∈ Finset.range (m + 1), ‖thetaBlock θ m r‖) * (∑' s, ‖θ s‖) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [tsum_mul_left, hθ_col r]
    rw [hle1, sq]
    refine mul_le_mul_of_nonneg_right ?_ (tsum_nonneg fun _ ↦ norm_nonneg _)
    have hsub : ∑ r ∈ Finset.range (m + 1), ‖thetaBlock θ m r‖ =
        ∑ s ∈ Finset.range (m + 1), ‖θ s‖ := by
      refine Finset.sum_bij (fun r _ ↦ m - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_range] at hr₁ hr₂; omega
      · intro s hs; rw [Finset.mem_range] at hs
        exact ⟨m - s, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr; rw [Finset.mem_range, Nat.lt_succ_iff] at hr; rw [thetaBlock_of_le hr]
    rw [hsub]
    exact hθ.sum_le_tsum (Finset.range (m + 1)) fun _ _ ↦ norm_nonneg _
  have hdom : Summable fun p : ℕ × ℕ ↦
      (‖pBlockFactored ψ l p.1‖ * C) * ‖pInvBlockFactored θ p.1 p.2‖ := by
    rw [summable_prod_of_nonneg fun _ ↦
      mul_nonneg (mul_nonneg (norm_nonneg _) hC) (norm_nonneg _)]
    have hm_sum : ∀ m : ℕ, Summable fun j : ℕ ↦
        (‖pBlockFactored ψ l m‖ * C) * ‖pInvBlockFactored θ m j‖ := fun m ↦
      (summable_norm_pInvBlockFactored hθ m).mul_left _
    refine ⟨hm_sum, ((hp_row.mul_right (C * (∑' s, ‖θ s‖) ^ 2)).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (norm_nonneg _) hC) (norm_nonneg _)) fun m ↦ ?_)⟩
    dsimp only; rw [tsum_mul_left]
    calc (‖pBlockFactored ψ l m‖ * C) * ∑' j : ℕ, ‖pInvBlockFactored θ m j‖
        ≤ (‖pBlockFactored ψ l m‖ * C) * (∑' s, ‖θ s‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (hpInv_row_bd m) (mul_nonneg (norm_nonneg _) hC)
      _ = ‖pBlockFactored ψ l m‖ * (C * (∑' s, ‖θ s‖) ^ 2) := by ring
  have hF := prod_tsum_facts hdom
    (f := fun m j ↦ pBlockFactored ψ l m (pInvBlockFactored θ m j (u j))) fun ⟨m, j⟩ ↦ by
      dsimp only
      calc ‖pBlockFactored ψ l m (pInvBlockFactored θ m j (u j))‖
          ≤ ‖pBlockFactored ψ l m‖ * ‖pInvBlockFactored θ m j‖ * ‖u j‖ :=
            norm_op_op_vec_le _ _ _
        _ ≤ ‖pBlockFactored ψ l m‖ * ‖pInvBlockFactored θ m j‖ * C :=
            mul_le_mul_of_nonneg_left (hu j) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (‖pBlockFactored ψ l m‖ * C) * ‖pInvBlockFactored θ m j‖ := by ring
  have hmap : ∀ m, pBlockFactored ψ l m (pInvAction θ u m) =
      ∑' j, pBlockFactored ψ l m (pInvBlockFactored θ m j (u j)) := fun m ↦ by
    rw [pInvAction_def]
    exact (pBlockFactored ψ l m).map_tsum
      (((summable_norm_pInvBlockFactored hθ m).mul_right C).of_norm_bounded fun j ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (hu j) (norm_nonneg _)))
  simp_rw [hmap]
  rw [← Summable.tsum_comm' (f := fun m j ↦ pBlockFactored ψ l m (pInvBlockFactored θ m j (u j)))
    hF.1 hF.2.1 hF.2.2.1]
  have hcol_eq : ∀ j : ℕ, (∑' m : ℕ, pBlockFactored ψ l m (pInvBlockFactored θ m j (u j))) =
      if l = j then u j else 0 := fun j ↦ by
    have hsOp : Summable fun m : ℕ ↦ pBlockFactored ψ l m ∘L pInvBlockFactored θ m j :=
      (hp_row.mul_right ((∑' s, ‖θ s‖) ^ 2)).of_norm_bounded fun m ↦
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          (((summable_norm_pInvBlockFactored hθ m).le_tsum j
            fun _ _ ↦ norm_nonneg _).trans (hpInv_row_bd m))
          (norm_nonneg _))
    have hclm : (∑' m : ℕ, pBlockFactored ψ l m (pInvBlockFactored θ m j (u j))) =
        (∑' m : ℕ, pBlockFactored ψ l m ∘L pInvBlockFactored θ m j) (u j) :=
      (tsum_apply_clm hsOp (u j)).symm
    rw [hclm, pInvBlockFactored_right_inv hψ hθ hψθ hθψ l j]
    split_ifs <;> simp
  simp_rw [hcol_eq]
  rw [show (fun j : ℕ ↦ if l = j then u j else 0) = fun j : ℕ ↦ if j = l then u j else 0 from
    funext fun j ↦ by simp only [eq_comm]]
  exact tsum_ite_eq l u

/-- Factored optimal spectral characteristic `optimalSpectralChar`
(`\label{simple_spectr A_e_n_c}`), both in strictly negative-frequency form and as
`incFactor • trigSeries b - hTildeTau`. -/
theorem optimalSpectralChar_eq_factored_and_sub_hTilde {x : ℝ} (hψ : Summable fun k ↦ ‖ψ k‖)
    (hθ : Summable fun k ↦ ‖θ k‖) (hφ : Summable fun m ↦ ‖φ m‖) (hb : Summable fun j ↦ ‖b j‖)
    (ha : Summable fun j ↦ ‖a_tau j‖)
    (hψθ : ∀ n, ∑ r ∈ Finset.range (n + 1), ψ r ∘L θ (n - r) = if n = 0 then 1 else 0)
    (hθψ : ∀ n, ∑ r ∈ Finset.range (n + 1), θ r ∘L ψ (n - r) = if n = 0 then 1 else 0)
    (hg : g x = causalSeries φ x ∘L (causalSeries φ x).adjoint)
    (hx : x ≠ 0) (hexp : cexp (I * x * τ) ≠ 1)
    (hfact : (incWeight d τ x : ℂ) • combinedDensity d f g x =
      causalSeries θ x ∘L (causalSeries θ x).adjoint)
    (hinv : combinedDensity d f g x ∘L pInv x = 1) :
    optimalSpectralChar d τ g pInv (trigSeries b) (trigSeries a_tau)
        (trigSeries (pInvAction θ (fun j ↦ b j - tAction ψ φ a_tau j))) x =
      incFactor d τ x • transposeOp (causalSeries ψ x)
        (vecSeriesMinusOne (cTauOneCoeff θ b) x - vecSeriesMinusOne (cTauGCoeff ψ φ a_tau) x) ∧
    optimalSpectralChar d τ g pInv (trigSeries b) (trigSeries a_tau)
        (trigSeries (pInvAction θ (fun j ↦ b j - tAction ψ φ a_tau j))) x =
      incFactor d τ x • trigSeries b x - hTildeTau d τ ψ θ φ b a_tau x := by
  have hsplit :
      optimalSpectralChar d τ g pInv (trigSeries b) (trigSeries a_tau)
          (trigSeries (pInvAction θ (fun j ↦ b j - tAction ψ φ a_tau j))) x =
        optimalSpectralCharB d τ pInv (trigSeries b) (trigSeries (pInvAction θ b)) x -
          optimalSpectralCharA d τ g pInv (trigSeries a_tau)
            (trigSeries (pInvAction θ (tAction ψ φ a_tau))) x := by
    have hsub := optimalSpectralChar_eq_sub d τ g pInv (trigSeries b) (trigSeries a_tau)
      (trigSeries (pInvAction θ b)) (trigSeries (pInvAction θ (tAction ψ φ a_tau))) x
    rw [optimalSpectralChar_def, trigSeries_pInvAction_sub_tAction hψ hθ hφ hb ha hψθ x]
    simpa [optimalSpectralChar_def] using hsub
  obtain ⟨hB1, hB2⟩ := optimalSpectralCharB_eq_sub_rTau_and_factored
    hψ hθ hb hψθ hθψ hx hexp hfact hinv
  have hA := optimalSpectralCharA_eq_factored
    hψ hθ hφ ha hψθ hθψ hg hx hexp hfact hinv
  refine ⟨?_, ?_⟩
  · rw [hsplit, hB2, hA, ← smul_sub, ← map_sub]
  · rw [hsplit, hB1, hA, hTildeTau_def, map_add, smul_sub, smul_add]; abel

/-- Four-integral factored mean-square error identity for `predictionMSE`. -/
theorem predictionMSE_eq_factoredIntegralMse {hTilde : ℝ → HVec ι} (hτ : 0 < τ)
    (hA : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      trigSeries a_tau x = (1 - cexp (I * x * τ)) ^ d • trigSeries a x)
    (hh : ∀ᵐ x ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      incFactor d τ x • trigSeries b x - hTau x = hTilde x)
    (hI1 : IntervalIntegrable (fun x ↦
        (spectralPairing (g x) (trigSeries a x) (trigSeries a x)).re)
      volume (-Real.pi) Real.pi)
    (hI2 : IntervalIntegrable (fun x ↦
        (spectralPairing (combinedDensity d f g x) (hTilde x) (hTilde x)).re)
      volume (-Real.pi) Real.pi)
    (hI3 : IntervalIntegrable (fun x ↦
        (((I * x) ^ d / (1 - cexp (-I * x * τ)) ^ d) *
          spectralPairing (g x) (hTilde x) (trigSeries a_tau x)).re)
      volume (-Real.pi) Real.pi)
    (hI4 : IntervalIntegrable (fun x ↦
        (((-I * x) ^ d / (1 - cexp (I * x * τ)) ^ d) *
          spectralPairing (g x) (trigSeries a_tau x) (hTilde x)).re)
      volume (-Real.pi) Real.pi) :
    predictionMSE d τ f g (trigSeries b) (trigSeries a) hTau =
      factoredIntegralMse d τ a a_tau f g hTilde := by
  have hae : mseIntegrand d τ f g (trigSeries b) (trigSeries a) hTau =ᵐ[uIocπ] fun x ↦
      (spectralPairing (g x) (trigSeries a x) (trigSeries a x)).re +
      (spectralPairing (combinedDensity d f g x) (hTilde x) (hTilde x)).re -
      (((I * x) ^ d / (1 - cexp (-I * x * τ)) ^ d) *
        spectralPairing (g x) (hTilde x) (trigSeries a_tau x)).re -
      (((-I * x) ^ d / (1 - cexp (I * x * τ)) ^ d) *
        spectralPairing (g x) (trigSeries a_tau x) (hTilde x)).re := by
    dsimp only [uIocπ]; rw [Set.uIoc_of_le pi_le]
    filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hA, hh] with x ⟨_, hexp⟩ hAx hhx
    have hc1 : (1 - cexp (I * x * τ)) ^ d ≠ 0 := pow_ne_zero d (sub_cexp_ne_zero hexp)
    have hAx' : trigSeries a x = ((1 - cexp (I * x * τ)) ^ d)⁻¹ • trigSeries a_tau x := by
      rw [hAx, smul_smul, inv_mul_cancel₀ hc1, one_smul]
    have hstar1 : star (((1 - cexp (I * x * τ)) ^ d)⁻¹) =
        ((1 - cexp (-I * x * τ)) ^ d)⁻¹ := by simp [← exp_conj]
    have hstar2 : star ((I * (x : ℂ)) ^ d) = (-I * x) ^ d := by simp
    have hmulI : (I * (x : ℂ)) ^ d * (-I * x) ^ d = (x : ℂ) ^ (2 * d) := by
      rw [← mul_pow, show (I * (x : ℂ)) * (-I * x) = (x : ℂ) ^ 2 by
        calc (I * (x : ℂ)) * (-I * x) = -(I * I) * ((x : ℂ) * x) := by ring
          _ = (x : ℂ) ^ 2 := by simp [sq], ← pow_mul]
    have ht0 : spectralPairing (f x) (hTilde x) (hTilde x) +
        spectralPairing (g x) ((I * x) ^ d • hTilde x) ((I * x) ^ d • hTilde x) =
        spectralPairing (combinedDensity d f g x) (hTilde x) (hTilde x) := by
      rw [spectralPairing_smul_left, spectralPairing_smul_right, ← mul_assoc, hstar2, hmulI,
        combinedDensity_def, spectralPairing_op_add, spectralPairing_op_smul]
    have ht1 : spectralPairing (g x) ((I * x) ^ d • hTilde x) (trigSeries a x) =
        ((I * x) ^ d / (1 - cexp (-I * x * τ)) ^ d) *
          spectralPairing (g x) (hTilde x) (trigSeries a_tau x) := by
      rw [hAx', spectralPairing_smul_left, spectralPairing_smul_right, ← mul_assoc, hstar1,
        div_eq_mul_inv]
    have ht2 : spectralPairing (g x) (trigSeries a x) ((I * x) ^ d • hTilde x) =
        ((-I * x) ^ d / (1 - cexp (I * x * τ)) ^ d) *
          spectralPairing (g x) (trigSeries a_tau x) (hTilde x) := by
      rw [hAx', spectralPairing_smul_left, spectralPairing_smul_right, ← mul_assoc, hstar2,
        mul_comm _ ((-I * (x : ℂ)) ^ d), div_eq_mul_inv]
    rw [mseIntegrand_def, hhx, spectralPairing_sub_left, spectralPairing_sub_right,
      spectralPairing_sub_right, ht1, ht2]
    have hre0 := congrArg Complex.re ht0
    simp only [add_re, sub_re] at hre0 ⊢
    linarith
  rw [predictionMSE_def, factoredIntegralMse_def, intervalIntegral.integral_congr_ae_restrict hae,
    intervalIntegral.integral_sub ((hI1.add hI2).sub hI3) hI4,
    intervalIntegral.integral_sub (hI1.add hI2) hI3,
    intervalIntegral.integral_add hI1 hI2]
  ring

end Theorem41

end Papers.arxiv_2401_08642

