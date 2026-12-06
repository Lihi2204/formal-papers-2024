module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Meixia Tao, Yaping
   Sun, Xiaodong Xu, Wenjun Zhang, Ping Zhang, "MambaJSCC: Adaptive Deep Joint Source-Channel
   Coding with Generalized State Space Model", arXiv:2409.16592 (v1),
   https://arxiv.org/abs/2409.16592v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Fin.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MambaJSCC Neural Building Blocks, Wireless Channels, and Evaluation Metrics

Formalization of the elementary neural network primitives (built on `Real.softplus`,
`Real.sigmoid`, `NeuralNetwork.layerNorm`, `NeuralNetwork.AffineLayer`, and
`NeuralNetwork.FeedForwardSublayer`), patch-reshaping bijection, wireless channel and equalization
models, and image transmission metrics used throughout the MambaJSCC encoder, wireless channel, and
decoder pipeline under standard Lean axioms.

## Main declarations

- **Smooth activations**: `hasDerivAt_softplus_inv` (for `Real.softplus`), `silu`, `silu_zero`,
  `continuous_silu`, `hasDerivAt_silu`.
- **Layer normalization bounds and 1D convolution**: `coordMean_smul`, `coordVar_smul`,
  `layerNorm_shift_invariant`, `layerNorm_scale_invariant`, `abs_layerNorm_le`,
  `abs_layerNorm_two_lt_one`, `layerNorm_two_sum_eq_zero`, `layerNorm_two_zero_pos`,
  `layerNorm_two_zero_neg`, `conv1dSame`, `conv1dSame_zero_input`, `conv1dSame_kernel_one`,
  `conv1dSame_add`.
- **2D patch division and pixel shuffle**: `pixelShuffleEquiv`, `pixelShuffle`, `pixelUnshuffle`,
  `pixelShuffle_apply_coord`, `pixelUnshuffle_pixelShuffle`, `pixelShuffle_pixelUnshuffle`,
  `pixelShuffle_normSq_sum`, `pixelUnshuffle_normSq_sum`.
- **Power normalization, wireless channels, and MMSE equalization**: `complexSignalEnergy`,
  `avgSignalPower`, `powerNorm`, `avgSignalPower_powerNorm`, `awgnChannel`, `rayleighChannel`,
  `mmseEqualizer`, `mmse_scalar_optimality`, `mmse_scalar_min_value`, `mmse_scalar_min_le`,
  `mmse_scalar_unique_minimizer`, `mmseEqualizer_apply_eq_optWeight`.
- **CBR, distortion, and perception metrics**: `channelBandwidthRatio`,
  `channelBandwidthRatio_pos`, `channelBandwidthRatio_eq_one_forty_eighth`, `imageMse`,
  `imageMse_nonneg`, `imageMse_eq_zero_iff`, `psnr`, `psnr_strictAnti_in_mse`, `msssimDb`,
  `msssimDb_strictMono`, `lpipsDb`, `lpipsDb_strictMono`.
- **Non-vacuity witnesses**: `powerNorm_witness`, `mmseEqualizer_witness`,
  `mmse_scalar_optimality_bpsk_witness`, `pixelShuffle_witness`, `layerNorm_witness`,
  `conv1dSame_and_feedForward_witness`.

## Source correspondence

In `MambaJSCC-v7.tex` (`arXiv:2409.16592v1`):
- Section II.B (System Overview, Fig. 1(a)): `pixelShuffleEquiv`, `pixelShuffle`, `pixelUnshuffle`,
  `powerNorm`, `avgSignalPower_powerNorm`, `awgnChannel`, `rayleighChannel`, `mmseEqualizer`,
  `mmse_scalar_optimality`, `channelBandwidthRatio`, `imageMse`.
- Section III.C (VSSM-CA Design, Fig. 1(b)): `Real.softplus`, `silu`, `NeuralNetwork.layerNorm`,
  `NeuralNetwork.AffineLayer`, `NeuralNetwork.FeedForwardSublayer`.
- Section IV.A (Experiment Setup): `channelBandwidthRatio_eq_one_forty_eighth`, `psnr`, `msssimDb`,
  `lpipsDb`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_16592

public section

open MeasureTheory
open scoped Matrix

/-! ### Smooth Neural Activations (`Real.softplus`, `silu`) -/

/-- Derivative of `Real.softplus` at `u` expressed as the logistic sigmoid
$(1 + \exp(-u))^{-1} = \sigma(u)$. -/
theorem hasDerivAt_softplus_inv (u : ℝ) :
    HasDerivAt Real.softplus (1 + Real.exp (-u))⁻¹ u := by
  have heq : Real.exp u / (1 + Real.exp u) = (1 + Real.exp (-u))⁻¹ := by
    rw [Real.exp_neg]
    have hexp : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
    field_simp [hexp]
    ring
  exact heq ▸ Real.hasDerivAt_softplus u

/-- Sigmoid-weighted Linear Unit (SiLU / Swish) activation
$\mathrm{silu}(u) = u \sigma(u) = u / (1 + \exp(-u))$. -/
noncomputable def silu (u : ℝ) : ℝ := u * Real.sigmoid u

/-- Definitional unfolding of `silu` in division form $u / (1 + \exp(-u))$. -/
theorem silu_def (u : ℝ) : silu u = u / (1 + Real.exp (-u)) := by
  rw [silu, Real.sigmoid_def, div_eq_mul_inv]

/-- `silu` vanishes at zero. -/
@[simp, grind =]
theorem silu_zero : silu 0 = 0 := by
  simp [silu_def]

/-- `silu` is continuous on `ℝ`. -/
theorem continuous_silu : Continuous silu :=
  continuous_id.mul
    (continuous_iff_continuousAt.mpr fun x ↦ (Real.hasDerivAt_sigmoid x).continuousAt)

/-- Derivative of `silu` at `u`. -/
theorem hasDerivAt_silu (u : ℝ) :
    HasDerivAt silu ((1 + (1 + u) * Real.exp (-u)) / (1 + Real.exp (-u)) ^ 2) u := by
  have hden : HasDerivAt (fun t ↦ 1 + Real.exp (-t)) (Real.exp (-u) * -1) u :=
    (hasDerivAt_neg u).exp.const_add 1
  have hdiv := (hasDerivAt_id u).fun_div hden (add_pos zero_lt_one (Real.exp_pos (-u))).ne'
  have hval : (1 * (1 + Real.exp (-u)) - u * (Real.exp (-u) * -1)) / (1 + Real.exp (-u)) ^ 2 =
      (1 + (1 + u) * Real.exp (-u)) / (1 + Real.exp (-u)) ^ 2 := by ring
  have hfun : (fun t ↦ t / (1 + Real.exp (-t))) = silu := by
    ext t; exact (silu_def t).symm
  rw [← hfun]
  exact hval ▸ hdiv

/-- Pointwise bound $|\mathrm{silu}(u)| \le |u|$. -/
theorem abs_silu_le_abs (u : ℝ) : |silu u| ≤ |u| := by
  rw [silu_def, abs_div, abs_of_pos (add_pos zero_lt_one (Real.exp_pos (-u)))]
  exact div_le_self (abs_nonneg u) (by linarith [Real.exp_pos (-u)])

/-- For nonnegative $u$, $\mathrm{silu}(u) \le u$. -/
theorem silu_le_of_nonneg {u : ℝ} (hu : 0 ≤ u) : silu u ≤ u := by
  rw [silu_def]; exact div_le_self hu (by linarith [Real.exp_pos (-u)])

/-- For $u \ge 1$, $\mathrm{silu}(u) > 1/2$. -/
theorem one_half_lt_silu_of_one_le {u : ℝ} (hu : 1 ≤ u) : (1 / 2 : ℝ) < silu u := by
  have hexp : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [silu_def, lt_div_iff₀ (add_pos zero_lt_one (Real.exp_pos (-u)))]; linarith

/-! ### Layer Normalization Bounds and 1D Same-Padded Convolution -/

/-- Scaling a vector by `c` scales `NeuralNetwork.coordMean` by `c`. -/
theorem coordMean_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    NeuralNetwork.coordMean (fun i ↦ c * x i) = c * NeuralNetwork.coordMean x := by
  simp only [NeuralNetwork.coordMean_def, ← Finset.mul_sum, mul_div_assoc]

/-- Scaling a vector by `c` scales `NeuralNetwork.coordVar` by `c ^ 2`. -/
theorem coordVar_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    NeuralNetwork.coordVar (fun i ↦ c * x i) = c ^ 2 * NeuralNetwork.coordVar x := by
  simp only [NeuralNetwork.coordVar_def, coordMean_smul]
  have hsum : (∑ i, (c * x i - c * NeuralNetwork.coordMean x) ^ 2) =
      c ^ 2 * ∑ i, (x i - NeuralNetwork.coordMean x) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hsum, mul_div_assoc]

/-- Standard `NeuralNetwork.layerNorm` (`γ = 1`, `β = 0`) is shift-invariant when `0 < d`. -/
theorem layerNorm_shift_invariant {d : ℕ} (hd : 0 < d) (eps : ℝ) (x : Fin d → ℝ) (c : ℝ) :
    NeuralNetwork.layerNorm eps 1 0 (fun i ↦ x i + c) = NeuralNetwork.layerNorm eps 1 0 x :=
  NeuralNetwork.layerNorm_add_const hd eps 1 0 x c

/-- Exact (`eps = 0`) `NeuralNetwork.layerNorm` is invariant under positive scalar multiplication
when `0 < NeuralNetwork.coordVar x`. -/
theorem layerNorm_scale_invariant {d : ℕ} {c : ℝ} (hc : 0 < c) (γ β x : Fin d → ℝ)
    (hvar : 0 < NeuralNetwork.coordVar x) :
    NeuralNetwork.layerNorm 0 γ β (fun i ↦ c * x i) = NeuralNetwork.layerNorm 0 γ β x := by
  have hsq : Real.sqrt (NeuralNetwork.coordVar x) ≠ 0 := (Real.sqrt_pos.mpr hvar).ne'
  ext i
  simp only [NeuralNetwork.layerNorm_apply, coordMean_smul, coordVar_smul, add_zero,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  field_simp [hsq, hc.ne']

/-- Coordinatewise magnitude bound for regularized `NeuralNetwork.layerNorm` (`0 < eps`):
$|\mathrm{layerNorm}(\varepsilon, \gamma, \beta, x)_i| \le |\gamma_i| \sqrt{d} + |\beta_i|$. -/
theorem abs_layerNorm_le {d : ℕ} {eps : ℝ} (heps : 0 < eps) (γ β x : Fin d → ℝ) (i : Fin d) :
    |NeuralNetwork.layerNorm eps γ β x i| ≤ |γ i| * Real.sqrt (d : ℝ) + |β i| := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have hden := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (NeuralNetwork.coordVar_nonneg x) heps)
  have hsq : (x i - NeuralNetwork.coordMean x) ^ 2 ≤
      (d : ℝ) * (NeuralNetwork.coordVar x + eps) := by
    have hsum := Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - NeuralNetwork.coordMean x))
      (Finset.mem_univ i)
    have hdv : (d : ℝ) * NeuralNetwork.coordVar x =
        ∑ j : Fin d, (x j - NeuralNetwork.coordMean x) ^ 2 := by
      rw [NeuralNetwork.coordVar_def, mul_div_cancel₀ _ hd0]
    nlinarith [NeuralNetwork.coordVar_nonneg x]
  have hnorm : |(x i - NeuralNetwork.coordMean x) /
      Real.sqrt (NeuralNetwork.coordVar x + eps)| ≤ Real.sqrt (d : ℝ) := by
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, ← Real.sqrt_sq_eq_abs,
      ← Real.sqrt_mul (Nat.cast_nonneg d)]
    exact Real.sqrt_le_sqrt hsq
  rw [NeuralNetwork.layerNorm_apply]
  have hm : |γ i * ((x i - NeuralNetwork.coordMean x) /
      Real.sqrt (NeuralNetwork.coordVar x + eps))| ≤ |γ i| * Real.sqrt (d : ℝ) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add hm le_rfl)

/-- For $d = 2$ and `0 < eps`, unit-gain zero-bias `NeuralNetwork.layerNorm` has entries strictly
inside $(-1, 1)$. -/
theorem abs_layerNorm_two_lt_one {eps : ℝ} (heps : 0 < eps) (x : Fin 2 → ℝ) (c : Fin 2) :
    |NeuralNetwork.layerNorm eps ![1, 1] ![0, 0] x c| < 1 := by
  have hm : NeuralNetwork.coordMean x = (x 0 + x 1) / 2 := by
    rw [NeuralNetwork.coordMean_def, Fin.sum_univ_two]; norm_num
  have hv : NeuralNetwork.coordVar x = ((x 0 - x 1) / 2) ^ 2 := by
    rw [NeuralNetwork.coordVar_def, Fin.sum_univ_two, hm]; norm_num; ring
  have hsq : (x c - NeuralNetwork.coordMean x) ^ 2 = NeuralNetwork.coordVar x := by
    rw [hv, hm]; fin_cases c <;> simp <;> ring
  have hden := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (NeuralNetwork.coordVar_nonneg x) heps)
  rw [NeuralNetwork.layerNorm_apply, show (![1, 1] : Fin 2 → ℝ) c = 1 by fin_cases c <;> rfl,
    show (![0, 0] : Fin 2 → ℝ) c = 0 by fin_cases c <;> rfl, one_mul, add_zero, abs_div,
    abs_of_pos hden, div_lt_one hden, ← Real.sqrt_sq_eq_abs, hsq]
  exact Real.sqrt_lt_sqrt (NeuralNetwork.coordVar_nonneg x) (by linarith)

/-- For $d = 2$, the two normalized coordinates of unit-gain zero-bias `NeuralNetwork.layerNorm`
sum to zero. -/
theorem layerNorm_two_sum_eq_zero (eps : ℝ) (x : Fin 2 → ℝ) :
    NeuralNetwork.layerNorm eps ![1, 1] ![0, 0] x 0 +
      NeuralNetwork.layerNorm eps ![1, 1] ![0, 0] x 1 = 0 := by
  have hm : NeuralNetwork.coordMean x = (x 0 + x 1) / 2 := by
    rw [NeuralNetwork.coordMean_def, Fin.sum_univ_two]; norm_num
  simp only [NeuralNetwork.layerNorm_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, add_zero, hm]; ring

/-- For $d = 2$ and `0 < eps`, `x 1 < x 0` implies
`0 < NeuralNetwork.layerNorm eps ![1, 1] ![0, 0] x 0`. -/
theorem layerNorm_two_zero_pos {eps : ℝ} (heps : 0 < eps) {x : Fin 2 → ℝ} (h : x 1 < x 0) :
    0 < NeuralNetwork.layerNorm eps ![1, 1] ![0, 0] x 0 := by
  have hm : NeuralNetwork.coordMean x = (x 0 + x 1) / 2 := by
    rw [NeuralNetwork.coordMean_def, Fin.sum_univ_two]; norm_num
  simp only [NeuralNetwork.layerNorm_apply, Fin.isValue, Matrix.cons_val_zero, one_mul,
    add_zero, hm]
  exact div_pos (by linarith)
    (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (NeuralNetwork.coordVar_nonneg x) heps))

/-- For $d = 2$ and `0 < eps`, `x 0 < x 1` implies
`NeuralNetwork.layerNorm eps ![1, 1] ![0, 0] x 0 < 0`. -/
theorem layerNorm_two_zero_neg {eps : ℝ} (heps : 0 < eps) {x : Fin 2 → ℝ} (h : x 0 < x 1) :
    NeuralNetwork.layerNorm eps ![1, 1] ![0, 0] x 0 < 0 := by
  have hm : NeuralNetwork.coordMean x = (x 0 + x 1) / 2 := by
    rw [NeuralNetwork.coordMean_def, Fin.sum_univ_two]; norm_num
  simp only [NeuralNetwork.layerNorm_apply, Fin.isValue, Matrix.cons_val_zero, one_mul,
    add_zero, hm]
  exact div_neg_of_neg_of_pos (by linarith)
    (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (NeuralNetwork.coordVar_nonneg x) heps))

/-- Depthwise 1D same-padded convolution over `Fin C → Fin L → ℝ` with kernel `K` and bias `b`,
using centered zero-padding with offset `Ksz / 2`. -/
def conv1dSame {C L Ksz : ℕ} (K : Fin C → Fin Ksz → ℝ) (b : Fin C → ℝ)
    (x : Fin C → Fin L → ℝ) : Fin C → Fin L → ℝ :=
  fun c t ↦
    (∑ k : Fin Ksz,
      if h : 0 ≤ (t.1 : ℤ) + (k.1 : ℤ) - ((Ksz / 2 : ℕ) : ℤ) ∧
          (t.1 : ℤ) + (k.1 : ℤ) - ((Ksz / 2 : ℕ) : ℤ) < (L : ℤ) then
        K c k * x c ⟨((t.1 : ℤ) + (k.1 : ℤ) - ((Ksz / 2 : ℕ) : ℤ)).toNat, by omega⟩
      else 0) + b c

/-- Definitional unfolding of `conv1dSame`. -/
theorem conv1dSame_def {C L Ksz : ℕ} (K : Fin C → Fin Ksz → ℝ) (b : Fin C → ℝ)
    (x : Fin C → Fin L → ℝ) :
    conv1dSame K b x = fun c t ↦
      (∑ k : Fin Ksz,
        if h : 0 ≤ (t.1 : ℤ) + (k.1 : ℤ) - ((Ksz / 2 : ℕ) : ℤ) ∧
            (t.1 : ℤ) + (k.1 : ℤ) - ((Ksz / 2 : ℕ) : ℤ) < (L : ℤ) then
          K c k * x c ⟨((t.1 : ℤ) + (k.1 : ℤ) - ((Ksz / 2 : ℕ) : ℤ)).toNat, by omega⟩
        else 0) + b c := by rfl

/-- Coordinatewise evaluation of `conv1dSame`. -/
@[simp, grind =]
theorem conv1dSame_apply {C L Ksz : ℕ} (K : Fin C → Fin Ksz → ℝ) (b : Fin C → ℝ)
    (x : Fin C → Fin L → ℝ) (c : Fin C) (t : Fin L) :
    conv1dSame K b x c t =
      (∑ k : Fin Ksz,
        if h : 0 ≤ (t.1 : ℤ) + (k.1 : ℤ) - ((Ksz / 2 : ℕ) : ℤ) ∧
            (t.1 : ℤ) + (k.1 : ℤ) - ((Ksz / 2 : ℕ) : ℤ) < (L : ℤ) then
          K c k * x c ⟨((t.1 : ℤ) + (k.1 : ℤ) - ((Ksz / 2 : ℕ) : ℤ)).toNat, by omega⟩
        else 0) + b c := by rfl

/-- Applying `conv1dSame` to the zero signal returns the channel bias `b`. -/
theorem conv1dSame_zero_input {C L Ksz : ℕ} (K : Fin C → Fin Ksz → ℝ) (b : Fin C → ℝ)
    (c : Fin C) (t : Fin L) : conv1dSame K b 0 c t = b c := by simp

/-- For kernel size `1`, `conv1dSame` reduces to pointwise channel scaling plus bias. -/
theorem conv1dSame_kernel_one {C L : ℕ} (K : Fin C → Fin 1 → ℝ) (b : Fin C → ℝ)
    (x : Fin C → Fin L → ℝ) (c : Fin C) (t : Fin L) :
    conv1dSame K b x c t = K c 0 * x c t + b c := by
  have hk : (1 / 2 : ℕ) = 0 := rfl
  simp only [conv1dSame_apply, Fin.sum_univ_one, Fin.val_zero, hk, Nat.cast_zero, add_zero,
    sub_zero]
  split_ifs with h
  · simp
  · exact absurd ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr t.isLt⟩ h

/-- Zero-bias `conv1dSame` is additive in the input signal. -/
theorem conv1dSame_add {C L Ksz : ℕ} (K : Fin C → Fin Ksz → ℝ) (x y : Fin C → Fin L → ℝ) :
    conv1dSame K 0 (x + y) = conv1dSame K 0 x + conv1dSame K 0 y := by
  ext c t
  simp only [conv1dSame_apply, Pi.zero_apply, add_zero, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with h <;> simp [mul_add]

/-! ### 2D Patch Division and Pixel Shuffle -/

/-- Explicit index bijection underlying 2D pixel shuffle, constructed directly from
`finProdFinEquiv`. Groups `c * (rh * rw)` input channels into `c` groups of `rh * rw` sub-pixel
offsets and cyclically interleaves them across spatial dimensions `rh * kh` and `rw * kw`. -/
@[expose] def pixelShuffleEquiv (c kh kw rh rw : ℕ) :
    (Fin (c * (rh * rw)) × Fin kh × Fin kw) ≃ (Fin c × Fin (rh * kh) × Fin (rw * kw)) :=
  let eChan : Fin (c * (rh * rw)) ≃ Fin c × (Fin rh × Fin rw) :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  let eRegroup : (Fin c × (Fin rh × Fin rw)) × (Fin kh × Fin kw) ≃
      Fin c × (Fin kh × Fin rh) × (Fin kw × Fin rw) :=
    { toFun := fun p ↦ (p.1.1, ((p.2.1, p.1.2.1), (p.2.2, p.1.2.2)))
      invFun := fun q ↦ ((q.1, (q.2.1.2, q.2.2.2)), (q.2.1.1, q.2.2.1))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eHeight : Fin kh × Fin rh ≃ Fin (rh * kh) :=
    finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_comm kh rh)).toEquiv
  let eWidth : Fin kw × Fin rw ≃ Fin (rw * kw) :=
    finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_comm kw rw)).toEquiv
  ((Equiv.prodCongr eChan (Equiv.refl _)).trans eRegroup).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr eHeight eWidth))

/-- 2D pixel shuffle mapping `(c * (rh * rw)) × kh × kw` to `c × (rh * kh) × (rw * kw)`. -/
def pixelShuffle {R : Type*} {c kh kw rh rw : ℕ}
    (x : Fin (c * (rh * rw)) → Fin kh → Fin kw → R) : Fin c → Fin (rh * kh) → Fin (rw * kw) → R :=
  fun ci i j ↦ let idx := (pixelShuffleEquiv c kh kw rh rw).symm (ci, i, j); x idx.1 idx.2.1 idx.2.2

/-- 2D pixel unshuffle mapping `c × (rh * kh) × (rw * kw)` to `(c * (rh * rw)) × kh × kw`. -/
def pixelUnshuffle {R : Type*} {c kh kw rh rw : ℕ}
    (y : Fin c → Fin (rh * kh) → Fin (rw * kw) → R) : Fin (c * (rh * rw)) → Fin kh → Fin kw → R :=
  fun ch a b ↦ let idx := pixelShuffleEquiv c kh kw rh rw (ch, a, b); y idx.1 idx.2.1 idx.2.2

/-- Definitional unfolding of `pixelShuffle`. -/
theorem pixelShuffle_def {R : Type*} {c kh kw rh rw : ℕ}
    (x : Fin (c * (rh * rw)) → Fin kh → Fin kw → R) :
    pixelShuffle x = fun ci i j ↦
      let idx := (pixelShuffleEquiv c kh kw rh rw).symm (ci, i, j); x idx.1 idx.2.1 idx.2.2 := by
  rfl

/-- Definitional unfolding of `pixelUnshuffle`. -/
theorem pixelUnshuffle_def {R : Type*} {c kh kw rh rw : ℕ}
    (y : Fin c → Fin (rh * kh) → Fin (rw * kw) → R) :
    pixelUnshuffle y = fun ch a b ↦
      let idx := pixelShuffleEquiv c kh kw rh rw (ch, a, b); y idx.1 idx.2.1 idx.2.2 := by rfl

/-- Coordinatewise evaluation of `pixelShuffle`. -/
@[simp, grind =]
theorem pixelShuffle_apply {R : Type*} {c kh kw rh rw : ℕ}
    (x : Fin (c * (rh * rw)) → Fin kh → Fin kw → R)
    (ci : Fin c) (i : Fin (rh * kh)) (j : Fin (rw * kw)) :
    pixelShuffle x ci i j =
      let idx := (pixelShuffleEquiv c kh kw rh rw).symm (ci, i, j); x idx.1 idx.2.1 idx.2.2 := by
  rfl

/-- Coordinatewise evaluation of `pixelUnshuffle`. -/
@[simp, grind =]
theorem pixelUnshuffle_apply {R : Type*} {c kh kw rh rw : ℕ}
    (y : Fin c → Fin (rh * kh) → Fin (rw * kw) → R)
    (ch : Fin (c * (rh * rw))) (a : Fin kh) (b : Fin kw) :
    pixelUnshuffle y ch a b =
      let idx := pixelShuffleEquiv c kh kw rh rw (ch, a, b); y idx.1 idx.2.1 idx.2.2 := by rfl

/-- Explicit cyclic coordinate selection identity for `pixelShuffle`. -/
theorem pixelShuffle_apply_coord {R : Type*} {c kh kw rh rw : ℕ}
    (t : Fin (c * (rh * rw)) → Fin kh → Fin kw → R)
    (ci : Fin c) (y : Fin kh) (dy : Fin rh) (x : Fin kw) (dx : Fin rw) :
    pixelShuffle t ci
        ((Fin.castOrderIso (Nat.mul_comm kh rh)).toEquiv (finProdFinEquiv (y, dy)))
        ((Fin.castOrderIso (Nat.mul_comm kw rw)).toEquiv (finProdFinEquiv (x, dx))) =
      t (finProdFinEquiv (ci, finProdFinEquiv (dy, dx))) y x := by
  let ch : Fin (c * (rh * rw)) := finProdFinEquiv (ci, finProdFinEquiv (dy, dx))
  have hmap : pixelShuffleEquiv c kh kw rh rw (ch, y, x) =
      (ci,
        (Fin.castOrderIso (Nat.mul_comm kh rh)).toEquiv (finProdFinEquiv (y, dy)),
        (Fin.castOrderIso (Nat.mul_comm kw rw)).toEquiv (finProdFinEquiv (x, dx))) := by
    simp [pixelShuffleEquiv, ch]
  rw [pixelShuffle_apply, ← hmap, Equiv.symm_apply_apply]

/-- `pixelUnshuffle` is a left inverse to `pixelShuffle`. -/
@[simp, grind =]
theorem pixelUnshuffle_pixelShuffle {R : Type*} {c kh kw rh rw : ℕ}
    (x : Fin (c * (rh * rw)) → Fin kh → Fin kw → R) :
    pixelUnshuffle (pixelShuffle x) = x := by
  ext ch a b; simp only [pixelUnshuffle_apply, pixelShuffle_apply]
  exact congrArg (fun p ↦ x p.1 p.2.1 p.2.2)
    ((pixelShuffleEquiv c kh kw rh rw).symm_apply_apply (ch, a, b))

/-- `pixelShuffle` is a left inverse to `pixelUnshuffle`. -/
@[simp, grind =]
theorem pixelShuffle_pixelUnshuffle {R : Type*} {c kh kw rh rw : ℕ}
    (y : Fin c → Fin (rh * kh) → Fin (rw * kw) → R) :
    pixelShuffle (pixelUnshuffle y) = y := by
  ext ci i j; simp only [pixelShuffle_apply, pixelUnshuffle_apply]
  exact congrArg (fun p ↦ y p.1 p.2.1 p.2.2)
    ((pixelShuffleEquiv c kh kw rh rw).apply_symm_apply (ci, i, j))

/-- `pixelShuffle` preserves total squared $\ell_2$ energy across all entries. -/
theorem pixelShuffle_normSq_sum {R : Type*} [SeminormedAddCommGroup R]
    {c kh kw rh rw : ℕ} (x : Fin (c * (rh * rw)) → Fin kh → Fin kw → R) :
    (∑ ci : Fin c, ∑ i : Fin (rh * kh), ∑ j : Fin (rw * kw), ‖pixelShuffle x ci i j‖ ^ 2) =
      ∑ ch : Fin (c * (rh * rw)), ∑ a : Fin kh, ∑ b : Fin kw, ‖x ch a b‖ ^ 2 := by
  have hlhs :
      (∑ ci : Fin c, ∑ i : Fin (rh * kh), ∑ j : Fin (rw * kw), ‖pixelShuffle x ci i j‖ ^ 2) =
        ∑ q : Fin c × Fin (rh * kh) × Fin (rw * kw),
          ‖x ((pixelShuffleEquiv c kh kw rh rw).symm q).1
            ((pixelShuffleEquiv c kh kw rh rw).symm q).2.1
            ((pixelShuffleEquiv c kh kw rh rw).symm q).2.2‖ ^ 2 := by
    simp_rw [← Fintype.sum_prod_type', pixelShuffle_apply]
  have hrhs : (∑ ch : Fin (c * (rh * rw)), ∑ a : Fin kh, ∑ b : Fin kw, ‖x ch a b‖ ^ 2) =
      ∑ p : Fin (c * (rh * rw)) × Fin kh × Fin kw, ‖x p.1 p.2.1 p.2.2‖ ^ 2 := by
    simp_rw [← Fintype.sum_prod_type']
  rw [hlhs, hrhs]
  exact Equiv.sum_comp (pixelShuffleEquiv c kh kw rh rw).symm
    (fun p : Fin (c * (rh * rw)) × Fin kh × Fin kw ↦ ‖x p.1 p.2.1 p.2.2‖ ^ 2)

/-- `pixelUnshuffle` preserves total squared $\ell_2$ energy across all entries. -/
theorem pixelUnshuffle_normSq_sum {R : Type*} [SeminormedAddCommGroup R]
    {c kh kw rh rw : ℕ} (y : Fin c → Fin (rh * kh) → Fin (rw * kw) → R) :
    (∑ ch : Fin (c * (rh * rw)), ∑ a : Fin kh, ∑ b : Fin kw,
        ‖pixelUnshuffle y ch a b‖ ^ 2) =
      ∑ ci : Fin c, ∑ i : Fin (rh * kh), ∑ j : Fin (rw * kw), ‖y ci i j‖ ^ 2 := by
  simpa [pixelShuffle_pixelUnshuffle] using (pixelShuffle_normSq_sum (pixelUnshuffle y)).symm

/-! ### Power Normalization, Wireless Channels, and MMSE Equalization -/

/-- Total squared Euclidean energy $\sum_i \|q_i\|^2$ of a `k`-symbol complex signal. -/
noncomputable def complexSignalEnergy {k : ℕ} (q : Fin k → ℂ) : ℝ := ∑ i, ‖q i‖ ^ 2

/-- Definitional unfolding of `complexSignalEnergy`. -/
theorem complexSignalEnergy_def {k : ℕ} (q : Fin k → ℂ) :
    complexSignalEnergy q = ∑ i, ‖q i‖ ^ 2 := by rfl

/-- `complexSignalEnergy` is always nonnegative. -/
theorem complexSignalEnergy_nonneg {k : ℕ} (q : Fin k → ℂ) : 0 ≤ complexSignalEnergy q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `complexSignalEnergy` vanishes if and only if the signal is identically zero. -/
theorem complexSignalEnergy_eq_zero_iff {k : ℕ} (q : Fin k → ℂ) :
    complexSignalEnergy q = 0 ↔ q = 0 := by
  rw [complexSignalEnergy_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖q i‖]
  constructor
  · intro h; ext i; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
  · intro h i _; simp [h]

/-- Average per-symbol transmit power $\frac{1}{k}\sum_i \|q_i\|^2$ of a complex signal. -/
noncomputable def avgSignalPower {k : ℕ} (q : Fin k → ℂ) : ℝ := complexSignalEnergy q / (k : ℝ)

/-- Definitional unfolding of `avgSignalPower`. -/
theorem avgSignalPower_def {k : ℕ} (q : Fin k → ℂ) :
    avgSignalPower q = complexSignalEnergy q / (k : ℝ) := by rfl

/-- `avgSignalPower` is always nonnegative. -/
theorem avgSignalPower_nonneg {k : ℕ} (q : Fin k → ℂ) : 0 ≤ avgSignalPower q :=
  div_nonneg (complexSignalEnergy_nonneg q) (Nat.cast_nonneg k)

/-- Transmit power normalization scaling a complex signal `q` to average per-symbol power `Ptx`
when `complexSignalEnergy q ≠ 0`, and returning `0` otherwise. -/
noncomputable def powerNorm {k : ℕ} (Ptx : ℝ) (q : Fin k → ℂ) : Fin k → ℂ :=
  if complexSignalEnergy q = 0 then 0
  else fun i ↦ (Real.sqrt ((k : ℝ) * Ptx / complexSignalEnergy q) : ℂ) * q i

/-- Definitional unfolding of `powerNorm`. -/
theorem powerNorm_def {k : ℕ} (Ptx : ℝ) (q : Fin k → ℂ) :
    powerNorm Ptx q =
      if complexSignalEnergy q = 0 then 0
      else fun i ↦ (Real.sqrt ((k : ℝ) * Ptx / complexSignalEnergy q) : ℂ) * q i := by rfl

/-- `powerNorm` maps a zero-energy signal to `0`. -/
@[simp, grind =]
theorem powerNorm_of_energy_zero {k : ℕ} (Ptx : ℝ) {q : Fin k → ℂ}
    (hq : complexSignalEnergy q = 0) : powerNorm Ptx q = 0 := by simp [powerNorm_def, hq]

/-- Coordinatewise formula for `powerNorm` when `complexSignalEnergy q ≠ 0`. -/
theorem powerNorm_of_energy_ne_zero {k : ℕ} (Ptx : ℝ) {q : Fin k → ℂ}
    (hq : complexSignalEnergy q ≠ 0) (i : Fin k) :
    powerNorm Ptx q i = (Real.sqrt ((k : ℝ) * Ptx / complexSignalEnergy q) : ℂ) * q i := by
  simp [powerNorm_def, hq]

/-- For any nonzero complex signal `q` of length `0 < k` and target power `0 ≤ Ptx`,
`powerNorm Ptx q` achieves exact average power `Ptx`. -/
theorem avgSignalPower_powerNorm {k : ℕ} (hk : 0 < k) {Ptx : ℝ} (hP : 0 ≤ Ptx)
    {q : Fin k → ℂ} (hq : q ≠ 0) : avgSignalPower (powerNorm Ptx q) = Ptx := by
  have hene : complexSignalEnergy q ≠ 0 := mt (complexSignalEnergy_eq_zero_iff q).mp hq
  have hepos : 0 < complexSignalEnergy q :=
    lt_of_le_of_ne (complexSignalEnergy_nonneg q) hene.symm
  have hr_nonneg : 0 ≤ (k : ℝ) * Ptx / complexSignalEnergy q := by positivity
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [avgSignalPower_def, complexSignalEnergy_def]
  have hsum : (∑ i : Fin k, ‖powerNorm Ptx q i‖ ^ 2) =
      ((k : ℝ) * Ptx / complexSignalEnergy q) * complexSignalEnergy q := by
    rw [complexSignalEnergy_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [powerNorm_of_energy_ne_zero Ptx hene, Complex.norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hr_nonneg,
      ← complexSignalEnergy_def]
  rw [hsum, div_mul_cancel₀ _ hene, mul_div_cancel_left₀ _ hk0]

/-- Additive white Gaussian noise (AWGN) channel model $r = q + n$. -/
def awgnChannel {k : ℕ} (q n : Fin k → ℂ) : Fin k → ℂ := q + n

/-- Definitional unfolding of `awgnChannel`. -/
theorem awgnChannel_def {k : ℕ} (q n : Fin k → ℂ) : awgnChannel q n = q + n := by rfl

/-- Coordinatewise evaluation of `awgnChannel`. -/
@[simp, grind =]
theorem awgnChannel_apply {k : ℕ} (q n : Fin k → ℂ) (i : Fin k) :
    awgnChannel q n i = q i + n i := by rfl

/-- Flat Rayleigh fading channel model $r_i = h_i q_i + n_i$. -/
def rayleighChannel {k : ℕ} (h q n : Fin k → ℂ) : Fin k → ℂ := fun i ↦ h i * q i + n i

/-- Definitional unfolding of `rayleighChannel`. -/
theorem rayleighChannel_def {k : ℕ} (h q n : Fin k → ℂ) :
    rayleighChannel h q n = fun i ↦ h i * q i + n i := by rfl

/-- Coordinatewise evaluation of `rayleighChannel`. -/
@[simp, grind =]
theorem rayleighChannel_apply {k : ℕ} (h q n : Fin k → ℂ) (i : Fin k) :
    rayleighChannel h q n i = h i * q i + n i := by rfl

/-- Under unit fading gains `h = 1`, `rayleighChannel` reduces to `awgnChannel`. -/
theorem rayleighChannel_one {k : ℕ} (q n : Fin k → ℂ) :
    rayleighChannel 1 q n = awgnChannel q n := by ext i; simp

/-- Minimum mean square error (MMSE) per-symbol linear equalizer for unit transmit power:
$\hat{q}_i = \frac{\overline{h_i}}{\|h_i\|^2 + \sigma^2} r_i$. -/
noncomputable def mmseEqualizer {k : ℕ} (h : Fin k → ℂ) (σSq : ℝ) (r : Fin k → ℂ) :
    Fin k → ℂ := fun i ↦ (star (h i) / ((‖h i‖ ^ 2 + σSq : ℝ) : ℂ)) * r i

/-- Definitional unfolding of `mmseEqualizer`. -/
theorem mmseEqualizer_def {k : ℕ} (h : Fin k → ℂ) (σSq : ℝ) (r : Fin k → ℂ) :
    mmseEqualizer h σSq r = fun i ↦ (star (h i) / ((‖h i‖ ^ 2 + σSq : ℝ) : ℂ)) * r i := by rfl

/-- Coordinatewise evaluation of `mmseEqualizer`. -/
@[simp, grind =]
theorem mmseEqualizer_apply {k : ℕ} (h : Fin k → ℂ) (σSq : ℝ) (r : Fin k → ℂ) (i : Fin k) :
    mmseEqualizer h σSq r i = (star (h i) / ((‖h i‖ ^ 2 + σSq : ℝ) : ℂ)) * r i := by rfl

/-- At zero noise variance (`σSq = 0`) and nonzero channel gain `h i ≠ 0`, `mmseEqualizer`
reduces to zero-forcing inversion $(h_i)^{-1} r_i$. -/
theorem mmseEqualizer_zero_noise {k : ℕ} (h : Fin k → ℂ) (r : Fin k → ℂ)
    {i : Fin k} (hi : h i ≠ 0) : mmseEqualizer h 0 r i = (h i)⁻¹ * r i := by
  rw [mmseEqualizer_apply, add_zero]; congr 1
  have hstar : star (h i) ≠ 0 := star_ne_zero.mpr hi
  rw [Complex.sq_norm, ← Complex.mul_conj, Complex.star_def]; field_simp [hi, hstar]

private lemma norm_add_sq_complex (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star b).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma scalar_mmse_quad_identity (Ptx σSq : ℝ) (w h : ℂ)
    (hD : Ptx * ‖h‖ ^ 2 + σSq ≠ 0) :
    Ptx * ‖w * h - 1‖ ^ 2 + σSq * ‖w‖ ^ 2 =
      (Ptx * ‖h‖ ^ 2 + σSq) *
        ‖w - (Ptx : ℂ) * star h / ((Ptx * ‖h‖ ^ 2 + σSq : ℝ) : ℂ)‖ ^ 2 +
      Ptx * σSq / (Ptx * ‖h‖ ^ 2 + σSq) := by
  have hnorm : ‖h‖ ^ 2 = h.re * h.re + h.im * h.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hdiv_re : ((Ptx : ℂ) * star h / ((Ptx * ‖h‖ ^ 2 + σSq : ℝ) : ℂ)).re =
      Ptx * h.re / (Ptx * ‖h‖ ^ 2 + σSq) := by
    simp only [Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, zero_mul, sub_zero]
  have hdiv_im : ((Ptx : ℂ) * star h / ((Ptx * ‖h‖ ^ 2 + σSq : ℝ) : ℂ)).im =
      -Ptx * h.im / (Ptx * ‖h‖ ^ 2 + σSq) := by
    simp only [Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_im, zero_mul, add_zero]; ring
  have hw1 : ‖w * h - 1‖ ^ 2 =
      (w.re * h.re - w.im * h.im - 1) ^ 2 + (w.re * h.im + w.im * h.re) ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im]; ring
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]; ring
  have hdiff : ‖w - (Ptx : ℂ) * star h / ((Ptx * ‖h‖ ^ 2 + σSq : ℝ) : ℂ)‖ ^ 2 =
      (w.re - Ptx * h.re / (Ptx * ‖h‖ ^ 2 + σSq)) ^ 2 +
        (w.im + Ptx * h.im / (Ptx * ‖h‖ ^ 2 + σSq)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      hdiv_re, hdiv_im]; ring
  set D : ℝ := Ptx * ‖h‖ ^ 2 + σSq
  refine mul_right_cancel₀ hD ?_
  have h1 : (D * ((w.re - Ptx * h.re / D) ^ 2 + (w.im + Ptx * h.im / D) ^ 2) +
      Ptx * σSq / D) * D = (D * w.re - Ptx * h.re) ^ 2 + (D * w.im + Ptx * h.im) ^ 2 +
        Ptx * σSq := by
    calc (D * ((w.re - Ptx * h.re / D) ^ 2 + (w.im + Ptx * h.im / D) ^ 2) + Ptx * σSq / D) * D
        = (D * (w.re - Ptx * h.re / D)) ^ 2 + (D * (w.im + Ptx * h.im / D)) ^ 2 +
            (Ptx * σSq / D) * D := by ring
      _ = _ := by
        rw [mul_sub, mul_add, mul_div_cancel₀ _ hD, mul_div_cancel₀ _ hD, div_mul_cancel₀ _ hD]
  rw [hw1, hw, hdiff, h1]; simp only [D, hnorm]; ring

/-- **Complex scalar MMSE optimality identity**: for a square-integrable transmitted symbol `q` of
second moment `Ptx > 0`, orthogonal square-integrable noise `n` of variance `σSq > 0`, and
channel gain `h`, the mean square equalization error decomposes as a quadratic form centered at the
MMSE weight $w^* = P_{\mathrm{tx}} \overline{h} / (P_{\mathrm{tx}}\|h\|^2 + \sigma^2)$. -/
theorem mmse_scalar_optimality {Ω : Type*} [MeasureSpace Ω]
    {q n : Ω → ℂ} (hq : MemLp q 2 volume) (hn : MemLp n 2 volume)
    {Ptx σSq : ℝ} (hP : 0 < Ptx) (hσ : 0 < σSq)
    (hq_pow : ∫ ω, ‖q ω‖ ^ 2 = Ptx) (hn_pow : ∫ ω, ‖n ω‖ ^ 2 = σSq)
    (h_orth : ∫ ω, q ω * star (n ω) = 0) (h w : ℂ) :
    ∫ ω, ‖w * (h * q ω + n ω) - q ω‖ ^ 2 =
      (Ptx * ‖h‖ ^ 2 + σSq) *
        ‖w - (Ptx : ℂ) * star h / ((Ptx * ‖h‖ ^ 2 + σSq : ℝ) : ℂ)‖ ^ 2 +
      Ptx * σSq / (Ptx * ‖h‖ ^ 2 + σSq) := by
  have hq_sq : Integrable (fun ω ↦ ‖q ω‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
  have hn_sq : Integrable (fun ω ↦ ‖n ω‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hn.aestronglyMeasurable).mp hn
  have hn_star : MemLp (fun ω ↦ star (n ω)) 2 volume := by
    convert (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hn using 1
    ext ω; simp
  set c : ℂ := (w * h - 1) * star w
  have hcqn : Integrable (fun ω ↦ c * (q ω * star (n ω))) volume :=
    (hq.integrable_mul hn_star).const_mul c
  have hterm1 : Integrable (fun ω ↦ ‖w * h - 1‖ ^ 2 * ‖q ω‖ ^ 2) volume := hq_sq.const_mul _
  have hterm2 : Integrable (fun ω ↦ ‖w‖ ^ 2 * ‖n ω‖ ^ 2) volume := hn_sq.const_mul _
  have hterm12 : Integrable (fun ω ↦ ‖w * h - 1‖ ^ 2 * ‖q ω‖ ^ 2 +
      ‖w‖ ^ 2 * ‖n ω‖ ^ 2) volume := hterm1.add hterm2
  have hterm3 : Integrable (fun ω ↦ 2 * (c * (q ω * star (n ω))).re) volume :=
    (Complex.reCLM.integrable_comp hcqn).const_mul 2
  have hpt : (fun ω ↦ ‖w * (h * q ω + n ω) - q ω‖ ^ 2) =
      fun ω ↦ (‖w * h - 1‖ ^ 2 * ‖q ω‖ ^ 2 + ‖w‖ ^ 2 * ‖n ω‖ ^ 2) +
        2 * (c * (q ω * star (n ω))).re := by
    ext ω
    have hlin : w * (h * q ω + n ω) - q ω = (w * h - 1) * q ω + w * n ω := by ring
    rw [hlin, norm_add_sq_complex, norm_mul, mul_pow, norm_mul, mul_pow]
    have hmul : ((w * h - 1) * q ω) * star (w * n ω) = c * (q ω * star (n ω)) := by
      simp only [c, star_mul']; ring
    rw [hmul]
  rw [hpt, integral_add hterm12 hterm3, integral_add hterm1 hterm2]
  have hI1 : (∫ ω, ‖w * h - 1‖ ^ 2 * ‖q ω‖ ^ 2) = Ptx * ‖w * h - 1‖ ^ 2 := by
    rw [integral_const_mul, hq_pow, mul_comm]
  have hI2 : (∫ ω, ‖w‖ ^ 2 * ‖n ω‖ ^ 2) = σSq * ‖w‖ ^ 2 := by
    rw [integral_const_mul, hn_pow, mul_comm]
  have hI3 : (∫ ω, 2 * (c * (q ω * star (n ω))).re) = 0 := by
    rw [integral_const_mul]
    have hre : (∫ ω, (c * (q ω * star (n ω))).re) =
        (∫ ω, c * (q ω * star (n ω))).re := by simpa using integral_re hcqn
    rw [hre, integral_const_mul, h_orth, mul_zero, Complex.zero_re, mul_zero]
  rw [hI1, hI2, hI3, add_zero]
  exact scalar_mmse_quad_identity Ptx σSq w h (by positivity)

/-- The MMSE equalizer weight achieves the minimum MSE value
$P_{\mathrm{tx}} \sigma^2 / (P_{\mathrm{tx}}\|h\|^2 + \sigma^2)$. -/
theorem mmse_scalar_min_value {Ω : Type*} [MeasureSpace Ω]
    {q n : Ω → ℂ} (hq : MemLp q 2 volume) (hn : MemLp n 2 volume)
    {Ptx σSq : ℝ} (hP : 0 < Ptx) (hσ : 0 < σSq)
    (hq_pow : ∫ ω, ‖q ω‖ ^ 2 = Ptx) (hn_pow : ∫ ω, ‖n ω‖ ^ 2 = σSq)
    (h_orth : ∫ ω, q ω * star (n ω) = 0) (h : ℂ) :
    let wOpt : ℂ := (Ptx : ℂ) * star h / ((Ptx * ‖h‖ ^ 2 + σSq : ℝ) : ℂ)
    ∫ ω, ‖wOpt * (h * q ω + n ω) - q ω‖ ^ 2 = Ptx * σSq / (Ptx * ‖h‖ ^ 2 + σSq) := by
  intro wOpt
  rw [mmse_scalar_optimality hq hn hP hσ hq_pow hn_pow h_orth h wOpt]
  simp [wOpt]

/-- Every linear equalizer weight incurs MSE at least the MMSE minimum. -/
theorem mmse_scalar_min_le {Ω : Type*} [MeasureSpace Ω]
    {q n : Ω → ℂ} (hq : MemLp q 2 volume) (hn : MemLp n 2 volume)
    {Ptx σSq : ℝ} (hP : 0 < Ptx) (hσ : 0 < σSq)
    (hq_pow : ∫ ω, ‖q ω‖ ^ 2 = Ptx) (hn_pow : ∫ ω, ‖n ω‖ ^ 2 = σSq)
    (h_orth : ∫ ω, q ω * star (n ω) = 0) (h w : ℂ) :
    Ptx * σSq / (Ptx * ‖h‖ ^ 2 + σSq) ≤ ∫ ω, ‖w * (h * q ω + n ω) - q ω‖ ^ 2 := by
  rw [mmse_scalar_optimality hq hn hP hσ hq_pow hn_pow h_orth h w]
  have hquad : 0 ≤ (Ptx * ‖h‖ ^ 2 + σSq) *
      ‖w - (Ptx : ℂ) * star h / ((Ptx * ‖h‖ ^ 2 + σSq : ℝ) : ℂ)‖ ^ 2 := by positivity
  linarith

/-- Uniqueness of the MMSE equalizer weight: a weight `w` achieves the minimum MSE if and only if
$w = P_{\mathrm{tx}} \overline{h} / (P_{\mathrm{tx}}\|h\|^2 + \sigma^2)$. -/
theorem mmse_scalar_unique_minimizer {Ω : Type*} [MeasureSpace Ω]
    {q n : Ω → ℂ} (hq : MemLp q 2 volume) (hn : MemLp n 2 volume)
    {Ptx σSq : ℝ} (hP : 0 < Ptx) (hσ : 0 < σSq)
    (hq_pow : ∫ ω, ‖q ω‖ ^ 2 = Ptx) (hn_pow : ∫ ω, ‖n ω‖ ^ 2 = σSq)
    (h_orth : ∫ ω, q ω * star (n ω) = 0) (h w : ℂ) :
    ∫ ω, ‖w * (h * q ω + n ω) - q ω‖ ^ 2 = Ptx * σSq / (Ptx * ‖h‖ ^ 2 + σSq) ↔
      w = (Ptx : ℂ) * star h / ((Ptx * ‖h‖ ^ 2 + σSq : ℝ) : ℂ) := by
  rw [mmse_scalar_optimality hq hn hP hσ hq_pow hn_pow h_orth h w]
  have hD : 0 < Ptx * ‖h‖ ^ 2 + σSq := by positivity
  constructor
  · intro heq
    have hzero : (Ptx * ‖h‖ ^ 2 + σSq) *
        ‖w - (Ptx : ℂ) * star h / ((Ptx * ‖h‖ ^ 2 + σSq : ℝ) : ℂ)‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hD0 | hsq
    · exact absurd hD0 hD.ne'
    · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · intro hw; simp [hw]

/-- At unit transmit power `Ptx = 1`, `mmseEqualizer` applies the unique scalar MMSE optimal
weight coordinatewise. -/
theorem mmseEqualizer_apply_eq_optWeight {k : ℕ} (h : Fin k → ℂ) (σSq : ℝ)
    (r : Fin k → ℂ) (i : Fin k) :
    mmseEqualizer h σSq r i =
      (((1 : ℝ) : ℂ) * star (h i) / (((1 : ℝ) * ‖h i‖ ^ 2 + σSq : ℝ) : ℂ)) * r i := by
  simp [mmseEqualizer_apply]

/-! ### Channel Bandwidth Ratio, Distortion, and Perception Metrics -/

/-- Channel bandwidth ratio (CBR) $R = \frac{c \cdot p \cdot w}{3 \cdot P \cdot W}$. -/
noncomputable def channelBandwidthRatio (c p w P W : ℕ) : ℝ :=
  (c * p * w : ℝ) / (3 * P * W : ℝ)

/-- Definitional unfolding of `channelBandwidthRatio`. -/
theorem channelBandwidthRatio_def (c p w P W : ℕ) :
    channelBandwidthRatio c p w P W = (c * p * w : ℝ) / (3 * P * W : ℝ) := by rfl

/-- `channelBandwidthRatio` is strictly positive when all channel and image dimensions are
strictly positive. -/
theorem channelBandwidthRatio_pos {c p w P W : ℕ} (hc : 0 < c) (hp : 0 < p) (hw : 0 < w)
    (hP : 0 < P) (hW : 0 < W) : 0 < channelBandwidthRatio c p w P W := by
  rw [channelBandwidthRatio_def]; positivity

/-- Standard benchmark configuration `c = 4, p = w = 16, P = W = 128` yields CBR `1 / 48`. -/
theorem channelBandwidthRatio_eq_one_forty_eighth :
    channelBandwidthRatio 4 16 16 128 128 = 1 / 48 := by
  norm_num [channelBandwidthRatio_def]

/-- Pixel-wise mean square error (MSE) between RGB images `s` and `sHat` of shape
`3 × P × W`. -/
noncomputable def imageMse {P W : ℕ} (s sHat : Fin 3 → Fin P → Fin W → ℝ) : ℝ :=
  (∑ ch : Fin 3, ∑ i : Fin P, ∑ j : Fin W, (s ch i j - sHat ch i j) ^ 2) / (3 * P * W : ℝ)

/-- Definitional unfolding of `imageMse`. -/
theorem imageMse_def {P W : ℕ} (s sHat : Fin 3 → Fin P → Fin W → ℝ) :
    imageMse s sHat =
      (∑ ch : Fin 3, ∑ i : Fin P, ∑ j : Fin W, (s ch i j - sHat ch i j) ^ 2) /
        (3 * P * W : ℝ) := by rfl

/-- `imageMse` is always nonnegative. -/
theorem imageMse_nonneg {P W : ℕ} (s sHat : Fin 3 → Fin P → Fin W → ℝ) :
    0 ≤ imageMse s sHat := by
  rw [imageMse_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

/-- `imageMse` is symmetric in its two image arguments. -/
theorem imageMse_symm {P W : ℕ} (s sHat : Fin 3 → Fin P → Fin W → ℝ) :
    imageMse s sHat = imageMse sHat s := by
  simp only [imageMse_def]
  congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- For positive image height `P` and width `W`, `imageMse s sHat = 0` iff `s = sHat`. -/
theorem imageMse_eq_zero_iff {P W : ℕ} (hP : 0 < P) (hW : 0 < W)
    (s sHat : Fin 3 → Fin P → Fin W → ℝ) : imageMse s sHat = 0 ↔ s = sHat := by
  have hden : (0 : ℝ) < (3 * P * W : ℝ) := by positivity
  rw [imageMse_def, div_eq_zero_iff]
  simp only [hden.ne', or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun ch _ ↦
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _]
  constructor
  · intro h
    ext ch i j
    have h1 := h ch (Finset.mem_univ ch)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ sq_nonneg _] at h1
    have h2 := h1 i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg _] at h2
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j)))
  · intro h ch _; simp [h]

/-- Peak signal-to-noise ratio in decibels:
$\mathrm{PSNR} = 10 \log_{10}(\mathrm{maxVal}^2 / \mathrm{mseVal})$. -/
noncomputable def psnr (maxVal mseVal : ℝ) : ℝ :=
  10 * Real.logb 10 (maxVal ^ 2 / mseVal)

/-- Definitional unfolding of `psnr`. -/
theorem psnr_def (maxVal mseVal : ℝ) :
    psnr maxVal mseVal = 10 * Real.logb 10 (maxVal ^ 2 / mseVal) := by rfl

/-- For fixed `0 < maxVal`, `psnr` is strictly antitone on positive MSE values. -/
theorem psnr_strictAnti_in_mse {maxVal : ℝ} (hmax : 0 < maxVal) {m₁ m₂ : ℝ}
    (hm₁ : 0 < m₁) (hm : m₁ < m₂) : psnr maxVal m₂ < psnr maxVal m₁ := by
  have hm₂ : 0 < m₂ := hm₁.trans hm
  have hquot : maxVal ^ 2 / m₂ < maxVal ^ 2 / m₁ :=
    div_lt_div_of_pos_left (sq_pos_of_pos hmax) hm₁ hm
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10)
    (div_pos (sq_pos_of_pos hmax) hm₂) hquot
  rw [psnr_def, psnr_def]; linarith

/-- For fixed `0 < mseVal`, `psnr` is strictly monotone on positive peak values `maxVal`. -/
theorem psnr_strictMono_in_maxVal {mseVal : ℝ} (hmse : 0 < mseVal) {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv : v₁ < v₂) : psnr v₁ mseVal < psnr v₂ mseVal := by
  have hsq : v₁ ^ 2 < v₂ ^ 2 := by nlinarith
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10)
    (div_pos (sq_pos_of_pos hv₁) hmse) (div_lt_div_of_pos_right hsq hmse)
  rw [psnr_def, psnr_def]; linarith

/-- Multi-scale structural similarity index expressed in decibels:
$\mathrm{MSSSIM}_{\mathrm{dB}}(m) = -10 \log_{10}(1 - m)$. -/
noncomputable def msssimDb (m : ℝ) : ℝ := -10 * Real.logb 10 (1 - m)

/-- Definitional unfolding of `msssimDb`. -/
theorem msssimDb_def (m : ℝ) : msssimDb m = -10 * Real.logb 10 (1 - m) := by rfl

/-- `msssimDb` vanishes at `m = 0`. -/
@[simp, grind =]
theorem msssimDb_zero : msssimDb 0 = 0 := by simp [msssimDb_def]

/-- `msssimDb` is nonnegative on `[0, 1)`. -/
theorem msssimDb_nonneg {m : ℝ} (hm : m ∈ Set.Ico 0 1) : 0 ≤ msssimDb m := by
  rw [msssimDb_def]
  have hlog : Real.logb 10 (1 - m) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (sub_pos.mpr hm.2).le (by linarith [hm.1])
  linarith

/-- `msssimDb` is strictly increasing on `[0, 1)`. -/
theorem msssimDb_strictMono : StrictMonoOn msssimDb (Set.Ico 0 1) := by
  intro m₁ hm₁ m₂ hm₂ hm
  have hlt : 1 - m₂ < 1 - m₁ := by linarith
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) (sub_pos.mpr hm₂.2) hlt
  rw [msssimDb_def, msssimDb_def]; linarith

/-- Learned perceptual image patch similarity expressed in decibels:
$\mathrm{LPIPS}_{\mathrm{dB}}(l) = 10 \log_{10}(l)$. -/
noncomputable def lpipsDb (l : ℝ) : ℝ := 10 * Real.logb 10 l

/-- Definitional unfolding of `lpipsDb`. -/
theorem lpipsDb_def (l : ℝ) : lpipsDb l = 10 * Real.logb 10 l := by rfl

/-- `lpipsDb` is strictly increasing on `(0, ∞)`. -/
theorem lpipsDb_strictMono : StrictMonoOn lpipsDb (Set.Ioi 0) := by
  intro l₁ hl₁ l₂ _ hl
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 10) hl₁ hl
  rw [lpipsDb_def, lpipsDb_def]; linarith

/-! ### Non-Vacuity Witness Instantiations -/

/-- Non-degenerate complex signal witness for `powerNorm` (`k = 2`, `Ptx = 4`). -/
theorem powerNorm_witness :
    let q : Fin 2 → ℂ := ![1, Complex.I]
    complexSignalEnergy q = 2 ∧ avgSignalPower (powerNorm 4 q) = 4 ∧
      powerNorm 4 q 0 = 2 ∧ powerNorm 4 q 1 = 2 * Complex.I := by
  intro q
  have hq0 : q ≠ 0 := by intro h; have := congrFun h 0; simp [q] at this
  have hE : complexSignalEnergy q = 2 := by
    norm_num [complexSignalEnergy_def, q, Fin.sum_univ_two]
  have hP : avgSignalPower (powerNorm 4 q) = 4 :=
    avgSignalPower_powerNorm (by norm_num) (by norm_num) hq0
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h0 : powerNorm 4 q 0 = 2 := by
    rw [powerNorm_of_energy_ne_zero 4 (by rw [hE]; norm_num), hE]
    norm_num [q, hsqrt4]
  have h1 : powerNorm 4 q 1 = 2 * Complex.I := by
    rw [powerNorm_of_energy_ne_zero 4 (by rw [hE]; norm_num), hE]
    norm_num [q, hsqrt4]
  exact ⟨hE, hP, h0, h1⟩

/-- Non-degenerate vector channel witness for `mmseEqualizer`. -/
theorem mmseEqualizer_witness :
    let h : Fin 2 → ℂ := ![1 + Complex.I, 2]
    let r : Fin 2 → ℂ := ![3, 5]
    mmseEqualizer h 1 r 0 = 1 - Complex.I ∧ mmseEqualizer h 1 r 1 = 2 := by
  intro h r
  have hnorm0 : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  have hnorm1 : ‖(2 : ℂ)‖ ^ 2 = 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  constructor
  · simp only [mmseEqualizer_apply, h, r, Matrix.cons_val_zero, hnorm0, Complex.star_def,
      map_add, map_one, Complex.conj_I]
    norm_num; ring
  · simp only [mmseEqualizer_apply, h, r, Matrix.cons_val_one, Matrix.cons_val_zero,
      hnorm1, Complex.star_def, map_ofNat]
    norm_num

/-- Non-degenerate 4-point BPSK probability-space witness certifying joint satisfiability of all
hypotheses in `mmse_scalar_optimality` and evaluating the achieved minimum MSE. -/
theorem mmse_scalar_optimality_bpsk_witness :
    let Ω := Fin 2 × Fin 2
    let μ : Measure Ω := ((4 : ENNReal)⁻¹) • Measure.count
    let q : Ω → ℂ := fun p ↦ if p.1 = 0 then 1 else -1
    let n : Ω → ℂ := fun p ↦ if p.2 = 0 then 1 else -1
    IsProbabilityMeasure μ ∧ MemLp q 2 μ ∧ MemLp n 2 μ ∧
      (∫ ω, ‖q ω‖ ^ 2 ∂μ = (1 : ℝ)) ∧ (∫ ω, ‖n ω‖ ^ 2 ∂μ = (1 : ℝ)) ∧
      (∫ ω, q ω * star (n ω) ∂μ = (0 : ℂ)) ∧
      (let h : ℂ := 1 + Complex.I
       let wOpt : ℂ := (1 : ℂ) * star h / ((1 * ‖h‖ ^ 2 + 1 : ℝ) : ℂ)
       ∫ ω, ‖wOpt * (h * q ω + n ω) - q ω‖ ^ 2 ∂μ = 1 / 3) := by
  intro Ω μ q n
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ, Ω]
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_natCard,
      Nat.card_eq_fintype_card]
    simp only [Fintype.card_prod, Fintype.card_fin]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hqL2 : MemLp q 2 μ := MemLp.of_bound (measurable_of_finite q).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p ↦ by fin_cases p <;> simp [q])
  have hnL2 : MemLp n 2 μ := MemLp.of_bound (measurable_of_finite n).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p ↦ by fin_cases p <;> simp [n])
  have hmeas_real (x : Ω) : μ.real {x} = (4 : ℝ)⁻¹ := by simp [μ, Measure.real_def]
  have hq_pow : ∫ ω, ‖q ω‖ ^ 2 ∂μ = (1 : ℝ) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    simp [hmeas_real, Fin.sum_univ_two, q]; norm_num
  have hn_pow : ∫ ω, ‖n ω‖ ^ 2 ∂μ = (1 : ℝ) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    simp [hmeas_real, Fin.sum_univ_two, n]; norm_num
  have h_orth : ∫ ω, q ω * star (n ω) ∂μ = (0 : ℂ) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    simp [hmeas_real, Fin.sum_univ_two, q, n]
  have hnorm_h : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  have hmin :
      let h : ℂ := 1 + Complex.I
      let wOpt : ℂ := (1 : ℂ) * star h / ((1 * ‖h‖ ^ 2 + 1 : ℝ) : ℂ)
      ∫ ω, ‖wOpt * (h * q ω + n ω) - q ω‖ ^ 2 ∂μ = 1 / 3 :=
    (@mmse_scalar_min_value Ω ⟨μ⟩ q n hqL2 hnL2 1 1
      one_pos one_pos hq_pow hn_pow h_orth (1 + Complex.I)).trans (by rw [hnorm_h]; norm_num)
  exact ⟨hprob, hqL2, hnL2, hq_pow, hn_pow, h_orth, hmin⟩

/-- Non-degenerate 2D pixel shuffle witness (`c = 1, kh = 2, kw = 2, rh = 2, rw = 2`). -/
theorem pixelShuffle_witness :
    let t : Fin (1 * (2 * 2)) → Fin 2 → Fin 2 → ℝ :=
      fun ch y x ↦ (ch : ℝ) * 10 + (y : ℝ) * 2 + (x : ℝ)
    pixelShuffle t 0 0 0 = 0 ∧ pixelShuffle t 0 0 1 = 10 ∧
      pixelShuffle t 0 1 0 = 20 ∧ pixelShuffle t 0 1 1 = 30 ∧
      pixelShuffle t 0 0 2 = 1 ∧ pixelUnshuffle (pixelShuffle t) = t := by
  intro t
  refine ⟨?_, ?_, ?_, ?_, ?_, pixelUnshuffle_pixelShuffle t⟩ <;>
    simp [pixelShuffle_apply, pixelShuffleEquiv, finProdFinEquiv, t] <;> norm_num

/-- Non-degenerate 2D `NeuralNetwork.layerNorm` witness certifying concrete values, shift
invariance, and exact scaling invariance. -/
theorem layerNorm_witness :
    let x : Fin 2 → ℝ := ![1, 3]
    NeuralNetwork.coordMean x = 2 ∧ NeuralNetwork.coordVar x = 1 ∧
      NeuralNetwork.layerNorm 0 1 0 x = ![-1, 1] ∧
      NeuralNetwork.layerNorm (1 / 100) 1 0 (fun i ↦ x i + 5) =
        NeuralNetwork.layerNorm (1 / 100) 1 0 x ∧
      NeuralNetwork.layerNorm 0 1 0 (fun i ↦ 3 * x i) = ![-1, 1] := by
  intro x
  have hmean : NeuralNetwork.coordMean x = 2 := by
    norm_num [NeuralNetwork.coordMean_def, Fin.sum_univ_two, x]
  have hvar : NeuralNetwork.coordVar x = 1 := by
    norm_num [NeuralNetwork.coordVar_def, hmean, Fin.sum_univ_two, x]
  have hln : NeuralNetwork.layerNorm 0 1 0 x = ![-1, 1] := by
    ext i; fin_cases i <;> simp [NeuralNetwork.layerNorm_apply, hmean, hvar, x] <;> norm_num
  have hshift := layerNorm_shift_invariant (by norm_num) (1 / 100) x 5
  have hscale : NeuralNetwork.layerNorm 0 1 0 (fun i ↦ 3 * x i) = ![-1, 1] := by
    rw [layerNorm_scale_invariant (by norm_num : (0 : ℝ) < 3) 1 0 x (by rw [hvar]; norm_num),
      hln]
  exact ⟨hmean, hvar, hln, hshift, hscale⟩

/-- Non-degenerate witness for `conv1dSame` (`C = 1, L = 3, Ksz = 3`) and
`NeuralNetwork.FeedForwardSublayer`. -/
theorem conv1dSame_and_feedForward_witness :
    let K : Fin 1 → Fin 3 → ℝ := fun _ k ↦ ![1, 2, 1] k
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let x : Fin 1 → Fin 3 → ℝ := fun _ t ↦ ![1, 2, 4] t
    let ffn : NeuralNetwork.FeedForwardSublayer 2 2 :=
      { fc1 := { weight := ![![1, 0], ![0, 1]], bias := 0 }
        fc2 := { weight := ![![1, 1], ![1, -1]], bias := 0 } }
    conv1dSame K b x 0 1 = 10 ∧ ffn.eval id ![1, 2] = ![3, -1] := by
  intro K b x ffn
  constructor
  · simp [conv1dSame_apply, K, b, x, Fin.sum_univ_three]; norm_num
  · ext i
    fin_cases i <;>
      simp [ffn, NeuralNetwork.FeedForwardSublayer.eval_apply, NeuralNetwork.AffineLayer.eval_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

end

end Papers.arxiv_2409_16592
