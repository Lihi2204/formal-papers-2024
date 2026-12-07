module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v2, https://arxiv.org/abs/2411.03145. Original paper copyright (c)
   2024 Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/


public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2411_03145.CharSeriesDefs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Inverse Fourier Moment Densities, Rescaling Identities, and Moment Differentiation

Formalizes the characteristic-function moment integral identities, `𝓕`/`𝓕⁻`/`bochnerFourier`
rescaling lemmas, and exponential-domination Taylor differentiation from Section 4
(`\label{sec:fullR}`, `\ref{eq:characFct}`–`\ref{eq:density}`) of Philipp J. di Dio, *"Absolutely
Continuous Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
Densities"* (`arXiv:2411.03145v2`), proved under standard Lean axioms.

## Main declarations

* `centeredBox`, `isCompact_centeredBox`, `fourierMomentDensity`, `fourierMomentDensityReal`.
* `fourierMomentDensity_eq_fourier_comp_smul`,
  `fourierMomentDensity_eq_fourierInv_comp_neg_smul`,
  `fourierMomentDensity_eq_smul_bochnerFourier`, `fourierMomentDensity_ofRealSeq_eq_re`,
  `im_fourierMomentDensity_ofRealSeq`.
* `integrable_cexp_inner_mul`, `integral_monomial_mul_eq_of_fourier_eq_mvCharSeriesReal`,
  `fourier_integral_eq_mvCharSeriesReal_of_exp_dom`,
  `charFun_eq_mvCharSeriesReal_of_representsMvMoments`.

## Source correspondence (`main.tex`)

Equations `(\ref{eq:characFct})`–`(\ref{eq:density})` and the moment differentiation preliminaries
of `\label{thm:fourierDensity}` (ll. 832–890).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped ENNReal NNReal ContDiff FourierTransform Real

/-! ### Inverse Fourier Moment Densities and Rescaling -/

/-- Centered coordinate hypercube `[-c, c]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def centeredBox {n : ℕ} (c : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ j : Fin n, |x j| ≤ c}

/-- Definitional unfolding of `Papers.arxiv_2411_03145.centeredBox`. -/
theorem centeredBox_def {n : ℕ} (c : ℝ) :
    centeredBox (n := n) c = {x | ∀ j : Fin n, |x j| ≤ c} := by rfl

@[simp, grind =]
theorem mem_centeredBox_iff {n : ℕ} {c : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ centeredBox c ↔ ∀ j : Fin n, |x j| ≤ c := Iff.rfl

/-- Compactness of `centeredBox c` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_centeredBox {n : ℕ} (c : ℝ) : IsCompact (centeredBox (n := n) c) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  have hclosed : IsClosed (centeredBox (n := n) c) := by
    rw [show centeredBox (n := n) c = ⋂ j : Fin n, {x | |x j| ≤ c} by ext x; simp]
    exact isClosed_iInter fun j ↦ isClosed_le
      (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)) continuous_const
  refine ⟨hclosed, isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt n * max c 0, fun x hx ↦ ?_⟩⟩
  rw [PiLp.norm_eq_of_L2]
  calc Real.sqrt (∑ j : Fin n, ‖x j‖ ^ 2)
      ≤ Real.sqrt (∑ _ : Fin n, (max c 0) ^ 2) := Real.sqrt_le_sqrt <| Finset.sum_le_sum
        fun j _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((hx j).trans (le_max_left c 0)) 2
    _ = Real.sqrt n * max c 0 := by
        simp [Finset.sum_const, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (le_max_right c 0)]

/-- Inverse Fourier moment density `g(x) = (2π)^{-n} ∫_{ℝⁿ} exp(-i ⟪x, z⟫) f(z) dz`. -/
noncomputable def fourierMomentDensity {n : ℕ} (s : (Fin n → ℕ) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) • ∫ z : EuclideanSpace ℝ (Fin n),
    Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) * mvCharSeriesReal s z

/-- Definitional unfolding of `Papers.arxiv_2411_03145.fourierMomentDensity`. -/
theorem fourierMomentDensity_def {n : ℕ} (s : (Fin n → ℕ) → ℂ) :
    fourierMomentDensity s = fun x ↦ ((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) •
      ∫ z : EuclideanSpace ℝ (Fin n),
        Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) * mvCharSeriesReal s z := by rfl

theorem fourierMomentDensity_apply {n : ℕ} (s : (Fin n → ℕ) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fourierMomentDensity s x = ((2 * Real.pi) ^ (-(n : ℝ)) : ℝ) •
      ∫ z : EuclideanSpace ℝ (Fin n),
        Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) * mvCharSeriesReal s z := by rfl

/-- Real-part inverse Fourier moment density associated to a real sequence `s : (Fin n → ℕ) → ℝ`. -/
noncomputable def fourierMomentDensityReal {n : ℕ} (s : (Fin n → ℕ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := (fourierMomentDensity (ofRealSeq s) x).re

/-- Definitional unfolding of `Papers.arxiv_2411_03145.fourierMomentDensityReal`. -/
theorem fourierMomentDensityReal_def {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    fourierMomentDensityReal s = fun x ↦ (fourierMomentDensity (ofRealSeq s) x).re := by rfl

theorem fourierMomentDensityReal_apply {n : ℕ} (s : (Fin n → ℕ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fourierMomentDensityReal s x = (fourierMomentDensity (ofRealSeq s) x).re := by rfl

private lemma finrank_euclideanSpace_fin (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp [finrank_euclideanSpace]

/-- Rescaling identity expressing `fourierMomentDensity s` via Mathlib's Fourier integral `𝓕`. -/
theorem fourierMomentDensity_eq_fourier_comp_smul {n : ℕ} (s : (Fin n → ℕ) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fourierMomentDensity s x =
      𝓕 (fun v : EuclideanSpace ℝ (Fin n) ↦ mvCharSeriesReal s ((2 * Real.pi) • v)) x := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hchg := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure _))
    (fun z ↦ Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) * mvCharSeriesReal s z)
    (2 * Real.pi) (hR := hpi.le)
  have hpow : ((2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ =
      (2 * Real.pi) ^ (-(n : ℝ)) := by
    rw [finrank_euclideanSpace_fin, ← Real.rpow_natCast, Real.rpow_neg hpi.le]
  rw [Real.fourier_eq', fourierMomentDensity_apply, ← hpow, ← hchg]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only; rw [smul_eq_mul, real_inner_smul_right, real_inner_comm]; congr 2; push_cast; ring

/-- Rescaling identity expressing `fourierMomentDensity s` via Mathlib's inverse Fourier integral
`𝓕⁻`. -/
theorem fourierMomentDensity_eq_fourierInv_comp_neg_smul {n : ℕ} (s : (Fin n → ℕ) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fourierMomentDensity s x =
      𝓕⁻ (fun v : EuclideanSpace ℝ (Fin n) ↦ mvCharSeriesReal s ((-2 * Real.pi) • v)) x := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hchg := Measure.integral_comp_smul (μ := (volume : Measure _))
    (fun z ↦ Complex.exp (-Complex.I * (inner ℝ x z : ℂ)) * mvCharSeriesReal s z) (-2 * Real.pi)
  have hpow : |((-2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹| =
      (2 * Real.pi) ^ (-(n : ℝ)) := by
    rw [finrank_euclideanSpace_fin, abs_inv, abs_pow,
      show |-2 * Real.pi| = 2 * Real.pi by rw [neg_mul, abs_neg, abs_of_pos hpi],
      ← Real.rpow_natCast, Real.rpow_neg hpi.le]
  rw [Real.fourierInv_eq', fourierMomentDensity_apply, ← hpow, ← hchg]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only; rw [smul_eq_mul, real_inner_smul_right, real_inner_comm]; congr 2; push_cast; ring

/-- Expressing `fourierMomentDensity s` via `MeasureTheory.bochnerFourier`. -/
theorem fourierMomentDensity_eq_smul_bochnerFourier {n : ℕ} (s : (Fin n → ℕ) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fourierMomentDensity s x =
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) • bochnerFourier (mvCharSeriesReal s) x := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [bochnerFourier_apply, finrank_euclideanSpace_fin, smul_smul, ← Real.rpow_add hpi,
    show -(n : ℝ) / 2 + -(n : ℝ) / 2 = -(n : ℝ) by ring, fourierMomentDensity_apply]
  congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
  rw [smul_eq_mul, real_inner_comm]; congr 2; ring

/-- Under `IsEntireMvCharSeries (ofRealSeq s)`, `fourierMomentDensity (ofRealSeq s) x` has
vanishing imaginary part (`fourierMomentDensity (ofRealSeq s) x = fourierMomentDensityReal s x`). -/
theorem fourierMomentDensity_ofRealSeq_eq_re {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s)) (x : EuclideanSpace ℝ (Fin n)) :
    fourierMomentDensity (ofRealSeq s) x = (fourierMomentDensityReal s x : ℂ) := by
  rw [fourierMomentDensityReal_apply, fourierMomentDensity_eq_fourierInv_comp_neg_smul]
  refine TauCeti.fourierInv_eq_re_of_map_neg_eq_conj _ (fun v ↦ ?_) x
  simpa only [Complex.star_def, smul_neg, neg_smul, neg_neg] using
    (star_mvCharSeriesReal_ofRealSeq hs ((-2 * Real.pi) • v)).symm

@[grind =]
theorem im_fourierMomentDensity_ofRealSeq {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s)) (x : EuclideanSpace ℝ (Fin n)) :
    (fourierMomentDensity (ofRealSeq s) x).im = 0 := by
  rw [fourierMomentDensity_ofRealSeq_eq_re hs, Complex.ofReal_im]

/-! ### Analytic Characteristic Functions, Moment Evaluation, and Determinacy -/

theorem integrable_cexp_inner_mul {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Integrable g μ) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x ↦ Complex.exp ((c * inner ℝ x z : ℂ) * Complex.I) * g x) μ := by
  have hm : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp ((c * inner ℝ x z : ℂ) * Complex.I)) := by
    have : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x z) :=
      continuous_id.inner continuous_const
    fun_prop
  refine hg.norm.mono' (hm.aestronglyMeasurable.mul hg.1) (.of_forall fun x ↦ ?_)
  rw [norm_mul, show (c * inner ℝ x z : ℂ) = ((c * inner ℝ x z : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private def coordShift {n : ℕ} (j : Fin n) (s : (Fin n → ℕ) → ℂ) : (Fin n → ℕ) → ℂ :=
  fun α ↦ s (α + Pi.single j 1)

private lemma prod_add_single_erase {M : Type*} [CommMonoid M] {n : ℕ} [DecidableEq (Fin n)]
    (j : Fin n) (γ : Fin n → ℕ) (f : Fin n → ℕ → M) :
    (∏ k : Fin n, f k ((γ + (Pi.single j 1 : Fin n → ℕ)) k)) =
      f j (γ j + 1) * ∏ k ∈ Finset.univ.erase j, f k (γ k) := by
  let e1 : Fin n → ℕ := Pi.single j 1
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ f k ((γ + e1) k)) (Finset.mem_univ j),
    show (γ + e1) j = γ j + 1 by simp [e1]]
  exact congrArg (f j (γ j + 1) * ·) (Finset.prod_congr rfl fun k hk ↦ by
    simp [e1, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)])

private lemma isEntireMvCharSeries_coordShift {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hs : IsEntireMvCharSeries s) (j : Fin n) : IsEntireMvCharSeries (coordShift j s) := by
  classical
  rw [isEntireMvCharSeries_iff]; intro w
  let e1 : Fin n → ℕ := Pi.single j 1; let u : Fin n → ℂ := fun k ↦ ((2 * ‖w k‖ + 2 : ℝ) : ℂ)
  have hnorm_u (k : Fin n) : ‖u k‖ = 2 * ‖w k‖ + 2 := by
    dsimp [u]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsub := (summable_norm_mvCharSeriesTerm hs u).comp_injective (add_left_injective e1)
  refine Summable.of_norm (hsub.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun α ↦ ?_)
  dsimp only [Function.comp_apply, coordShift]; rw [mvCharSeriesTerm_apply, mvCharSeriesTerm_apply]
  simp only [norm_mul, norm_div, Complex.norm_pow, Complex.norm_I, one_pow, one_mul,
    norm_prod, Complex.norm_natCast]
  have hfac : (∏ k : Fin n, (((α + e1) k).factorial : ℝ)) =
      (α j + 1 : ℝ) * ∏ k : Fin n, ((α k).factorial : ℝ) := by
    rw [prod_add_single_erase j α (fun _ m ↦ (m.factorial : ℝ)), ← Finset.mul_prod_erase
      Finset.univ (fun k ↦ ((α k).factorial : ℝ)) (Finset.mem_univ j), Nat.factorial_succ]
    push_cast; ring
  have hpow : (α j + 1 : ℝ) * ∏ k : Fin n, ‖w k‖ ^ α k ≤ ∏ k : Fin n, ‖u k‖ ^ (α + e1) k := by
    rw [prod_add_single_erase j α (fun k m ↦ ‖u k‖ ^ m), ← Finset.mul_prod_erase Finset.univ
      (fun k ↦ ‖w k‖ ^ α k) (Finset.mem_univ j), ← mul_assoc]
    refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ by
      rw [hnorm_u]; gcongr; linarith [norm_nonneg (w k)])
      (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    rw [hnorm_u j]
    have h2 : (α j + 1 : ℝ) ≤ (2 : ℝ) ^ (α j + 1) := by
      exact_mod_cast (Nat.lt_pow_self (a := 2) (n := α j + 1) (by omega)).le
    calc (α j + 1 : ℝ) * ‖w j‖ ^ α j ≤ (2 : ℝ) ^ (α j + 1) * (‖w j‖ + 1) ^ (α j + 1) := by
          gcongr; exact le_trans (by gcongr; linarith [norm_nonneg (w j)])
            (pow_le_pow_right₀ (by linarith [norm_nonneg (w j)]) (Nat.le_succ _))
      _ = (2 * ‖w j‖ + 2) ^ (α j + 1) := by rw [← mul_pow]; ring
  have hfac_pos : 0 < ∏ k : Fin n, ((α k).factorial : ℝ) :=
    Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [hfac, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc (‖s (α + e1)‖ * ∏ k, ‖w k‖ ^ α k) / (∏ k, ((α k).factorial : ℝ)) *
        ((α j + 1 : ℝ) * ∏ k, ((α k).factorial : ℝ))
      = ‖s (α + e1)‖ * ((α j + 1 : ℝ) * ∏ k, ‖w k‖ ^ α k) := by field_simp [hfac_pos.ne']
    _ ≤ ‖s (α + e1)‖ * ∏ k, ‖u k‖ ^ (α + e1) k := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)

private lemma hasDerivAt_mvCharSeriesReal_coord {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hs : IsEntireMvCharSeries s) (j : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ mvCharSeriesReal s (z + t • EuclideanSpace.single j 1))
      (Complex.I * mvCharSeriesReal (coordShift j s) z) 0 := by
  classical
  let e1 : Fin n → ℕ := Pi.single j 1; have hshift := isEntireMvCharSeries_coordShift hs j
  let R : Fin n → ℂ := fun k ↦ ((|z k| + 1 : ℝ) : ℂ)
  let g : (Fin n → ℕ) → ℝ → ℂ := fun α t ↦
    mvCharSeriesTerm s (euclideanToComplexVec (z + t • EuclideanSpace.single j 1)) α
  let g' : (Fin n → ℕ) → ℝ → ℂ := fun α t ↦ if α j = 0 then 0 else
    Complex.I * mvCharSeriesTerm (coordShift j s)
      (euclideanToComplexVec (z + t • EuclideanSpace.single j 1)) (α - e1)
  let u : (Fin n → ℕ) → ℝ := fun α ↦
    if α j = 0 then 0 else ‖mvCharSeriesTerm (coordShift j s) R (α - e1)‖
  let eqv : (Fin n → ℕ) ≃ ({α : Fin n → ℕ | α j ≠ 0} : Set (Fin n → ℕ)) :=
    { toFun := fun γ ↦ ⟨γ + e1, by simp [e1]⟩, invFun := fun α ↦ α.1 - e1
      left_inv := fun γ ↦ by ext k; exact Nat.add_sub_cancel_right (γ k) (e1 k)
      right_inv := fun α ↦ by
        ext k; by_cases hk : k = j
        · subst hk; have := Nat.one_le_iff_ne_zero.mpr α.2
          simp only [Pi.sub_apply, Pi.add_apply, e1, Pi.single_eq_same]; omega
        · simp [e1, hk] }
  have hu_sum : Summable u := by
    have hcomp : Summable (u ∘ (Subtype.val : {α : Fin n → ℕ | α j ≠ 0} → Fin n → ℕ)) := by
      rw [← eqv.summable_iff]; refine (summable_norm_mvCharSeriesTerm hshift R).congr fun γ ↦ ?_
      have hsub : γ + e1 - e1 = γ := by ext k; exact Nat.add_sub_cancel_right (γ k) (e1 k)
      change ‖mvCharSeriesTerm (coordShift j s) R γ‖ =
        if (γ + e1) j = 0 then 0 else ‖mvCharSeriesTerm (coordShift j s) R (γ + e1 - e1)‖
      simp [e1, hsub]
    exact (summable_subtype_iff_indicator.mp hcomp).congr fun α ↦ by
      by_cases h0 : α j = 0 <;> simp [u, h0]
  have hvec (t : ℝ) (k : Fin n) :
      euclideanToComplexVec (z + t • EuclideanSpace.single j 1) k =
        if k = j then (z j : ℂ) + (t : ℂ) else (z k : ℂ) := by
    rw [euclideanToComplexVec_apply, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
      PiLp.single_apply]; by_cases hk : k = j <;> simp [hk]
  have hg_deriv (α : Fin n → ℕ) (t : ℝ) : HasDerivAt (g α) (g' α t) t := by
    have hrewrite : g α = fun τ : ℝ ↦
        ((Complex.I ^ (∑ k, α k) * s α / ∏ k, ((α k).factorial : ℂ)) *
          ∏ k ∈ Finset.univ.erase j, (z k : ℂ) ^ α k) * ((z j : ℂ) + (τ : ℂ)) ^ α j := by
      ext τ; dsimp [g]; rw [mvCharSeriesTerm_apply, ← Finset.mul_prod_erase Finset.univ
        (fun k ↦ euclideanToComplexVec (z + τ • EuclideanSpace.single j 1) k ^ α k)
        (Finset.mem_univ j)]
      have her : ∏ k ∈ Finset.univ.erase j,
          euclideanToComplexVec (z + τ • EuclideanSpace.single j 1) k ^ α k =
          ∏ k ∈ Finset.univ.erase j, (z k : ℂ) ^ α k := Finset.prod_congr rfl fun k hk ↦ by
        rw [hvec, ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.ne_of_mem_erase hk h)]
      rw [hvec τ j, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), her]; ring
    rw [hrewrite]; by_cases h0 : α j = 0
    · simp only [h0, pow_zero, mul_one, g']; exact hasDerivAt_const t _
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hlin : HasDerivAt (fun τ : ℝ ↦ (z j : ℂ) + (τ : ℂ)) 1 t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add (z j : ℂ)
      have hpow_d : HasDerivAt (fun τ : ℝ ↦ ((z j : ℂ) + (τ : ℂ)) ^ α j)
          ((m + 1 : ℂ) * ((z j : ℂ) + (t : ℂ)) ^ m) t := by
        rw [hm]; exact (hlin.pow (m + 1)).congr_deriv (by simp)
      refine (hpow_d.const_mul _).congr_deriv ?_; dsimp [g']
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h0 h), mvCharSeriesTerm_apply, coordShift]
      have hsub_add : α - e1 + e1 = α := by ext k; by_cases hk : k = j <;> simp [e1, hk, hm]
      have hsum_idx : (∑ k, α k) = (∑ k, (α - e1) k) + 1 := by
        conv_lhs => rw [← hsub_add]
        simp [Finset.sum_add_distrib, e1]
      have hj_sub : (α - e1) j = m := by simp [e1, hm]
      have hfac : (∏ k : Fin n, ((α k).factorial : ℂ)) =
          (m + 1 : ℂ) * ∏ k : Fin n, (((α - e1) k).factorial : ℂ) := by
        conv_lhs => rw [← hsub_add]
        rw [prod_add_single_erase j (α - e1) (fun _ d ↦ (d.factorial : ℂ)),
          ← Finset.mul_prod_erase Finset.univ (fun k ↦ (((α - e1) k).factorial : ℂ))
            (Finset.mem_univ j), hj_sub, Nat.factorial_succ]; push_cast; ring
      have hprod_z : (∏ k : Fin n,
          euclideanToComplexVec (z + t • EuclideanSpace.single j 1) k ^ (α - e1) k) =
          ((z j : ℂ) + (t : ℂ)) ^ m * ∏ k ∈ Finset.univ.erase j, (z k : ℂ) ^ α k := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hj_sub, hvec t j,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        refine congrArg (((z j : ℂ) + (t : ℂ)) ^ m * ·) (Finset.prod_congr rfl fun k hk ↦ ?_)
        have hne := Finset.ne_of_mem_erase hk
        rw [hvec, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
        simp [e1, Pi.single_eq_of_ne hne]
      have hm_ne : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hfac_ne : (∏ k : Fin n, (((α - e1) k).factorial : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hsub_add, hsum_idx, pow_add, pow_one, hfac, hprod_z]; field_simp [hm_ne, hfac_ne]
  have hg_bound (α : Fin n → ℕ) (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : ‖g' α t‖ ≤ u α := by
    dsimp [g', u]; by_cases h0 : α j = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, norm_mul, Complex.norm_I, one_mul, mvCharSeriesTerm_apply,
        norm_prod]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ by
        rw [norm_pow, norm_pow]; gcongr; dsimp [R]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), hvec]
        split_ifs with hkj
        · subst hkj; exact (norm_add_le _ _).trans (by
            simp only [Complex.norm_real, Real.norm_eq_abs]; linarith [abs_lt.mpr ht])
        · simp only [Complex.norm_real, Real.norm_eq_abs]; linarith) (norm_nonneg _)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hmain := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    (fun α t _ ↦ hg_deriv α t) hg_bound h0_mem ((isEntireMvCharSeries_iff.mp hs)
      (euclideanToComplexVec (z + (0 : ℝ) • EuclideanSpace.single j 1))) h0_mem
  rw [show (fun t : ℝ ↦ mvCharSeriesReal s (z + t • EuclideanSpace.single j 1)) =
      fun t : ℝ ↦ ∑' α : Fin n → ℕ, g α t by ext t; rw [mvCharSeriesReal_apply, mvCharSeries_apply]]
  refine hmain.congr_deriv ?_
  have hsupp : Function.support (fun α : Fin n → ℕ ↦ g' α 0) ⊆ {α : Fin n → ℕ | α j ≠ 0} :=
    fun α hα h0 ↦ hα (by simp [g', h0])
  rw [← tsum_subtype_eq_of_support_subset hsupp, ← eqv.tsum_eq,
    show (fun γ : Fin n → ℕ ↦ g' (eqv γ).1 0) =
        fun γ ↦ Complex.I * mvCharSeriesTerm (coordShift j s) (euclideanToComplexVec z) γ from
      funext fun γ ↦ by
        have hsub : γ + e1 - e1 = γ := by ext k; exact Nat.add_sub_cancel_right (γ k) (e1 k)
        change g' (γ + e1) 0 = _; dsimp [g']; simp [e1, hsub],
    tsum_mul_left, ← mvCharSeries_apply, ← mvCharSeriesReal_apply]

/-- Iterated directional differentiation of `z ↦ ∫ exp(i ⟪x, z⟫) g(x) dμ(x)` at `z = 0` recovers
every Taylor coefficient `s α` whenever all polynomial moments against `g` are `μ`-integrable. -/
theorem integral_monomial_mul_eq_of_fourier_eq_mvCharSeriesReal {n : ℕ}
    {s : (Fin n → ℕ) → ℂ} (hs : IsEntireMvCharSeries s)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hint : ∀ α : Fin n → ℕ,
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (∏ k, (x k : ℂ) ^ α k) * g x) μ)
    (hfour : ∀ z : EuclideanSpace ℝ (Fin n),
      (∫ x, Complex.exp ((inner ℝ x z : ℂ) * Complex.I) * g x ∂μ) = mvCharSeriesReal s z)
    (α : Fin n → ℕ) : (∫ x, (∏ k, (x k : ℂ) ^ α k) * g x ∂μ) = s α := by
  classical
  have hind : ∀ (d : ℕ) (β : Fin n → ℕ), (∑ k, β k) = d →
      IsEntireMvCharSeries (fun γ ↦ s (γ + β)) ∧ ∀ z : EuclideanSpace ℝ (Fin n),
        (∫ x, Complex.exp ((inner ℝ x z : ℂ) * Complex.I) * ((∏ k, (x k : ℂ) ^ β k) * g x) ∂μ) =
          mvCharSeriesReal (fun γ ↦ s (γ + β)) z := by
    intro d; induction d with
    | zero =>
      intro β hβ
      have hβ0 : β = 0 := by ext k; exact Finset.sum_eq_zero_iff.mp hβ k (Finset.mem_univ k)
      subst hβ0; rw [show (fun γ : Fin n → ℕ ↦ s (γ + 0)) = s by ext γ; simp]
      exact ⟨hs, fun z ↦ by simpa using hfour z⟩
    | succ d ih =>
      intro β hβ
      obtain ⟨j, _, hj⟩ : ∃ j ∈ Finset.univ, β j ≠ 0 := by
        by_contra h; push Not at h; have := Finset.sum_eq_zero h; omega
      let e1 : Fin n → ℕ := Pi.single j 1; let β' : Fin n → ℕ := β - e1
      have hβ_eq : β = β' + e1 := by
        ext k; by_cases hk : k = j
        · subst hk; have := Nat.one_le_iff_ne_zero.mpr hj
          simp only [β', e1, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp [β', e1, hk]
      have hsum_β' : ∑ k : Fin n, β' k = d := by
        have : ∑ k : Fin n, β k = (∑ k, β' k) + 1 := by
          rw [hβ_eq]; simp [Pi.add_apply, Finset.sum_add_distrib, e1]
        omega
      obtain ⟨hs', hfour'⟩ := ih β' hsum_β'
      rw [show (fun γ : Fin n → ℕ ↦ s (γ + β)) = coordShift j (fun γ ↦ s (γ + β')) by
        ext γ; dsimp [coordShift, e1]; congr 1; rw [hβ_eq]; dsimp [e1]; abel]
      refine ⟨isEntireMvCharSeries_coordShift hs' j, fun z ↦ ?_⟩
      let F : ℝ → EuclideanSpace ℝ (Fin n) → ℂ := fun t x ↦
        Complex.exp ((inner ℝ x (z + t • EuclideanSpace.single j 1) : ℂ) * Complex.I) *
          ((∏ k, (x k : ℂ) ^ β' k) * g x)
      let F' : ℝ → EuclideanSpace ℝ (Fin n) → ℂ := fun t x ↦
        Complex.I * (Complex.exp ((inner ℝ x (z + t • EuclideanSpace.single j 1) : ℂ) * Complex.I) *
          ((∏ k, (x k : ℂ) ^ β k) * g x))
      have hF_int (t : ℝ) : Integrable (F t) μ :=
        (integrable_cexp_inner_mul (hint β') 1 (z + t • EuclideanSpace.single j 1)).congr
          (.of_forall fun x ↦ by simp [F])
      have hF'_meas : AEStronglyMeasurable (F' 0) μ :=
        (integrable_cexp_inner_mul (hint β) 1 z).const_mul Complex.I |>.1.congr
          (.of_forall fun x ↦ by simp [F'])
      have hderiv_pt (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
          HasDerivAt (fun τ ↦ F τ x) (F' t x) t := by
        have hinner (τ : ℝ) : inner ℝ x (z + τ • EuclideanSpace.single j 1) =
            inner ℝ x z + τ * x j := by
          rw [inner_add_right, real_inner_smul_right]; simp [EuclideanSpace.inner_single_right]
        have h1 : HasDerivAt (fun τ : ℝ ↦ inner ℝ x z + τ * x j) (x j) t := by
          simpa using ((hasDerivAt_id t).mul_const (x j)).const_add (inner ℝ x z)
        have hexp : HasDerivAt (fun τ : ℝ ↦
            Complex.exp ((inner ℝ x (z + τ • EuclideanSpace.single j 1) : ℂ) * Complex.I))
            (Complex.exp ((inner ℝ x (z + t • EuclideanSpace.single j 1) : ℂ) * Complex.I) *
              ((x j : ℂ) * Complex.I)) t := by
          simp_rw [hinner]
          exact (show HasDerivAt (fun τ : ℝ ↦ ((inner ℝ x z + τ * x j : ℝ) : ℂ) * Complex.I)
              ((x j : ℂ) * Complex.I) t by simpa [Complex.real_smul] using h1.smul_const Complex.I
            ).cexp
        refine (hexp.mul_const _).congr_deriv ?_; dsimp [F']
        have hmon : (x j : ℂ) * (∏ k, (x k : ℂ) ^ β' k) = ∏ k, (x k : ℂ) ^ β k := by
          rw [hβ_eq, prod_add_single_erase j β' (fun k m ↦ (x k : ℂ) ^ m),
            ← Finset.mul_prod_erase Finset.univ (fun k ↦ (x k : ℂ) ^ β' k) (Finset.mem_univ j),
            pow_succ]; ring
        linear_combination Complex.I *
          Complex.exp ((inner ℝ x (z + t • EuclideanSpace.single j 1) : ℂ) * Complex.I) * g x * hmon
      have hderiv_lhs : HasDerivAt (fun t : ℝ ↦ ∫ x, F t x ∂μ) (∫ x, F' 0 x ∂μ) 0 :=
        (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
          (.of_forall fun t ↦ (hF_int t).1) (hF_int 0) hF'_meas
          (.of_forall fun x t _ ↦ by
            dsimp [F']; rw [norm_mul, Complex.norm_I, one_mul, norm_mul,
              Complex.norm_exp_ofReal_mul_I, one_mul])
          (hint β).norm (.of_forall fun x t _ ↦ hderiv_pt x t)).2
      rw [show (fun t : ℝ ↦ ∫ x, F t x ∂μ) = fun t : ℝ ↦
          mvCharSeriesReal (fun γ ↦ s (γ + β')) (z + t • EuclideanSpace.single j 1) by
        ext t; exact hfour' (z + t • EuclideanSpace.single j 1)] at hderiv_lhs
      have h_uniq := hderiv_lhs.unique (hasDerivAt_mvCharSeriesReal_coord hs' j z)
      rw [show F' 0 = fun x ↦ Complex.I * (Complex.exp ((inner ℝ x z : ℂ) * Complex.I) *
          ((∏ k, (x k : ℂ) ^ β k) * g x)) by ext x; simp [F'], integral_const_mul] at h_uniq
      exact mul_left_cancel₀ Complex.I_ne_zero h_uniq
  simpa using (hind (∑ k, α k) α rfl).2 0

private lemma integrable_exp_abs_coord_of_representsMvMoments {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s)) {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : RepresentsMvMoments ν s) (j : Fin n) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (R * |x j|)) ν := by
  classical
  let em : ℕ → (Fin n → ℕ) := fun m ↦ (2 * m) • Pi.single j 1
  have hem_inj : Function.Injective em := fun m₁ m₂ h ↦ by
    have hj := congrFun h j
    simp only [em, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hj; omega
  let w : Fin n → ℂ := Function.update 0 j (R : ℂ)
  have hsum_w : Summable (fun m : ℕ ↦ ‖mvCharSeriesTerm (ofRealSeq s) w (em m)‖) :=
    (summable_norm_mvCharSeriesTerm hs w).comp_injective hem_inj
  have hmon_eq (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
      (∏ k : Fin n, x k ^ em m k) = (x j) ^ (2 * m) :=
    (Finset.prod_eq_single j (fun k _ hk ↦ by simp [em, Pi.single_eq_of_ne hk])
      fun hj ↦ False.elim (hj (Finset.mem_univ j))).trans (by simp [em])
  have hint_even (m : ℕ) : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x j) ^ (2 * m)) ν := by
    simpa only [hmon_eq m] using hν.integrable_monomial (em m)
  have hs_eq (m : ℕ) : s (em m) = ∫ x : EuclideanSpace ℝ (Fin n), (x j) ^ (2 * m) ∂ν := by
    simpa only [hmon_eq m] using (hν.integral_monomial (em m)).symm
  have hterm_norm (m : ℕ) : ‖mvCharSeriesTerm (ofRealSeq s) w (em m)‖ =
      R ^ (2 * m) / ((2 * m).factorial : ℝ) * ∫ x, (x j) ^ (2 * m) ∂ν := by
    have hs_nonneg : 0 ≤ s (em m) := by
      rw [hs_eq m]; exact integral_nonneg fun x ↦ Even.pow_nonneg ⟨m, by ring⟩ (x j)
    rw [mvCharSeriesTerm_apply, ofRealSeq_apply]
    simp only [norm_mul, norm_div, Complex.norm_pow, Complex.norm_I, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hs_nonneg, norm_prod, Complex.norm_natCast]
    have hfac : (∏ k : Fin n, ((em m k).factorial : ℝ)) = ((2 * m).factorial : ℝ) :=
      (Finset.prod_eq_single j (fun k _ hk ↦ by simp [em, Pi.single_eq_of_ne hk])
        fun hj ↦ False.elim (hj (Finset.mem_univ j))).trans (by simp [em])
    have hw_prod : (∏ k : Fin n, ‖w k‖ ^ em m k) = R ^ (2 * m) :=
      (Finset.prod_eq_single j (fun k _ hk ↦ by simp [em, Pi.single_eq_of_ne hk])
        fun hj ↦ False.elim (hj (Finset.mem_univ j))).trans <| by
        simp [em, w, Complex.norm_real, Real.norm_of_nonneg hR]
    rw [hfac, hw_prod, hs_eq m]; ring
  let term : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun m x ↦ 2 * (R ^ (2 * m) / ((2 * m).factorial : ℝ) * (x j) ^ (2 * m))
  have hterm_nonneg (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ term m x :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (Even.pow_nonneg ⟨m, by ring⟩ (x j)))
  have hlint_lt : (∫⁻ x, (∑' m : ℕ, ENNReal.ofReal (term m x)) ∂ν) < ⊤ := by
    rw [lintegral_tsum fun m ↦
      (((hint_even m).const_mul _).const_mul 2).1.aemeasurable.ennreal_ofReal]
    have heq_m (m : ℕ) : (∫⁻ x, ENNReal.ofReal (term m x) ∂ν) =
        ENNReal.ofReal (2 * ‖mvCharSeriesTerm (ofRealSeq s) w (em m)‖) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (((hint_even m).const_mul _).const_mul 2)
        (.of_forall (hterm_nonneg m)), integral_const_mul, integral_const_mul, hterm_norm m]
    rw [tsum_congr heq_m,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_w.mul_left 2)]
    exact ENNReal.ofReal_lt_top
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (R * |x j|)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)))
  refine ⟨hcont.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlint_lt⟩
  rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hpow_eq (m : ℕ) : 2 * ((R * |x j|) ^ (2 * m) / ((2 * m).factorial : ℝ)) = term m x := by
    rw [mul_pow, Even.pow_abs ⟨m, by ring⟩ (x j)]; dsimp [term]; ring
  have hsum_x : Summable (fun m : ℕ ↦ term m x) := by
    simp_rw [← hpow_eq]; exact ((Real.summable_pow_div_factorial (R * |x j|)).comp_injective
      fun a b (h : 2 * a = 2 * b) ↦ by omega).mul_left 2
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hterm_nonneg m x) hsum_x]
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : Real.exp (R * |x j|) ≤
      2 * ∑' m : ℕ, (R * |x j|) ^ (2 * m) / ((2 * m).factorial : ℝ) := by
    rw [(Real.hasSum_cosh _).tsum_eq, Real.cosh_eq]; linarith [Real.exp_pos (-(R * |x j|))]
  rw [← tsum_mul_left] at hle; simpa only [hpow_eq] using hle

theorem fourier_integral_eq_mvCharSeriesReal_of_exp_dom {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    {s : (Fin n → ℕ) → ℂ} {z : EuclideanSpace ℝ (Fin n)}
    (hmom : ∀ α : Fin n → ℕ, Integrable (fun x ↦ ((∏ j, x j ^ α j : ℝ) : ℂ) * g x) μ)
    (hs_eq : ∀ α : Fin n → ℕ, (∫ x, ((∏ j, x j ^ α j : ℝ) : ℂ) * g x ∂μ) = s α)
    (hdom : Integrable (fun x ↦ Real.exp (∑ j : Fin n, |z j| * |x j|) * ‖g x‖) μ) :
    (∫ x, Complex.exp ((inner ℝ x z : ℂ) * Complex.I) * g x ∂μ) = mvCharSeriesReal s z := by
  let term : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ := fun α x ↦
    (Complex.I ^ (∑ j, α j) / (∏ j, ((α j).factorial : ℂ)) * ∏ j, (z j : ℂ) ^ α j) *
      (((∏ j, x j ^ α j : ℝ) : ℂ) * g x)
  have hterm_meas (α : Fin n → ℕ) : AEStronglyMeasurable (term α) μ := (hmom α).1.const_mul _
  have hnorm_sum : (∑' α : Fin n → ℕ, ∫⁻ x, ‖term α x‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum fun α ↦ (hterm_meas α).eNorm]
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hdom.2)
    have hnorm_eq (α : Fin n → ℕ) : ‖term α x‖ =
        (∏ j : Fin n, ((|z j| * |x j|) ^ α j / ((α j).factorial : ℝ))) * ‖g x‖ := by
      dsimp [term]
      simp only [norm_mul, norm_div, Complex.norm_pow, Complex.norm_I, one_pow, norm_prod,
        Complex.norm_real, Real.norm_eq_abs, abs_pow, Complex.norm_natCast,
        Finset.prod_div_distrib, ← mul_assoc]
      congr 1
      have hfac_ne : (∏ j : Fin n, ((α j).factorial : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfac_ne]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ (mul_pow _ _ _).symm
    have h1d (j : Fin n) : Summable (fun m : ℕ ↦ ‖(|z j| * |x j|) ^ m / (m.factorial : ℝ)‖) :=
      (Real.summable_pow_div_factorial (|z j| * |x j|)).congr fun m ↦
        (Real.norm_of_nonneg (by positivity)).symm
    have hprod_sum : Summable (fun α : Fin n → ℕ ↦
        (∏ j : Fin n, ((|z j| * |x j|) ^ α j / ((α j).factorial : ℝ))) * ‖g x‖) :=
      ((TauCeti.summable_norm_prod_of_summable_norm h1d).congr fun α ↦
        Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)).mul_right _
    have htsum_eq : (∑' α : Fin n → ℕ, ‖term α x‖) =
        Real.exp (∑ j : Fin n, |z j| * |x j|) * ‖g x‖ := by
      simp_rw [hnorm_eq]; rw [tsum_mul_right, ← TauCeti.prod_tsum_of_summable_norm h1d,
        Real.exp_sum]; congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
        (by simpa only [hnorm_eq] using hprod_sum), htsum_eq,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
  have hpt_sum (x : EuclideanSpace ℝ (Fin n)) :
      (∑' α : Fin n → ℕ, term α x) = Complex.exp ((inner ℝ x z : ℂ) * Complex.I) * g x := by
    let f1d : Fin n → ℕ → ℂ := fun j m ↦ (Complex.I * (x j : ℂ) * (z j : ℂ)) ^ m / (m.factorial : ℂ)
    have hf1d_norm (j : Fin n) : Summable (fun m : ℕ ↦ ‖f1d j m‖) :=
      (Real.summable_pow_div_factorial (|x j| * |z j|)).congr fun m ↦ by
        dsimp [f1d]; simp [norm_pow, Complex.norm_real, mul_pow]
    have hterm_prod (α : Fin n → ℕ) : term α x = (∏ j : Fin n, f1d j (α j)) * g x := by
      dsimp [term, f1d]; rw [Finset.prod_div_distrib]; push_cast
      rw [show (∏ j : Fin n, (Complex.I * (x j : ℂ) * (z j : ℂ)) ^ α j) =
          Complex.I ^ (∑ j, α j) * (∏ j, (z j : ℂ) ^ α j) * (∏ j, (x j : ℂ) ^ α j) by
        simp_rw [mul_pow]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring]
      ring
    simp_rw [hterm_prod]; rw [tsum_mul_right, ← TauCeti.prod_tsum_of_summable_norm hf1d_norm]
    simp_rw [show ∀ j : Fin n, (∑' m : ℕ, f1d j m) = Complex.exp (Complex.I * (x j : ℂ) * (z j : ℂ))
      from fun _ ↦ by rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]]
    rw [← Complex.exp_sum]; congr 2; rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [← hpt_sum]
  rw [integral_tsum hterm_meas hnorm_sum, mvCharSeriesReal_apply, mvCharSeries_apply]
  refine tsum_congr fun α ↦ ?_; dsimp [term]
  rw [integral_const_mul, hs_eq α, mvCharSeriesTerm_apply, euclideanToComplexVec_def]; ring

/-- Any representing measure `ν` of a sequence `s` whose characteristic series is entire has
characteristic function `charFun ν = mvCharSeriesReal (ofRealSeq s)`. -/
theorem charFun_eq_mvCharSeriesReal_of_representsMvMoments {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s)) {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : RepresentsMvMoments ν s) (z : EuclideanSpace ℝ (Fin n)) :
    charFun ν z = mvCharSeriesReal (ofRealSeq s) z := by
  classical
  have := hν.isFiniteMeasure; rw [charFun_apply]
  have h1 := fourier_integral_eq_mvCharSeriesReal_of_exp_dom (μ := ν) (g := fun _ ↦ (1 : ℂ))
    (s := ofRealSeq s) (z := z)
    (fun α ↦ (Complex.ofRealCLM.integrable_comp (hν.integrable_monomial α)).congr
      (.of_forall fun x ↦ by simp))
    (fun α ↦ by simp only [mul_one, integral_complex_ofReal, hν.integral_monomial α,
      ofRealSeq_apply]) ?_
  · simpa only [mul_one] using h1
  · let B : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ 1 + ∑ j : Fin n, Real.exp (((n : ℝ) * |z j|) * |x j|)
    have hB_int : Integrable B ν := (integrable_const 1).add (integrable_finsetSum _ fun j _ ↦
      integrable_exp_abs_coord_of_representsMvMoments hs hν j (by positivity))
    have hcont : Continuous
        (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (∑ j : Fin n, |z j| * |x j|) * ‖(1 : ℂ)‖) := by
      have (j : Fin n) : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) :=
        PiLp.continuous_apply 2 (fun _ ↦ ℝ) j
      fun_prop
    refine hB_int.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [norm_one, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    by_cases hn : n = 0
    · subst hn; simp [B]
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ |z j| * |x j|)
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩)
      have hexp_le : Real.exp (∑ j : Fin n, |z j| * |x j|) ≤
          Real.exp (((n : ℝ) * |z j₀|) * |x j₀|) := Real.exp_le_exp.mpr <|
        (Finset.sum_le_sum fun j _ ↦ hj₀ j (Finset.mem_univ j)).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])
      have hj₀_le := Finset.single_le_sum
        (f := fun j : Fin n ↦ Real.exp (((n : ℝ) * |z j|) * |x j|))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)
      dsimp [B]; linarith


end Papers.arxiv_2411_03145
