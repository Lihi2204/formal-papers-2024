module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, "A stochastic first-order method
   with multi-extrapolated momentum for highly smooth unconstrained optimization",
   arXiv:2412.14488, https://arxiv.org/abs/2412.14488. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.HighOrder.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2412_14488.Algorithm

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.InfinitePi

/-!
# Mean-Squared Smoothness Characterization and Section 4 Counterexample

This module formalizes Appendix A (`\label{apx:ctexp}`) and the non-mean-squared-smooth
stochastic gradient oracle from Section 4 (`\label{sec:ne}`) of `arXiv:2412.14488`, together with
a complete intended-domain witness satisfying every hypothesis of the `p = 3` and general-`p`
complexity theorems:

- The additive Gaussian-noise oracle `specialOracle gradf g x s = gradf x + s • g x` under the
  standard normal law `gaussianReal 0 1`, proving unbiasedness and bounded variance whenever
  `‖g x‖ ≤ σ` (`specialOracle_isUnbiasedBoundedVar`) and proving that mean-squared smoothness holds
  if and only if `g` is globally Lipschitz (`specialOracle_isMeanSquaredSmooth_iff`,
  `specialOracle_prop`, corresponding to `\label{pro:special}`).
- The concrete counterexample on `EuclideanSpace ℝ (Fin 2)` with smooth objective
  `counterexampleObj x = cos (x 0)`, gradient `counterexampleGrad`, perturbation
  `counterexampleNoiseVec x = min (√‖x‖) 1 • allOnesVec`, and stochastic oracle
  `counterexampleOracle`: the objective is bounded below (attaining `-1` at `(π, 0)`), has a
  `1`-Lipschitz gradient, and is `C^p` with `1`-Lipschitz `p`-th iterated Fréchet derivative for
  every `p`, while `counterexampleOracle` satisfies `IsUnbiasedBoundedVar` with `σ = √2` and fails
  `IsMeanSquaredSmooth` for every `L > 0`.
- The full i.i.d. standard normal process (`iidGaussianMeasure` on `ℕ → ℝ`, coordinate maps
  `iidGaussianRV`) bundled with `counterexampleObj` and `counterexampleOracle` in
  `counterexample_intendedDomain_sfom` and `exists_intendedDomain_sfom_instance`.

## Main declarations

- `Papers.«arxiv-2412.14488».specialOracle`
- `Papers.«arxiv-2412.14488».specialOracle_isUnbiasedBoundedVar`
- `Papers.«arxiv-2412.14488».integral_norm_specialOracle_sub_sq`
- `Papers.«arxiv-2412.14488».specialOracle_isMeanSquaredSmooth_iff`
- `Papers.«arxiv-2412.14488».specialOracle_prop`
- `Papers.«arxiv-2412.14488».counterexampleObj`, `counterexampleGrad`, `allOnesVec`,
  `counterexampleNoiseVec`, `counterexampleOracle`
- `Papers.«arxiv-2412.14488».counterexampleObj_hasLipschitzGrad`,
  `counterexampleObj_hasLipschitzIteratedFDeriv`
- `Papers.«arxiv-2412.14488».counterexampleOracle_isUnbiasedBoundedVar`,
  `Papers.«arxiv-2412.14488».not_isMeanSquaredSmooth_counterexampleOracle`
- `Papers.«arxiv-2412.14488».iidGaussianMeasure`, `iidGaussianRV`
- `Papers.«arxiv-2412.14488».counterexample_intendedDomain_sfom`,
  `Papers.«arxiv-2412.14488».exists_intendedDomain_sfom_instance`

## Source correspondence

From `arXiv:2412.14488`:

- Appendix A (`\label{apx:ctexp}`), `\label{pro:special}`: `specialOracle`,
  `specialOracle_isUnbiasedBoundedVar`, `integral_norm_specialOracle_sub_sq`,
  `specialOracle_isMeanSquaredSmooth_iff`, `specialOracle_prop`.
- Section 4 (`\label{sec:ne}`) and Appendix A (`\label{apx:ctexp}`): `counterexampleObj`,
  `counterexampleNoiseVec`, `counterexampleOracle`, `counterexampleOracle_isUnbiasedBoundedVar`,
  `not_isMeanSquaredSmooth_counterexampleOracle`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_14488

/-! ### Section 1: Mean-Squared Smoothness Characterization (`pro:special`) -/

section SpecialOracle

/-- Additive scalar-noise stochastic gradient oracle `G(x; s) = gradf x + s • g x`. -/
def specialOracle {E : Type*} [Add E] [SMul ℝ E] (gradf g : E → E) (x : E) (s : ℝ) : E :=
  gradf x + s • g x

/-- Defining formula for `specialOracle`. -/
theorem specialOracle_def {E : Type*} [Add E] [SMul ℝ E] (gradf g : E → E) (x : E) (s : ℝ) :
    specialOracle gradf g x s = gradf x + s • g x := rfl

@[simp, grind =]
theorem specialOracle_apply {E : Type*} [Add E] [SMul ℝ E] (gradf g : E → E) (x : E) (s : ℝ) :
    specialOracle gradf g x s = gradf x + s • g x := rfl

private lemma integral_id_gaussianReal_zero_one :
    ∫ s : ℝ, s ∂(gaussianReal 0 1) = 0 :=
  ProbabilityTheory.integral_id_gaussianReal

private lemma integrable_id_gaussianReal_zero_one :
    Integrable (fun s : ℝ ↦ s) (gaussianReal 0 1) :=
  (ProbabilityTheory.memLp_id_gaussianReal 2).integrable one_le_two

private lemma integrable_sq_gaussianReal_zero_one :
    Integrable (fun s : ℝ ↦ s ^ 2) (gaussianReal 0 1) :=
  (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq

private lemma integral_sq_gaussianReal_zero_one :
    ∫ s : ℝ, s ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar : Var[id; gaussianReal 0 1] = 1 := ProbabilityTheory.variance_id_gaussianReal
  have heq : Var[id; gaussianReal 0 1] = ∫ s : ℝ, s ^ 2 ∂(gaussianReal 0 1) :=
    ProbabilityTheory.variance_of_integral_eq_zero measurable_id.aemeasurable
      integral_id_gaussianReal_zero_one
  linarith

private lemma memLp_smul_const_gaussianReal_zero_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : E) :
    MemLp (fun s : ℝ ↦ s • v) 2 (gaussianReal 0 1) := by
  refine (memLp_two_iff_integrable_sq_norm ?_).2 ?_
  · exact (continuous_id.smul continuous_const).aestronglyMeasurable
  · have hsq : (fun s : ℝ ↦ ‖s • v‖ ^ 2) = fun s : ℝ ↦ s ^ 2 * ‖v‖ ^ 2 := by
      ext s
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hsq]
    exact integrable_sq_gaussianReal_zero_one.mul_const (‖v‖ ^ 2)

private lemma integrable_norm_specialOracle_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradf g : E → E) (x y : E) :
    Integrable (fun s ↦ ‖specialOracle gradf g y s - specialOracle gradf g x s‖ ^ 2)
      (gaussianReal 0 1) := by
  let u : E := gradf y - gradf x
  let v : E := g y - g x
  have hrew : (fun s : ℝ ↦ ‖specialOracle gradf g y s - specialOracle gradf g x s‖ ^ 2) =
      fun s : ℝ ↦ ‖u‖ ^ 2 + (2 * ⟪u, v⟫) * s + ‖v‖ ^ 2 * s ^ 2 := by
    ext s
    have hdiff : specialOracle gradf g y s - specialOracle gradf g x s = u + s • v := by
      simp only [specialOracle_apply, u, v, smul_sub]
      abel
    rw [hdiff, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hrew]
  exact ((integrable_const (‖u‖ ^ 2)).add
    (integrable_id_gaussianReal_zero_one.const_mul (2 * ⟪u, v⟫))).add
    (integrable_sq_gaussianReal_zero_one.const_mul (‖v‖ ^ 2))

/-- Joint continuity of `Function.uncurry (specialOracle gradf g)` when `gradf` and `g` are
continuous. -/
theorem continuous_uncurry_specialOracle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {gradf g : E → E} (hgrad : Continuous gradf) (hg : Continuous g) :
    Continuous (Function.uncurry (specialOracle gradf g)) :=
  (hgrad.comp continuous_fst).add (continuous_snd.smul (hg.comp continuous_fst))

/-- Joint measurability of `Function.uncurry (specialOracle gradf g)` when `gradf` and `g` are
measurable on a separable Borel normed space. -/
theorem measurable_uncurry_specialOracle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {gradf g : E → E}
    (hgrad : Measurable gradf) (hg : Measurable g) :
    Measurable (Function.uncurry (specialOracle gradf g)) :=
  (hgrad.comp measurable_fst).add (measurable_snd.smul (hg.comp measurable_fst))

/-- On a real Banach space, if `0 < σ` and `‖g x‖ ≤ σ` for all `x`, then
`specialOracle gradf g` under the standard normal distribution `gaussianReal 0 1` is unbiased
with variance bounded by `σ ^ 2` (`IsUnbiasedBoundedVar`). -/
theorem specialOracle_isUnbiasedBoundedVar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (gradf g : E → E) {σ : ℝ} (hσ : 0 < σ) (hg : ∀ x, ‖g x‖ ≤ σ) :
    IsUnbiasedBoundedVar (specialOracle gradf g) gradf (gaussianReal 0 1) σ := by
  rw [isUnbiasedBoundedVar_iff]
  refine ⟨hσ, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h1 : MemLp (fun _ : ℝ ↦ gradf x) 2 (gaussianReal 0 1) := memLp_const (gradf x)
    have h2 : MemLp (fun s : ℝ ↦ s • g x) 2 (gaussianReal 0 1) :=
      memLp_smul_const_gaussianReal_zero_one (g x)
    have hadd : specialOracle gradf g x = (fun _ : ℝ ↦ gradf x) + fun s : ℝ ↦ s • g x := rfl
    rw [hadd]
    exact h1.add h2
  · have h1 : Integrable (fun _ : ℝ ↦ gradf x) (gaussianReal 0 1) := integrable_const (gradf x)
    have h2 : Integrable (fun s : ℝ ↦ s • g x) (gaussianReal 0 1) :=
      (memLp_smul_const_gaussianReal_zero_one (g x)).integrable one_le_two
    calc ∫ s, specialOracle gradf g x s ∂(gaussianReal 0 1)
        = ∫ s, gradf x + s • g x ∂(gaussianReal 0 1) := by simp [specialOracle_apply]
      _ = (∫ _s, gradf x ∂(gaussianReal 0 1)) +
            ∫ s, s • g x ∂(gaussianReal 0 1) := integral_add h1 h2
      _ = gradf x + (∫ s : ℝ, s ∂(gaussianReal 0 1)) • g x := by
            rw [integral_const, probReal_univ, one_smul, integral_smul_const]
      _ = gradf x := by rw [integral_id_gaussianReal_zero_one, zero_smul, add_zero]
  · have hrew : (fun s : ℝ ↦ ‖specialOracle gradf g x s - gradf x‖ ^ 2) =
        fun s : ℝ ↦ s ^ 2 * ‖g x‖ ^ 2 := by
      ext s
      simp only [specialOracle_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]
    rw [hrew, integral_mul_const, integral_sq_gaussianReal_zero_one, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg x) 2

/-- Exact second-moment difference identity for `specialOracle` under `gaussianReal 0 1`:
`∫ s, ‖G y s - G x s‖ ^ 2 ∂ν = ‖gradf y - gradf x‖ ^ 2 + ‖g y - g x‖ ^ 2`. -/
theorem integral_norm_specialOracle_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradf g : E → E) (x y : E) :
    ∫ s, ‖specialOracle gradf g y s - specialOracle gradf g x s‖ ^ 2 ∂(gaussianReal 0 1) =
      ‖gradf y - gradf x‖ ^ 2 + ‖g y - g x‖ ^ 2 := by
  let u : E := gradf y - gradf x
  let v : E := g y - g x
  have hrew : ∀ s : ℝ, ‖specialOracle gradf g y s - specialOracle gradf g x s‖ ^ 2 =
      (‖u‖ ^ 2 + (2 * ⟪u, v⟫) * s) + ‖v‖ ^ 2 * s ^ 2 := by
    intro s
    have hdiff : specialOracle gradf g y s - specialOracle gradf g x s = u + s • v := by
      simp only [specialOracle_apply, u, v, smul_sub]
      abel
    rw [hdiff, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hint1 : Integrable (fun _ : ℝ ↦ ‖u‖ ^ 2) (gaussianReal 0 1) := integrable_const _
  have hint2 : Integrable (fun s : ℝ ↦ (2 * ⟪u, v⟫) * s) (gaussianReal 0 1) :=
    integrable_id_gaussianReal_zero_one.const_mul _
  have hint12 : Integrable (fun s : ℝ ↦ ‖u‖ ^ 2 + (2 * ⟪u, v⟫) * s) (gaussianReal 0 1) :=
    hint1.add hint2
  have hint3 : Integrable (fun s : ℝ ↦ ‖v‖ ^ 2 * s ^ 2) (gaussianReal 0 1) :=
    integrable_sq_gaussianReal_zero_one.const_mul _
  simp_rw [hrew]
  rw [integral_add hint12 hint3, integral_add hint1 hint2,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_id_gaussianReal_zero_one, mul_zero, add_zero, integral_const_mul,
    integral_sq_gaussianReal_zero_one, mul_one]

/-- Assuming `f` has `L_1`-Lipschitz gradient `gradf` (`TauCeti.HasLipschitzGrad`),
`specialOracle gradf g` under `gaussianReal 0 1` is mean-squared smooth for some `L > 0` if and
only if `g` is globally Lipschitz. Lower boundedness of `f` and higher-order smoothness are not
needed for this equivalence. -/
theorem specialOracle_isMeanSquaredSmooth_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {gradf : E → E} {L_1 : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_1 f gradf) (g : E → E) :
    (∃ L, IsMeanSquaredSmooth (specialOracle gradf g) (gaussianReal 0 1) L) ↔
      ∃ K : ℝ≥0, LipschitzWith K g := by
  constructor
  · rintro ⟨L, hL⟩
    rw [isMeanSquaredSmooth_iff] at hL
    refine ⟨L.toNNReal, LipschitzWith.of_dist_le_mul fun y x ↦ ?_⟩
    have hle := (hL.2 x y).2
    rw [integral_norm_specialOracle_sub_sq] at hle
    have hsq : ‖g y - g x‖ ^ 2 ≤ (L * ‖y - x‖) ^ 2 := by
      have hgrad_nn : 0 ≤ ‖gradf y - gradf x‖ ^ 2 := sq_nonneg _
      nlinarith
    have hnorm : ‖g y - g x‖ ≤ L * ‖y - x‖ := by
      nlinarith [norm_nonneg (g y - g x), mul_nonneg hL.1.le (norm_nonneg (y - x))]
    simpa [dist_eq_norm, Real.coe_toNNReal L hL.1.le] using hnorm
  · rintro ⟨K, hK⟩
    refine ⟨Real.sqrt (L_1 ^ 2 + (K : ℝ) ^ 2) + 1, ?_⟩
    rw [isMeanSquaredSmooth_iff]
    have hL_pos : 0 < Real.sqrt (L_1 ^ 2 + (K : ℝ) ^ 2) + 1 := by
      linarith [Real.sqrt_nonneg (L_1 ^ 2 + (K : ℝ) ^ 2)]
    refine ⟨hL_pos, fun x y ↦
      ⟨integrable_norm_specialOracle_sub_sq gradf g x y, ?_⟩⟩
    rw [integral_norm_specialOracle_sub_sq]
    have hgrad_le : ‖gradf y - gradf x‖ ≤ L_1 * ‖y - x‖ := hf.lipschitz y x
    have hg_le : ‖g y - g x‖ ≤ (K : ℝ) * ‖y - x‖ := by
      simpa [dist_eq_norm] using hK.dist_le_mul y x
    have hgrad_sq : ‖gradf y - gradf x‖ ^ 2 ≤ L_1 ^ 2 * ‖y - x‖ ^ 2 := by
      calc ‖gradf y - gradf x‖ ^ 2 ≤ (L_1 * ‖y - x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
        _ = L_1 ^ 2 * ‖y - x‖ ^ 2 := by ring
    have hg_sq : ‖g y - g x‖ ^ 2 ≤ (K : ℝ) ^ 2 * ‖y - x‖ ^ 2 := by
      calc ‖g y - g x‖ ^ 2 ≤ ((K : ℝ) * ‖y - x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hg_le 2
        _ = (K : ℝ) ^ 2 * ‖y - x‖ ^ 2 := by ring
    have hsum_sq : L_1 ^ 2 + (K : ℝ) ^ 2 ≤ (Real.sqrt (L_1 ^ 2 + (K : ℝ) ^ 2) + 1) ^ 2 := by
      have hsq : Real.sqrt (L_1 ^ 2 + (K : ℝ) ^ 2) ^ 2 = L_1 ^ 2 + (K : ℝ) ^ 2 :=
        Real.sq_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (L_1 ^ 2 + (K : ℝ) ^ 2)]
    calc ‖gradf y - gradf x‖ ^ 2 + ‖g y - g x‖ ^ 2
        ≤ (L_1 ^ 2 + (K : ℝ) ^ 2) * ‖y - x‖ ^ 2 := by linarith
      _ ≤ (Real.sqrt (L_1 ^ 2 + (K : ℝ) ^ 2) + 1) ^ 2 * ‖y - x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _)

/-- Positive real Lipschitz-constant characterization equivalent to
`specialOracle_isMeanSquaredSmooth_iff`. -/
theorem specialOracle_isMeanSquaredSmooth_iff_exists_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {gradf : E → E} {L_1 : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_1 f gradf) (g : E → E) :
    (∃ L, IsMeanSquaredSmooth (specialOracle gradf g) (gaussianReal 0 1) L) ↔
      ∃ K : ℝ, 0 < K ∧ ∀ x y : E, ‖g y - g x‖ ≤ K * ‖y - x‖ := by
  rw [specialOracle_isMeanSquaredSmooth_iff hf g]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨(K : ℝ) + 1, by positivity, fun x y ↦ ?_⟩
    have hle : ‖g y - g x‖ ≤ (K : ℝ) * ‖y - x‖ := by
      simpa [dist_eq_norm] using hK.dist_le_mul y x
    nlinarith [norm_nonneg (y - x)]
  · rintro ⟨K, hK, hbound⟩
    exact ⟨K.toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal K hK.le] using hbound y x⟩

/-- Combined Gaussian additive-oracle characterization on a real Hilbert space `E` under
`TauCeti.HasLipschitzGrad`: `specialOracle gradf g` under `gaussianReal 0 1` satisfies
`IsUnbiasedBoundedVar` whenever `0 < σ` and `∀ x, ‖g x‖ ≤ σ`, and satisfies `IsMeanSquaredSmooth`
for some `L > 0` if and only if `g` is globally Lipschitz. -/
theorem specialOracle_prop {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {gradf : E → E} {L_1 : ℝ}
    (hf : TauCeti.HasLipschitzGrad L_1 f gradf) (g : E → E) {σ : ℝ} (hσ : 0 < σ)
    (hg : ∀ x, ‖g x‖ ≤ σ) :
    IsUnbiasedBoundedVar (specialOracle gradf g) gradf (gaussianReal 0 1) σ ∧
      ((∃ L, IsMeanSquaredSmooth (specialOracle gradf g) (gaussianReal 0 1) L) ↔
        ∃ K : ℝ≥0, LipschitzWith K g) :=
  ⟨specialOracle_isUnbiasedBoundedVar gradf g hσ hg, specialOracle_isMeanSquaredSmooth_iff hf g⟩

end SpecialOracle

/-! ### Section 2: Concrete Non-Mean-Squared-Smooth Counterexample on `ℝ^2` -/

section Counterexample

/-- Smooth objective `f(x) = cos (x 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def counterexampleObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.cos (x 0)

/-- Defining formula for `counterexampleObj`. -/
theorem counterexampleObj_def (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleObj x = Real.cos (x 0) := rfl

@[simp, grind =]
theorem counterexampleObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleObj x = Real.cos (x 0) := rfl

/-- Exact gradient `∇f(x) = -sin (x 0) • e_0` of `counterexampleObj`. -/
noncomputable def counterexampleGrad (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (-Real.sin (x 0)) • EuclideanSpace.single 0 (1 : ℝ)

/-- Defining formula for `counterexampleGrad`. -/
theorem counterexampleGrad_def (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleGrad x = (-Real.sin (x 0)) • EuclideanSpace.single 0 (1 : ℝ) := rfl

@[simp, grind =]
theorem counterexampleGrad_apply (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleGrad x = (-Real.sin (x 0)) • EuclideanSpace.single 0 (1 : ℝ) := rfl

/-- All-ones vector `1 ∈ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def allOnesVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))

/-- Defining formula for `allOnesVec`. -/
theorem allOnesVec_def : allOnesVec = WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) := rfl

@[simp, grind =]
theorem allOnesVec_apply (i : Fin 2) : allOnesVec i = 1 := rfl

/-- Euclidean norm of `allOnesVec` in `ℝ^2` is `√2`. -/
theorem norm_allOnesVec : ‖allOnesVec‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq]
  simp only [allOnesVec_apply, norm_one, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]

/-- Perturbation vector field `g(x) = min (√‖x‖) 1 • allOnesVec` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def counterexampleNoiseVec (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  min (Real.sqrt ‖x‖) 1 • allOnesVec

/-- Defining formula for `counterexampleNoiseVec`. -/
theorem counterexampleNoiseVec_def (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleNoiseVec x = min (Real.sqrt ‖x‖) 1 • allOnesVec := rfl

@[simp, grind =]
theorem counterexampleNoiseVec_apply (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleNoiseVec x = min (Real.sqrt ‖x‖) 1 • allOnesVec := rfl

/-- Counterexample stochastic gradient oracle `G(x; s) = ∇f(x) + s • g(x)`. -/
noncomputable def counterexampleOracle (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  specialOracle counterexampleGrad counterexampleNoiseVec x s

/-- Defining formula for `counterexampleOracle`. -/
theorem counterexampleOracle_def (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    counterexampleOracle x s = specialOracle counterexampleGrad counterexampleNoiseVec x s := rfl

@[simp, grind =]
theorem counterexampleOracle_apply (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    counterexampleOracle x s = counterexampleGrad x + s • counterexampleNoiseVec x := rfl

private noncomputable def coordZeroCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

private lemma coordZeroCLM_apply (x : EuclideanSpace ℝ (Fin 2)) :
    coordZeroCLM x = x 0 := by
  simp [coordZeroCLM, EuclideanSpace.inner_single_left]

private lemma norm_coordZeroCLM_le_one : ‖coordZeroCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [coordZeroCLM_apply, one_mul]
  exact PiLp.norm_apply_le x 0

/-- `counterexampleObj` is globally bounded below by `-1`. -/
theorem counterexampleObj_ge_neg_one (x : EuclideanSpace ℝ (Fin 2)) :
    (-1 : ℝ) ≤ counterexampleObj x :=
  Real.neg_one_le_cos (x 0)

/-- `counterexampleObj` attains its global minimum `-1` at `(π, 0)`. -/
theorem counterexampleObj_isMinOn :
    IsMinOn counterexampleObj Set.univ (EuclideanSpace.single 0 Real.pi) := by
  intro x _
  have h0 : counterexampleObj (EuclideanSpace.single 0 Real.pi) = -1 := by
    simp [counterexampleObj_apply]
  rw [h0]
  exact counterexampleObj_ge_neg_one x

/-- `counterexampleGrad` is nonzero at the initial point `allOnesVec`. -/
theorem counterexampleGrad_allOnesVec_ne_zero : counterexampleGrad allOnesVec ≠ 0 := by
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  intro h0
  have h0_eval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp [counterexampleGrad_apply] at h0_eval
  linarith

/-- `counterexampleObj` satisfies `TauCeti.HasLipschitzGrad 1` with gradient
`counterexampleGrad`. -/
theorem counterexampleObj_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 1 counterexampleObj counterexampleGrad := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hcoord_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) = coordZeroCLM :=
      funext fun y ↦ (coordZeroCLM_apply y).symm
    have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) coordZeroCLM x :=
      hcoord_eq ▸ coordZeroCLM.hasFDerivAt
    have hcos := (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x hcoord
    have hgrad_eq : innerSL ℝ (counterexampleGrad x) = (-Real.sin (x 0)) • coordZeroCLM := by
      rw [counterexampleGrad_apply, map_smul, coordZeroCLM]
    rw [hgrad_eq]
    exact hcos
  · have hnorm_e0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
    have hdiff : counterexampleGrad x - counterexampleGrad y =
        (Real.sin (y 0) - Real.sin (x 0)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      simp only [counterexampleGrad_apply, ← sub_smul]
      congr 1
      ring
    rw [hdiff, norm_smul, hnorm_e0, mul_one, Real.norm_eq_abs, one_mul]
    calc |Real.sin (y 0) - Real.sin (x 0)|
        ≤ |y 0 - x 0| := Real.abs_sin_sub_sin_le (y 0) (x 0)
      _ = ‖(x - y) 0‖ := by rw [abs_sub_comm, Real.norm_eq_abs]; rfl
      _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0

/-- `counterexampleObj` is `C^p` for every order `p : ℕ`. -/
theorem counterexampleObj_contDiff (p : ℕ) : ContDiff ℝ p counterexampleObj := by
  have heq : counterexampleObj = Real.cos ∘ coordZeroCLM := by
    ext x
    simp [counterexampleObj_apply, coordZeroCLM_apply]
  rw [heq]
  exact Real.contDiff_cos.comp coordZeroCLM.contDiff

/-- `counterexampleObj` has `1`-Lipschitz `p`-th iterated Fréchet derivative for every `p : ℕ`. -/
theorem counterexampleObj_hasLipschitzIteratedFDeriv (p : ℕ) :
    Optimization.HasLipschitzIteratedFDeriv counterexampleObj p 1 := by
  rw [Optimization.hasLipschitzIteratedFDeriv_iff]
  refine ⟨zero_le_one, fun x y ↦ ?_⟩
  have heq : counterexampleObj = Real.cos ∘ coordZeroCLM := by
    ext z
    simp [counterexampleObj_apply, coordZeroCLM_apply]
  rw [heq]
  have hcomp_x : iteratedFDeriv ℝ p (Real.cos ∘ coordZeroCLM) x =
      (iteratedFDeriv ℝ p Real.cos (coordZeroCLM x)).compContinuousLinearMap
        (fun _ ↦ coordZeroCLM) :=
    coordZeroCLM.iteratedFDeriv_comp_right (Real.contDiff_cos (n := p)) x le_rfl
  have hcomp_y : iteratedFDeriv ℝ p (Real.cos ∘ coordZeroCLM) y =
      (iteratedFDeriv ℝ p Real.cos (coordZeroCLM y)).compContinuousLinearMap
        (fun _ ↦ coordZeroCLM) :=
    coordZeroCLM.iteratedFDeriv_comp_right (Real.contDiff_cos (n := p)) y le_rfl
  have hsub :
      iteratedFDeriv ℝ p (Real.cos ∘ coordZeroCLM) x -
          iteratedFDeriv ℝ p (Real.cos ∘ coordZeroCLM) y =
        (iteratedFDeriv ℝ p Real.cos (coordZeroCLM x) -
          iteratedFDeriv ℝ p Real.cos (coordZeroCLM y)).compContinuousLinearMap
          (fun _ ↦ coordZeroCLM) := by
    rw [hcomp_x, hcomp_y]
    ext m
    simp
  rw [hsub]
  have hnorm_comp :
      ‖(iteratedFDeriv ℝ p Real.cos (coordZeroCLM x) -
          iteratedFDeriv ℝ p Real.cos (coordZeroCLM y)).compContinuousLinearMap
          (fun _ ↦ coordZeroCLM)‖ ≤
        ‖iteratedFDeriv ℝ p Real.cos (coordZeroCLM x) -
          iteratedFDeriv ℝ p Real.cos (coordZeroCLM y)‖ * ‖coordZeroCLM‖ ^ p := by
    refine ((iteratedFDeriv ℝ p Real.cos (coordZeroCLM x) -
      iteratedFDeriv ℝ p Real.cos (coordZeroCLM y)).norm_compContinuousLinearMap_le _).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnorm_cos_diff :
      ‖iteratedFDeriv ℝ p Real.cos (coordZeroCLM x) -
          iteratedFDeriv ℝ p Real.cos (coordZeroCLM y)‖ ≤
        ‖coordZeroCLM x - coordZeroCLM y‖ := by
    have hpi : iteratedFDeriv ℝ p Real.cos (coordZeroCLM x) -
        iteratedFDeriv ℝ p Real.cos (coordZeroCLM y) =
        ContinuousMultilinearMap.piFieldEquiv ℝ (Fin p) ℝ
          (iteratedDeriv p Real.cos (coordZeroCLM x) -
            iteratedDeriv p Real.cos (coordZeroCLM y)) := by
      rw [map_sub, ← Function.comp_apply (f := ContinuousMultilinearMap.piFieldEquiv ℝ (Fin p) ℝ),
        ← Function.comp_apply (f := ContinuousMultilinearMap.piFieldEquiv ℝ (Fin p) ℝ),
        ← iteratedFDeriv_eq_equiv_comp]
    rw [hpi, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
    have hmean := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (f := iteratedDeriv p Real.cos) (C := 1)
      (fun z _ ↦ (Real.differentiable_iteratedDeriv_cos p z))
      (fun z _ ↦ by
        rw [← iteratedDeriv_succ, Real.norm_eq_abs]
        exact Real.abs_iteratedDeriv_cos_le_one (p + 1) z)
      (Set.mem_univ (coordZeroCLM x)) (Set.mem_univ (coordZeroCLM y))
    simpa [Real.norm_eq_abs, abs_sub_comm] using hmean
  have hnorm_coord : ‖coordZeroCLM x - coordZeroCLM y‖ ≤ ‖x - y‖ := by
    rw [← map_sub]
    exact (coordZeroCLM.le_opNorm (x - y)).trans
      ((mul_le_mul_of_nonneg_right norm_coordZeroCLM_le_one (norm_nonneg _)).trans_eq (one_mul _))
  have hpow_le : ‖coordZeroCLM‖ ^ p ≤ 1 := pow_le_one₀ (norm_nonneg _) norm_coordZeroCLM_le_one
  calc ‖(iteratedFDeriv ℝ p Real.cos (coordZeroCLM x) -
          iteratedFDeriv ℝ p Real.cos (coordZeroCLM y)).compContinuousLinearMap
          (fun _ ↦ coordZeroCLM)‖
      ≤ ‖iteratedFDeriv ℝ p Real.cos (coordZeroCLM x) -
          iteratedFDeriv ℝ p Real.cos (coordZeroCLM y)‖ * ‖coordZeroCLM‖ ^ p := hnorm_comp
    _ ≤ ‖coordZeroCLM x - coordZeroCLM y‖ * 1 :=
        mul_le_mul hnorm_cos_diff hpow_le (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
    _ ≤ 1 * ‖x - y‖ := by simpa only [mul_one, one_mul] using hnorm_coord

/-- Global bound `‖counterexampleNoiseVec x‖ ≤ √2` for all `x`. -/
theorem norm_counterexampleNoiseVec_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖counterexampleNoiseVec x‖ ≤ Real.sqrt 2 := by
  rw [counterexampleNoiseVec_apply, norm_smul, norm_allOnesVec]
  have hmin_nn : 0 ≤ min (Real.sqrt ‖x‖) 1 := le_min (Real.sqrt_nonneg _) zero_le_one
  have hmin_le : min (Real.sqrt ‖x‖) 1 ≤ 1 := min_le_right _ _
  rw [Real.norm_of_nonneg hmin_nn]
  exact (mul_le_mul_of_nonneg_right hmin_le (Real.sqrt_nonneg 2)).trans_eq (one_mul _)

/-- Continuity of `counterexampleNoiseVec`. -/
theorem continuous_counterexampleNoiseVec : Continuous counterexampleNoiseVec := by
  have heq : counterexampleNoiseVec = fun x : EuclideanSpace ℝ (Fin 2) ↦
      min (Real.sqrt ‖x‖) 1 • allOnesVec := rfl
  rw [heq]
  exact ((continuous_norm.sqrt).min continuous_const).smul continuous_const

/-- Joint continuity of `Function.uncurry counterexampleOracle`. -/
theorem continuous_uncurry_counterexampleOracle :
    Continuous (Function.uncurry counterexampleOracle) := by
  have heq : Function.uncurry counterexampleOracle =
      Function.uncurry (specialOracle counterexampleGrad counterexampleNoiseVec) := rfl
  rw [heq]
  exact continuous_uncurry_specialOracle counterexampleObj_hasLipschitzGrad.continuous_grad
    continuous_counterexampleNoiseVec

/-- Joint measurability of `Function.uncurry counterexampleOracle`. -/
theorem measurable_uncurry_counterexampleOracle :
    Measurable (Function.uncurry counterexampleOracle) :=
  continuous_uncurry_counterexampleOracle.measurable

/-- `counterexampleOracle` satisfies `IsUnbiasedBoundedVar` with `σ = √2` under
`gaussianReal 0 1`. -/
theorem counterexampleOracle_isUnbiasedBoundedVar :
    IsUnbiasedBoundedVar counterexampleOracle counterexampleGrad (gaussianReal 0 1)
      (Real.sqrt 2) := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have heq : counterexampleOracle =
      specialOracle counterexampleGrad counterexampleNoiseVec := rfl
  rw [heq]
  exact specialOracle_isUnbiasedBoundedVar counterexampleGrad counterexampleNoiseVec hsqrt
    norm_counterexampleNoiseVec_le

/-- `counterexampleNoiseVec` fails to be globally Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_lipschitzWith_counterexampleNoiseVec :
    ¬ ∃ K : ℝ≥0, LipschitzWith K counterexampleNoiseVec := by
  rintro ⟨K, hK⟩
  let c : ℝ := ((K : ℝ) + 1)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  have hc_le_one : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith [K.coe_nonneg])
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let y : EuclideanSpace ℝ (Fin 2) := (c ^ 2) • e0
  have hy_norm : ‖y‖ = c ^ 2 := by
    rw [norm_smul, he0_norm, mul_one, Real.norm_of_nonneg (sq_nonneg c)]
  have hsqrt_y : Real.sqrt ‖y‖ = c := by
    rw [hy_norm, Real.sqrt_sq hc_pos.le]
  have hmin_y : min (Real.sqrt ‖y‖) 1 = c := by
    rw [hsqrt_y]
    exact min_eq_left hc_le_one
  have hg0 : counterexampleNoiseVec 0 = 0 := by
    simp [counterexampleNoiseVec_apply]
  have hdist_lhs : dist (counterexampleNoiseVec y) (counterexampleNoiseVec 0) =
      c * Real.sqrt 2 := by
    rw [hg0, dist_zero_right, counterexampleNoiseVec_apply, hmin_y, norm_smul, norm_allOnesVec,
      Real.norm_of_nonneg hc_pos.le]
  have hdist_rhs : dist y 0 = c ^ 2 := by
    rw [dist_zero_right, hy_norm]
  have hlip := hK.dist_le_mul y 0
  rw [hdist_lhs, hdist_rhs] at hlip
  have hsqrt2_le : Real.sqrt 2 ≤ (K : ℝ) * c := by
    have hmul : c * Real.sqrt 2 ≤ c * ((K : ℝ) * c) := by linarith
    exact le_of_mul_le_mul_left hmul hc_pos
  have hKc_lt_one : (K : ℝ) * c < 1 := by
    have hden : 0 < (K : ℝ) + 1 := by positivity
    rw [show (K : ℝ) * c = (K : ℝ) / ((K : ℝ) + 1) by simp [c, div_eq_mul_inv], div_lt_one hden]
    linarith
  have h1_lt_sqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

/-- `counterexampleOracle` violates mean-squared smoothness `IsMeanSquaredSmooth` for every
`L > 0`. -/
theorem not_isMeanSquaredSmooth_counterexampleOracle :
    ¬ ∃ L, IsMeanSquaredSmooth counterexampleOracle (gaussianReal 0 1) L := by
  have heq : counterexampleOracle =
      specialOracle counterexampleGrad counterexampleNoiseVec := rfl
  rw [heq, specialOracle_isMeanSquaredSmooth_iff counterexampleObj_hasLipschitzGrad]
  exact not_lipschitzWith_counterexampleNoiseVec

end Counterexample

/-! ### Section 3: Intended-Domain Joint Non-Vacuity Witness -/

section IntendedDomainWitness

/-- Product probability measure `⨂_{k : ℕ} N(0, 1)` on `ℕ → ℝ`. -/
noncomputable def iidGaussianMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

/-- Defining formula for `iidGaussianMeasure`. -/
theorem iidGaussianMeasure_def :
    iidGaussianMeasure = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := rfl

/-- The infinite product Gaussian measure `iidGaussianMeasure` is a probability measure. -/
instance instIsProbabilityMeasureIidGaussianMeasure :
    IsProbabilityMeasure iidGaussianMeasure := by
  rw [iidGaussianMeasure_def]
  infer_instance

/-- Coordinate random variable `ξ_k(ω) = ω k` on `ℕ → ℝ`. -/
def iidGaussianRV (k : ℕ) (ω : ℕ → ℝ) : ℝ := ω k

/-- Defining formula for `iidGaussianRV`. -/
theorem iidGaussianRV_def (k : ℕ) (ω : ℕ → ℝ) : iidGaussianRV k ω = ω k := rfl

@[simp, grind =]
theorem iidGaussianRV_apply (k : ℕ) (ω : ℕ → ℝ) : iidGaussianRV k ω = ω k := rfl

/-- Each coordinate sample `iidGaussianRV k` is measurable. -/
theorem measurable_iidGaussianRV (k : ℕ) : Measurable (iidGaussianRV k) :=
  measurable_pi_apply k

/-- Each coordinate sample `iidGaussianRV k` has law `gaussianReal 0 1` under
`iidGaussianMeasure`. -/
theorem map_iidGaussianRV (k : ℕ) :
    Measure.map (iidGaussianRV k) iidGaussianMeasure = gaussianReal 0 1 := by
  rw [iidGaussianMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) k

/-- The coordinate samples `(iidGaussianRV k)_{k ≥ 0}` are mutually independent under
`iidGaussianMeasure`. -/
theorem iIndepFun_iidGaussianRV : iIndepFun iidGaussianRV iidGaussianMeasure := by
  rw [iidGaussianMeasure_def]
  exact ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (s : ℝ) ↦ s) fun _ ↦ measurable_id

/-- Concrete intended-domain witness theorem: on `EuclideanSpace ℝ (Fin 2)` with the explicit
counterexample objective `counterexampleObj`, oracle `counterexampleOracle`, standard normal law
`gaussianReal 0 1`, product space `(ℕ → ℝ, iidGaussianMeasure)`, and i.i.d. process `iidGaussianRV`,
all assumptions of the `p = 3` and general-`p` convergence theorems hold simultaneously while
mean-squared smoothness fails. -/
theorem counterexample_intendedDomain_sfom :
    (∀ x, (-1 : ℝ) ≤ counterexampleObj x) ∧
      IsMinOn counterexampleObj Set.univ (EuclideanSpace.single 0 Real.pi) ∧
      counterexampleGrad allOnesVec ≠ 0 ∧
      TauCeti.HasLipschitzGrad 1 counterexampleObj counterexampleGrad ∧
      (∀ p : ℕ, 2 ≤ p →
        ContDiff ℝ p counterexampleObj ∧
          Optimization.HasLipschitzIteratedFDeriv counterexampleObj p 1) ∧
      IsUnbiasedBoundedVar counterexampleOracle counterexampleGrad (gaussianReal 0 1)
        (Real.sqrt 2) ∧
      Measurable (Function.uncurry counterexampleOracle) ∧
      IsProbabilityMeasure (gaussianReal 0 1) ∧
      IsProbabilityMeasure iidGaussianMeasure ∧
      (∀ k, Measurable (iidGaussianRV k)) ∧
      (∀ k, Measure.map (iidGaussianRV k) iidGaussianMeasure = gaussianReal 0 1) ∧
      iIndepFun iidGaussianRV iidGaussianMeasure ∧
      ¬ ∃ L, IsMeanSquaredSmooth counterexampleOracle (gaussianReal 0 1) L :=
  ⟨counterexampleObj_ge_neg_one, counterexampleObj_isMinOn,
    counterexampleGrad_allOnesVec_ne_zero, counterexampleObj_hasLipschitzGrad,
    fun p _ ↦ ⟨counterexampleObj_contDiff p, counterexampleObj_hasLipschitzIteratedFDeriv p⟩,
    counterexampleOracle_isUnbiasedBoundedVar, measurable_uncurry_counterexampleOracle,
    inferInstance, inferInstance, measurable_iidGaussianRV, map_iidGaussianRV,
    iIndepFun_iidGaussianRV, not_isMeanSquaredSmooth_counterexampleOracle⟩

/-- Existential intended-domain joint non-vacuity witness certifying that all standing objective,
higher-order smoothness, unbiased bounded-variance oracle, measurability, and i.i.d. Gaussian
sampling hypotheses (together with failure of mean-squared smoothness) are jointly satisfiable on a
non-degenerate Hilbert space `EuclideanSpace ℝ (Fin 2)` with a non-stationary initial point. -/
theorem exists_intendedDomain_sfom_instance :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (G : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (ν : Measure ℝ) (μ : Measure (ℕ → ℝ)) (ξ : ℕ → (ℕ → ℝ) → ℝ),
      (∀ x, (-1 : ℝ) ≤ f x) ∧
      IsMinOn f Set.univ (EuclideanSpace.single 0 Real.pi) ∧
      gradf allOnesVec ≠ 0 ∧
      TauCeti.HasLipschitzGrad 1 f gradf ∧
      (∀ p : ℕ, 2 ≤ p → ContDiff ℝ p f ∧ Optimization.HasLipschitzIteratedFDeriv f p 1) ∧
      IsUnbiasedBoundedVar G gradf ν (Real.sqrt 2) ∧
      Measurable (Function.uncurry G) ∧
      IsProbabilityMeasure ν ∧
      IsProbabilityMeasure μ ∧
      (∀ k, Measurable (ξ k)) ∧
      (∀ k, Measure.map (ξ k) μ = ν) ∧
      iIndepFun ξ μ ∧
      ¬ ∃ L, IsMeanSquaredSmooth G ν L :=
  ⟨counterexampleObj, counterexampleGrad, counterexampleOracle, gaussianReal 0 1,
    iidGaussianMeasure, iidGaussianRV, counterexample_intendedDomain_sfom⟩

end IntendedDomainWitness

end Papers.arxiv_2412_14488
