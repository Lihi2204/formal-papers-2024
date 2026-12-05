module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Akherati, Xinmiao Zhang, "Efficient
   Homomorphically Encrypted Convolutional Neural Network Without Rotation", arXiv:2409.05205,
   https://arxiv.org/abs/2409.05205. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.LWE.Module
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2409_05205.ConvLayer
public import Papers.arxiv_2409_05205.FcLayer
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Security, Noise Variance Analysis, and Non-Vacuity Witnesses

This module formalizes Section III.D (`sec:security_analysis`, `main.tex:376-385`) of Sajjad
Akherati and Xinmiao Zhang, *Efficient Homomorphically Encrypted Convolutional Neural Network
Without Rotation* (`arXiv:2409.05205`), together with unconditional non-degenerate joint-hypothesis
witnesses for the Conv protocol, FC protocol, and noise-variance theorems.

## Main definitions

* `ckksTernaryMeasure`: the CKKS encryption randomness distribution over `{0, 1, -1}` with
  probabilities `1/2, 1/4, 1/4` (`main.tex:111`).
* `symmetricNoiseMeasure`: symmetric `±τ` distribution with mean `0` and variance `τ ^ 2`, used
  for concrete non-vacuity inhabitation of the noise-variance theorems.

## Main results

* `convInitServerPoly_eq_moduleLWE_sample`, `fcInitServerPoly_eq_moduleLWE_sample`,
  `ckksKeyGen_b_eq_moduleLWE_sample`: exact correspondence between the server initialization
  messages `p^(n) = a * \hat{f}^(n) + e_Δ^(n)`, `p = a * w + e_Δ`, the public key `b = -a * s + e`,
  and rank-1 `Cslib.Crypto.ModuleLWE.sample` (`main.tex:380`).
* `moduleLWE_advantage_scale_unit` and `serverInit_indistinguishable_of_decisionModuleLWE`:
  exact concrete advantage invariance under invertible scaling `Δ ∈ (ZMod Q)ˣ` and computational
  indistinguishability under `Cslib.Crypto.DecisionModuleLWEWith` (`main.tex:380`).
* `integral_id_ckksTernaryMeasure` and `variance_id_ckksTernaryMeasure`: mean `0` and variance
  `1 / 2` for the CKKS ternary distribution (`main.tex:111`).
* `variance_proposed_c1_noise_eq` and `variance_proposed_c1_noise_le`: exact variance identity
  `h * (N / 2) * Δ^2 * σ^2` and upper bound for `v(X) * s(X) * e_Δ(X)` (`main.tex:382`).
* `variance_original_rotation_noise_eq`, `variance_proposed_le_half_original`, and
  `variance_combined_r_noise_le`: variance `h * N * Δ^2 * σ^2` of the rotation-based decryption
  noise (at least twice the proposed `c_1` noise variance) and combined `c_0^r + c_1^r` variance
  bound (`main.tex:382-384`).
* `conv_protocol_nonvacuity_witness`, `fc_protocol_nonvacuity_witness`,
  `noise_variance_nonvacuity_witness`: unconditional non-degenerate joint witnesses.
-/

public section

namespace Papers.arxiv_2409_05205

open Cslib Cslib.Crypto MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix ProbabilityTheory

/-! ### Security Analysis via Rank-1 Module-LWE / Ring-LWE (`main.tex:380`) -/

section SecurityAnalysis

/-- The Conv server initialization polynomial `p^(n)(X) = \hat{f}^(n)(X) * a(X) + e_Δ^(n)(X)`
is a rank-1 `Cslib.Crypto.ModuleLWE.sample` over `ZMod Q [X] / (X^N + 1)` (`main.tex:380`). -/
theorem convInitServerPoly_eq_moduleLWE_sample {N Q : ℕ}
    (a fhat eDelta : Negacyclic (ZMod Q) N) :
    (convInitServerPoly a fhat eDelta).coeffs =
      ModuleLWE.sample
        (Matrix.of fun (_ _ : Fin 1) ↦ a.coeffs)
        (fun _ : Fin 1 ↦ fhat.coeffs)
        (fun _ : Fin 1 ↦ eDelta.coeffs) 0 := by
  have h := congrFun (ModuleLWE.ofCoeffs_comp_sample
    (Matrix.of fun (_ _ : Fin 1) ↦ a.coeffs)
    (fun _ : Fin 1 ↦ fhat.coeffs)
    (fun _ : Fin 1 ↦ eDelta.coeffs)) 0
  have hval := congrArg Negacyclic.coeffs h
  simp only [Function.comp_apply, Negacyclic.coeffs_ofCoeffs, Pi.add_apply, Matrix.mulVec,
    dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.map_apply, Matrix.of_apply, Negacyclic.ofCoeffs_coeffs] at hval
  rw [hval, convInitServerPoly_eq, mul_comm]

/-- The FC server initialization polynomial `p(X) = w(X) * a(X) + e_Δ(X)` is a rank-1
`Cslib.Crypto.ModuleLWE.sample` over `ZMod Q [X] / (X^N + 1)` (`main.tex:380`). -/
theorem fcInitServerPoly_eq_moduleLWE_sample {N Q : ℕ}
    (a w eDelta : Negacyclic (ZMod Q) N) :
    (fcInitServerPoly a w eDelta).coeffs =
      ModuleLWE.sample
        (Matrix.of fun (_ _ : Fin 1) ↦ a.coeffs)
        (fun _ : Fin 1 ↦ w.coeffs)
        (fun _ : Fin 1 ↦ eDelta.coeffs) 0 := by
  rw [fcInitServerPoly_eq, ← convInitServerPoly_eq]
  exact convInitServerPoly_eq_moduleLWE_sample a w eDelta

/-- The CKKS public-key component `b(X) = -a(X) * s(X) + e(X)` is a rank-1
`Cslib.Crypto.ModuleLWE.sample` with secret `-s(X)` and error `e(X)` (`main.tex:107, 380`). -/
theorem ckksKeyGen_b_eq_moduleLWE_sample {N Q : ℕ}
    (s a e : Negacyclic (ZMod Q) N) :
    (ckksKeyGen s a e).b.coeffs =
      ModuleLWE.sample
        (Matrix.of fun (_ _ : Fin 1) ↦ a.coeffs)
        (fun _ : Fin 1 ↦ (-s).coeffs)
        (fun _ : Fin 1 ↦ e.coeffs) 0 := by
  have h := convInitServerPoly_eq_moduleLWE_sample a (-s) e
  rw [← h, convInitServerPoly_eq, ckksKeyGen_b]
  congr 1
  ring

/-- Coefficientwise scalar multiplication on polynomial vectors over `ZMod q`. -/
def scalePolyVec {r n q : ℕ} (c : ZMod q) (x : Fin r → Fin n → ZMod q) :
    Fin r → Fin n → ZMod q :=
  fun j i ↦ c * x j i

/-- Scaling both the secret and error by `c` scales the `ModuleLWE.sample` by `c`
(`main.tex:380`). -/
theorem moduleLWE_sample_scale {m d n q : ℕ} (c : ZMod q)
    (A : Matrix (Fin m) (Fin d) (Fin n → ZMod q))
    (s : Fin d → Fin n → ZMod q) (e : Fin m → Fin n → ZMod q) :
    ModuleLWE.sample A (scalePolyVec c s) (scalePolyVec c e) =
      scalePolyVec c (ModuleLWE.sample A s e) := by
  funext j
  have h1 := congrFun (ModuleLWE.ofCoeffs_comp_sample A (scalePolyVec c s) (scalePolyVec c e)) j
  have h2 := congrFun (ModuleLWE.ofCoeffs_comp_sample A s e) j
  have hscale_s : (Negacyclic.ofCoeffs ∘ scalePolyVec c s) =
      fun l ↦ c • Negacyclic.ofCoeffs (s l) := by
    funext l; ext i; simp [scalePolyVec]
  have hscale_e : Negacyclic.ofCoeffs (scalePolyVec c e j) = c • Negacyclic.ofCoeffs (e j) := by
    ext i; simp [scalePolyVec]
  have hmul : (A.map Negacyclic.ofCoeffs *ᵥ (Negacyclic.ofCoeffs ∘ scalePolyVec c s)) j =
      c • (A.map Negacyclic.ofCoeffs *ᵥ (Negacyclic.ofCoeffs ∘ s)) j := by
    rw [hscale_s]
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Finset.smul_sum, mul_smul_comm]
  have heq : Negacyclic.ofCoeffs (ModuleLWE.sample A (scalePolyVec c s) (scalePolyVec c e) j) =
      c • Negacyclic.ofCoeffs (ModuleLWE.sample A s e j) := by
    simp only [Function.comp_apply, Pi.add_apply] at h1 h2
    rw [h1, h2, hmul, hscale_e, smul_add]
  have hcoeffs := congrArg Negacyclic.coeffs heq
  funext i
  simpa [scalePolyVec, Pi.smul_apply, smul_eq_mul] using congrFun hcoeffs i

private def scalePolyVecEquiv {r n q : ℕ} (u : (ZMod q)ˣ) :
    (Fin r → Fin n → ZMod q) ≃ (Fin r → Fin n → ZMod q) where
  toFun := scalePolyVec (u : ZMod q)
  invFun := scalePolyVec (u⁻¹ : ZMod q)
  left_inv x := by
    funext j i
    simp [scalePolyVec, ← mul_assoc]
  right_inv x := by
    funext j i
    simp [scalePolyVec, ← mul_assoc]

/-- **Scaled-Secret RLWE / Module-LWE Security Equivalence (`main.tex:380`)**:
when the scaling factor `u : (ZMod q)ˣ` is invertible modulo `q`, scaling both the secret
(filter weights `Δ * F`) and the error (`e_Δ` of standard deviation `Δ * σ`) by `u` preserves
the exact concrete Module-LWE distinguishing advantage for every distinguisher `D` (via the
bijective post-processing `b ↦ u • b`). -/
theorem moduleLWE_advantage_scale_unit {m d n q : ℕ} [NeZero q] (u : (ZMod q)ˣ)
    (secretLaw : PMF (Fin d → Fin n → ZMod q))
    (errorLaw : PMF (Fin m → Fin n → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool) :
    ModuleLWE.advantage
        (secretLaw.map (scalePolyVec (u : ZMod q)))
        (errorLaw.map (scalePolyVec (u : ZMod q))) D =
      ModuleLWE.advantage secretLaw errorLaw
        (fun A b ↦ D A (scalePolyVec (u : ZMod q) b)) := by
  have hreal :
      ModuleLWE.realGame
          (secretLaw.map (scalePolyVec (u : ZMod q)))
          (errorLaw.map (scalePolyVec (u : ZMod q))) D =
        ModuleLWE.realGame secretLaw errorLaw
          (fun A b ↦ D A (scalePolyVec (u : ZMod q) b)) := by
    change (secretLaw.map (scalePolyVec (u : ZMod q))).bind (fun s ↦
      (errorLaw.map (scalePolyVec (u : ZMod q))).bind (fun e ↦
        ProbComp.eval (ModuleLWE.realExperiment s e D))) =
      secretLaw.bind (fun s ↦ errorLaw.bind (fun e ↦
        ProbComp.eval (ModuleLWE.realExperiment s e (fun A b ↦ D A (scalePolyVec (u : ZMod q) b)))))
    simp only [ModuleLWE.eval_realExperiment, PMF.bind_map, Function.comp_def,
      moduleLWE_sample_scale]
  have hrand :
      ModuleLWE.randomGame D =
        ModuleLWE.randomGame (fun A b ↦ D A (scalePolyVec (u : ZMod q) b)) := by
    simp only [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment]
    refine congrArg (PMF.bind _) (funext fun A ↦ ?_)
    have hunif :
        (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).map
            (scalePolyVecEquiv u) =
          Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q) :=
      Cslib.Probability.PMF.uniformOfFintype_map_equiv (scalePolyVecEquiv u)
    conv_lhs => rw [← hunif]
    rw [PMF.bind_map]
    rfl
  simp only [ModuleLWE.advantage, hreal, hrand]

/-- Under the rank-1 `Cslib.Crypto.DecisionModuleLWEWith` assumption for the filter and scaled
error laws, the server's initialization messages `(a, p)` are computationally indistinguishable
from uniform pairs over `R_Q^2` (`main.tex:380`). -/
theorem serverInit_indistinguishable_of_decisionModuleLWE
    (n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (filterLaw : (κ : ℕ) → PMF (Fin 1 → Fin (n κ) → ZMod (q κ)))
    (errorLaw : (κ : ℕ) → PMF (Fin 1 → Fin (n κ) → ZMod (q κ)))
    (hMLWE : DecisionModuleLWEWith (fun _ ↦ 1) (fun _ ↦ 1) n q filterLaw errorLaw) :
    ComputationallyIndistinguishable
      (ModuleLWE.realEnsemble (fun _ ↦ 1) (fun _ ↦ 1) n q filterLaw errorLaw)
      (ModuleLWE.uniformEnsemble (fun _ ↦ 1) (fun _ ↦ 1) n q) :=
  hMLWE.encoded

end SecurityAnalysis

/-! ### Noise Variance Analysis (Section III.D, `main.tex:382-384`) -/

section NoiseVariance

private def swapFin {N : ℕ} (k j : Fin N) : Fin N :=
  if h : j.val ≤ k.val then ⟨k.val - j.val, by omega⟩ else ⟨N + k.val - j.val, by omega⟩

private theorem swapFin_val {N : ℕ} (k j : Fin N) :
    (swapFin k j).val = if j.val ≤ k.val then k.val - j.val else N + k.val - j.val := by
  unfold swapFin
  split_ifs <;> rfl

private theorem swapFin_involutive {N : ℕ} (k : Fin N) : Function.Involutive (swapFin k) := by
  intro j
  ext
  rw [swapFin_val, swapFin_val]
  split_ifs <;> omega

private def swapFinEquiv {N : ℕ} (k : Fin N) : Fin N ≃ Fin N where
  toFun := swapFin k
  invFun := swapFin k
  left_inv := swapFin_involutive k
  right_inv := swapFin_involutive k

/-- Every row of `rotMatrix a` is a signed permutation of `a`, so its squared Euclidean norm
equals `∑ j, (a j) ^ 2`. -/
theorem sum_sq_rotMatrix_row {N : ℕ} (a : Fin N → ℝ) (k : Fin N) :
    ∑ j : Fin N, (rotMatrix a k j) ^ 2 = ∑ j : Fin N, (a j) ^ 2 := by
  calc ∑ j : Fin N, (rotMatrix a k j) ^ 2
      = ∑ j : Fin N, (a (swapFin k j)) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [rotMatrix, Matrix.of_apply, swapFin]
        split_ifs <;> simp
    _ = ∑ j : Fin N, (a j) ^ 2 := (swapFinEquiv k).sum_comp fun j ↦ (a j) ^ 2

/-- The CKKS encryption randomness distribution on `ℝ` supported on `{0, 1, -1}` with
probabilities `1/2, 1/4, 1/4` (`main.tex:111`). -/
noncomputable def ckksTernaryMeasure : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 4) • Measure.dirac 1 +
    ENNReal.ofReal (1 / 4) • Measure.dirac (-1)

/-- `ckksTernaryMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_ckksTernaryMeasure : IsProbabilityMeasure ckksTernaryMeasure := by
  constructor
  simp only [ckksTernaryMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Integration against `ckksTernaryMeasure` evaluates to
`(1 / 2) * f 0 + (1 / 4) * f 1 + (1 / 4) * f (-1)`. -/
theorem integral_ckksTernaryMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂ckksTernaryMeasure = (1 / 2) * f 0 + (1 / 4) * f 1 + (1 / 4) * f (-1) := by
  have h1 : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h3 : Integrable f (ENNReal.ofReal (1 / 4) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  simp only [ckksTernaryMeasure]
  rw [integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  simp only [smul_eq_mul]

/-- The CKKS ternary distribution has mean `0` (`main.tex:111`). -/
theorem integral_id_ckksTernaryMeasure : ∫ x, x ∂ckksTernaryMeasure = 0 := by
  rw [integral_ckksTernaryMeasure]
  norm_num

/-- The CKKS ternary distribution has variance `1 / 2` (`main.tex:111, 382`). -/
theorem variance_id_ckksTernaryMeasure : Var[id; ckksTernaryMeasure] = 1 / 2 := by
  have : IsProbabilityMeasure ckksTernaryMeasure := isProbabilityMeasure_ckksTernaryMeasure
  rw [variance_of_integral_eq_zero measurable_id.aemeasurable integral_id_ckksTernaryMeasure]
  change ∫ x, x ^ 2 ∂ckksTernaryMeasure = 1 / 2
  rw [integral_ckksTernaryMeasure]
  norm_num

/-- Symmetric `±τ` distribution on `ℝ` with probabilities `1/2, 1/2` (mean `0`, variance `τ^2`). -/
noncomputable def symmetricNoiseMeasure (τ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac τ + ENNReal.ofReal (1 / 2) • Measure.dirac (-τ)

/-- `symmetricNoiseMeasure τ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_symmetricNoiseMeasure (τ : ℝ) :
    IsProbabilityMeasure (symmetricNoiseMeasure τ) := by
  constructor
  simp only [symmetricNoiseMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Integration against `symmetricNoiseMeasure τ` evaluates to `(1/2)*f(τ) + (1/2)*f(-τ)`. -/
theorem integral_symmetricNoiseMeasure (τ : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂symmetricNoiseMeasure τ = (1 / 2) * f τ + (1 / 2) * f (-τ) := by
  have h1 : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac τ) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 / 2) • Measure.dirac (-τ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  simp only [symmetricNoiseMeasure]
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num)]
  simp only [smul_eq_mul]

/-- `symmetricNoiseMeasure τ` has mean `0`. -/
theorem integral_id_symmetricNoiseMeasure (τ : ℝ) : ∫ x, x ∂symmetricNoiseMeasure τ = 0 := by
  rw [integral_symmetricNoiseMeasure]
  ring

/-- `symmetricNoiseMeasure τ` has variance `τ ^ 2`. -/
theorem variance_id_symmetricNoiseMeasure (τ : ℝ) :
    Var[id; symmetricNoiseMeasure τ] = τ ^ 2 := by
  have : IsProbabilityMeasure (symmetricNoiseMeasure τ) :=
    isProbabilityMeasure_symmetricNoiseMeasure τ
  rw [variance_of_integral_eq_zero measurable_id.aemeasurable
    (integral_id_symmetricNoiseMeasure τ)]
  change ∫ x, x ^ 2 ∂symmetricNoiseMeasure τ = τ ^ 2
  rw [integral_symmetricNoiseMeasure]
  ring

/-- Exact coefficient variance of multiplying a deterministic polynomial `u` by a random
polynomial `e` with pairwise-uncorrelated `MemLp 2` coefficients. -/
theorem variance_negacyclicMul_fixed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (u : Negacyclic ℝ N) (e : Ω → Negacyclic ℝ N)
    (he_mem : ∀ j : Fin N, MemLp (fun ω ↦ (e ω).coeffs j) 2 μ)
    (he_uncorr : ∀ i j : Fin N, i ≠ j →
      cov[fun ω ↦ (e ω).coeffs i, fun ω ↦ (e ω).coeffs j; μ] = 0)
    (k : Fin N) :
    Var[fun ω ↦ (u * e ω).coeffs k; μ] =
      ∑ j : Fin N, (rotMatrix u.coeffs k j) ^ 2 * Var[fun ω ↦ (e ω).coeffs j; μ] := by
  have hfun : (fun ω ↦ (u * e ω).coeffs k) =
      ∑ j : Fin N, (fun ω ↦ rotMatrix u.coeffs k j * (e ω).coeffs j) := by
    funext ω
    rw [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct, Finset.sum_apply]
  rw [hfun, variance_sum (fun j ↦ (he_mem j).const_mul (rotMatrix u.coeffs k j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [covariance_self ((he_mem i).const_mul (rotMatrix u.coeffs k i)).aemeasurable,
      variance_const_mul]
  · intro j _ hij
    rw [covariance_const_mul_left, covariance_const_mul_right, he_uncorr i j hij.symm,
      mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- When all coefficients of `e` have equal variance `τ`, every coefficient of `u * e` has
variance `(∑ j, u_j^2) * τ`. -/
theorem variance_negacyclicMul_fixed_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (u : Negacyclic ℝ N) (e : Ω → Negacyclic ℝ N) (τ : ℝ)
    (he_mem : ∀ j : Fin N, MemLp (fun ω ↦ (e ω).coeffs j) 2 μ)
    (he_uncorr : ∀ i j : Fin N, i ≠ j →
      cov[fun ω ↦ (e ω).coeffs i, fun ω ↦ (e ω).coeffs j; μ] = 0)
    (he_var : ∀ j : Fin N, Var[fun ω ↦ (e ω).coeffs j; μ] = τ)
    (k : Fin N) :
    Var[fun ω ↦ (u * e ω).coeffs k; μ] = (∑ j : Fin N, (u.coeffs j) ^ 2) * τ := by
  rw [variance_negacyclicMul_fixed u e he_mem he_uncorr k]
  simp_rw [he_var]
  rw [← Finset.sum_mul, sum_sq_rotMatrix_row]

/-- When all coefficients of `e` have variance at most `τ`, every coefficient of `u * e` has
variance at most `(∑ j, u_j^2) * τ`. -/
theorem variance_negacyclicMul_fixed_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (u : Negacyclic ℝ N) (e : Ω → Negacyclic ℝ N) (τ : ℝ)
    (he_mem : ∀ j : Fin N, MemLp (fun ω ↦ (e ω).coeffs j) 2 μ)
    (he_uncorr : ∀ i j : Fin N, i ≠ j →
      cov[fun ω ↦ (e ω).coeffs i, fun ω ↦ (e ω).coeffs j; μ] = 0)
    (he_var : ∀ j : Fin N, Var[fun ω ↦ (e ω).coeffs j; μ] ≤ τ)
    (k : Fin N) :
    Var[fun ω ↦ (u * e ω).coeffs k; μ] ≤ (∑ j : Fin N, (u.coeffs j) ^ 2) * τ := by
  rw [variance_negacyclicMul_fixed u e he_mem he_uncorr k, ← sum_sq_rotMatrix_row u.coeffs k,
    Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (he_var j) (sq_nonneg _)

/-- **Original Rotation-Based Decryption Noise Variance (`main.tex:384`)**:
when the rotation error polynomial `e_rot` has pairwise-uncorrelated `MemLp 2` coefficients of
variance `N * Δ^2 * σ^2` and the secret key `s` has squared norm `∑ s_j^2 = h`, every coefficient
of `s * e_rot` has variance `h * N * Δ^2 * σ^2`. -/
theorem variance_original_rotation_noise_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (h : ℝ) (Δ σ : ℝ)
    (s : Negacyclic ℝ N) (eRot : Ω → Negacyclic ℝ N)
    (hs_norm : ∑ j : Fin N, (s.coeffs j) ^ 2 = h)
    (he_mem : ∀ j : Fin N, MemLp (fun ω ↦ (eRot ω).coeffs j) 2 μ)
    (he_uncorr : ∀ i j : Fin N, i ≠ j →
      cov[fun ω ↦ (eRot ω).coeffs i, fun ω ↦ (eRot ω).coeffs j; μ] = 0)
    (he_var : ∀ j : Fin N, Var[fun ω ↦ (eRot ω).coeffs j; μ] = (N : ℝ) * Δ ^ 2 * σ ^ 2)
    (k : Fin N) :
    Var[fun ω ↦ (s * eRot ω).coeffs k; μ] = h * (N : ℝ) * Δ ^ 2 * σ ^ 2 := by
  rw [variance_negacyclicMul_fixed_eq s eRot ((N : ℝ) * Δ ^ 2 * σ ^ 2) he_mem he_uncorr he_var k,
    hs_norm]
  ring

private theorem integral_mul_eq_zero_of_cov_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hXm : ∫ ω, X ω ∂μ = 0) (hYm : ∫ ω, Y ω ∂μ = 0)
    (hcov : cov[X, Y; μ] = 0) :
    ∫ ω, X ω * Y ω ∂μ = 0 := by
  rw [covariance_eq_sub hX hY, hXm, hYm, mul_zero, sub_zero] at hcov
  exact hcov

private theorem memLp_rotMatrix_mul_fixed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (s : Negacyclic ℝ N) (v : Ω → Negacyclic ℝ N)
    (hv_mem : ∀ j : Fin N, MemLp (fun ω ↦ (v ω).coeffs j) 2 μ)
    (k j : Fin N) :
    MemLp (fun ω ↦ rotMatrix (v ω * s).coeffs k j) 2 μ := by
  have hrot : (fun ω ↦ rotMatrix (v ω * s).coeffs k j) = fun ω ↦
      if h : j.val ≤ k.val then
        ∑ m : Fin N, rotMatrix s.coeffs ⟨k.val - j.val, by omega⟩ m * (v ω).coeffs m
      else
        -(∑ m : Fin N, rotMatrix s.coeffs ⟨N + k.val - j.val, by omega⟩ m * (v ω).coeffs m) := by
    funext ω
    rw [mul_comm (v ω) s, Negacyclic.coeffs_mul, negacyclicMul]
    simp only [rotMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct]
  rw [hrot]
  by_cases hjk : j.val ≤ k.val
  · simp only [dite_eq_left hjk]
    exact memLp_finsetSum Finset.univ fun m _ ↦ (hv_mem m).const_mul _
  · simp only [dite_eq_right hjk]
    exact (memLp_finsetSum Finset.univ fun m _ ↦ (hv_mem m).const_mul _).neg

/-- Core second-moment identity for the proposed `c_1` noise term `v(X) * s(X) * e_Δ(X)`:
`Var[(v * s * e_Δ)_k] = ∑ j, (∫ (rotMatrix (v * s) k j)^2) * Var[(e_Δ)_j]`. -/
private theorem variance_triple_prod_eq_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (s : Negacyclic ℝ N)
    (v eDelta : Ω → Negacyclic ℝ N)
    (hv_mem : ∀ j : Fin N, MemLp (fun ω ↦ (v ω).coeffs j) 2 μ)
    (he_mem : ∀ j : Fin N, MemLp (fun ω ↦ (eDelta ω).coeffs j) 2 μ)
    (he_mean : ∀ j : Fin N, ∫ ω, (eDelta ω).coeffs j ∂μ = 0)
    (he_uncorr : ∀ i j : Fin N, i ≠ j →
      cov[fun ω ↦ (eDelta ω).coeffs i, fun ω ↦ (eDelta ω).coeffs j; μ] = 0)
    (h_indep : IndepFun (fun ω ↦ (v ω).coeffs) (fun ω ↦ (eDelta ω).coeffs) μ)
    (k : Fin N) :
    Var[fun ω ↦ (v ω * s * eDelta ω).coeffs k; μ] =
      ∑ j : Fin N,
        (∫ ω, (rotMatrix (v ω * s).coeffs k j) ^ 2 ∂μ) *
          Var[fun ω ↦ (eDelta ω).coeffs j; μ] := by
  let U : Fin N → Ω → ℝ := fun j ω ↦ rotMatrix (v ω * s).coeffs k j
  let E : Fin N → Ω → ℝ := fun j ω ↦ (eDelta ω).coeffs j
  have hU_lin : ∀ j : Fin N,
      U j = fun ω ↦ rotMatrix (negacyclicMul s.coeffs (v ω).coeffs) k j := by
    intro j; funext ω; simp only [U, Negacyclic.coeffs_mul, negacyclicMul_comm]
  let φU : Fin N → (Fin N → ℝ) → ℝ := fun j x ↦ rotMatrix (negacyclicMul s.coeffs x) k j
  have hφU_meas : ∀ j : Fin N, Measurable (φU j) := by
    intro j
    have hcont : Continuous (φU j) := by
      simp only [φU, rotMatrix, Matrix.of_apply, negacyclicMul, Matrix.mulVec, dotProduct]
      split_ifs <;> fun_prop
    exact hcont.measurable
  have hφE_meas : ∀ j : Fin N, Measurable (fun y : Fin N → ℝ ↦ y j) := fun j ↦
    measurable_pi_apply j
  have hU_eq : ∀ j : Fin N, U j = φU j ∘ (fun ω ↦ (v ω).coeffs) := by
    intro j; funext ω; exact congrFun (hU_lin j) ω
  have hE_eq : ∀ j : Fin N, E j = (fun y : Fin N → ℝ ↦ y j) ∘ (fun ω ↦ (eDelta ω).coeffs) := by
    intro j; rfl
  have hU_mem : ∀ j : Fin N, MemLp (U j) 2 μ := fun j ↦ memLp_rotMatrix_mul_fixed s v hv_mem k j
  have hInd_UE : ∀ j : Fin N, IndepFun (U j) (E j) μ := fun j ↦ by
    rw [hU_eq j, hE_eq j]
    exact h_indep.comp (hφU_meas j) (hφE_meas j)
  have hInd_prod : ∀ i j : Fin N,
      IndepFun (fun ω ↦ U i ω * U j ω) (fun ω ↦ E i ω * E j ω) μ := fun i j ↦ by
    have h1 : (fun ω ↦ U i ω * U j ω) = (fun x ↦ φU i x * φU j x) ∘ (fun ω ↦ (v ω).coeffs) := by
      funext ω; simp [hU_eq]
    have h2 : (fun ω ↦ E i ω * E j ω) = (fun y : Fin N → ℝ ↦ y i * y j) ∘
        (fun ω ↦ (eDelta ω).coeffs) := by
      funext ω; rfl
    rw [h1, h2]
    exact h_indep.comp ((hφU_meas i).mul (hφU_meas j)) ((hφE_meas i).mul (hφE_meas j))
  have hX_eq : ∀ ω, (v ω * s * eDelta ω).coeffs k = ∑ j : Fin N, U j ω * E j ω := by
    intro ω
    rw [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  have hUE_int : ∀ j : Fin N, Integrable (fun ω ↦ U j ω * E j ω) μ := fun j ↦
    (hInd_UE j).integrable_mul ((hU_mem j).integrable one_le_two)
      ((he_mem j).integrable one_le_two)
  have hX_mean : ∫ ω, (v ω * s * eDelta ω).coeffs k ∂μ = 0 := by
    simp_rw [hX_eq]
    rw [integral_finsetSum _ fun j _ ↦ hUE_int j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [(hInd_UE j).integral_fun_mul_eq_mul_integral (hU_mem j).aestronglyMeasurable
      (he_mem j).aestronglyMeasurable, he_mean j, mul_zero]
  have hX_meas : AEMeasurable (fun ω ↦ (v ω * s * eDelta ω).coeffs k) μ := by
    simp_rw [hX_eq]
    exact Finset.aemeasurable_fun_sum _ fun j _ ↦ (hUE_int j).aemeasurable
  rw [variance_of_integral_eq_zero hX_meas hX_mean]
  have hsq : ∀ ω, (v ω * s * eDelta ω).coeffs k ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, (U i ω * U j ω) * (E i ω * E j ω) := by
    intro ω
    rw [hX_eq ω, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm_int : ∀ i j : Fin N,
      Integrable (fun ω ↦ (U i ω * U j ω) * (E i ω * E j ω)) μ := fun i j ↦
    (hInd_prod i j).integrable_mul ((hU_mem i).integrable_mul (hU_mem j))
      ((he_mem i).integrable_mul (he_mem j))
  simp_rw [hsq]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hterm_int i j]
  rw [Finset.sum_eq_single i]
  · rw [(hInd_prod i i).integral_fun_mul_eq_mul_integral
      ((hU_mem i).aestronglyMeasurable.mul (hU_mem i).aestronglyMeasurable)
      ((he_mem i).aestronglyMeasurable.mul (he_mem i).aestronglyMeasurable)]
    have hE_var : ∫ ω, E i ω * E i ω ∂μ = Var[E i; μ] := by
      rw [variance_of_integral_eq_zero (he_mem i).aemeasurable (he_mean i)]
      simp_rw [sq]
      rfl
    rw [hE_var]
    simp_rw [sq]
    rfl
  · intro j _ hij
    rw [(hInd_prod i j).integral_fun_mul_eq_mul_integral
      ((hU_mem i).aestronglyMeasurable.mul (hU_mem j).aestronglyMeasurable)
      ((he_mem i).aestronglyMeasurable.mul (he_mem j).aestronglyMeasurable)]
    rw [integral_mul_eq_zero_of_cov_zero (he_mem i) (he_mem j) (he_mean i) (he_mean j)
      (he_uncorr i j hij.symm), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Helper identity expressing the sum of expected squared row entries of `rotMatrix (v * s)`
as the sum of coordinate variances of `s * v`. -/
private theorem sum_integral_sq_rotMatrix_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (s : Negacyclic ℝ N) (v : Ω → Negacyclic ℝ N)
    (hv_mem : ∀ j : Fin N, MemLp (fun ω ↦ (v ω).coeffs j) 2 μ)
    (hv_mean : ∀ j : Fin N, ∫ ω, (v ω).coeffs j ∂μ = 0)
    (k : Fin N) :
    (∑ j : Fin N, ∫ ω, (rotMatrix (v ω * s).coeffs k j) ^ 2 ∂μ) =
      ∑ m : Fin N, Var[fun ω ↦ (s * v ω).coeffs m; μ] := by
  have hrot_int : ∀ j : Fin N,
      Integrable (fun ω ↦ (rotMatrix (v ω * s).coeffs k j) ^ 2) μ := fun j ↦
    (memLp_rotMatrix_mul_fixed s v hv_mem k j).integrable_sq
  have hvs_int : ∀ m : Fin N, Integrable (fun ω ↦ ((v ω * s).coeffs m) ^ 2) μ := by
    intro m
    have hmem : MemLp (fun ω ↦ (v ω * s).coeffs m) 2 μ := by
      have h1 : (fun ω ↦ (v ω * s).coeffs m) =
          fun ω ↦ ∑ j : Fin N, rotMatrix s.coeffs m j * (v ω).coeffs j := by
        funext ω
        rw [mul_comm (v ω) s, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
      rw [h1]
      exact memLp_finsetSum Finset.univ fun j _ ↦ (hv_mem j).const_mul _
    exact hmem.integrable_sq
  rw [← integral_finsetSum _ fun j _ ↦ hrot_int j]
  simp_rw [sum_sq_rotMatrix_row]
  rw [integral_finsetSum _ fun m _ ↦ hvs_int m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : (fun ω ↦ (s * v ω).coeffs m) =
      fun ω ↦ ∑ j : Fin N, rotMatrix s.coeffs m j * (v ω).coeffs j := by
    funext ω
    rw [Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct]
  have hmean_m : ∫ ω, (s * v ω).coeffs m ∂μ = 0 := by
    rw [h1, integral_finsetSum _ fun j _ ↦ ((hv_mem j).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, hv_mean j, mul_zero]
  have hmeas_m : AEMeasurable (fun ω ↦ (s * v ω).coeffs m) μ := by
    rw [h1]
    exact Finset.aemeasurable_fun_sum _ fun j _ ↦ ((hv_mem j).const_mul _).aemeasurable
  have hcomm : (fun ω ↦ ((v ω * s).coeffs m) ^ 2) = fun ω ↦ ((s * v ω).coeffs m) ^ 2 := by
    funext ω; rw [mul_comm]
  rw [hcomm, variance_of_integral_eq_zero hmeas_m hmean_m]

/-- **Exact Proposed `c_1` Noise Variance (`main.tex:382`)**:
for a secret key `s` with `∑ s_j^2 = h`, independent zero-mean uncorrelated encryption polynomial
`v` with coordinate variances `1 / 2` (matching `ckksTernaryMeasure`), and zero-mean uncorrelated
server error `e_Δ` with coordinate variances `Δ^2 * σ^2`, every coefficient of
`v(X) * s(X) * e_Δ(X)` has exact variance `h * (N / 2) * Δ^2 * σ^2`. -/
theorem variance_proposed_c1_noise_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (h Δ σ : ℝ)
    (s : Negacyclic ℝ N) (v eDelta : Ω → Negacyclic ℝ N)
    (hs_norm : ∑ j : Fin N, (s.coeffs j) ^ 2 = h)
    (hv_mem : ∀ j : Fin N, MemLp (fun ω ↦ (v ω).coeffs j) 2 μ)
    (hv_mean : ∀ j : Fin N, ∫ ω, (v ω).coeffs j ∂μ = 0)
    (hv_uncorr : ∀ i j : Fin N, i ≠ j →
      cov[fun ω ↦ (v ω).coeffs i, fun ω ↦ (v ω).coeffs j; μ] = 0)
    (hv_var : ∀ j : Fin N, Var[fun ω ↦ (v ω).coeffs j; μ] = 1 / 2)
    (he_mem : ∀ j : Fin N, MemLp (fun ω ↦ (eDelta ω).coeffs j) 2 μ)
    (he_mean : ∀ j : Fin N, ∫ ω, (eDelta ω).coeffs j ∂μ = 0)
    (he_uncorr : ∀ i j : Fin N, i ≠ j →
      cov[fun ω ↦ (eDelta ω).coeffs i, fun ω ↦ (eDelta ω).coeffs j; μ] = 0)
    (he_var : ∀ j : Fin N, Var[fun ω ↦ (eDelta ω).coeffs j; μ] = Δ ^ 2 * σ ^ 2)
    (h_indep : IndepFun (fun ω ↦ (v ω).coeffs) (fun ω ↦ (eDelta ω).coeffs) μ)
    (k : Fin N) :
    Var[fun ω ↦ (v ω * s * eDelta ω).coeffs k; μ] = h * ((N : ℝ) / 2) * Δ ^ 2 * σ ^ 2 := by
  rw [variance_triple_prod_eq_sum s v eDelta hv_mem he_mem he_mean he_uncorr h_indep k]
  simp_rw [he_var, ← Finset.sum_mul]
  rw [sum_integral_sq_rotMatrix_mul s v hv_mem hv_mean k]
  have hterm : ∀ m : Fin N, Var[fun ω ↦ (s * v ω).coeffs m; μ] = h * (1 / 2) := fun m ↦ by
    rw [variance_negacyclicMul_fixed_eq s v (1 / 2) hv_mem hv_uncorr hv_var m, hs_norm]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Proposed `c_1` Noise Variance Upper Bound (`main.tex:382`)**:
for `∑ s_j^2 ≤ h`, coordinate variances `Var[v_j] ≤ 1/2`, and `Var[e_{Δ, j}] ≤ Δ^2 * σ^2`,
every coefficient of `v(X) * s(X) * e_Δ(X)` has variance at most `h * (N / 2) * Δ^2 * σ^2`. -/
theorem variance_proposed_c1_noise_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (h Δ σ : ℝ)
    (s : Negacyclic ℝ N) (v eDelta : Ω → Negacyclic ℝ N)
    (hs_norm : ∑ j : Fin N, (s.coeffs j) ^ 2 ≤ h)
    (hv_mem : ∀ j : Fin N, MemLp (fun ω ↦ (v ω).coeffs j) 2 μ)
    (hv_mean : ∀ j : Fin N, ∫ ω, (v ω).coeffs j ∂μ = 0)
    (hv_uncorr : ∀ i j : Fin N, i ≠ j →
      cov[fun ω ↦ (v ω).coeffs i, fun ω ↦ (v ω).coeffs j; μ] = 0)
    (hv_var : ∀ j : Fin N, Var[fun ω ↦ (v ω).coeffs j; μ] ≤ 1 / 2)
    (he_mem : ∀ j : Fin N, MemLp (fun ω ↦ (eDelta ω).coeffs j) 2 μ)
    (he_mean : ∀ j : Fin N, ∫ ω, (eDelta ω).coeffs j ∂μ = 0)
    (he_uncorr : ∀ i j : Fin N, i ≠ j →
      cov[fun ω ↦ (eDelta ω).coeffs i, fun ω ↦ (eDelta ω).coeffs j; μ] = 0)
    (he_var : ∀ j : Fin N, Var[fun ω ↦ (eDelta ω).coeffs j; μ] ≤ Δ ^ 2 * σ ^ 2)
    (h_indep : IndepFun (fun ω ↦ (v ω).coeffs) (fun ω ↦ (eDelta ω).coeffs) μ)
    (k : Fin N) :
    Var[fun ω ↦ (v ω * s * eDelta ω).coeffs k; μ] ≤ h * ((N : ℝ) / 2) * Δ ^ 2 * σ ^ 2 := by
  rw [variance_triple_prod_eq_sum s v eDelta hv_mem he_mem he_mean he_uncorr h_indep k]
  have hstep1 :
      (∑ j : Fin N,
          (∫ ω, (rotMatrix (v ω * s).coeffs k j) ^ 2 ∂μ) * Var[fun ω ↦ (eDelta ω).coeffs j; μ]) ≤
        (∑ j : Fin N, ∫ ω, (rotMatrix (v ω * s).coeffs k j) ^ 2 ∂μ) * (Δ ^ 2 * σ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (he_var j) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hstep2 :
      (∑ j : Fin N, ∫ ω, (rotMatrix (v ω * s).coeffs k j) ^ 2 ∂μ) ≤ h * ((N : ℝ) / 2) := by
    rw [sum_integral_sq_rotMatrix_mul s v hv_mem hv_mean k]
    have hterm : ∀ m : Fin N, Var[fun ω ↦ (s * v ω).coeffs m; μ] ≤ h * (1 / 2) := fun m ↦
      calc Var[fun ω ↦ (s * v ω).coeffs m; μ]
          ≤ (∑ j : Fin N, (s.coeffs j) ^ 2) * (1 / 2) :=
            variance_negacyclicMul_fixed_le s v (1 / 2) hv_mem hv_uncorr hv_var m
        _ ≤ h * (1 / 2) := mul_le_mul_of_nonneg_right hs_norm (by norm_num)
    calc (∑ m : Fin N, Var[fun ω ↦ (s * v ω).coeffs m; μ])
        ≤ ∑ _m : Fin N, h * (1 / 2) := Finset.sum_le_sum fun m _ ↦ hterm m
      _ = h * ((N : ℝ) / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  calc (∑ j : Fin N,
          (∫ ω, (rotMatrix (v ω * s).coeffs k j) ^ 2 ∂μ) * Var[fun ω ↦ (eDelta ω).coeffs j; μ])
      ≤ (∑ j : Fin N, ∫ ω, (rotMatrix (v ω * s).coeffs k j) ^ 2 ∂μ) * (Δ ^ 2 * σ ^ 2) := hstep1
    _ ≤ (h * ((N : ℝ) / 2)) * (Δ ^ 2 * σ ^ 2) :=
      mul_le_mul_of_nonneg_right hstep2 (by positivity)
    _ = h * ((N : ℝ) / 2) * Δ ^ 2 * σ ^ 2 := by ring

/-- **Factor-of-2 Noise Variance Reduction vs. Rotation-Based Schemes (`main.tex:384`)**:
the rotation-based decryption noise variance `h * N * Δ^2 * σ^2` is at least twice the proposed
`c_1` noise variance `Var[(v * s * e_Δ)_k]`. -/
theorem variance_proposed_le_half_original {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (h Δ σ : ℝ)
    (s : Negacyclic ℝ N) (v eDelta eRot : Ω → Negacyclic ℝ N)
    (hs_norm : ∑ j : Fin N, (s.coeffs j) ^ 2 = h)
    (hv_mem : ∀ j : Fin N, MemLp (fun ω ↦ (v ω).coeffs j) 2 μ)
    (hv_mean : ∀ j : Fin N, ∫ ω, (v ω).coeffs j ∂μ = 0)
    (hv_uncorr : ∀ i j : Fin N, i ≠ j →
      cov[fun ω ↦ (v ω).coeffs i, fun ω ↦ (v ω).coeffs j; μ] = 0)
    (hv_var : ∀ j : Fin N, Var[fun ω ↦ (v ω).coeffs j; μ] ≤ 1 / 2)
    (he_mem : ∀ j : Fin N, MemLp (fun ω ↦ (eDelta ω).coeffs j) 2 μ)
    (he_mean : ∀ j : Fin N, ∫ ω, (eDelta ω).coeffs j ∂μ = 0)
    (he_uncorr : ∀ i j : Fin N, i ≠ j →
      cov[fun ω ↦ (eDelta ω).coeffs i, fun ω ↦ (eDelta ω).coeffs j; μ] = 0)
    (he_var : ∀ j : Fin N, Var[fun ω ↦ (eDelta ω).coeffs j; μ] ≤ Δ ^ 2 * σ ^ 2)
    (h_indep : IndepFun (fun ω ↦ (v ω).coeffs) (fun ω ↦ (eDelta ω).coeffs) μ)
    (hrot_mem : ∀ j : Fin N, MemLp (fun ω ↦ (eRot ω).coeffs j) 2 μ)
    (hrot_uncorr : ∀ i j : Fin N, i ≠ j →
      cov[fun ω ↦ (eRot ω).coeffs i, fun ω ↦ (eRot ω).coeffs j; μ] = 0)
    (hrot_var : ∀ j : Fin N, Var[fun ω ↦ (eRot ω).coeffs j; μ] = (N : ℝ) * Δ ^ 2 * σ ^ 2)
    (k : Fin N) :
    2 * Var[fun ω ↦ (v ω * s * eDelta ω).coeffs k; μ] ≤
      Var[fun ω ↦ (s * eRot ω).coeffs k; μ] := by
  have h1 := variance_proposed_c1_noise_le h Δ σ s v eDelta (le_of_eq hs_norm)
    hv_mem hv_mean hv_uncorr hv_var he_mem he_mean he_uncorr he_var h_indep k
  have h2 := variance_original_rotation_noise_eq h Δ σ s eRot hs_norm
    hrot_mem hrot_uncorr hrot_var k
  linarith

/-- **Combined `c_0^r + c_1^r` Noise Variance Bound (`main.tex:382`)**:
for uncorrelated `c_0^r` noise of variance at most `Δ^2 * σ^2` and `c_1^r` noise of variance at
most `h * (N / 2) * Δ^2 * σ^2`, the combined variance in `r(X)` is at most
`(1 + h * (N / 2)) * Δ^2 * σ^2`, which is bounded by `h * N * Δ^2 * σ^2` whenever `2 ≤ h * N`. -/
theorem variance_combined_r_noise_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h N Δ σ : ℝ) (c0Noise c1Noise : Ω → ℝ)
    (hc0_mem : MemLp c0Noise 2 μ) (hc1_mem : MemLp c1Noise 2 μ)
    (hcov : cov[c0Noise, c1Noise; μ] = 0)
    (hc0_var : Var[c0Noise; μ] ≤ Δ ^ 2 * σ ^ 2)
    (hc1_var : Var[c1Noise; μ] ≤ h * (N / 2) * Δ ^ 2 * σ ^ 2)
    (hN : 2 ≤ h * N) :
    Var[c0Noise + c1Noise; μ] ≤ (1 + h * (N / 2)) * Δ ^ 2 * σ ^ 2 ∧
      Var[c0Noise + c1Noise; μ] ≤ h * N * Δ ^ 2 * σ ^ 2 := by
  have hvar : Var[c0Noise + c1Noise; μ] = Var[c0Noise; μ] + Var[c1Noise; μ] := by
    rw [variance_add hc0_mem hc1_mem, hcov, mul_zero, add_zero]
  have hbound1 : Var[c0Noise + c1Noise; μ] ≤ (1 + h * (N / 2)) * Δ ^ 2 * σ ^ 2 := by
    rw [hvar]
    linarith
  have hbound2 : (1 + h * (N / 2)) * Δ ^ 2 * σ ^ 2 ≤ h * N * Δ ^ 2 * σ ^ 2 := by
    have hcoeff : 1 + h * (N / 2) ≤ h * N := by linarith
    have hnonneg : 0 ≤ Δ ^ 2 * σ ^ 2 := by positivity
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcoeff hnonneg
  exact ⟨hbound1, le_trans hbound1 hbound2⟩

end NoiseVariance

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate intended-domain witness for Algorithm 1
(`convProtocolRun_recovers_batchConv`, Fig. 3 / Fig. 4 parameters `c_i = 4`, `c_o = 2`,
`w_i = h_i = 2`, `f_w = 2`, `f_h = 1`, `N = 16`, nonzero inputs, filters, keys, and noises). -/
theorem conv_protocol_nonvacuity_witness :
    ∃ (I : Fin 4 → Fin 2 → Fin 2 → ℤ) (F : Fin 2 → Fin 4 → Fin 2 → Fin 1 → ℤ)
      (s a e v e0 : Negacyclic ℤ 16) (eDelta : Fin 2 → Negacyclic ℤ 16),
      batchConv I (F ⟨1, by omega⟩) ⟨0, by omega⟩ ⟨1, by omega⟩ (by omega) (by omega) ≠ 0 ∧
      (convProtocolRun 16 4 2 (ckksKeyGen s a e) s v e0
          ((2 : ℤ) • convBatchInputPoly 16 4 4 2 2 2 I)
          (fun n' ↦ convProposedFilterPoly 16 4 2 2 2 1 (3 : ℤ) (F n') n')
          eDelta).coeffs ⟨4 * (0 * 2 + 1) + 1 * (4 / 2), by omega⟩ =
        2 * 3 * batchConv I (F ⟨1, by omega⟩) ⟨0, by omega⟩ ⟨1, by omega⟩ (by omega) (by omega) +
          (convNoisePoly e v e0 s
            (convProposedFilterPoly 16 4 2 2 2 1 (3 : ℤ) (F ⟨1, by omega⟩) ⟨1, by omega⟩)
            (eDelta ⟨1, by omega⟩)).coeffs ⟨4 * (0 * 2 + 1) + 1 * (4 / 2), by omega⟩ := by
  let I : Fin 4 → Fin 2 → Fin 2 → ℤ := fun m k l ↦ (m.val : ℤ) + (k.val : ℤ) + (l.val : ℤ) + 1
  let F : Fin 2 → Fin 4 → Fin 2 → Fin 1 → ℤ := fun n m k _ ↦
    (n.val : ℤ) + (m.val : ℤ) + (k.val : ℤ) + 1
  let s : Negacyclic ℤ 16 := Negacyclic.ofCoeffs fun i ↦
    if i.val = 0 then 1 else if i.val = 3 then -1 else 0
  let a : Negacyclic ℤ 16 := Negacyclic.ofCoeffs fun i ↦ (i.val : ℤ) + 1
  let e : Negacyclic ℤ 16 := Negacyclic.ofCoeffs fun i ↦ if i.val = 1 then 1 else 0
  let v : Negacyclic ℤ 16 := Negacyclic.ofCoeffs fun i ↦ if i.val = 2 then 1 else 0
  let e0 : Negacyclic ℤ 16 := Negacyclic.ofCoeffs fun i ↦ if i.val = 0 then 1 else 0
  let eDelta : Fin 2 → Negacyclic ℤ 16 := fun n ↦
    Negacyclic.ofCoeffs fun i ↦ if i.val = n.val then 2 else 0
  refine ⟨I, F, s, a, e, v, e0, eDelta, ?_, ?_⟩
  · rw [batchConv_eq_sum_sisoConv]
    have hpos : 0 < ∑ m : Fin 4, sisoConv (I m) (F ⟨1, by omega⟩ m) ⟨0, by omega⟩ ⟨1, by omega⟩
        (by omega) (by omega) := by
      refine Finset.sum_pos (fun m _ ↦ ?_) Finset.univ_nonempty
      rw [sisoConv_eq_sum]
      refine Finset.sum_pos (fun k' _ ↦ Finset.sum_pos (fun l' _ ↦ ?_) Finset.univ_nonempty)
        Finset.univ_nonempty
      dsimp [I, F]
      positivity
    omega
  · exact convProtocolRun_recovers_batchConv (N := 16) (ci := 4) (co := 2) (wi := 2) (hi := 2)
      (fw := 2) (fh := 1) (by omega) (by omega) (by decide) (by omega) (by omega) (by omega)
      (by omega) (by omega) s a e v e0 2 3 I F eDelta ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩

/-- Unconditional non-degenerate intended-domain witness for Theorem 1 and Algorithm 2
(`theorem_fc_for_sparse`, `fcProtocolRun_recovers_fcEval`, Fig. 5 parameters `n_i = 4`, `n_o = 2`,
`N = 8`, nonzero weights, inputs, biases, keys, and noises). -/
theorem fc_protocol_nonvacuity_witness :
    ∃ (W : Matrix (Fin 2) (Fin 4) ℤ) (I : Fin 4 → ℤ) (B : Fin 2 → ℤ)
      (s a e v e0 eDelta : Negacyclic ℤ 8),
      fcEval W ((2 : ℤ) • I) B ⟨1, by omega⟩ ≠ 0 ∧
      (fcProtocolRun (ckksKeyGen s a e) s v e0
          ((2 : ℤ) • fcInputPoly 8 4 2 I)
          (fcWeightPoly (by omega) 8 W)
          (fcBiasPoly 8 B)
          eDelta).coeffs ⟨1, by omega⟩ =
        fcEval W ((2 : ℤ) • I) B ⟨1, by omega⟩ +
          (fcNoisePoly e v e0 s (fcWeightPoly (by omega) 8 W) eDelta).coeffs ⟨1, by omega⟩ := by
  let W : Matrix (Fin 2) (Fin 4) ℤ := Matrix.of fun k j ↦ (k.val : ℤ) + (j.val : ℤ) + 1
  let I : Fin 4 → ℤ := fun j ↦ (j.val : ℤ) + 1
  let B : Fin 2 → ℤ := fun k ↦ (k.val : ℤ) + 5
  let s : Negacyclic ℤ 8 := Negacyclic.ofCoeffs fun i ↦
    if i.val = 1 then 1 else if i.val = 5 then -1 else 0
  let a : Negacyclic ℤ 8 := Negacyclic.ofCoeffs fun i ↦ (i.val : ℤ) + 2
  let e : Negacyclic ℤ 8 := Negacyclic.ofCoeffs fun i ↦ if i.val = 0 then 1 else 0
  let v : Negacyclic ℤ 8 := Negacyclic.ofCoeffs fun i ↦ if i.val = 3 then -1 else 0
  let e0 : Negacyclic ℤ 8 := Negacyclic.ofCoeffs fun i ↦ if i.val = 2 then 1 else 0
  let eDelta : Negacyclic ℤ 8 := Negacyclic.ofCoeffs fun i ↦ if i.val = 4 then 3 else 0
  refine ⟨W, I, B, s, a, e, v, e0, eDelta, ?_, ?_⟩
  · rw [fcEval_apply]
    have hpos : 0 < (∑ l : Fin 4, W ⟨1, by omega⟩ l * ((2 : ℤ) • I) l) + B ⟨1, by omega⟩ := by
      have h1 : 0 ≤ ∑ l : Fin 4, W ⟨1, by omega⟩ l * ((2 : ℤ) • I) l :=
        Finset.sum_nonneg fun l _ ↦ by dsimp [W, I]; positivity
      have h2 : 0 < B ⟨1, by omega⟩ := by dsimp [B]; omega
      omega
    omega
  · exact fcProtocolRun_recovers_fcEval (ni := 4) (no := 2) (by omega) (by omega)
      s a e v e0 eDelta 2 W I B ⟨1, by omega⟩

/-- Unconditional non-degenerate intended-domain witness for the noise variance theorem
(`variance_proposed_c1_noise_eq`) on a concrete product probability space
`Ω = (Fin 4 → ℝ) × (Fin 4 → ℝ)` with `N = 4`, `h = 2`, `Δ = 3`, `σ = 2`, proving all hypotheses
hold simultaneously and yielding exact variance `2 * (4 / 2) * 3^2 * 2^2 = 144`. -/
theorem noise_variance_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (s : Negacyclic ℝ 4) (v eDelta : Ω → Negacyclic ℝ 4),
      (∑ j : Fin 4, (s.coeffs j) ^ 2 = (2 : ℝ)) ∧
      IndepFun (fun ω ↦ (v ω).coeffs) (fun ω ↦ (eDelta ω).coeffs) μ ∧
      Var[fun ω ↦ (v ω * s * eDelta ω).coeffs ⟨0, by omega⟩; μ] = 144 := by
  let : IsProbabilityMeasure ckksTernaryMeasure := isProbabilityMeasure_ckksTernaryMeasure
  let : IsProbabilityMeasure (symmetricNoiseMeasure 6) :=
    isProbabilityMeasure_symmetricNoiseMeasure 6
  let μV : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ ckksTernaryMeasure
  let μE : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ symmetricNoiseMeasure 6
  let μ : Measure ((Fin 4 → ℝ) × (Fin 4 → ℝ)) := μV.prod μE
  let s : Negacyclic ℝ 4 := Negacyclic.ofCoeffs fun i ↦
    if i.val = 0 then 1 else if i.val = 2 then -1 else 0
  let v : (Fin 4 → ℝ) × (Fin 4 → ℝ) → Negacyclic ℝ 4 := fun ω ↦ Negacyclic.ofCoeffs ω.1
  let eDelta : (Fin 4 → ℝ) × (Fin 4 → ℝ) → Negacyclic ℝ 4 := fun ω ↦ Negacyclic.ofCoeffs ω.2
  have hs_norm : ∑ j : Fin 4, (s.coeffs j) ^ 2 = (2 : ℝ) := by
    rw [Fin.sum_univ_four]
    simp [s]
    norm_num
  have h_indep : IndepFun (fun ω ↦ (v ω).coeffs) (fun ω ↦ (eDelta ω).coeffs) μ := by
    simpa [v, eDelta] using indepFun_prod (μ := μV) (ν := μE) measurable_id measurable_id
  have hckks_mem : MemLp (id : ℝ → ℝ) 2 ckksTernaryMeasure := by
    refine (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr ?_
    have h1 : Integrable (fun x : ℝ ↦ x ^ 2) (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (ENNReal.ofReal (1 / 4) • Measure.dirac (1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h3 : Integrable (fun x : ℝ ↦ x ^ 2) (ENNReal.ofReal (1 / 4) • Measure.dirac (-1 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    exact (h1.add_measure h2).add_measure h3
  have hsym_mem : MemLp (id : ℝ → ℝ) 2 (symmetricNoiseMeasure 6) := by
    refine (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr ?_
    have h1 : Integrable (fun x : ℝ ↦ x ^ 2) (ENNReal.ofReal (1 / 2) • Measure.dirac (6 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable (fun x : ℝ ↦ x ^ 2) (ENNReal.ofReal (1 / 2) • Measure.dirac (-6 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    exact h1.add_measure h2
  have hmp_v : ∀ j : Fin 4, MeasurePreserving (fun ω : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ ω.1 j)
      μ ckksTernaryMeasure := fun j ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ ckksTernaryMeasure) j).comp
      MeasureTheory.measurePreserving_fst
  have hmp_e : ∀ j : Fin 4, MeasurePreserving (fun ω : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ ω.2 j)
      μ (symmetricNoiseMeasure 6) := fun j ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ symmetricNoiseMeasure 6) j).comp
      MeasureTheory.measurePreserving_snd
  have hv_mem : ∀ j : Fin 4, MemLp (fun ω ↦ (v ω).coeffs j) 2 μ := fun j ↦
    hckks_mem.comp_measurePreserving (hmp_v j)
  have he_mem : ∀ j : Fin 4, MemLp (fun ω ↦ (eDelta ω).coeffs j) 2 μ := fun j ↦
    hsym_mem.comp_measurePreserving (hmp_e j)
  have hv_mean : ∀ j : Fin 4, ∫ ω, (v ω).coeffs j ∂μ = 0 := fun j ↦ by
    have hmap := (hmp_v j).map_eq
    have hi := MeasureTheory.integral_map (μ := μ)
      (φ := fun ω : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ ω.1 j) (f := (id : ℝ → ℝ))
      (hmp_v j).measurable.aemeasurable measurable_id.aestronglyMeasurable
    rw [hmap] at hi
    simpa [v] using hi.symm.trans integral_id_ckksTernaryMeasure
  have he_mean : ∀ j : Fin 4, ∫ ω, (eDelta ω).coeffs j ∂μ = 0 := fun j ↦ by
    have hmap := (hmp_e j).map_eq
    have hi := MeasureTheory.integral_map (μ := μ)
      (φ := fun ω : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ ω.2 j) (f := (id : ℝ → ℝ))
      (hmp_e j).measurable.aemeasurable measurable_id.aestronglyMeasurable
    rw [hmap] at hi
    simpa [eDelta] using hi.symm.trans (integral_id_symmetricNoiseMeasure 6)
  have hv_var : ∀ j : Fin 4, Var[fun ω ↦ (v ω).coeffs j; μ] = 1 / 2 := fun j ↦ by
    have hmap := (hmp_v j).map_eq
    have hv' := variance_map (X := (id : ℝ → ℝ)) (μ := μ)
      (Y := fun ω : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ ω.1 j)
      measurable_id.aemeasurable (hmp_v j).measurable.aemeasurable
    rw [hmap] at hv'
    simpa [v] using hv'.symm.trans variance_id_ckksTernaryMeasure
  have he_var : ∀ j : Fin 4, Var[fun ω ↦ (eDelta ω).coeffs j; μ] = (3 : ℝ) ^ 2 * (2 : ℝ) ^ 2 :=
    fun j ↦ by
      have hmap := (hmp_e j).map_eq
      have he' := variance_map (X := (id : ℝ → ℝ)) (μ := μ)
        (Y := fun ω : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ ω.2 j)
        measurable_id.aemeasurable (hmp_e j).measurable.aemeasurable
      rw [hmap] at he'
      have hval := he'.symm.trans (variance_id_symmetricNoiseMeasure 6)
      simpa [eDelta] using hval.trans (by norm_num)
  have hv_pi_mem : ∀ j : Fin 4, MemLp (fun x : Fin 4 → ℝ ↦ x j) 2 μV := fun j ↦
    hckks_mem.comp_measurePreserving
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ ckksTernaryMeasure) j)
  have he_pi_mem : ∀ j : Fin 4, MemLp (fun x : Fin 4 → ℝ ↦ x j) 2 μE := fun j ↦
    hsym_mem.comp_measurePreserving
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ symmetricNoiseMeasure 6) j)
  have hv_uncorr : ∀ i j : Fin 4, i ≠ j →
      cov[fun ω ↦ (v ω).coeffs i, fun ω ↦ (v ω).coeffs j; μ] = 0 := fun i j hij ↦ by
    have hmap : μ.map Prod.fst = μV :=
      (MeasureTheory.measurePreserving_fst (μ := μV) (ν := μE)).map_eq
    have hcov := covariance_map_fun (X := fun x : Fin 4 → ℝ ↦ x i) (Y := fun x : Fin 4 → ℝ ↦ x j)
      (Z := Prod.fst) (μ := μ) (by rw [hmap]; exact (hv_pi_mem i).aestronglyMeasurable)
      (by rw [hmap]; exact (hv_pi_mem j).aestronglyMeasurable) measurable_fst.aemeasurable
    rw [hmap] at hcov
    have hi := iIndepFun_pi (μ := fun _ : Fin 4 ↦ ckksTernaryMeasure)
      (X := fun (_ : Fin 4) (x : ℝ) ↦ x) (fun _ ↦ measurable_id.aemeasurable)
    simpa [v] using hcov.symm.trans
      ((hi.indepFun hij).covariance_eq_zero (hv_pi_mem i) (hv_pi_mem j))
  have he_uncorr : ∀ i j : Fin 4, i ≠ j →
      cov[fun ω ↦ (eDelta ω).coeffs i, fun ω ↦ (eDelta ω).coeffs j; μ] = 0 := fun i j hij ↦ by
    have hmap : μ.map Prod.snd = μE :=
      (MeasureTheory.measurePreserving_snd (μ := μV) (ν := μE)).map_eq
    have hcov := covariance_map_fun (X := fun x : Fin 4 → ℝ ↦ x i) (Y := fun x : Fin 4 → ℝ ↦ x j)
      (Z := Prod.snd) (μ := μ) (by rw [hmap]; exact (he_pi_mem i).aestronglyMeasurable)
      (by rw [hmap]; exact (he_pi_mem j).aestronglyMeasurable) measurable_snd.aemeasurable
    rw [hmap] at hcov
    have hi := iIndepFun_pi (μ := fun _ : Fin 4 ↦ symmetricNoiseMeasure 6)
      (X := fun (_ : Fin 4) (x : ℝ) ↦ x) (fun _ ↦ measurable_id.aemeasurable)
    simpa [eDelta] using hcov.symm.trans
      ((hi.indepFun hij).covariance_eq_zero (he_pi_mem i) (he_pi_mem j))
  refine ⟨(Fin 4 → ℝ) × (Fin 4 → ℝ), inferInstance, μ, inferInstance, s, v, eDelta,
    hs_norm, h_indep, ?_⟩
  have hmain := variance_proposed_c1_noise_eq (h := 2) (Δ := 3) (σ := 2) s v eDelta hs_norm
    hv_mem hv_mean hv_uncorr hv_var he_mem he_mean he_uncorr he_var h_indep ⟨0, by omega⟩
  rw [hmain]
  norm_num

end NonVacuityWitnesses

end Papers.arxiv_2409_05205
