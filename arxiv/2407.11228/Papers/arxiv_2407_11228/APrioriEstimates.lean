module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Jan-Frederik
   Pietschmann, Markus Schmidtchen, "Existence of weak solutions for a volume-filling model of
   cell invasion into extracellular matrix", arXiv:2407.11228v3, https://arxiv.org/abs/2407.11228v3,
   DOI: https://doi.org/10.1016/j.jde.2025.02.023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11228.EntropyEstimates
public import Papers.arxiv_2407_11228.TimeInterp

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Uniform Spatial Gradient and Discrete Time-Derivative Estimates

Establishes the uniform time-step-independent `L²(0, T; H¹(Ω))` and discrete time-derivative
estimates for the piecewise-constant interpolations `(u_τ, m_τ)` of the regularized implicit Euler
scheme of Crossley, Pietschmann, and Schmidtchen (`arXiv:2407.11228`). Choosing macro-step length
`l = ⌊1 / (2 lam τ)⌋₊` so that `Δt = l τ ∈ (1 / (4 lam), 1 / (2 lam)]` for `0 < τ ≤ 1 / (4 lam)`
closes a discrete Grönwall recurrence on the macro-block cell-gradient energies, yielding explicit
bounds independent of `N` and `τ = T / N`.

## Main declarations

* Explicit uniform `τ`-independent constants:
  `Papers.«arxiv-2407.11228».macroBlockCount`, `Papers.«arxiv-2407.11228».aprioriBlockConst`,
  `Papers.«arxiv-2407.11228».aprioriBoundGradU`, `Papers.«arxiv-2407.11228».aprioriBoundGradM`,
  `Papers.«arxiv-2407.11228».aprioriBoundTimeDerivU`,
  `Papers.«arxiv-2407.11228».aprioriBoundTimeDerivM`,
  `Papers.«arxiv-2407.11228».aprioriBoundGradU_nonneg`,
  `Papers.«arxiv-2407.11228».aprioriBoundGradM_nonneg`,
  `Papers.«arxiv-2407.11228».aprioriBoundTimeDerivU_nonneg`,
  `Papers.«arxiv-2407.11228».aprioriBoundTimeDerivM_nonneg`.
* Uniform `L²(0, T; L²(Ω))` gradient and `L²(0, T; H¹(Ω))` estimates:
  `Papers.«arxiv-2407.11228».norm_piecewiseConst_grad_u_sq_le`,
  `Papers.«arxiv-2407.11228».norm_piecewiseConst_grad_u_sq_le_self`,
  `Papers.«arxiv-2407.11228».norm_piecewiseConst_grad_m_sq_le`,
  `Papers.«arxiv-2407.11228».norm_piecewiseConst_grad_m_sq_le_self`,
  `Papers.«arxiv-2407.11228».norm_piecewiseConst_u_H1_sq_le`,
  `Papers.«arxiv-2407.11228».norm_piecewiseConst_m_H1_sq_le`.
* Discrete dual weak PDE identity and uniform time-difference bounds:
  `Papers.«arxiv-2407.11228».discrete_u_dual_apply`,
  `Papers.«arxiv-2407.11228».piecewiseConst_timeDeriv_u_apply_ae`,
  `Papers.«arxiv-2407.11228».norm_gelfandDual_discreteBackwardDiff_u_le`,
  `Papers.«arxiv-2407.11228».norm_piecewiseConst_timeDeriv_u_sq_le`,
  `Papers.«arxiv-2407.11228».norm_piecewiseConst_timeDeriv_u_sq_le_self`,
  `Papers.«arxiv-2407.11228».discreteBackwardDiff_m_ae`,
  `Papers.«arxiv-2407.11228».piecewiseConst_timeDeriv_m_ae`,
  `Papers.«arxiv-2407.11228».norm_piecewiseConst_timeDeriv_m_sq_le`.

## Source correspondence

* `arxiv-update.tex` (`arXiv:2407.11228`):
  * `\label{lem:L2-gradu}`: `norm_piecewiseConst_grad_u_sq_le`,
    `norm_piecewiseConst_grad_u_sq_le_self`, `norm_piecewiseConst_u_H1_sq_le`.
  * `\label{lem:L2-gradm}`: `norm_piecewiseConst_grad_m_sq_le`,
    `norm_piecewiseConst_grad_m_sq_le_self`, `norm_piecewiseConst_m_H1_sq_le`.
  * `\label{lem:time-reg}` and `\label{eq:discrete-u}`: `discrete_u_dual_apply`,
    `piecewiseConst_timeDeriv_u_apply_ae`, `norm_gelfandDual_discreteBackwardDiff_u_le`,
    `norm_piecewiseConst_timeDeriv_u_sq_le`, `norm_piecewiseConst_timeDeriv_u_sq_le_self`,
    `discreteBackwardDiff_m_ae`, `piecewiseConst_timeDeriv_m_ae`,
    `norm_piecewiseConst_timeDeriv_m_sq_le`.

## Formalization notes

The proof of `norm_piecewiseConst_grad_u_sq_le` uses the repaired conditional estimate
`conditional_grad_m_sq_le`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_11228

/-! ### 1. Explicit Uniform Constants -/

section UniformConstants

/-- Number of macro-blocks `⌊4 * lam * T⌋₊ + 1` covering `(0, T]` when `Δt > 1 / (4 * lam)`. -/
def macroBlockCount (T lam : ℝ) : ℕ := ⌊4 * lam * T⌋₊ + 1

/-- Unfolding identity for `macroBlockCount`. -/
theorem macroBlockCount_def (T lam : ℝ) : macroBlockCount T lam = ⌊4 * lam * T⌋₊ + 1 := by rfl

/-- Base macro-block constant `2 * volΩ * (2 + 1 / (2 * lam)) + (2 / lam) * gradM0Sq`. -/
def aprioriBlockConst (volΩ lam gradM0Sq : ℝ) : ℝ :=
  2 * volΩ * (2 + 1 / (2 * lam)) + (2 / lam) * gradM0Sq

/-- Unfolding identity for `aprioriBlockConst`. -/
theorem aprioriBlockConst_def (volΩ lam gradM0Sq : ℝ) :
    aprioriBlockConst volΩ lam gradM0Sq =
      2 * volΩ * (2 + 1 / (2 * lam)) + (2 / lam) * gradM0Sq := by rfl

private lemma aprioriBlockConst_nonneg {volΩ lam gradM0Sq : ℝ} (hvol : 0 ≤ volΩ)
    (hlam : 0 < lam) (hgrad : 0 ≤ gradM0Sq) : 0 ≤ aprioriBlockConst volΩ lam gradM0Sq := by
  rw [aprioriBlockConst_def]; positivity

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Uniform `L²(0, T; L²(Ω))` squared norm bound on `∇u_τ`, independent of `N` and `τ = T / N`. -/
def aprioriBoundGradU (Ω : Opens E) (T lam gradM0Sq : ℝ) : ℝ :=
  (macroBlockCount T lam : ℝ) * (4 : ℝ) ^ macroBlockCount T lam *
    aprioriBlockConst (volume.real (Ω : Set E)) lam gradM0Sq

/-- Unfolding identity for `aprioriBoundGradU`. -/
theorem aprioriBoundGradU_def (Ω : Opens E) (T lam gradM0Sq : ℝ) :
    aprioriBoundGradU Ω T lam gradM0Sq =
      (macroBlockCount T lam : ℝ) * (4 : ℝ) ^ macroBlockCount T lam *
        aprioriBlockConst (volume.real (Ω : Set E)) lam gradM0Sq := by rfl

/-- Nonnegativity of `aprioriBoundGradU` for `0 < lam` and `0 ≤ gradM0Sq`. -/
theorem aprioriBoundGradU_nonneg {Ω : Opens E} {T lam gradM0Sq : ℝ} (hlam : 0 < lam)
    (hgrad : 0 ≤ gradM0Sq) : 0 ≤ aprioriBoundGradU Ω T lam gradM0Sq := by
  rw [aprioriBoundGradU_def]
  have hA := aprioriBlockConst_nonneg (volΩ := volume.real (Ω : Set E)) measureReal_nonneg hlam
    hgrad
  positivity

/-- Uniform `L²(0, T; L²(Ω))` squared norm bound on `∇m_τ`, independent of `N` and `τ = T / N`. -/
def aprioriBoundGradM (Ω : Opens E) (T lam gradM0Sq : ℝ) : ℝ :=
  2 * T * gradM0Sq + 2 * T ^ 2 * lam ^ 2 * aprioriBoundGradU Ω T lam gradM0Sq

/-- Unfolding identity for `aprioriBoundGradM`. -/
theorem aprioriBoundGradM_def (Ω : Opens E) (T lam gradM0Sq : ℝ) :
    aprioriBoundGradM Ω T lam gradM0Sq =
      2 * T * gradM0Sq + 2 * T ^ 2 * lam ^ 2 * aprioriBoundGradU Ω T lam gradM0Sq := by rfl

/-- Nonnegativity of `aprioriBoundGradM` for `0 ≤ T`, `0 < lam`, and `0 ≤ gradM0Sq`. -/
theorem aprioriBoundGradM_nonneg {Ω : Opens E} {T lam gradM0Sq : ℝ} (hT : 0 ≤ T)
    (hlam : 0 < lam) (hgrad : 0 ≤ gradM0Sq) : 0 ≤ aprioriBoundGradM Ω T lam gradM0Sq := by
  rw [aprioriBoundGradM_def]
  have hU := aprioriBoundGradU_nonneg (Ω := Ω) (T := T) hlam hgrad
  positivity

/-- Uniform `L²(0, T; (H¹(Ω))')` squared norm bound on the discrete time difference of `u_τ`. -/
def aprioriBoundTimeDerivU (Ω : Opens E) (T lam gradM0Sq : ℝ) : ℝ :=
  4 * (T * volume.real (Ω : Set E) * (T + 3) +
    aprioriBoundGradU Ω T lam gradM0Sq + aprioriBoundGradM Ω T lam gradM0Sq)

/-- Unfolding identity for `aprioriBoundTimeDerivU`. -/
theorem aprioriBoundTimeDerivU_def (Ω : Opens E) (T lam gradM0Sq : ℝ) :
    aprioriBoundTimeDerivU Ω T lam gradM0Sq =
      4 * (T * volume.real (Ω : Set E) * (T + 3) +
        aprioriBoundGradU Ω T lam gradM0Sq + aprioriBoundGradM Ω T lam gradM0Sq) := by rfl

/-- Nonnegativity of `aprioriBoundTimeDerivU` for `0 ≤ T`, `0 < lam`, and `0 ≤ gradM0Sq`. -/
theorem aprioriBoundTimeDerivU_nonneg {Ω : Opens E} {T lam gradM0Sq : ℝ} (hT : 0 ≤ T)
    (hlam : 0 < lam) (hgrad : 0 ≤ gradM0Sq) : 0 ≤ aprioriBoundTimeDerivU Ω T lam gradM0Sq := by
  rw [aprioriBoundTimeDerivU_def]
  have hU := aprioriBoundGradU_nonneg (Ω := Ω) (T := T) hlam hgrad
  have hM := aprioriBoundGradM_nonneg (Ω := Ω) hT hlam hgrad
  have hvol : 0 ≤ volume.real (Ω : Set E) := measureReal_nonneg
  positivity

/-- Uniform `L²(0, T; L²(Ω))` squared norm bound `T * lam ^ 2 * |Ω|` on `d_τ m_τ`. -/
def aprioriBoundTimeDerivM (Ω : Opens E) (T lam : ℝ) : ℝ :=
  T * lam ^ 2 * volume.real (Ω : Set E)

/-- Unfolding identity for `aprioriBoundTimeDerivM`. -/
theorem aprioriBoundTimeDerivM_def (Ω : Opens E) (T lam : ℝ) :
    aprioriBoundTimeDerivM Ω T lam = T * lam ^ 2 * volume.real (Ω : Set E) := by rfl

/-- Nonnegativity of `aprioriBoundTimeDerivM` for `0 ≤ T`. -/
theorem aprioriBoundTimeDerivM_nonneg {Ω : Opens E} {T : ℝ} (hT : 0 ≤ T) (lam : ℝ) :
    0 ≤ aprioriBoundTimeDerivM Ω T lam := by
  rw [aprioriBoundTimeDerivM_def]
  have hvol : 0 ≤ volume.real (Ω : Set E) := measureReal_nonneg
  positivity

end UniformConstants

/-! ### 2. Uniform `L²(0, T; L²(Ω))` Estimate for `∇u_τ` -/

section GradUEstimate

private lemma sum_pow_two_add_one (n : ℕ) :
    (∑ k ∈ Finset.range n, (2 : ℝ) ^ k) + 1 = (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith

private lemma dyadic_gronwall_bound {φ : ℕ → ℝ} {A : ℝ}
    (hrec : ∀ n : ℕ, φ n ≤ A * (2 : ℝ) ^ n + ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - k) * φ k)
    (n : ℕ) : φ n ≤ A * (4 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with | ind m ih =>
  have hsum : (∑ k ∈ Finset.range m, (2 : ℝ) ^ (m - k) * φ k) ≤
      ∑ k ∈ Finset.range m, A * (2 : ℝ) ^ m * (2 : ℝ) ^ k := Finset.sum_le_sum fun k hk ↦ by
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hpow : (2 : ℝ) ^ (m - k) * (4 : ℝ) ^ k = (2 : ℝ) ^ m * (2 : ℝ) ^ k := by
      rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num,
        ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk_lt.le]
    refine (mul_le_mul_of_nonneg_left (ih k hk_lt) (by positivity)).trans_eq ?_
    calc (2 : ℝ) ^ (m - k) * (A * (4 : ℝ) ^ k) = A * ((2 : ℝ) ^ (m - k) * (4 : ℝ) ^ k) := by ring
      _ = A * (2 : ℝ) ^ m * (2 : ℝ) ^ k := by rw [hpow]; ring
  calc φ m ≤ A * (2 : ℝ) ^ m + ∑ k ∈ Finset.range m, A * (2 : ℝ) ^ m * (2 : ℝ) ^ k :=
        (hrec m).trans (add_le_add_right hsum _)
    _ = A * (2 : ℝ) ^ m * ((∑ k ∈ Finset.range m, (2 : ℝ) ^ k) + 1) := by
        rw [← Finset.mul_sum]; ring
    _ = A * (4 : ℝ) ^ m := by
        rw [sum_pow_two_add_one, mul_assoc, ← mul_pow]; norm_num

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma sum_range_mul_eq_sum_macroBlockGradUSq (Ω : Opens E) (τ : ℝ)
    (uSeq : ℕ → W1p volume Ω 2) (M l : ℕ) :
    (∑ j ∈ Finset.range (M * l), τ * ‖W1p.gradient (uSeq (j + 1))‖ ^ 2) =
      ∑ n ∈ Finset.range M, macroBlockGradUSq Ω τ uSeq l n := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, macroBlockGradUSq_def]

private lemma norm_piecewiseConst_w1p_sq_eq {Ω : Opens E} {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 0 < N) (v : ℕ → W1p volume Ω 2) :
    ‖piecewiseConstLp hT hN v‖ ^ 2 =
      ‖piecewiseConstLp hT hN (fun k ↦ W1p.value (v k))‖ ^ 2 +
        ‖piecewiseConstLp hT hN (fun k ↦ W1p.gradient (v k))‖ ^ 2 := by
  simp only [norm_piecewiseConstLp_sq hT hN, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    Finset.sum_add_distrib, mul_add]

private lemma norm_piecewiseConst_value_sq_le {Ω : Opens E} {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 0 < N) {v : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hv : ∀ k : ℕ, ‖v (k + 1)‖ ≤ √(volume.real (Ω : Set E))) :
    ‖piecewiseConstLp hT hN v‖ ^ 2 ≤ T * volume.real (Ω : Set E) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [norm_piecewiseConstLp_sq hT hN]
  have hsum : (∑ k ∈ Finset.range N, ‖v (k + 1)‖ ^ 2) ≤
      ∑ _ ∈ Finset.range N, volume.real (Ω : Set E) :=
    Finset.sum_le_sum fun k _ ↦
      (pow_le_pow_left₀ (norm_nonneg _) (hv k) 2).trans_eq (Real.sq_sqrt measureReal_nonneg)
  refine (mul_le_mul_of_nonneg_left hsum (div_nonneg hT.le hN_pos.le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ T hN_pos.ne']

variable {Ω : Opens E} [IsFiniteMeasure (volume.restrict (Ω : Set E))]

/-- Uniform `L²(0, T; L²(Ω))` estimate on `∇u_τ`: when `0 < T / N ≤ 1 / (4 * lam)` and
`‖∇m₀‖_{L²(Ω)}² ≤ gradM0Sq`, the piecewise-constant spatial gradient interpolation of an implicit
Euler sequence is bounded by `aprioriBoundGradU Ω T lam gradM0Sq`. -/
theorem norm_piecewiseConst_grad_u_sq_le {T : ℝ} (hT : 0 < T) {lam : ℝ} (hlam : 0 < lam)
    {N : ℕ} (hN : 0 < N) (hτ_small : T / N ≤ 1 / (4 * lam))
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2} {gradM0Sq : ℝ}
    (hm0_grad : ‖W1p.gradient m₀‖ ^ 2 ≤ gradM0Sq)
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq) :
    ‖piecewiseConstLp hT hN (fun k ↦ W1p.gradient (uSeq k))‖ ^ 2 ≤
      aprioriBoundGradU Ω T lam gradM0Sq := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set τ : ℝ := T / N
  have hτ : 0 < τ := div_pos hT hN_pos
  have h4lamτ : 4 * lam * τ ≤ 1 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * lam)).mp hτ_small]
  set l : ℕ := ⌊1 / (2 * lam * τ)⌋₊
  have hl_ge_two : (2 : ℝ) ≤ l := by
    exact_mod_cast Nat.le_floor (by rw [Nat.cast_ofNat, le_div_iff₀ (by positivity)]; linarith)
  set Δt : ℝ := (l : ℝ) * τ
  have hΔt_pos : 0 < Δt := by positivity
  have hΔt_le : Δt ≤ 1 / (2 * lam) :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hτ.le).trans_eq
      (by field_simp [hlam.ne', hτ.ne'])
  have hΔt_gt : 1 / (4 * lam) < Δt := by
    have hlt2 : 1 / (2 * lam * τ) < 2 * (l : ℝ) := by
      linarith [Nat.lt_floor_add_one (1 / (2 * lam * τ))]
    calc 1 / (4 * lam) = (1 / (2 * lam * τ)) * (τ / 2) := by field_simp [hlam.ne', hτ.ne']; ring
      _ < (2 * (l : ℝ)) * (τ / 2) := mul_lt_mul_of_pos_right hlt2 (half_pos hτ)
      _ = Δt := by dsimp only [Δt]; ring
  have hΔt_lam_sq : 2 * Δt ^ 2 * lam ^ 2 ≤ 1 / 2 := by
    have h1 : Δt * lam ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hΔt_le hlam.le).trans_eq (by field_simp [hlam.ne'])
    nlinarith [mul_nonneg hΔt_pos.le hlam.le]
  rcases (isImplicitEulerSeq_iff Ω τ lam u₀ m₀ uSeq mSeq wSeq).mp hSeq with ⟨_, _, hsteps⟩
  let ESeq : ℕ → ℝ := fun j ↦ entropyFunctional Ω (uValSeq Ω u₀ uSeq j) (W1p.value (mSeq j))
  set A : ℝ := aprioriBlockConst (volume.real (Ω : Set E)) lam gradM0Sq
  have hrec : ∀ n : ℕ, macroBlockGradUSq Ω τ uSeq l n ≤ A * (2 : ℝ) ^ n +
      ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - k) * macroBlockGradUSq Ω τ uSeq l k := fun n ↦ by
    set φn : ℝ := macroBlockGradUSq Ω τ uSeq l n
    let Cn : ℝ := τ * volume.real (Ω : Set E) + 2 * τ * ‖W1p.gradient (mSeq (n * l))‖ ^ 2 +
      2 * τ ^ 2 * lam ^ 2 * (l : ℝ) * φn
    have hterm : ∀ i ∈ Finset.range l, τ * ‖W1p.gradient (uSeq (n * l + i + 1))‖ ^ 2 ≤
        Cn + (ESeq (n * l + i) - ESeq (n * l + (i + 1))) := fun i hi ↦ by
      have hmul := mul_le_mul_of_nonneg_left (grad_u_sq_le_of_isDiscreteEulerStep hτ hlam.le
        (hSeq.inAdmissibleBox_step (n * l + i)) (hsteps (n * l + i))) hτ.le
      have hgu' : τ * ‖W1p.gradient (uSeq (n * l + i + 1))‖ ^ 2 ≤
          τ * volume.real (Ω : Set E) + (ESeq (n * l + i) - ESeq (n * l + (i + 1))) +
            τ * ‖W1p.gradient (mSeq (n * l + (i + 1)))‖ ^ 2 := by
        dsimp only [ESeq]; rw [show n * l + (i + 1) = n * l + i + 1 by omega, uValSeq_succ]
        rw [mul_add, mul_add, mul_div_cancel₀ _ hτ.ne'] at hmul; linarith
      have hgm := mul_le_mul_of_nonneg_left (norm_grad_m_block_sq_le hτ hlam.le hSeq n l
        (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) hτ.le
      dsimp only [Cn]; linarith
    have hsum_le : φn ≤
        (l : ℝ) * Cn + ∑ i ∈ Finset.range l, (ESeq (n * l + i) - ESeq (n * l + (i + 1))) := by
      rw [show φn = ∑ i ∈ Finset.range l, τ * ‖W1p.gradient (uSeq (n * l + i + 1))‖ ^ 2 from
        macroBlockGradUSq_def Ω τ uSeq l n]
      simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
        Finset.sum_le_sum hterm
    have hlCn : (l : ℝ) * Cn = Δt * volume.real (Ω : Set E) +
        2 * Δt * ‖W1p.gradient (mSeq (n * l))‖ ^ 2 + 2 * Δt ^ 2 * lam ^ 2 * φn := by
      dsimp only [Cn, Δt]; ring
    have htele : (∑ i ∈ Finset.range l, (ESeq (n * l + i) - ESeq (n * l + (i + 1)))) ≤
        2 * volume.real (Ω : Set E) := by
      have hsub := Finset.sum_range_sub' (fun i ↦ ESeq (n * l + i)) l
      have hE0 := entropyFunctional_nonpos Ω (hSeq.inAdmissibleBox_step (n * l))
      have hEl : -2 * volume.real (Ω : Set E) ≤ ESeq (n * l + l) :=
        (abs_le.mp (abs_entropyFunctional_le Ω (hSeq.inAdmissibleBox_step (n * l + l)))).1.trans_eq'
          (by ring)
      simp only [Nat.add_zero] at hsub; linarith
    have habsorb : 2 * Δt ^ 2 * lam ^ 2 * φn ≤ (1 / 2) * φn :=
      mul_le_mul_of_nonneg_right hΔt_lam_sq (macroBlockGradUSq_nonneg hτ.le uSeq l n)
    have hcond_mul := mul_le_mul_of_nonneg_left (conditional_grad_m_sq_le hτ hlam.le hSeq n l)
      (by positivity : 0 ≤ 4 * Δt)
    rw [mul_add] at hcond_mul
    have hp1 : 2 * volume.real (Ω : Set E) * (2 + Δt) ≤
        (2 * volume.real (Ω : Set E) * (2 + 1 / (2 * lam))) * (2 : ℝ) ^ n :=
      (mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg zero_le_two measureReal_nonneg)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    have hp2 : (4 * Δt) * ((2 : ℝ) ^ n * ‖W1p.gradient m₀‖ ^ 2) ≤
        ((2 / lam) * gradM0Sq) * (2 : ℝ) ^ n := by
      have h4Δt : 4 * Δt ≤ 2 / lam :=
        (mul_le_mul_of_nonneg_left hΔt_le (by norm_num)).trans_eq (by ring)
      have hm_le : (2 : ℝ) ^ n * ‖W1p.gradient m₀‖ ^ 2 ≤ (2 : ℝ) ^ n * gradM0Sq :=
        mul_le_mul_of_nonneg_left hm0_grad (by positivity)
      exact (mul_le_mul h4Δt hm_le (by positivity) (by positivity)).trans_eq (by ring)
    have hp3 : (4 * Δt) * (τ * lam ^ 2 * (l : ℝ) *
          ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - k) * macroBlockGradUSq Ω τ uSeq l k) ≤
        ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - k) * macroBlockGradUSq Ω τ uSeq l k := by
      have hsum_nn : 0 ≤
          ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - k) * macroBlockGradUSq Ω τ uSeq l k :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg (by positivity) (macroBlockGradUSq_nonneg hτ.le uSeq l k)
      have hcoeff : 4 * Δt * (τ * lam ^ 2 * (l : ℝ)) ≤ 1 := by
        have heq : 4 * Δt * (τ * lam ^ 2 * (l : ℝ)) = 2 * (2 * Δt ^ 2 * lam ^ 2) := by
          dsimp only [Δt]; ring
        linarith
      simpa only [← mul_assoc] using mul_le_of_le_one_left hsum_nn hcoeff
    have hA_split : A * (2 : ℝ) ^ n =
        (2 * volume.real (Ω : Set E) * (2 + 1 / (2 * lam))) * (2 : ℝ) ^ n +
          ((2 / lam) * gradM0Sq) * (2 : ℝ) ^ n := by
      dsimp only [A]; rw [aprioriBlockConst_def]; ring
    linarith
  set M : ℕ := macroBlockCount T lam
  have hN_le_Ml : N ≤ M * l := by
    have hM_gt : 4 * lam * T < (M : ℝ) := by
      dsimp only [M]; rw [macroBlockCount_def, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hT_lt : T < ((M * l : ℕ) : ℝ) * τ :=
      calc T = (4 * lam * T) * (1 / (4 * lam)) := by field_simp [hlam.ne']
        _ < (M : ℝ) * Δt := mul_lt_mul'' hM_gt hΔt_gt (by positivity) (by positivity)
        _ = ((M * l : ℕ) : ℝ) * τ := by dsimp only [Δt]; push_cast; ring
    have hNτ : (N : ℝ) * τ = T := by rw [mul_comm]; exact div_mul_cancel₀ T hN_pos.ne'
    exact (Nat.cast_lt.mp (lt_of_mul_lt_mul_right (hNτ.trans_lt hT_lt) hτ.le)).le
  have hA_nn : 0 ≤ A := aprioriBlockConst_nonneg measureReal_nonneg hlam
    ((sq_nonneg _).trans hm0_grad)
  calc ‖piecewiseConstLp hT hN (fun k ↦ W1p.gradient (uSeq k))‖ ^ 2
      = ∑ j ∈ Finset.range N, τ * ‖W1p.gradient (uSeq (j + 1))‖ ^ 2 := by
          rw [norm_piecewiseConstLp_sq hT hN, Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (M * l), τ * ‖W1p.gradient (uSeq (j + 1))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le_Ml)
            fun _ _ _ ↦ by positivity
    _ = ∑ n ∈ Finset.range M, macroBlockGradUSq Ω τ uSeq l n :=
          sum_range_mul_eq_sum_macroBlockGradUSq Ω τ uSeq M l
    _ ≤ ∑ _ ∈ Finset.range M, A * (4 : ℝ) ^ M := Finset.sum_le_sum fun n hn ↦
          (dyadic_gronwall_bound hrec n).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hn).le) hA_nn)
    _ = aprioriBoundGradU Ω T lam gradM0Sq := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, aprioriBoundGradU_def]
          dsimp only [M, A]; ring

/-- Specialization of `norm_piecewiseConst_grad_u_sq_le` to `gradM0Sq = ‖W1p.gradient m₀‖ ^ 2`. -/
theorem norm_piecewiseConst_grad_u_sq_le_self {T : ℝ} (hT : 0 < T) {lam : ℝ} (hlam : 0 < lam)
    {N : ℕ} (hN : 0 < N) (hτ_small : T / N ≤ 1 / (4 * lam))
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq) :
    ‖piecewiseConstLp hT hN (fun k ↦ W1p.gradient (uSeq k))‖ ^ 2 ≤
      aprioriBoundGradU Ω T lam (‖W1p.gradient m₀‖ ^ 2) :=
  norm_piecewiseConst_grad_u_sq_le hT hlam hN hτ_small le_rfl hSeq

/-! ### 3. Uniform `L²(0, T; L²(Ω))` Estimate for `∇m_τ` and `L²(0, T; H¹(Ω))` Bounds -/

/-- Uniform `L²(0, T; L²(Ω))` estimate on `∇m_τ`: when `0 < T / N ≤ 1 / (4 * lam)` and
`‖∇m₀‖_{L²(Ω)}² ≤ gradM0Sq`, the piecewise-constant spatial gradient interpolation of `mSeq` is
bounded by `aprioriBoundGradM Ω T lam gradM0Sq`. -/
theorem norm_piecewiseConst_grad_m_sq_le {T : ℝ} (hT : 0 < T) {lam : ℝ} (hlam : 0 < lam)
    {N : ℕ} (hN : 0 < N) (hτ_small : T / N ≤ 1 / (4 * lam))
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2} {gradM0Sq : ℝ}
    (hm0_grad : ‖W1p.gradient m₀‖ ^ 2 ≤ gradM0Sq)
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq) :
    ‖piecewiseConstLp hT hN (fun k ↦ W1p.gradient (mSeq k))‖ ^ 2 ≤
      aprioriBoundGradM Ω T lam gradM0Sq := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set τ : ℝ := T / N
  have hτ : 0 < τ := div_pos hT hN_pos
  have hτN : τ * (N : ℝ) = T := div_mul_cancel₀ T hN_pos.ne'
  have hm0_eq : mSeq 0 = m₀ :=
    ((isImplicitEulerSeq_iff Ω τ lam u₀ m₀ uSeq mSeq wSeq).mp hSeq).2.1
  have hstep_sq : ∀ k ∈ Finset.range N, ‖W1p.gradient (mSeq (k + 1))‖ ^ 2 ≤
      2 * gradM0Sq +
        2 * T * lam ^ 2 * ‖piecewiseConstLp hT hN (fun i ↦ W1p.gradient (uSeq i))‖ ^ 2 := by
    intro k hk
    have hk_le : k + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hadd := norm_grad_m_add_le hτ hlam.le hSeq 0 (k + 1)
    simp only [Nat.zero_add, hm0_eq] at hadd
    set S : ℝ := ∑ i ∈ Finset.range (k + 1), ‖W1p.gradient (uSeq (i + 1))‖
    have hsq1 : ‖W1p.gradient (mSeq (k + 1))‖ ^ 2 ≤
        2 * ‖W1p.gradient m₀‖ ^ 2 + 2 * (τ * lam * S) ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hadd 2,
        sq_nonneg (‖W1p.gradient m₀‖ - τ * lam * S)]
    have hcs : S ^ 2 ≤
        ((k + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (k + 1), ‖W1p.gradient (uSeq (i + 1))‖ ^ 2 := by
      simpa [S] using sq_sum_le_card_mul_sum_sq (s := Finset.range (k + 1))
        (f := fun i ↦ ‖W1p.gradient (uSeq (i + 1))‖)
    have hcs_N : S ^ 2 ≤ (N : ℝ) * ∑ i ∈ Finset.range N, ‖W1p.gradient (uSeq (i + 1))‖ ^ 2 :=
      hcs.trans (mul_le_mul (Nat.cast_le.mpr hk_le)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_le) fun _ _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N))
    have hterm2 : 2 * (τ * lam * S) ^ 2 ≤
        2 * T * lam ^ 2 * ‖piecewiseConstLp hT hN (fun i ↦ W1p.gradient (uSeq i))‖ ^ 2 := by
      rw [norm_piecewiseConstLp_sq hT hN,
        show 2 * (τ * lam * S) ^ 2 = (2 * τ ^ 2 * lam ^ 2) * S ^ 2 by ring,
        show 2 * T * lam ^ 2 * (τ * ∑ i ∈ Finset.range N, ‖W1p.gradient (uSeq (i + 1))‖ ^ 2) =
          (2 * τ ^ 2 * lam ^ 2) *
            ((N : ℝ) * ∑ i ∈ Finset.range N, ‖W1p.gradient (uSeq (i + 1))‖ ^ 2) by
          rw [← hτN]; ring]
      exact mul_le_mul_of_nonneg_left hcs_N (by positivity)
    linarith
  have hgu_le := norm_piecewiseConst_grad_u_sq_le hT hlam hN hτ_small hm0_grad hSeq
  calc ‖piecewiseConstLp hT hN (fun k ↦ W1p.gradient (mSeq k))‖ ^ 2
      = τ * ∑ k ∈ Finset.range N, ‖W1p.gradient (mSeq (k + 1))‖ ^ 2 :=
          norm_piecewiseConstLp_sq hT hN _
    _ ≤ τ * ∑ _ ∈ Finset.range N, (2 * gradM0Sq +
          2 * T * lam ^ 2 * ‖piecewiseConstLp hT hN (fun i ↦ W1p.gradient (uSeq i))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_sq) hτ.le
    _ = 2 * T * gradM0Sq +
          2 * T ^ 2 * lam ^ 2 * ‖piecewiseConstLp hT hN (fun i ↦ W1p.gradient (uSeq i))‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, hτN]; ring
    _ ≤ aprioriBoundGradM Ω T lam gradM0Sq := by rw [aprioriBoundGradM_def]; gcongr

/-- Specialization of `norm_piecewiseConst_grad_m_sq_le` to `gradM0Sq = ‖W1p.gradient m₀‖ ^ 2`. -/
theorem norm_piecewiseConst_grad_m_sq_le_self {T : ℝ} (hT : 0 < T) {lam : ℝ} (hlam : 0 < lam)
    {N : ℕ} (hN : 0 < N) (hτ_small : T / N ≤ 1 / (4 * lam))
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq) :
    ‖piecewiseConstLp hT hN (fun k ↦ W1p.gradient (mSeq k))‖ ^ 2 ≤
      aprioriBoundGradM Ω T lam (‖W1p.gradient m₀‖ ^ 2) :=
  norm_piecewiseConst_grad_m_sq_le hT hlam hN hτ_small le_rfl hSeq

/-- Uniform `L²(0, T; H¹(Ω))` squared norm bound on the cell-density interpolation `u_τ`. -/
theorem norm_piecewiseConst_u_H1_sq_le {T : ℝ} (hT : 0 < T) {lam : ℝ} (hlam : 0 < lam)
    {N : ℕ} (hN : 0 < N) (hτ_small : T / N ≤ 1 / (4 * lam))
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2} {gradM0Sq : ℝ}
    (hm0_grad : ‖W1p.gradient m₀‖ ^ 2 ≤ gradM0Sq)
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq) :
    ‖piecewiseConstLp hT hN uSeq‖ ^ 2 ≤
      T * volume.real (Ω : Set E) + aprioriBoundGradU Ω T lam gradM0Sq := by
  rw [norm_piecewiseConst_w1p_sq_eq hT hN uSeq]
  refine add_le_add (norm_piecewiseConst_value_sq_le hT hN fun k ↦ ?_)
    (norm_piecewiseConst_grad_u_sq_le hT hlam hN hτ_small hm0_grad hSeq)
  simpa only [uValSeq_succ] using
    (norm_le_of_inAdmissibleBox Ω (hSeq.inAdmissibleBox_step (k + 1))).1

/-- Uniform `L²(0, T; H¹(Ω))` squared norm bound on the ECM-density interpolation `m_τ`. -/
theorem norm_piecewiseConst_m_H1_sq_le {T : ℝ} (hT : 0 < T) {lam : ℝ} (hlam : 0 < lam)
    {N : ℕ} (hN : 0 < N) (hτ_small : T / N ≤ 1 / (4 * lam))
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2} {gradM0Sq : ℝ}
    (hm0_grad : ‖W1p.gradient m₀‖ ^ 2 ≤ gradM0Sq)
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq) :
    ‖piecewiseConstLp hT hN mSeq‖ ^ 2 ≤
      T * volume.real (Ω : Set E) + aprioriBoundGradM Ω T lam gradM0Sq := by
  rw [norm_piecewiseConst_w1p_sq_eq hT hN mSeq]
  refine add_le_add (norm_piecewiseConst_value_sq_le hT hN fun k ↦ ?_)
    (norm_piecewiseConst_grad_m_sq_le hT hlam hN hτ_small hm0_grad hSeq)
  exact (norm_le_of_inAdmissibleBox Ω (hSeq.inAdmissibleBox_step (k + 1))).2

end GradUEstimate

/-! ### 4. Discrete Weak PDE Identity and Uniform Time-Difference Bounds -/

section TimeRegularity

private lemma four_add_sq_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Ω : Opens E}

private lemma stepFlux_norm_ae {τ lam : ℝ}
    {u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))} {u_k m_k w_k : W1p volume Ω 2}
    (hstep : IsDiscreteEulerStep Ω τ lam u_prev m_prev u_k m_k w_k) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ‖(1 - W1p.value m_k x) • W1p.gradient u_k x + W1p.value u_k x • W1p.gradient m_k x‖ ≤
        1 * ‖W1p.gradient u_k x‖ + 1 * ‖W1p.gradient m_k x‖ := by
  filter_upwards [(inStrictAdmissibleBox_def Ω _ _).mp hstep.inStrictAdmissibleBox] with x hx
  have hm1 : |1 - W1p.value m_k x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hx.2.2], by linarith⟩
  have hu1 : |W1p.value u_k x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [hx.2.1, hx.2.2]⟩
  exact (norm_add_le _ _).trans <| by
    simp only [norm_smul, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_right hm1 (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hu1 (norm_nonneg _))

private lemma memLp_stepFlux {τ lam : ℝ}
    {u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))} {u_k m_k w_k : W1p volume Ω 2}
    (hstep : IsDiscreteEulerStep Ω τ lam u_prev m_prev u_k m_k w_k) :
    MemLp (fun x ↦ (1 - W1p.value m_k x) • W1p.gradient u_k x +
      W1p.value u_k x • W1p.gradient m_k x) 2 (volume.restrict (Ω : Set E)) :=
  MemLp.mono' ((Lp.memLp (W1p.gradient u_k)).norm.add (Lp.memLp (W1p.gradient m_k)).norm)
    (((aestronglyMeasurable_const.sub (Lp.aestronglyMeasurable (W1p.value m_k))).smul
        (Lp.aestronglyMeasurable (W1p.gradient u_k))).add
      ((Lp.aestronglyMeasurable (W1p.value u_k)).smul (Lp.aestronglyMeasurable (W1p.gradient m_k))))
    ((stepFlux_norm_ae hstep).mono fun x hx ↦ by
      simpa only [Pi.add_apply, one_mul] using hx)

private lemma stepReaction_norm_le_one_ae {τ lam : ℝ}
    {u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))} {u_k m_k w_k : W1p volume Ω 2}
    (hstep : IsDiscreteEulerStep Ω τ lam u_prev m_prev u_k m_k w_k) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ‖W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x))‖ ≤ (1 : ℝ) := by
  filter_upwards [(inStrictAdmissibleBox_def Ω _ _).mp hstep.inStrictAdmissibleBox] with x hx
  have hu1 : W1p.value u_k x ≤ 1 := by linarith [hx.2.1, hx.2.2]
  have hρ0 : 0 ≤ 1 - (W1p.value u_k x + W1p.value m_k x) := sub_nonneg.mpr hx.2.2.le
  have hρ1 : 1 - (W1p.value u_k x + W1p.value m_k x) ≤ 1 := by linarith [hx.1, hx.2.1]
  rw [Real.norm_of_nonneg (mul_nonneg hx.1.le hρ0)]; nlinarith

/-- Pointwise a.e. ECM discrete ODE formula for `discreteBackwardDiff` on `mSeq`. -/
theorem discreteBackwardDiff_m_ae {T : ℝ} {N : ℕ} {lam : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2} {k : ℕ}
    (hstep : IsDiscreteEulerStep Ω (T / N) lam (uValSeq Ω u₀ uSeq k) (W1p.value (mSeq k))
      (uSeq (k + 1)) (mSeq (k + 1)) (wSeq (k + 1))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set E),
      discreteBackwardDiff T N (fun j ↦ W1p.value (mSeq j)) (k + 1) x =
        -lam * W1p.value (mSeq (k + 1)) x * W1p.value (uSeq (k + 1)) x := by
  have hm_ode :=
    ((isDiscreteEulerStep_iff Ω (T / N) lam (uValSeq Ω u₀ uSeq k) (W1p.value (mSeq k))
      (uSeq (k + 1)) (mSeq (k + 1)) (wSeq (k + 1))).mp hstep).2.2.2
  rw [discreteBackwardDiff_succ]
  filter_upwards [Lp.coeFn_smul (T / N)⁻¹ (W1p.value (mSeq (k + 1)) - W1p.value (mSeq k)),
    Lp.coeFn_sub (W1p.value (mSeq (k + 1))) (W1p.value (mSeq k)), hm_ode]
    with x hsmul hsub hode
  rw [hsmul, Pi.smul_apply, hsub, Pi.sub_apply, smul_eq_mul, inv_mul_eq_div, hode]

/-- Almost-everywhere on `(0, T)` and `Ω` discrete ECM ODE identity for the piecewise-constant
interpolations of an implicit Euler sequence. -/
theorem piecewiseConst_timeDeriv_m_ae {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {lam : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set E),
      piecewiseConstLp hT hN (discreteBackwardDiff T N (fun j ↦ W1p.value (mSeq j))) t x =
        -lam * W1p.value (piecewiseConstLp hT hN mSeq t) x *
          W1p.value (piecewiseConstLp hT hN uSeq t) x := by
  rcases (isImplicitEulerSeq_iff Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq).mp hSeq with ⟨_, _, hsteps⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr
      ((iUnion_timeCell_ae_eq_Ioo hT hN).mono fun _ h ↦ h.mpr),
    piecewiseConstLp_apply_ae_mem hT hN uSeq, piecewiseConstLp_apply_ae_mem hT hN mSeq,
    piecewiseConstLp_apply_ae_mem hT hN (discreteBackwardDiff T N (fun j ↦ W1p.value (mSeq j)))]
    with t htU hu hm hdm
  rcases mem_iUnion₂.mp htU with ⟨k, hk_mem, htk⟩
  have hk : k < N := Finset.mem_range.mp hk_mem
  rw [hu k hk htk, hm k hk htk, hdm k hk htk]
  exact discreteBackwardDiff_m_ae (hsteps k)

variable [IsFiniteMeasure (volume.restrict (Ω : Set E))]

private lemma memLp_stepReaction {τ lam : ℝ}
    {u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))} {u_k m_k w_k : W1p volume Ω 2}
    (hstep : IsDiscreteEulerStep Ω τ lam u_prev m_prev u_k m_k w_k) :
    MemLp (fun x ↦ W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x))) 2
      (volume.restrict (Ω : Set E)) :=
  MemLp.of_bound
    ((Lp.aestronglyMeasurable (W1p.value u_k)).mul
      (aestronglyMeasurable_const.sub
        ((Lp.aestronglyMeasurable (W1p.value u_k)).add (Lp.aestronglyMeasurable (W1p.value m_k)))))
    1 (stepReaction_norm_le_one_ae hstep)

/-- Step-wise discrete dual PDE identity: the Gelfand-dual evaluation of the backward time
difference `discreteBackwardDiff T N (uValSeq Ω u₀ uSeq) (k + 1)` against `φ ∈ H¹(Ω)` equals the
negative regularizing pairing minus the cross-diffusion flux pairing plus the reaction pairing. -/
theorem discrete_u_dual_apply {T : ℝ} {N : ℕ} {lam : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2} {k : ℕ}
    (hstep : IsDiscreteEulerStep Ω (T / N) lam (uValSeq Ω u₀ uSeq k) (W1p.value (mSeq k))
      (uSeq (k + 1)) (mSeq (k + 1)) (wSeq (k + 1))) (φ : W1p volume Ω 2) :
    ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (discreteBackwardDiff T N (uValSeq Ω u₀ uSeq) (k + 1))) φ =
      -(T / N) * (∫ x in (Ω : Set E),
          (⟪W1p.gradient (wSeq (k + 1)) x, W1p.gradient φ x⟫_ℝ +
            W1p.value (wSeq (k + 1)) x * W1p.value φ x)) -
        (∫ x in (Ω : Set E),
          ⟪(1 - W1p.value (mSeq (k + 1)) x) • W1p.gradient (uSeq (k + 1)) x +
              W1p.value (uSeq (k + 1)) x • W1p.gradient (mSeq (k + 1)) x,
            W1p.gradient φ x⟫_ℝ) +
        ∫ x in (Ω : Set E), W1p.value (uSeq (k + 1)) x *
          (1 - (W1p.value (uSeq (k + 1)) x + W1p.value (mSeq (k + 1)) x)) * W1p.value φ x := by
  set τ : ℝ := T / N
  set u_k := uSeq (k + 1); set m_k := mSeq (k + 1); set w_k := wSeq (k + 1)
  set u_prev := uValSeq Ω u₀ uSeq k
  have hpde := ((isDiscreteEulerStep_iff Ω τ lam u_prev (W1p.value (mSeq k)) u_k m_k w_k).mp
    hstep).2.2.1 φ
  have hdual_eq :
      ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (discreteBackwardDiff T N (uValSeq Ω u₀ uSeq) (k + 1))) φ =
        ∫ x in (Ω : Set E), ((W1p.value u_k x - u_prev x) / τ) * W1p.value φ x := by
    rw [ContinuousLinearMap.gelfandDual_apply, W1p.valueL_apply, L2.inner_def,
      discreteBackwardDiff_succ, uValSeq_succ]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul τ⁻¹ (W1p.value u_k - u_prev),
      Lp.coeFn_sub (W1p.value u_k) u_prev] with x hsmul hsub
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hsmul, Pi.smul_apply, hsub, Pi.sub_apply, smul_eq_mul]; dsimp only [τ]; ring
  have hint_reg : Integrable
      (fun x ↦ ⟪W1p.gradient w_k x, W1p.gradient φ x⟫_ℝ + W1p.value w_k x * W1p.value φ x)
      (volume.restrict (Ω : Set E)) :=
    (L2.integrable_inner (𝕜 := ℝ) (W1p.gradient w_k) (W1p.gradient φ)).add
      ((Lp.memLp (W1p.value w_k)).integrable_mul (Lp.memLp (W1p.value φ)))
  have hint_flux : Integrable
      (fun x ↦ ⟪(1 - W1p.value m_k x) • W1p.gradient u_k x +
          W1p.value u_k x • W1p.gradient m_k x, W1p.gradient φ x⟫_ℝ)
      (volume.restrict (Ω : Set E)) :=
    (L2.integrable_inner (𝕜 := ℝ) ((memLp_stepFlux hstep).toLp _) (W1p.gradient φ)).congr
      ((memLp_stepFlux hstep).coeFn_toLp.mono fun x hx ↦ congrArg (⟪·, W1p.gradient φ x⟫_ℝ) hx)
  have hint_reac : Integrable
      (fun x ↦ W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) * W1p.value φ x)
      (volume.restrict (Ω : Set E)) :=
    (memLp_stepReaction hstep).integrable_mul (Lp.memLp (W1p.value φ))
  have hint_diff : Integrable (fun x ↦ ((W1p.value u_k x - u_prev x) / τ) * W1p.value φ x)
      (volume.restrict (Ω : Set E)) :=
    ((((Lp.memLp (W1p.value u_k)).sub (Lp.memLp u_prev)).integrable_mul
      (Lp.memLp (W1p.value φ))).div_const τ).congr (Eventually.of_forall fun _ ↦ by dsimp; ring)
  have hlhs :
      (∫ x in (Ω : Set E),
          ((τ + W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x))) *
              ⟪W1p.gradient w_k x, W1p.gradient φ x⟫_ℝ + τ * W1p.value w_k x * W1p.value φ x)) =
        τ * (∫ x in (Ω : Set E),
            (⟪W1p.gradient w_k x, W1p.gradient φ x⟫_ℝ + W1p.value w_k x * W1p.value φ x)) +
          ∫ x in (Ω : Set E), ⟪(1 - W1p.value m_k x) • W1p.gradient u_k x +
            W1p.value u_k x • W1p.gradient m_k x, W1p.gradient φ x⟫_ℝ := by
    have hae :
        (fun x ↦ (τ + W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x))) *
            ⟪W1p.gradient w_k x, W1p.gradient φ x⟫_ℝ + τ * W1p.value w_k x * W1p.value φ x) =ᵐ[
          volume.restrict (Ω : Set E)] fun x ↦
            τ * (⟪W1p.gradient w_k x, W1p.gradient φ x⟫_ℝ + W1p.value w_k x * W1p.value φ x) +
              ⟪(1 - W1p.value m_k x) • W1p.gradient u_k x +
                W1p.value u_k x • W1p.gradient m_k x, W1p.gradient φ x⟫_ℝ := by
      filter_upwards [hstep.mobility_gradient_w_ae] with x hmob
      rw [← hmob, real_inner_smul_left]; ring
    rw [integral_congr_ae hae, integral_add (hint_reg.const_mul τ) hint_flux, integral_const_mul]
  have hrhs :
      (∫ x in (Ω : Set E),
          (W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) -
              (W1p.value u_k x - u_prev x) / τ) * W1p.value φ x) =
        (∫ x in (Ω : Set E),
            W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) * W1p.value φ x) -
          ∫ x in (Ω : Set E), ((W1p.value u_k x - u_prev x) / τ) * W1p.value φ x := by
    rw [show (fun x ↦ (W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) -
            (W1p.value u_k x - u_prev x) / τ) * W1p.value φ x) =
        fun x ↦ W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) * W1p.value φ x -
          ((W1p.value u_k x - u_prev x) / τ) * W1p.value φ x by ext x; ring,
      integral_sub hint_reac hint_diff]
  rw [hlhs, hrhs] at hpde; rw [hdual_eq]; dsimp only [τ] at hpde ⊢; linarith

private lemma piecewiseConst_dual_step_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (dualSeq : ℕ → StrongDual ℝ V) (uSeq mSeq wSeq : ℕ → V)
    (R : V → V → V → V → ℝ)
    (hstep : ∀ k < N, ∀ φ : V, dualSeq (k + 1) φ = R (uSeq (k + 1)) (mSeq (k + 1)) (wSeq (k + 1)) φ)
    (ψ : ℝ → V) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      (piecewiseConstLp hT hN dualSeq t) (ψ t) =
        R (piecewiseConstLp hT hN uSeq t) (piecewiseConstLp hT hN mSeq t)
          (piecewiseConstLp hT hN wSeq t) (ψ t) := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr
      ((iUnion_timeCell_ae_eq_Ioo hT hN).mono fun _ h ↦ h.mpr),
    piecewiseConstLp_apply_ae_mem hT hN uSeq, piecewiseConstLp_apply_ae_mem hT hN mSeq,
    piecewiseConstLp_apply_ae_mem hT hN wSeq, piecewiseConstLp_apply_ae_mem hT hN dualSeq]
    with t htU hu hm hw hdu
  rcases mem_iUnion₂.mp htU with ⟨k, hk_mem, htk⟩
  have hk : k < N := Finset.mem_range.mp hk_mem
  rw [hdu k hk htk, hu k hk htk, hm k hk htk, hw k hk htk]
  exact hstep k hk (ψ t)

/-- Almost-everywhere on `(0, T)` weak PDE identity for the piecewise-constant interpolations of
an implicit Euler sequence tested against any time-dependent family `ψ : ℝ → H¹(Ω)`. -/
theorem piecewiseConst_timeDeriv_u_apply_ae {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) {lam : ℝ}
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq) (ψ : ℝ → W1p volume Ω 2) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      (piecewiseConstLp hT hN
          (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
            (discreteBackwardDiff T N (uValSeq Ω u₀ uSeq) k)) t) (ψ t) =
        -(T / N) * (∫ x in (Ω : Set E),
            (⟪W1p.gradient (piecewiseConstLp hT hN wSeq t) x, W1p.gradient (ψ t) x⟫_ℝ +
              W1p.value (piecewiseConstLp hT hN wSeq t) x * W1p.value (ψ t) x)) -
          (∫ x in (Ω : Set E),
            ⟪(1 - W1p.value (piecewiseConstLp hT hN mSeq t) x) •
                  W1p.gradient (piecewiseConstLp hT hN uSeq t) x +
                W1p.value (piecewiseConstLp hT hN uSeq t) x •
                  W1p.gradient (piecewiseConstLp hT hN mSeq t) x, W1p.gradient (ψ t) x⟫_ℝ) +
          ∫ x in (Ω : Set E), W1p.value (piecewiseConstLp hT hN uSeq t) x *
            (1 - (W1p.value (piecewiseConstLp hT hN uSeq t) x +
              W1p.value (piecewiseConstLp hT hN mSeq t) x)) * W1p.value (ψ t) x := by
  rcases (isImplicitEulerSeq_iff Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq).mp hSeq with ⟨_, _, hsteps⟩
  exact piecewiseConst_dual_step_ae hT hN _ uSeq mSeq wSeq
    (fun u m w φ ↦
      -(T / N) * (∫ x in (Ω : Set E),
          (⟪W1p.gradient w x, W1p.gradient φ x⟫_ℝ + W1p.value w x * W1p.value φ x)) -
        (∫ x in (Ω : Set E),
          ⟪(1 - W1p.value m x) • W1p.gradient u x + W1p.value u x • W1p.gradient m x,
            W1p.gradient φ x⟫_ℝ) +
        ∫ x in (Ω : Set E), W1p.value u x *
          (1 - (W1p.value u x + W1p.value m x)) * W1p.value φ x)
    (fun k _ φ ↦ discrete_u_dual_apply (hsteps k) φ) ψ

/-- Single-step `(H¹(Ω))'` dual operator-norm bound on the discrete backward time difference of
`u`. -/
theorem norm_gelfandDual_discreteBackwardDiff_u_le {T : ℝ} (hT : 0 < T) {N : ℕ}
    {lam : ℝ} {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2} {k : ℕ}
    (hstep : IsDiscreteEulerStep Ω (T / N) lam (uValSeq Ω u₀ uSeq k) (W1p.value (mSeq k))
      (uSeq (k + 1)) (mSeq (k + 1)) (wSeq (k + 1))) :
    ‖(W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
        (discreteBackwardDiff T N (uValSeq Ω u₀ uSeq) (k + 1))‖ ≤
      (T / N) * ‖wSeq (k + 1)‖ + ‖W1p.gradient (uSeq (k + 1))‖ +
        ‖W1p.gradient (mSeq (k + 1))‖ + Real.sqrt (volume.real (Ω : Set E)) := by
  have hτ_nn : 0 ≤ T / N := div_nonneg hT.le (Nat.cast_nonneg N)
  set u_k := uSeq (k + 1); set m_k := mSeq (k + 1); set w_k := wSeq (k + 1)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
  rw [Real.norm_eq_abs, discrete_u_dual_apply hstep φ]
  have hreg_le :
      |∫ x in (Ω : Set E),
          (⟪W1p.gradient w_k x, W1p.gradient φ x⟫_ℝ + W1p.value w_k x * W1p.value φ x)| ≤
        ‖w_k‖ * ‖φ‖ := by
    have hint_val : Integrable (fun x ↦ W1p.value w_k x * W1p.value φ x)
        (volume.restrict (Ω : Set E)) :=
      (Lp.memLp (W1p.value w_k)).integrable_mul (Lp.memLp (W1p.value φ))
    rw [integral_add (L2.integrable_inner (𝕜 := ℝ) (W1p.gradient w_k) (W1p.gradient φ)) hint_val,
      ← L2.inner_def (𝕜 := ℝ), ← W1p.inner_value_eq_setIntegral]
    have hsq : (‖W1p.gradient w_k‖ * ‖W1p.gradient φ‖ + ‖W1p.value w_k‖ * ‖W1p.value φ‖) ^ 2 ≤
        (‖w_k‖ * ‖φ‖) ^ 2 := by
      rw [mul_pow, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w_k,
        W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq φ]
      nlinarith [sq_nonneg
        (‖W1p.gradient w_k‖ * ‖W1p.value φ‖ - ‖W1p.value w_k‖ * ‖W1p.gradient φ‖)]
    exact (abs_add_le _ _).trans ((add_le_add
      (abs_real_inner_le_norm (W1p.gradient w_k) (W1p.gradient φ))
      (abs_real_inner_le_norm (W1p.value w_k) (W1p.value φ))).trans
      (nonneg_le_nonneg_of_sq_le_sq (by positivity) (by rwa [← sq, ← sq])))
  let fluxLp := (memLp_stepFlux hstep).toLp _
  have hflux_norm : ‖fluxLp‖ ≤ ‖W1p.gradient u_k‖ + ‖W1p.gradient m_k‖ := by
    simpa only [one_mul] using Lp.norm_le_add_of_ae_norm_le (f := fluxLp) (g := W1p.gradient u_k)
      (h := W1p.gradient m_k) zero_le_one zero_le_one <| by
        filter_upwards [(memLp_stepFlux hstep).coeFn_toLp, stepFlux_norm_ae hstep] with x hcoe hx
        rwa [hcoe]
  have hflux_le :
      |∫ x in (Ω : Set E), ⟪(1 - W1p.value m_k x) • W1p.gradient u_k x +
          W1p.value u_k x • W1p.gradient m_k x, W1p.gradient φ x⟫_ℝ| ≤
        (‖W1p.gradient u_k‖ + ‖W1p.gradient m_k‖) * ‖φ‖ := by
    rw [show (∫ x in (Ω : Set E), ⟪(1 - W1p.value m_k x) • W1p.gradient u_k x +
          W1p.value u_k x • W1p.gradient m_k x, W1p.gradient φ x⟫_ℝ) = ⟪fluxLp, W1p.gradient φ⟫_ℝ by
      rw [L2.inner_def (𝕜 := ℝ)]
      exact integral_congr_ae ((memLp_stepFlux hstep).coeFn_toLp.mono fun x hx ↦
        (congrArg (⟪·, W1p.gradient φ x⟫_ℝ) hx).symm)]
    exact (abs_real_inner_le_norm fluxLp (W1p.gradient φ)).trans
      (mul_le_mul hflux_norm (W1p.norm_gradient_le φ) (norm_nonneg _) (by positivity))
  let reacLp := (memLp_stepReaction hstep).toLp _
  have hreac_norm : ‖reacLp‖ ≤ Real.sqrt (volume.real (Ω : Set E)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [(memLp_stepReaction hstep).norm_toLp_sq]
    exact (integral_mono_ae (memLp_stepReaction hstep).norm.integrable_sq (integrable_const 1)
      ((stepReaction_norm_le_one_ae hstep).mono fun _ hx ↦ pow_le_one₀ (norm_nonneg _) hx)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_one])
  have hreac_le :
      |∫ x in (Ω : Set E),
          W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) * W1p.value φ x| ≤
        Real.sqrt (volume.real (Ω : Set E)) * ‖φ‖ := by
    rw [show (∫ x in (Ω : Set E),
          W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) * W1p.value φ x) =
        ⟪reacLp, W1p.value φ⟫_ℝ by
      rw [L2.inner_def (𝕜 := ℝ)]
      refine integral_congr_ae ((memLp_stepReaction hstep).coeFn_toLp.mono fun x hx ↦ ?_)
      simp only [RCLike.inner_apply, conj_trivial]; change _ = W1p.value φ x * reacLp x
      rw [hx]; ring]
    exact (abs_real_inner_le_norm reacLp (W1p.value φ)).trans
      (mul_le_mul hreac_norm (W1p.norm_value_le φ) (norm_nonneg _) (by positivity))
  have htri : ∀ a b c : ℝ, |-(T / N) * a - b + c| ≤ (T / N) * |a| + |b| + |c| := fun a b c ↦
    (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans_eq
      (by rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hτ_nn])) le_rfl)
  have h1 := htri
    (∫ x in (Ω : Set E),
      (⟪W1p.gradient w_k x, W1p.gradient φ x⟫_ℝ + W1p.value w_k x * W1p.value φ x))
    (∫ x in (Ω : Set E), ⟪(1 - W1p.value m_k x) • W1p.gradient u_k x +
      W1p.value u_k x • W1p.gradient m_k x, W1p.gradient φ x⟫_ℝ)
    (∫ x in (Ω : Set E),
      W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) * W1p.value φ x)
  linarith [mul_le_mul_of_nonneg_left hreg_le hτ_nn]

/-- Uniform `L²(0, T; (H¹(Ω))')` squared norm bound on the piecewise-constant discrete time
difference of `u_τ` when `0 < T / N ≤ 1 / (4 * lam)`. -/
theorem norm_piecewiseConst_timeDeriv_u_sq_le {T : ℝ} (hT : 0 < T) {lam : ℝ} (hlam : 0 < lam)
    {N : ℕ} (hN : 0 < N) (hτ_small : T / N ≤ 1 / (4 * lam))
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2} {gradM0Sq : ℝ}
    (hm0_grad : ‖W1p.gradient m₀‖ ^ 2 ≤ gradM0Sq)
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq) :
    ‖piecewiseConstLp hT hN
        (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (discreteBackwardDiff T N (uValSeq Ω u₀ uSeq) k))‖ ^ 2 ≤
      aprioriBoundTimeDerivU Ω T lam gradM0Sq := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set τ : ℝ := T / N
  have hτ : 0 < τ := div_pos hT hN_pos
  have hτ_le_T : τ ≤ T := div_le_self hT.le (by exact_mod_cast hN)
  rcases (isImplicitEulerSeq_iff Ω τ lam u₀ m₀ uSeq mSeq wSeq).mp hSeq with ⟨_, _, hsteps⟩
  let dualSeq : ℕ → StrongDual ℝ (W1p volume Ω 2) :=
    fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
      (discreteBackwardDiff T N (uValSeq Ω u₀ uSeq) k)
  have hstep_sq : ∀ k ∈ Finset.range N, ‖dualSeq (k + 1)‖ ^ 2 ≤
      4 * (τ ^ 2 * ‖wSeq (k + 1)‖ ^ 2 + ‖W1p.gradient (uSeq (k + 1))‖ ^ 2 +
        ‖W1p.gradient (mSeq (k + 1))‖ ^ 2 + volume.real (Ω : Set E)) := fun k _ ↦
    ((pow_le_pow_left₀ (norm_nonneg _)
      (norm_gelfandDual_discreteBackwardDiff_u_le hT (hsteps k)) 2).trans
      (four_add_sq_le _ _ _ _)).trans_eq (by rw [mul_pow, Real.sq_sqrt measureReal_nonneg])
  have hw_term : τ ^ 2 * (τ * ∑ k ∈ Finset.range N, ‖wSeq (k + 1)‖ ^ 2) ≤
      T * volume.real (Ω : Set E) * (T + 2) := by
    rw [show τ ^ 2 * (τ * ∑ k ∈ Finset.range N, ‖wSeq (k + 1)‖ ^ 2) =
        τ * (τ * ‖piecewiseConstLp hT hN wSeq‖ ^ 2) by rw [norm_piecewiseConstLp_sq hT hN]; ring]
    exact (mul_le_mul hτ_le_T (tau_mul_norm_piecewiseConst_w_sq_le hT hN hlam.le hSeq)
      (by positivity) hT.le).trans_eq (by ring)
  have hgu_le := norm_piecewiseConst_grad_u_sq_le hT hlam hN hτ_small hm0_grad hSeq
  have hgm_le := norm_piecewiseConst_grad_m_sq_le hT hlam hN hτ_small hm0_grad hSeq
  have hτN : τ * (N : ℝ) = T := div_mul_cancel₀ T hN_pos.ne'
  change ‖piecewiseConstLp hT hN dualSeq‖ ^ 2 ≤ _
  rw [norm_piecewiseConstLp_sq hT hN dualSeq, aprioriBoundTimeDerivU_def]
  rw [norm_piecewiseConstLp_sq hT hN] at hgu_le hgm_le
  have hsum_le := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_sq) hτ.le
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum_le
  have hlin : τ * (4 * (τ ^ 2 * ∑ k ∈ Finset.range N, ‖wSeq (k + 1)‖ ^ 2 +
        ∑ k ∈ Finset.range N, ‖W1p.gradient (uSeq (k + 1))‖ ^ 2 +
        ∑ k ∈ Finset.range N, ‖W1p.gradient (mSeq (k + 1))‖ ^ 2 +
        (N : ℝ) * volume.real (Ω : Set E))) =
      4 * (τ ^ 2 * (τ * ∑ k ∈ Finset.range N, ‖wSeq (k + 1)‖ ^ 2) +
        τ * ∑ k ∈ Finset.range N, ‖W1p.gradient (uSeq (k + 1))‖ ^ 2 +
        τ * ∑ k ∈ Finset.range N, ‖W1p.gradient (mSeq (k + 1))‖ ^ 2 +
        (τ * (N : ℝ)) * volume.real (Ω : Set E)) := by ring
  rw [hlin, hτN] at hsum_le; linarith

/-- Specialization of `norm_piecewiseConst_timeDeriv_u_sq_le` to
`gradM0Sq = ‖W1p.gradient m₀‖ ^ 2`. -/
theorem norm_piecewiseConst_timeDeriv_u_sq_le_self {T : ℝ} (hT : 0 < T) {lam : ℝ} (hlam : 0 < lam)
    {N : ℕ} (hN : 0 < N) (hτ_small : T / N ≤ 1 / (4 * lam))
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq) :
    ‖piecewiseConstLp hT hN
        (fun k ↦ (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).gelfandDual
          (discreteBackwardDiff T N (uValSeq Ω u₀ uSeq) k))‖ ^ 2 ≤
      aprioriBoundTimeDerivU Ω T lam (‖W1p.gradient m₀‖ ^ 2) :=
  norm_piecewiseConst_timeDeriv_u_sq_le hT hlam hN hτ_small le_rfl hSeq

/-- Uniform `L²(0, T; L²(Ω))` squared norm bound on the piecewise-constant discrete time
difference of `m_τ`. -/
theorem norm_piecewiseConst_timeDeriv_m_sq_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {lam : ℝ} {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq) :
    ‖piecewiseConstLp hT hN (discreteBackwardDiff T N (fun k ↦ W1p.value (mSeq k)))‖ ^ 2 ≤
      aprioriBoundTimeDerivM Ω T lam := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases (isImplicitEulerSeq_iff Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq).mp hSeq with ⟨_, _, hsteps⟩
  have hstep_sq : ∀ k ∈ Finset.range N,
      ‖discreteBackwardDiff T N (fun j ↦ W1p.value (mSeq j)) (k + 1)‖ ^ 2 ≤
        lam ^ 2 * volume.real (Ω : Set E) := by
    intro k _
    let d_k := discreteBackwardDiff T N (fun j ↦ W1p.value (mSeq j)) (k + 1)
    rw [← Lp.integral_norm_sq_eq_norm_sq d_k]
    have hae : ∀ᵐ x ∂volume.restrict (Ω : Set E), ‖d_k x‖ ^ 2 ≤ lam ^ 2 := by
      filter_upwards [discreteBackwardDiff_m_ae (hsteps k),
        (inStrictAdmissibleBox_def Ω _ _).mp (hsteps k).inStrictAdmissibleBox] with x hdm hkx
      rw [hdm, Real.norm_eq_abs, sq_abs]
      have hu1 : W1p.value (uSeq (k + 1)) x ≤ 1 := by linarith [hkx.2.1, hkx.2.2]
      have hm1 : W1p.value (mSeq (k + 1)) x ≤ 1 := by linarith [hkx.1, hkx.2.2]
      have hsq_prod : (W1p.value (mSeq (k + 1)) x * W1p.value (uSeq (k + 1)) x) ^ 2 ≤ 1 :=
        pow_le_one₀ (mul_nonneg hkx.2.1.le hkx.1.le) (by nlinarith [hkx.1, hkx.2.1])
      calc (-lam * W1p.value (mSeq (k + 1)) x * W1p.value (uSeq (k + 1)) x) ^ 2
          = lam ^ 2 * (W1p.value (mSeq (k + 1)) x * W1p.value (uSeq (k + 1)) x) ^ 2 := by ring
        _ ≤ lam ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq_prod (sq_nonneg lam)
        _ = lam ^ 2 := mul_one _
    exact (integral_mono_ae (Lp.memLp d_k).norm.integrable_sq (integrable_const (lam ^ 2))
      hae).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  rw [norm_piecewiseConstLp_sq hT hN, aprioriBoundTimeDerivM_def]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_sq)
    (div_nonneg hT.le hN_pos.le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
    div_mul_cancel₀ T hN_pos.ne']

end TimeRegularity

end Papers.arxiv_2407_11228

end
