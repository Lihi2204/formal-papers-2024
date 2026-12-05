module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Perelli, Carola-Bibiane
   Schonlieb, Matthias J. Ehrhardt, "Stochastic Multiresolution Image Sketching for Inverse
   Imaging Problems", arXiv:2412.10249, https://arxiv.org/abs/2412.10249. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Alessandro Perelli, Carola-Bibiane Schönlieb, and Matthias J. Ehrhardt,
"Stochastic Multiresolution Image Sketching for Inverse Imaging Problems",
arXiv:2412.10249 (v1), https://arxiv.org/abs/2412.10249.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv_2412_10249/README.md.
-/

public import Papers.arxiv_2412_10249.SaddleOperator
public import Papers.arxiv_2412_10249.StepSizeRange
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Linear Convergence of Normalized Primal-Dual SAGA

This module formalizes the variance bound, one-step iterate and gradient-memory contraction
estimates, and linear convergence theorem for normalized primal-dual SAGA
(`Sec3_Convergence_Analysis.tex`, Section 3.4) from `arXiv:2412.10249v1` in
`namespace Papers.arxiv_2412_10249`.

## Main declarations

* `finWeightedExpectation`, `finWeightedExpectation_norm_sub_sq_eq`,
  `finWeightedExpectation_norm_sub_sq_le`, `integral_norm_sub_integral_sq_le`:
  variance-by-second-moment inequality $\mathbb{E}\|X - \mathbb{E}X\|^2 \le \mathbb{E}\|X\|^2$
  both for finite probability distributions and for square-integrable Hilbert-space-valued random
  variables on a probability space (Lemma 3.4).
* `iterErrorSq`, `gradErrorSq`, `lyapunovPotential`: iterate error $\Delta_k = \|z^k - z^*\|^2$,
  gradient-memory error $\Gamma_k = \sum_{i=1}^n p_i^{-1} \|B_i z^* - g_i^k\|^2$, and combined
  Lyapunov potential $\Delta_k + b \Gamma_k$.
* `expected_iterErrorSq_succ_le`: one-step conditional expectation inequality for $\Delta_{k+1}$
  (Lemma 3.5).
* `expected_gradErrorSq_succ_le`: one-step conditional expectation inequality for $\Gamma_{k+1}$
  (Lemma 3.6).
* `expected_lyapunovPotential_succ_le`, `samplePathExtend`, `normalizedSaga_expected_norm_sq_le`,
  `normalizedSagaPrimalDual_expected_norm_sq_le`: one-step Lyapunov contraction and $K$-step
  linear convergence $\mathbb{E}\|z^K - z^*\|^2 \le \theta^K C$ (Theorem 3.3).

## Source correspondence

Read against `Sec3_Convergence_Analysis.tex` of `arXiv:2412.10249v1`:

* Lemma 3.4 (`\label{lem:var}`, lines 208–210): `finWeightedExpectation_norm_sub_sq_le`,
  `integral_norm_sub_integral_sq_le`.
* Lemma 3.5 (`\label{lem:step1}`, lines 212–262): `iterErrorSq`, `gradErrorSq`,
  `expected_iterErrorSq_succ_le`.
* Lemma 3.6 (`\label{lem:step2}`, lines 264–280): `expected_gradErrorSq_succ_le`.
* Theorem 3.3 (`\label{thm:normalized}`, lines 195–205, 282–294): `lyapunovPotential`,
  `expected_lyapunovPotential_succ_le`, `normalizedSaga_expected_lyapunovPotential_le`,
  `normalizedSaga_expected_norm_sq_le`, `normalizedSagaPrimalDual_expected_norm_sq_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_10249

/-! ### Variance bound by second moment (Lemma 3.4) -/

section VarianceBound

/-- Finite probability-weighted expectation `∑ i, p i • X i`. -/
def finWeightedExpectation {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : Fin n → ℝ) (X : Fin n → E) : E :=
  ∑ i : Fin n, p i • X i

theorem finWeightedExpectation_def {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (p : Fin n → ℝ) (X : Fin n → E) :
    finWeightedExpectation p X = ∑ i : Fin n, p i • X i := (rfl)

/-- Centered finite weighted expectation vanishes whenever `∑ i, p i = 1`. -/
theorem finWeightedExpectation_sub_self {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : Fin n → ℝ} (hp_sum : ∑ i : Fin n, p i = 1) (X : Fin n → E) :
    finWeightedExpectation p (fun i ↦ X i - finWeightedExpectation p X) = 0 := by
  simp only [finWeightedExpectation_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    hp_sum, one_smul, sub_self]

/-- Exact finite-distribution variance identity
`∑ i, p i * ‖X i - E[X]‖ ^ 2 = (∑ i, p i * ‖X i‖ ^ 2) - ‖E[X]‖ ^ 2` when `∑ i, p i = 1`. -/
theorem finWeightedExpectation_norm_sub_sq_eq {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : Fin n → ℝ} (hp_sum : ∑ i : Fin n, p i = 1) (X : Fin n → H) :
    ∑ i : Fin n, p i * ‖X i - finWeightedExpectation p X‖ ^ 2 =
      (∑ i : Fin n, p i * ‖X i‖ ^ 2) - ‖finWeightedExpectation p X‖ ^ 2 := by
  set μ := finWeightedExpectation p X
  have hexp : ∀ i : Fin n,
      p i * ‖X i - μ‖ ^ 2 =
        p i * ‖X i‖ ^ 2 - 2 * ⟪p i • X i, μ⟫ + p i * ‖μ‖ ^ 2 := fun i ↦ by
    rw [norm_sub_sq_real, real_inner_smul_left]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← sum_inner, hp_sum, one_mul]
  have hinner : ⟪∑ i : Fin n, p i • X i, μ⟫ = ‖μ‖ ^ 2 := real_inner_self_eq_norm_sq μ
  rw [hinner]
  ring

/-- Finite-distribution variance inequality (Lemma 3.4):
`∑ i, p i * ‖X i - E[X]‖ ^ 2 ≤ ∑ i, p i * ‖X i‖ ^ 2` for `p i ≥ 0` with `∑ i, p i = 1`. -/
theorem finWeightedExpectation_norm_sub_sq_le {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : Fin n → ℝ} (hp_sum : ∑ i : Fin n, p i = 1) (X : Fin n → H) :
    ∑ i : Fin n, p i * ‖X i - finWeightedExpectation p X‖ ^ 2 ≤
      ∑ i : Fin n, p i * ‖X i‖ ^ 2 := by
  rw [finWeightedExpectation_norm_sub_sq_eq hp_sum]
  exact sub_le_self _ (sq_nonneg _)

/-- Measure-theoretic variance inequality (Lemma 3.4): for any square-integrable random variable
`X : Ω → H` on a probability space `(Ω, μ)` taking values in a complete real Hilbert space `H`,
`∫ ω, ‖X ω - ∫ ω', X ω' ∂μ‖ ^ 2 ∂μ ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ`. -/
theorem integral_norm_sub_integral_sq_le {Ω H : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Ω → H} (hX : MemLp X 2 volume) :
    ∫ ω, ‖X ω - ∫ ω', X ω'‖ ^ 2 ≤ ∫ ω, ‖X ω‖ ^ 2 := by
  set mX := ∫ ω', X ω'
  have hX_int : Integrable X volume := hX.integrable one_le_two
  have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) volume := hX.norm.integrable_sq
  have h_inner_int : Integrable (fun ω ↦ ⟪mX, X ω⟫) volume :=
    (innerSL ℝ mX).integrable_comp hX_int
  have h_const_int : Integrable (fun _ : Ω ↦ ‖mX‖ ^ 2) volume := integrable_const _
  have h_inner_eq : ∫ ω, innerSL ℝ mX (X ω) = ‖mX‖ ^ 2 := by
    rw [(innerSL ℝ mX).integral_comp_comm hX_int]
    exact real_inner_self_eq_norm_sq mX
  simp only [innerSL_apply_apply] at h_inner_eq
  have h_expand (ω : Ω) : ‖X ω - mX‖ ^ 2 = (‖X ω‖ ^ 2 - 2 * ⟪mX, X ω⟫) + ‖mX‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm (X ω) mX]
  simp_rw [h_expand]
  have h_sub_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2 - 2 * ⟪mX, X ω⟫) volume :=
    hX_sq.sub (h_inner_int.const_mul 2)
  rw [integral_add h_sub_int h_const_int, integral_sub hX_sq (h_inner_int.const_mul 2),
    integral_const_mul, integral_const, probReal_univ, one_smul, h_inner_eq]
  linarith [sq_nonneg ‖mX‖]

end VarianceBound

/-! ### Young's inequality and Lyapunov error functionals -/

section LyapunovErrors

/-- Young's inequality `‖u + v‖ ^ 2 ≤ (1 + a) * ‖u‖ ^ 2 + (1 + a⁻¹) * ‖v‖ ^ 2` for `0 < a`. -/
theorem norm_add_sq_le_young {H : Type*} [NormedAddCommGroup H]
    (u v : H) {a : ℝ} (ha : 0 < a) :
    ‖u + v‖ ^ 2 ≤ (1 + a) * ‖u‖ ^ 2 + (1 + a⁻¹) * ‖v‖ ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt a * ‖u‖ - (Real.sqrt a)⁻¹ * ‖v‖) ^ 2 := sq_nonneg _
  have hcross : 2 * ‖u‖ * ‖v‖ ≤ a * ‖u‖ ^ 2 + a⁻¹ * ‖v‖ ^ 2 := by
    have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
    have h1 : (Real.sqrt a * ‖u‖ - (Real.sqrt a)⁻¹ * ‖v‖) ^ 2 =
        a * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + a⁻¹ * ‖v‖ ^ 2 := by
      calc (Real.sqrt a * ‖u‖ - (Real.sqrt a)⁻¹ * ‖v‖) ^ 2 =
          (Real.sqrt a) ^ 2 * ‖u‖ ^ 2 - 2 * (Real.sqrt a * (Real.sqrt a)⁻¹) * ‖u‖ * ‖v‖ +
            ((Real.sqrt a) ^ 2)⁻¹ * ‖v‖ ^ 2 := by ring
        _ = a * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + a⁻¹ * ‖v‖ ^ 2 := by
          rw [Real.sq_sqrt ha.le, mul_inv_cancel₀ hs]; ring
    linarith
  have htri : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [norm_nonneg u, norm_nonneg v]

/-- Squared iterate error `Δ = ‖z - zStar‖ ^ 2` in `WithLp 2 (X × Y)`. -/
def iterErrorSq {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (z zStar : WithLp 2 (X × Y)) : ℝ :=
  ‖z - zStar‖ ^ 2

theorem iterErrorSq_def {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (z zStar : WithLp 2 (X × Y)) :
    iterErrorSq z zStar = ‖z - zStar‖ ^ 2 := (rfl)

theorem iterErrorSq_nonneg {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (z zStar : WithLp 2 (X × Y)) :
    0 ≤ iterErrorSq z zStar :=
  sq_nonneg _

/-- Weighted gradient-memory error `Γ = ∑ i, (p i)⁻¹ * ‖B_i zStar - gMem i‖ ^ 2`. -/
def gradErrorSq {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {n : ℕ}
    (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ)
    (zStar : WithLp 2 (X × Y)) (gMem : Fin n → WithLp 2 (X × Y)) : ℝ :=
  ∑ i : Fin n, (p i)⁻¹ * ‖saddleBlockOp (A i) zStar - gMem i‖ ^ 2

theorem gradErrorSq_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {n : ℕ}
    (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ)
    (zStar : WithLp 2 (X × Y)) (gMem : Fin n → WithLp 2 (X × Y)) :
    gradErrorSq A p zStar gMem =
      ∑ i : Fin n, (p i)⁻¹ * ‖saddleBlockOp (A i) zStar - gMem i‖ ^ 2 := (rfl)

theorem gradErrorSq_nonneg {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {n : ℕ}
    (A : Fin n → X →L[ℝ] Y) {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (zStar : WithLp 2 (X × Y)) (gMem : Fin n → WithLp 2 (X × Y)) :
    0 ≤ gradErrorSq A p zStar gMem :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.2 (hp i)) (sq_nonneg _)

/-- Combined Lyapunov potential `Δ + b * Γ` for normalized primal-dual SAGA. -/
def lyapunovPotential {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {n : ℕ}
    (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (b : ℝ) (zStar : WithLp 2 (X × Y))
    (state : WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) : ℝ :=
  iterErrorSq state.1 zStar + b * gradErrorSq A p zStar state.2

theorem lyapunovPotential_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {n : ℕ}
    (A : Fin n → X →L[ℝ] Y) (p : Fin n → ℝ) (b : ℝ) (zStar : WithLp 2 (X × Y))
    (state : WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) :
    lyapunovPotential A p b zStar state =
      iterErrorSq state.1 zStar + b * gradErrorSq A p zStar state.2 := (rfl)

theorem iterErrorSq_le_lyapunovPotential {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {n : ℕ} (A : Fin n → X →L[ℝ] Y) {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    {b : ℝ} (hb : 0 ≤ b) (zStar : WithLp 2 (X × Y))
    (state : WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) :
    iterErrorSq state.1 zStar ≤ lyapunovPotential A p b zStar state :=
  le_add_of_nonneg_right (mul_nonneg hb (gradErrorSq_nonneg A hp zStar state.2))

end LyapunovErrors

/-! ### One-step iterate and gradient-memory contraction bounds (Lemmas 3.5 and 3.6) -/

section OneStepEstimates

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- One-step conditional expectation estimate for the squared iterate error (Lemma 3.5). -/
theorem expected_iterErrorSq_succ_le {n : ℕ}
    {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : TauCeti.IsProper gTilde) (hg_lsc : LowerSemicontinuous gTilde)
    (hg_sc : IsStronglyConvex 1 gTilde)
    (hf : TauCeti.IsProper fStarTilde) (hf_lsc : LowerSemicontinuous fStarTilde)
    (hf_sc : IsStronglyConvex 1 fStarTilde)
    (A : Fin n → X →L[ℝ] Y) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_sum : ∑ i : Fin n, p i = 1) {σ : ℝ≥0} (hσ : 0 < σ) {a : ℝ} (ha : 0 < a)
    (state : WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) :
    let zStar := normalizedSaddlePoint gTilde fStarTilde (∑ i : Fin n, A i)
    ∑ idx : Fin n, p idx *
        iterErrorSq (normalizedSagaStep gTilde fStarTilde A p σ state idx).1 zStar ≤
      (1 + (σ : ℝ) ^ 2 * (‖saddleBlockOp (∑ i : Fin n, A i)‖ ^ 2 +
        (1 + a) * ‖saddleWeightedCorrOp A p‖ ^ 2)) / (1 + (σ : ℝ)) ^ 2 *
        iterErrorSq state.1 zStar +
      (1 + a⁻¹) * (σ : ℝ) ^ 2 / (1 + (σ : ℝ)) ^ 2 *
        gradErrorSq A p zStar state.2 := by
  dsimp only
  set zStar := normalizedSaddlePoint gTilde fStarTilde (∑ i : Fin n, A i)
  set B := saddleBlockOp (∑ i : Fin n, A i)
  set e := state.1 - zStar
  set fVec : Fin n → WithLp 2 (X × Y) :=
    fun idx ↦ (p idx)⁻¹ • (saddleBlockOp (A idx) state.1 - state.2 idx)
  set μf := finWeightedExpectation p fVec
  have hμf_eq : μf = B state.1 - ∑ i : Fin n, state.2 i := by
    simp only [μf, finWeightedExpectation_def, fVec, smul_smul]
    have hcancel : ∀ idx : Fin n,
        (p idx * (p idx)⁻¹) • (saddleBlockOp (A idx) state.1 - state.2 idx) =
          saddleBlockOp (A idx) state.1 - state.2 idx := fun idx ↦ by
      rw [mul_inv_cancel₀ (hp idx).ne', one_smul]
    simp_rw [hcancel, Finset.sum_sub_distrib, B, saddleBlockOp_sum, sum_apply]
  have hzStar_fix :
      TauCeti.proximalMap (jointPenalty gTilde fStarTilde) σ (zStar - (σ : ℝ) • B zStar) =
        zStar :=
    proximalMap_normalizedSaddlePoint hg hg_lsc hg_sc hf hf_lsc hf_sc (∑ i : Fin n, A i) hσ
  have hj_prop := isProper_jointPenalty hg hf
  have hj_lsc := lowerSemicontinuous_jointPenalty hg_lsc hf_lsc
  have hj_sc := isStronglyConvex_one_jointPenalty hg hf hg_sc hf_sc
  have hpointwise : ∀ idx : Fin n,
      iterErrorSq (normalizedSagaStep gTilde fStarTilde A p σ state idx).1 zStar ≤
        ((1 + (σ : ℝ)) ^ 2)⁻¹ *
          ‖(e - (σ : ℝ) • B e) - (σ : ℝ) • (fVec idx - μf)‖ ^ 2 := by
    intro idx
    rw [iterErrorSq_def, normalizedSagaStep_fst]
    conv_lhs => rw [← hzStar_fix]
    have hlip := norm_proximalMap_sub_le_of_isStronglyConvex_one hj_prop hj_lsc hj_sc hσ
      (state.1 - (σ : ℝ) • ((p idx)⁻¹ • (saddleBlockOp (A idx) state.1 - state.2 idx) +
        ∑ i : Fin n, state.2 i))
      (zStar - (σ : ℝ) • B zStar)
    have harg :
        (state.1 - (σ : ℝ) • ((p idx)⁻¹ • (saddleBlockOp (A idx) state.1 - state.2 idx) +
          ∑ i : Fin n, state.2 i)) - (zStar - (σ : ℝ) • B zStar) =
          (e - (σ : ℝ) • B e) - (σ : ℝ) • (fVec idx - μf) := by
      have hfidx : (p idx)⁻¹ • (saddleBlockOp (A idx) state.1 - state.2 idx) = fVec idx := rfl
      rw [hfidx, show fVec idx + ∑ i : Fin n, state.2 i = (fVec idx - μf) + B state.1 by
        rw [hμf_eq]; abel]
      simp only [e, map_sub, smul_add, smul_sub]
      abel
    rw [harg] at hlip
    calc ‖TauCeti.proximalMap (jointPenalty gTilde fStarTilde) σ
            (state.1 - (σ : ℝ) • ((p idx)⁻¹ • (saddleBlockOp (A idx) state.1 - state.2 idx) +
              ∑ i : Fin n, state.2 i)) -
          TauCeti.proximalMap (jointPenalty gTilde fStarTilde) σ (zStar - (σ : ℝ) • B zStar)‖ ^ 2
        ≤ ((1 + (σ : ℝ))⁻¹ * ‖(e - (σ : ℝ) • B e) - (σ : ℝ) • (fVec idx - μf)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlip 2
      _ = ((1 + (σ : ℝ)) ^ 2)⁻¹ *
            ‖(e - (σ : ℝ) • B e) - (σ : ℝ) • (fVec idx - μf)‖ ^ 2 := by
          rw [mul_pow, inv_pow]
  have hsum_step1 :
      ∑ idx : Fin n, p idx *
          iterErrorSq (normalizedSagaStep gTilde fStarTilde A p σ state idx).1 zStar ≤
        ((1 + (σ : ℝ)) ^ 2)⁻¹ *
          ∑ idx : Fin n, p idx * ‖(e - (σ : ℝ) • B e) - (σ : ℝ) • (fVec idx - μf)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun idx _ ↦ ?_
    calc p idx * iterErrorSq (normalizedSagaStep gTilde fStarTilde A p σ state idx).1 zStar
        ≤ p idx * (((1 + (σ : ℝ)) ^ 2)⁻¹ *
            ‖(e - (σ : ℝ) • B e) - (σ : ℝ) • (fVec idx - μf)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hpointwise idx) (hp idx).le
      _ = ((1 + (σ : ℝ)) ^ 2)⁻¹ *
            (p idx * ‖(e - (σ : ℝ) • B e) - (σ : ℝ) • (fVec idx - μf)‖ ^ 2) := by ring
  set u := e - (σ : ℝ) • B e
  have horth :
      ∑ idx : Fin n, p idx * ‖u - (σ : ℝ) • (fVec idx - μf)‖ ^ 2 =
        ‖u‖ ^ 2 + (σ : ℝ) ^ 2 * ∑ idx : Fin n, p idx * ‖fVec idx - μf‖ ^ 2 := by
    have hcenter : ∑ idx : Fin n, p idx • (fVec idx - μf) = 0 :=
      finWeightedExpectation_sub_self hp_sum fVec
    have hexp : ∀ idx : Fin n,
        p idx * ‖u - (σ : ℝ) • (fVec idx - μf)‖ ^ 2 =
          p idx * ‖u‖ ^ 2 - 2 * (σ : ℝ) * ⟪u, p idx • (fVec idx - μf)⟫ +
            (σ : ℝ) ^ 2 * (p idx * ‖fVec idx - μf‖ ^ 2) := fun idx ↦ by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg σ.coe_nonneg]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← inner_sum, hcenter, inner_zero_right, hp_sum]
    ring
  have hvar :
      ∑ idx : Fin n, p idx * ‖fVec idx - μf‖ ^ 2 ≤
        (1 + a) * ‖saddleWeightedCorrOp A p‖ ^ 2 * iterErrorSq state.1 zStar +
          (1 + a⁻¹) * gradErrorSq A p zStar state.2 := by
    have h1 := finWeightedExpectation_norm_sub_sq_le hp_sum fVec
    have h2 : ∑ idx : Fin n, p idx * ‖fVec idx‖ ^ 2 =
        ∑ idx : Fin n, (p idx)⁻¹ * ‖saddleBlockOp (A idx) state.1 - state.2 idx‖ ^ 2 := by
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      simp only [fVec, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hp idx).le), mul_pow]
      have hne : p idx ≠ 0 := (hp idx).ne'
      field_simp [hne]
    have h3 :
        ∑ idx : Fin n, (p idx)⁻¹ * ‖saddleBlockOp (A idx) state.1 - state.2 idx‖ ^ 2 ≤
          (1 + a) * ∑ idx : Fin n, (p idx)⁻¹ * ‖saddleBlockOp (A idx) e‖ ^ 2 +
            (1 + a⁻¹) * gradErrorSq A p zStar state.2 := by
      rw [gradErrorSq_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun idx _ ↦ ?_
      have hsplit : saddleBlockOp (A idx) state.1 - state.2 idx =
          saddleBlockOp (A idx) e + (saddleBlockOp (A idx) zStar - state.2 idx) := by
        simp only [e, map_sub]; abel
      rw [hsplit]
      have hy := norm_add_sq_le_young (saddleBlockOp (A idx) e)
        (saddleBlockOp (A idx) zStar - state.2 idx) ha
      have hpinv : 0 ≤ (p idx)⁻¹ := inv_nonneg.2 (hp idx).le
      calc (p idx)⁻¹ * ‖saddleBlockOp (A idx) e + (saddleBlockOp (A idx) zStar - state.2 idx)‖ ^ 2
          ≤ (p idx)⁻¹ * ((1 + a) * ‖saddleBlockOp (A idx) e‖ ^ 2 +
              (1 + a⁻¹) * ‖saddleBlockOp (A idx) zStar - state.2 idx‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hy hpinv
        _ = (1 + a) * ((p idx)⁻¹ * ‖saddleBlockOp (A idx) e‖ ^ 2) +
              (1 + a⁻¹) * ((p idx)⁻¹ * ‖saddleBlockOp (A idx) zStar - state.2 idx‖ ^ 2) := by
            ring
    have h4 := sum_inv_mul_norm_saddleBlockOp_sq_le A hp e
    rw [iterErrorSq_def]
    calc ∑ idx : Fin n, p idx * ‖fVec idx - μf‖ ^ 2
        ≤ ∑ idx : Fin n, p idx * ‖fVec idx‖ ^ 2 := h1
      _ = ∑ idx : Fin n, (p idx)⁻¹ * ‖saddleBlockOp (A idx) state.1 - state.2 idx‖ ^ 2 := h2
      _ ≤ (1 + a) * ∑ idx : Fin n, (p idx)⁻¹ * ‖saddleBlockOp (A idx) e‖ ^ 2 +
            (1 + a⁻¹) * gradErrorSq A p zStar state.2 := h3
      _ ≤ (1 + a) * (‖saddleWeightedCorrOp A p‖ ^ 2 * ‖e‖ ^ 2) +
            (1 + a⁻¹) * gradErrorSq A p zStar state.2 := by gcongr
      _ = (1 + a) * ‖saddleWeightedCorrOp A p‖ ^ 2 * ‖e‖ ^ 2 +
            (1 + a⁻¹) * gradErrorSq A p zStar state.2 := by ring
  have hdet : ‖u‖ ^ 2 ≤ (1 + (σ : ℝ) ^ 2 * ‖B‖ ^ 2) * iterErrorSq state.1 zStar :=
    norm_sub_smul_saddleBlockOp_sq_le (∑ i : Fin n, A i) (σ : ℝ) e
  have hcomb :
      ‖u‖ ^ 2 + (σ : ℝ) ^ 2 * ∑ idx : Fin n, p idx * ‖fVec idx - μf‖ ^ 2 ≤
        (1 + (σ : ℝ) ^ 2 * (‖B‖ ^ 2 + (1 + a) * ‖saddleWeightedCorrOp A p‖ ^ 2)) *
          iterErrorSq state.1 zStar +
        (1 + a⁻¹) * (σ : ℝ) ^ 2 * gradErrorSq A p zStar state.2 := by
    have hσ_sq : 0 ≤ (σ : ℝ) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hvar hσ_sq
    linarith
  calc ∑ idx : Fin n, p idx *
          iterErrorSq (normalizedSagaStep gTilde fStarTilde A p σ state idx).1 zStar
      ≤ ((1 + (σ : ℝ)) ^ 2)⁻¹ *
          ∑ idx : Fin n, p idx * ‖u - (σ : ℝ) • (fVec idx - μf)‖ ^ 2 := hsum_step1
    _ = ((1 + (σ : ℝ)) ^ 2)⁻¹ *
          (‖u‖ ^ 2 + (σ : ℝ) ^ 2 * ∑ idx : Fin n, p idx * ‖fVec idx - μf‖ ^ 2) := by
        rw [horth]
    _ ≤ ((1 + (σ : ℝ)) ^ 2)⁻¹ *
          ((1 + (σ : ℝ) ^ 2 * (‖B‖ ^ 2 + (1 + a) * ‖saddleWeightedCorrOp A p‖ ^ 2)) *
            iterErrorSq state.1 zStar +
          (1 + a⁻¹) * (σ : ℝ) ^ 2 * gradErrorSq A p zStar state.2) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (1 + (σ : ℝ) ^ 2 * (‖B‖ ^ 2 + (1 + a) * ‖saddleWeightedCorrOp A p‖ ^ 2)) /
          (1 + (σ : ℝ)) ^ 2 * iterErrorSq state.1 zStar +
        (1 + a⁻¹) * (σ : ℝ) ^ 2 / (1 + (σ : ℝ)) ^ 2 * gradErrorSq A p zStar state.2 := by
        ring

/-- One-step conditional expectation estimate for the gradient-memory error (Lemma 3.6). -/
theorem expected_gradErrorSq_succ_le {n : ℕ} [NeZero n]
    (gTilde : X → EReal) (fStarTilde : Y → EReal)
    (A : Fin n → X →L[ℝ] Y) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_sum : ∑ i : Fin n, p i = 1) (σ : ℝ≥0)
    (state : WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) (zStar : WithLp 2 (X × Y)) :
    ∑ idx : Fin n, p idx *
        gradErrorSq A p zStar (normalizedSagaStep gTilde fStarTilde A p σ state idx).2 ≤
      ‖saddleCorrOp A‖ ^ 2 * iterErrorSq state.1 zStar +
        (1 - minProb p) * gradErrorSq A p zStar state.2 := by
  have hsingle : ∀ idx : Fin n,
      gradErrorSq A p zStar (normalizedSagaStep gTilde fStarTilde A p σ state idx).2 =
        gradErrorSq A p zStar state.2 +
          (p idx)⁻¹ * ‖saddleBlockOp (A idx) (state.1 - zStar)‖ ^ 2 -
          (p idx)⁻¹ * ‖saddleBlockOp (A idx) zStar - state.2 idx‖ ^ 2 := by
    intro idx
    rw [gradErrorSq_def, gradErrorSq_def, normalizedSagaStep_snd,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
    have hrest :
        ∑ i ∈ Finset.univ.erase idx,
          (p i)⁻¹ * ‖saddleBlockOp (A i) zStar -
            Function.update state.2 idx (saddleBlockOp (A idx) state.1) i‖ ^ 2 =
        ∑ i ∈ Finset.univ.erase idx,
          (p i)⁻¹ * ‖saddleBlockOp (A i) zStar - state.2 i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [Function.update_self, hrest,
      show saddleBlockOp (A idx) zStar - saddleBlockOp (A idx) state.1 =
        -(saddleBlockOp (A idx) (state.1 - zStar)) by rw [map_sub]; abel,
      norm_neg]
    ring
  have hsum_eq :
      ∑ idx : Fin n, p idx *
          gradErrorSq A p zStar (normalizedSagaStep gTilde fStarTilde A p σ state idx).2 =
        gradErrorSq A p zStar state.2 +
          ∑ idx : Fin n, ‖saddleBlockOp (A idx) (state.1 - zStar)‖ ^ 2 -
          ∑ idx : Fin n, ‖saddleBlockOp (A idx) zStar - state.2 idx‖ ^ 2 := by
    simp_rw [hsingle, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hp_sum, one_mul]
    have hcancel1 : ∀ idx : Fin n,
        p idx * ((p idx)⁻¹ * ‖saddleBlockOp (A idx) (state.1 - zStar)‖ ^ 2) =
          ‖saddleBlockOp (A idx) (state.1 - zStar)‖ ^ 2 := fun idx ↦ by
      have hne : p idx ≠ 0 := (hp idx).ne'
      field_simp [hne]
    have hcancel2 : ∀ idx : Fin n,
        p idx * ((p idx)⁻¹ * ‖saddleBlockOp (A idx) zStar - state.2 idx‖ ^ 2) =
          ‖saddleBlockOp (A idx) zStar - state.2 idx‖ ^ 2 := fun idx ↦ by
      have hne : p idx ≠ 0 := (hp idx).ne'
      field_simp [hne]
    simp_rw [hcancel1, hcancel2]
  have hmin_le :
      minProb p * gradErrorSq A p zStar state.2 ≤
        ∑ idx : Fin n, ‖saddleBlockOp (A idx) zStar - state.2 idx‖ ^ 2 := by
    rw [gradErrorSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun idx _ ↦ ?_
    have hpi_ne : p idx ≠ 0 := (hp idx).ne'
    have hpi_le : minProb p ≤ p idx := minProb_le p idx
    have hsq_nn : 0 ≤ ‖saddleBlockOp (A idx) zStar - state.2 idx‖ ^ 2 := sq_nonneg _
    calc minProb p * ((p idx)⁻¹ * ‖saddleBlockOp (A idx) zStar - state.2 idx‖ ^ 2)
        ≤ p idx * ((p idx)⁻¹ * ‖saddleBlockOp (A idx) zStar - state.2 idx‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hpi_le (mul_nonneg (inv_nonneg.2 (hp idx).le) hsq_nn)
      _ = ‖saddleBlockOp (A idx) zStar - state.2 idx‖ ^ 2 := by field_simp [hpi_ne]
  have hcorr := sum_norm_saddleBlockOp_sq_le A (state.1 - zStar)
  rw [hsum_eq, iterErrorSq_def]
  linarith

end OneStepEstimates

/-! ### Main convergence theorem for normalized primal-dual SAGA (Theorem 3.3) -/

section ConvergenceTheorem

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- One-step Lyapunov contraction bound combining Lemma 3.5 and Lemma 3.6. -/
theorem expected_lyapunovPotential_succ_le {n : ℕ} [NeZero n]
    {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : TauCeti.IsProper gTilde) (hg_lsc : LowerSemicontinuous gTilde)
    (hg_sc : IsStronglyConvex 1 gTilde)
    (hf : TauCeti.IsProper fStarTilde) (hf_lsc : LowerSemicontinuous fStarTilde)
    (hf_sc : IsStronglyConvex 1 fStarTilde)
    (A : Fin n → X →L[ℝ] Y) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_sum : ∑ i : Fin n, p i = 1) {σ : ℝ≥0} (hσ : 0 < σ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (state : WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) :
    let zStar := normalizedSaddlePoint gTilde fStarTilde (∑ i : Fin n, A i)
    ∑ idx : Fin n, p idx *
        lyapunovPotential A p b zStar (normalizedSagaStep gTilde fStarTilde A p σ state idx) ≤
      convThetaAB ‖saddleBlockOp (∑ i : Fin n, A i)‖ ‖saddleWeightedCorrOp A p‖
          ‖saddleCorrOp A‖ (minProb p) a b (stepEta (σ : ℝ)) *
        lyapunovPotential A p b zStar state := by
  dsimp only
  set zStar := normalizedSaddlePoint gTilde fStarTilde (∑ i : Fin n, A i)
  set L := ‖saddleBlockOp (∑ i : Fin n, A i)‖
  set LbarP := ‖saddleWeightedCorrOp A p‖
  set Lbar := ‖saddleCorrOp A‖
  set θ := convThetaAB L LbarP Lbar (minProb p) a b (stepEta (σ : ℝ))
  have h1 := expected_iterErrorSq_succ_le hg hg_lsc hg_sc hf hf_lsc hf_sc A hp hp_sum hσ ha state
  have h2 := expected_gradErrorSq_succ_le gTilde fStarTilde A hp hp_sum σ state zStar
  have hθ_eq :
      θ = max ((1 + (σ : ℝ) ^ 2 * (L ^ 2 + (1 + a) * LbarP ^ 2)) / (1 + (σ : ℝ)) ^ 2 +
            b * Lbar ^ 2)
          ((1 + a⁻¹) * (σ : ℝ) ^ 2 / (b * (1 + (σ : ℝ)) ^ 2) + 1 - minProb p) :=
    convThetaAB_stepEta (NNReal.coe_pos.2 hσ) ha
  have hcoeff1 :
      (1 + (σ : ℝ) ^ 2 * (L ^ 2 + (1 + a) * LbarP ^ 2)) / (1 + (σ : ℝ)) ^ 2 + b * Lbar ^ 2 ≤ θ := by
    rw [hθ_eq]; exact le_max_left _ _
  have hcoeff2 :
      (1 + a⁻¹) * (σ : ℝ) ^ 2 / (1 + (σ : ℝ)) ^ 2 + b * (1 - minProb p) ≤ θ * b := by
    have hle : (1 + a⁻¹) * (σ : ℝ) ^ 2 / (b * (1 + (σ : ℝ)) ^ 2) + 1 - minProb p ≤ θ := by
      rw [hθ_eq]; exact le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle hb.le
    have hb_ne : b ≠ 0 := hb.ne'
    calc (1 + a⁻¹) * (σ : ℝ) ^ 2 / (1 + (σ : ℝ)) ^ 2 + b * (1 - minProb p)
        = ((1 + a⁻¹) * (σ : ℝ) ^ 2 / (b * (1 + (σ : ℝ)) ^ 2) + 1 - minProb p) * b := by
          field_simp [hb_ne]; ring
      _ ≤ θ * b := hmul
  have hlin :
      ∑ idx : Fin n, p idx *
          lyapunovPotential A p b zStar (normalizedSagaStep gTilde fStarTilde A p σ state idx) =
        (∑ idx : Fin n, p idx *
            iterErrorSq (normalizedSagaStep gTilde fStarTilde A p σ state idx).1 zStar) +
          b * ∑ idx : Fin n, p idx *
            gradErrorSq A p zStar (normalizedSagaStep gTilde fStarTilde A p σ state idx).2 := by
    simp only [lyapunovPotential_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ by ring
  rw [hlin, lyapunovPotential_def]
  have hcomb :
      (∑ idx : Fin n, p idx *
          iterErrorSq (normalizedSagaStep gTilde fStarTilde A p σ state idx).1 zStar) +
        b * ∑ idx : Fin n, p idx *
          gradErrorSq A p zStar (normalizedSagaStep gTilde fStarTilde A p σ state idx).2 ≤
        ((1 + (σ : ℝ) ^ 2 * (L ^ 2 + (1 + a) * LbarP ^ 2)) / (1 + (σ : ℝ)) ^ 2 + b * Lbar ^ 2) *
          iterErrorSq state.1 zStar +
        ((1 + a⁻¹) * (σ : ℝ) ^ 2 / (1 + (σ : ℝ)) ^ 2 + b * (1 - minProb p)) *
          gradErrorSq A p zStar state.2 := by
    have h2b := mul_le_mul_of_nonneg_left h2 hb.le
    linarith
  have hΔ_nn : 0 ≤ iterErrorSq state.1 zStar := iterErrorSq_nonneg _ _
  have hΓ_nn : 0 ≤ gradErrorSq A p zStar state.2 := gradErrorSq_nonneg A (fun i ↦ (hp i).le) _ _
  calc (∑ idx : Fin n, p idx *
            iterErrorSq (normalizedSagaStep gTilde fStarTilde A p σ state idx).1 zStar) +
          b * ∑ idx : Fin n, p idx *
            gradErrorSq A p zStar (normalizedSagaStep gTilde fStarTilde A p σ state idx).2
      ≤ ((1 + (σ : ℝ) ^ 2 * (L ^ 2 + (1 + a) * LbarP ^ 2)) / (1 + (σ : ℝ)) ^ 2 + b * Lbar ^ 2) *
          iterErrorSq state.1 zStar +
        ((1 + a⁻¹) * (σ : ℝ) ^ 2 / (1 + (σ : ℝ)) ^ 2 + b * (1 - minProb p)) *
          gradErrorSq A p zStar state.2 := hcomb
    _ ≤ θ * iterErrorSq state.1 zStar + (θ * b) * gradErrorSq A p zStar state.2 :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeff1 hΔ_nn)
          (mul_le_mul_of_nonneg_right hcoeff2 hΓ_nn)
    _ = θ * (iterErrorSq state.1 zStar + b * gradErrorSq A p zStar state.2) := by ring

/-- Extends a finite prefix `ω : Fin K → Fin n` to an infinite sample path `ℕ → Fin n`. -/
def samplePathExtend {n K : ℕ} [NeZero n] (ω : Fin K → Fin n) (k : ℕ) : Fin n :=
  if h : k < K then ω ⟨k, h⟩ else ⟨0, NeZero.pos n⟩

@[simp]
theorem samplePathExtend_of_lt {n K : ℕ} [NeZero n] (ω : Fin K → Fin n) {k : ℕ} (hk : k < K) :
    samplePathExtend ω k = ω ⟨k, hk⟩ := by
  simp [samplePathExtend, hk]

private def snocPath {n K : ℕ} (ω : Fin K → Fin n) (idx : Fin n) : Fin (K + 1) → Fin n :=
  fun k ↦ if h : k.val < K then ω ⟨k.val, h⟩ else idx

private def snocPathEquiv (n K : ℕ) : ((Fin K → Fin n) × Fin n) ≃ (Fin (K + 1) → Fin n) where
  toFun p := snocPath p.1 p.2
  invFun ω := (fun k ↦ ω k.castSucc, ω (Fin.last K))
  left_inv := by
    rintro ⟨ω, idx⟩
    ext x
    · simp [snocPath, x.isLt]
    · simp [snocPath]
  right_inv ω := by
    funext k
    by_cases h : k.val < K
    · simp [snocPath, h]
    · have hk : k = Fin.last K := Fin.ext (by simp [Fin.val_last]; have := k.isLt; omega)
      subst hk
      simp [snocPath]

/-- `K`-step expected Lyapunov potential bound for `normalizedSagaTrajectory` over all `K`-step
sample paths `ω : Fin K → Fin n` weighted by product probabilities `∏ k : Fin K, p (ω k)`. -/
theorem normalizedSaga_expected_lyapunovPotential_le {n : ℕ} [NeZero n]
    {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : TauCeti.IsProper gTilde) (hg_lsc : LowerSemicontinuous gTilde)
    (hg_sc : IsStronglyConvex 1 gTilde)
    (hf : TauCeti.IsProper fStarTilde) (hf_lsc : LowerSemicontinuous fStarTilde)
    (hf_sc : IsStronglyConvex 1 fStarTilde)
    (A : Fin n → X →L[ℝ] Y) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_sum : ∑ i : Fin n, p i = 1) {σ : ℝ≥0} (hσ : 0 < σ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (init : WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) (K : ℕ) :
    let zStar := normalizedSaddlePoint gTilde fStarTilde (∑ i : Fin n, A i)
    let θ := convThetaAB ‖saddleBlockOp (∑ i : Fin n, A i)‖ ‖saddleWeightedCorrOp A p‖
      ‖saddleCorrOp A‖ (minProb p) a b (stepEta (σ : ℝ))
    ∑ ω : Fin K → Fin n, (∏ k : Fin K, p (ω k)) *
        lyapunovPotential A p b zStar
          (normalizedSagaTrajectory gTilde fStarTilde A p σ init (samplePathExtend ω) K) ≤
      θ ^ K * lyapunovPotential A p b zStar init := by
  dsimp only
  set zStar := normalizedSaddlePoint gTilde fStarTilde (∑ i : Fin n, A i)
  set θ := convThetaAB ‖saddleBlockOp (∑ i : Fin n, A i)‖ ‖saddleWeightedCorrOp A p‖
    ‖saddleCorrOp A‖ (minProb p) a b (stepEta (σ : ℝ))
  have hθ_nn : 0 ≤ θ := by
    dsimp [θ]
    rw [convThetaAB_stepEta (NNReal.coe_pos.2 hσ) ha]
    exact le_trans (by positivity) (le_max_left _ _)
  induction K with
  | zero =>
    rw [Fintype.sum_unique]
    simp [normalizedSagaTrajectory_zero]
  | succ K ih =>
    have htraj_eq : ∀ (ω : Fin K → Fin n) (idx : Fin n),
        normalizedSagaTrajectory gTilde fStarTilde A p σ init
            (samplePathExtend (snocPath ω idx)) (K + 1) =
          normalizedSagaStep gTilde fStarTilde A p σ
            (normalizedSagaTrajectory gTilde fStarTilde A p σ init (samplePathExtend ω) K) idx := by
      intro ω idx
      rw [normalizedSagaTrajectory_succ]
      have hlast : samplePathExtend (snocPath ω idx) K = idx := by
        rw [samplePathExtend_of_lt _ (Nat.lt_succ_self K)]
        simp [snocPath]
      rw [hlast]
      congr 1
      suffices hprefix : ∀ m ≤ K,
          normalizedSagaTrajectory gTilde fStarTilde A p σ init
              (samplePathExtend (snocPath ω idx)) m =
            normalizedSagaTrajectory gTilde fStarTilde A p σ init (samplePathExtend ω) m from
        hprefix K le_rfl
      intro m hm
      induction m with
      | zero => rw [normalizedSagaTrajectory_zero, normalizedSagaTrajectory_zero]
      | succ m ihm =>
        rw [normalizedSagaTrajectory_succ, normalizedSagaTrajectory_succ,
          ihm (Nat.le_of_succ_le hm)]
        have hm_lt : m < K := Nat.lt_of_succ_le hm
        rw [samplePathExtend_of_lt _ (Nat.lt_succ_of_lt hm_lt),
          samplePathExtend_of_lt _ hm_lt]
        simp [snocPath, hm_lt]
    rw [← (snocPathEquiv n K).sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ ω : Fin K → Fin n,
        ∑ idx : Fin n, (∏ k : Fin (K + 1), p (snocPath ω idx k)) *
            lyapunovPotential A p b zStar
              (normalizedSagaTrajectory gTilde fStarTilde A p σ init
                (samplePathExtend (snocPath ω idx)) (K + 1)) ≤
          (∏ k : Fin K, p (ω k)) *
            (θ * lyapunovPotential A p b zStar
              (normalizedSagaTrajectory gTilde fStarTilde A p σ init (samplePathExtend ω) K)) := by
      intro ω
      have hprod : ∀ idx : Fin n,
          (∏ k : Fin (K + 1), p (snocPath ω idx k)) = (∏ k : Fin K, p (ω k)) * p idx := by
        intro idx
        rw [Fin.prod_univ_castSucc]
        simp [snocPath]
      simp_rw [hprod, htraj_eq, mul_assoc]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (expected_lyapunovPotential_succ_le hg hg_lsc hg_sc hf hf_lsc hf_sc A hp hp_sum hσ ha hb _)
        (Finset.prod_nonneg fun k _ ↦ (hp (ω k)).le)
    calc ∑ ω : Fin K → Fin n, ∑ idx : Fin n,
            (∏ k : Fin (K + 1), p (snocPath ω idx k)) *
            lyapunovPotential A p b zStar
              (normalizedSagaTrajectory gTilde fStarTilde A p σ init
                (samplePathExtend (snocPath ω idx)) (K + 1))
        ≤ ∑ ω : Fin K → Fin n, (∏ k : Fin K, p (ω k)) *
            (θ * lyapunovPotential A p b zStar
              (normalizedSagaTrajectory gTilde fStarTilde A p σ init (samplePathExtend ω) K)) :=
          Finset.sum_le_sum fun ω _ ↦ hsplit ω
      _ = θ * ∑ ω : Fin K → Fin n, (∏ k : Fin K, p (ω k)) *
            lyapunovPotential A p b zStar
              (normalizedSagaTrajectory gTilde fStarTilde A p σ init (samplePathExtend ω) K) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ ↦ by ring
      _ ≤ θ * (θ ^ K * lyapunovPotential A p b zStar init) :=
          mul_le_mul_of_nonneg_left ih hθ_nn
      _ = θ ^ (K + 1) * lyapunovPotential A p b zStar init := by
          rw [pow_succ']; ring

/-- Main convergence theorem for normalized joint-variable SAGA (Theorem 3.3): after `K`
iterations, for any `a, b > 0`,
`𝔼‖z^K - z^*‖^2 ≤ θ^K (‖z^0 - z^*‖^2 + b ∑_{i=1}^n p_i⁻¹ ‖B_i z^* - g_i^0‖^2)`. -/
theorem normalizedSaga_expected_norm_sq_le {n : ℕ} [NeZero n]
    {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : TauCeti.IsProper gTilde) (hg_lsc : LowerSemicontinuous gTilde)
    (hg_sc : IsStronglyConvex 1 gTilde)
    (hf : TauCeti.IsProper fStarTilde) (hf_lsc : LowerSemicontinuous fStarTilde)
    (hf_sc : IsStronglyConvex 1 fStarTilde)
    (A : Fin n → X →L[ℝ] Y) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_sum : ∑ i : Fin n, p i = 1) {σ : ℝ≥0} (hσ : 0 < σ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (init : WithLp 2 (X × Y) × (Fin n → WithLp 2 (X × Y))) (K : ℕ) :
    let zStar := normalizedSaddlePoint gTilde fStarTilde (∑ i : Fin n, A i)
    let θ := convThetaAB ‖saddleBlockOp (∑ i : Fin n, A i)‖ ‖saddleWeightedCorrOp A p‖
      ‖saddleCorrOp A‖ (minProb p) a b (stepEta (σ : ℝ))
    ∑ ω : Fin K → Fin n, (∏ k : Fin K, p (ω k)) *
        ‖(normalizedSagaTrajectory gTilde fStarTilde A p σ init (samplePathExtend ω) K).1 -
          zStar‖ ^ 2 ≤
      θ ^ K * lyapunovPotential A p b zStar init := by
  dsimp only
  have hlyap := normalizedSaga_expected_lyapunovPotential_le hg hg_lsc hg_sc hf hf_lsc hf_sc
    A hp hp_sum hσ ha hb init K
  refine le_trans (Finset.sum_le_sum fun ω _ ↦ ?_) hlyap
  exact mul_le_mul_of_nonneg_left
    (iterErrorSq_le_lyapunovPotential A (fun i ↦ (hp i).le) hb.le _ _)
    (Finset.prod_nonneg fun k _ ↦ (hp (ω k)).le)

/-- Primal-dual normalized SAGA convergence theorem (Theorem 3.3),
deduced directly from `normalizedSaga_expected_norm_sq_le` via trajectory equivalence. -/
theorem normalizedSagaPrimalDual_expected_norm_sq_le {n : ℕ} [NeZero n]
    {gTilde : X → EReal} {fStarTilde : Y → EReal}
    (hg : TauCeti.IsProper gTilde) (hg_lsc : LowerSemicontinuous gTilde)
    (hg_sc : IsStronglyConvex 1 gTilde)
    (hf : TauCeti.IsProper fStarTilde) (hf_lsc : LowerSemicontinuous fStarTilde)
    (hf_sc : IsStronglyConvex 1 fStarTilde)
    (A : Fin n → X →L[ℝ] Y) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (hp_sum : ∑ i : Fin n, p i = 1) {σ : ℝ≥0} (hσ : 0 < σ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (init : X × Y × (Fin n → Y) × (Fin n → X)) (K : ℕ) :
    let zStar := normalizedSaddlePoint gTilde fStarTilde (∑ i : Fin n, A i)
    let θ := convThetaAB ‖saddleBlockOp (∑ i : Fin n, A i)‖ ‖saddleWeightedCorrOp A p‖
      ‖saddleCorrOp A‖ (minProb p) a b (stepEta (σ : ℝ))
    ∑ ω : Fin K → Fin n, (∏ k : Fin K, p (ω k)) *
        ‖WithLp.toLp 2
            ((normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ init
                (samplePathExtend ω) K).1,
              (normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ init
                (samplePathExtend ω) K).2.1) -
          zStar‖ ^ 2 ≤
      θ ^ K * lyapunovPotential A p b zStar (sagaPrimalDualJointEquiv X Y n init) := by
  dsimp only
  have hmain := normalizedSaga_expected_norm_sq_le hg hg_lsc hg_sc hf hf_lsc hf_sc
    A hp hp_sum hσ ha hb (sagaPrimalDualJointEquiv X Y n init) K
  have hconj : ∀ ω : Fin K → Fin n,
      WithLp.toLp 2
          ((normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ init
              (samplePathExtend ω) K).1,
            (normalizedSagaPrimalDualTrajectory gTilde fStarTilde A p σ init
              (samplePathExtend ω) K).2.1) =
        (normalizedSagaTrajectory gTilde fStarTilde A p σ
          (sagaPrimalDualJointEquiv X Y n init) (samplePathExtend ω) K).1 := fun ω ↦ by
    have heq := sagaPrimalDualJointEquiv_normalizedSagaPrimalDualTrajectory
      hg (hg_sc.convex_epigraph zero_le_one) hg_lsc
      hf (hf_sc.convex_epigraph zero_le_one) hf_lsc A p hσ init (samplePathExtend ω) K
    simpa [sagaPrimalDualJointEquiv_apply] using congrArg Prod.fst heq
  simpa only [hconj] using hmain

end ConvergenceTheorem

end Papers.arxiv_2412_10249

end

end
