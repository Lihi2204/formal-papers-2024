module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yuan Gao, Sebastian U.
   Stich, "Towards Faster Decentralized Stochastic Optimization with Communication Compression",
   arXiv:2405.20114 (v2), https://arxiv.org/abs/2405.20114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20114.Defs
public import Papers.arxiv_2405_20114.Compressors
public import Papers.arxiv_2405_20114.Algorithms
public import Papers.arxiv_2405_20114.Oracles
public import Papers.arxiv_2405_20114.TrackingDescent
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# `MoTEF-VR` Repaired Momentum Bounds and Lyapunov Descent

Formalization in Lean with standard Lean axioms of the repaired momentum error bounds (Lemmas 17,
18, and 19), orthogonal `Ω_4` splitting, absolute constants,
and one-step Lyapunov descent (Lemma 20) for `MoTEF-VR`
from `arXiv:2405.20114v2`.

## Main declarations

* `Papers.arxiv_2405_20114.descent_hatG_motefVR_sharp`,
  `Papers.arxiv_2405_20114.descent_hatG_motefVR`,
  `Papers.arxiv_2405_20114.descent_tildeG_motefVR_sharp`,
  `Papers.arxiv_2405_20114.descent_tildeG_motefVR`: repaired Lemmas 17 and 18 in `(3/2, 3)` and
  `(2, 2)` splittings.
* `Papers.arxiv_2405_20114.motefVRDeltaDet`, `Papers.arxiv_2405_20114.motefVRDeltaNoise`,
  `Papers.arxiv_2405_20114.integral_norm_motefVR_M_sub_sq_le`,
  `Papers.arxiv_2405_20114.descent_Omega4_motefVR`: orthogonal decomposition of `M^{t+1} - M^t`,
  repaired Lemma 19, and `Ω_4` descent without `σ^2 / (γ ρ)` blowup.
* `Papers.arxiv_2405_20114.motefVRLyapunov`, `Papers.arxiv_2405_20114.motefVRStdLyapunov`,
  `Papers.arxiv_2405_20114.motefVRLyapunov_step_le`,
  `Papers.arxiv_2405_20114.descent_motefVRStdLyapunov`,
  `Papers.arxiv_2405_20114.descent_motefVRStdLyapunov_nSq`: Lyapunov potential `Ψ^t`, standard
  constants, general linear-system descent, and verbatim Lemma 20 (`n^3` and `n^2` forms).

## Source correspondence

* Appendix C:
  * Lemma 17 (`\label{lem:descent_Gt_hat_mvr}`, lines 1421–1455): `descent_hatG_motefVR_sharp`,
    `descent_hatG_motefVR`.
  * Lemma 18 (`\label{lem:descent_Gt_tilde_mvr}`, lines 1456–1465): `descent_tildeG_motefVR_sharp`,
    `descent_tildeG_motefVR`.
  * Lemma 19 (`\label{lem:mom_bound_mvr}`, lines 1468–1492): `motefVRDeltaDet`,
    `motefVRDeltaNoise`, `integral_norm_motefVR_M_sub_sq_le`, `descent_Omega4_motefVR`.
  * Linear system and constants (`\label{eq:dsvwenfoew}`,
    lines 1565–1799) and Lemma 20 (`\label{lem:descent_lyapunov_beermvr}`, lines 1576–1585):
    `motefVRConstCLmb`–`motefVRConstD6`, `motefVRLyapunov`, `motefVRStdLyapunov`,
    `motefVRLyapunov_step_le`, `descent_motefVRStdLyapunov`, `descent_motefVRStdLyapunov_nSq`.

## Formalization Notes

* Repairs Errata 2, 3, and 4 documented in `README.md#formalization-notes`:
  * Restores the dropped factor of `2` on `ℓ^2 𝔼[‖X^{t+1} - X^t‖_F^2]` in Lemmas 17 and 18
    (repaired bounds `descent_hatG_motefVR`, `descent_tildeG_motefVR` and `(3/2, 3)` sharp forms
    `descent_hatG_motefVR_sharp`, `descent_tildeG_motefVR_sharp`).
  * Replaces Lemma 19 (`integral_norm_motefVR_M_sub_sq_le`) by centering `M^{t+1} - M^t` into
    `motefVRDeltaDet + motefVRDeltaNoise`, yielding `2 λ^2 G̃^t + 2 λ^2 n σ^2 + 4 ℓ^2 𝔼[...]`
    and preserving Lemma 20 verbatim under the paper's exact constants
    `\label{eq:absolute_constants_mvr}`.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2405_20114

section Helpers

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma memLp_two_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

private lemma memLp_two_integrable_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω} {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ := by
  have h_eq : (fun ω ↦ ⟪f ω, g ω⟫_ℝ) =
      fun ω ↦ (2 : ℝ)⁻¹ * (‖f ω + g ω‖ ^ 2 - ‖f ω‖ ^ 2 - ‖g ω‖ ^ 2) := by
    ext ω; linarith [norm_add_sq_real (f ω) (g ω)]
  rw [h_eq]
  exact (((memLp_two_integrable_norm_sq (hf.add hg)).sub
    (memLp_two_integrable_norm_sq hf)).sub (memLp_two_integrable_norm_sq hg)).const_mul _

private lemma norm_smul_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (x : E) : ‖c • x‖ ^ 2 = c ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma norm_add_sq_le_sharp {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  linarith [sq_nonneg (‖a‖ - 2 * ‖b‖)]

private lemma norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma integral_norm_add_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Ω} {A B : Ω → E} (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hortho : (∫ ω, ⟪A ω, B ω⟫_ℝ ∂μ) = 0) :
    (∫ ω, ‖A ω + B ω‖ ^ 2 ∂μ) = (∫ ω, ‖A ω‖ ^ 2 ∂μ) + ∫ ω, ‖B ω‖ ^ 2 ∂μ := by
  have hA2 : Integrable (fun ω ↦ ‖A ω‖ ^ 2) μ := memLp_two_integrable_norm_sq hA
  have hB2 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ := memLp_two_integrable_norm_sq hB
  have hAB : Integrable (fun ω ↦ 2 * ⟪A ω, B ω⟫_ℝ) μ :=
    (memLp_two_integrable_inner hA hB).const_mul 2
  have hA2AB : Integrable (fun ω ↦ ‖A ω‖ ^ 2 + 2 * ⟪A ω, B ω⟫_ℝ) μ := hA2.add hAB
  simp_rw [fun ω ↦ norm_add_sq_real (A ω) (B ω)]
  rw [integral_add hA2AB hB2, integral_add hA2 hAB, integral_const_mul, hortho, mul_zero,
    add_zero]

private lemma integral_lin_eq_zero {μ : Measure Ω} {u v : Ω → ℝ} (a b : ℝ)
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hu0 : (∫ ω, u ω ∂μ) = 0) (hv0 : (∫ ω, v ω ∂μ) = 0) :
    (∫ ω, a * u ω + b * (v ω - u ω) ∂μ) = 0 := by
  have h1 : Integrable (fun ω ↦ a * u ω) μ := hu.const_mul a
  have h2 : Integrable (fun ω ↦ v ω - u ω) μ := hv.sub hu
  have h3 : Integrable (fun ω ↦ b * (v ω - u ω)) μ := h2.const_mul b
  rw [integral_add h1 h3, integral_const_mul, integral_const_mul, integral_sub hv hu, hu0, hv0]
  ring

private lemma integral_le_linear_comb {μ : Measure Ω} {f g h : Ω → ℝ} {a b : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hle : ∀ ω, f ω ≤ a * g ω + b * h ω) :
    (∫ ω, f ω ∂μ) ≤ a * (∫ ω, g ω ∂μ) + b * ∫ ω, h ω ∂μ := by
  have ha : Integrable (fun ω ↦ a * g ω) μ := hg.const_mul a
  have hb : Integrable (fun ω ↦ b * h ω) μ := hh.const_mul b
  have hab : Integrable (fun ω ↦ a * g ω + b * h ω) μ := ha.add hb
  exact (integral_mono hf hab hle).trans_eq
    (by rw [integral_add ha hb, integral_const_mul, integral_const_mul])

private lemma frobenius_norm_gradMatrix_sub_sq_le_of_lipschitz
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {ℓ : ℝ}
    (hlip : ∀ (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)), ‖gradF i x - gradF i y‖ ≤ ℓ * ‖x - y‖)
    (X Y : Matrix (Fin d) (Fin n) ℝ) :
    ‖gradMatrix gradF X - gradMatrix gradF Y‖ ^ 2 ≤ ℓ ^ 2 * ‖X - Y‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_colVec, frobenius_norm_sq_eq_sum_colVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [colVec_sub, colVec_gradMatrix, colVec_gradMatrix, colVec_sub]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hlip i (colVec X i) (colVec Y i)) 2
  nlinarith [sq_nonneg (ℓ * ‖colVec X i - colVec Y i‖)]

private lemma frobenius_real_inner_smul_right (A B : Matrix (Fin d) (Fin n) ℝ) (r : ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]

private lemma mul_le_one_of_nonneg {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    a * b ≤ 1 := (mul_le_mul_of_nonneg_right ha hb₀).trans (by linarith)

private lemma le_of_sub_eq_mul_nonpos {a b s e : ℝ}
    (h : a - b = s * e) (hs : 0 ≤ s) (he : e ≤ 0) : a ≤ b :=
  sub_nonpos.1 (h ▸ mul_nonpos_of_nonneg_of_nonpos hs he)

end Helpers

/-! ### Repaired Lemmas 17 & 18: Momentum error descent for `Ĝ^t` and `G̃^t` -/

section MomentumErrorDescent

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {s₀ : Ω → MotefState d n}
  {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private lemma descent_hatG_motefVR_aux {σ ℓ lmb c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsplit_norm : ∀ a b : EuclideanSpace ℝ (Fin d), ‖a + b‖ ^ 2 ≤ c₁ * ‖a‖ ^ 2 + c₂ * ‖b‖ ^ 2)
    (hlmb₀ : 0 ≤ lmb) (hlmb₁ : lmb ≤ 1)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hX_succ : MatrixMemLp (fun ω ↦ (S (t + 1) ω).X) μ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hdX_succ : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X))
    (hM : ∀ ω, (S (t + 1) ω).M = stochGradMatrix (g t) ω (S (t + 1) ω).X +
      (1 - lmb) • ((S t ω).M - stochGradMatrix (g t) ω (S t ω).X)) :
    hatG_err gradF μ S (t + 1) ≤ (1 - lmb) * hatG_err gradF μ S t +
      c₁ * lmb ^ 2 * (n : ℝ) * σ ^ 2 +
      c₂ * ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ := by
  have hdX := hdS.comp MotefState.X
  let W_var : Ω → Matrix (Fin d) (Fin n) ℝ :=
    fun ω ↦ (1 - lmb) • (gradMatrix gradF (S t ω).X - (S t ω).M)
  have hW : MatrixMemLp W_var μ :=
    ((hG.matrixMemLp_gradMatrix t hS_t.X hdX).sub hS_t.M).smul (1 - lmb)
  have hdW : DependsOnHistory s₀ Ch Cg g t W_var :=
    hdS.comp fun s ↦ (1 - lmb) • (gradMatrix gradF s.X - s.M)
  let N_succ : Ω → Matrix (Fin d) (Fin n) ℝ :=
    fun ω ↦ stochGradMatrix (g t) ω (S (t + 1) ω).X - gradMatrix gradF (S (t + 1) ω).X
  let N_curr : Ω → Matrix (Fin d) (Fin n) ℝ :=
    fun ω ↦ stochGradMatrix (g t) ω (S t ω).X - gradMatrix gradF (S t ω).X
  have hN_succ := (hG.matrixMemLp_stochGradMatrix t hX_succ hdX_succ).sub
    (hG.matrixMemLp_gradMatrix t hX_succ hdX_succ)
  have hN_curr := (hG.matrixMemLp_stochGradMatrix t hS_t.X hdX).sub
    (hG.matrixMemLp_gradMatrix t hS_t.X hdX)
  let A : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ sumCols (W_var ω)
  let B₁ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ -(lmb • sumCols (N_succ ω))
  let B₂ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ -((1 - lmb) • sumCols (N_succ ω - N_curr ω))
  let B : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ B₁ ω + B₂ ω
  have hB₁ : MemLp B₁ 2 μ := (hN_succ.sumCols.const_smul lmb).neg
  have hB₂ : MemLp B₂ 2 μ := ((hN_succ.sub hN_curr).sumCols.const_smul (1 - lmb)).neg
  have hsplit (ω : Ω) :
      sumCols (gradMatrix gradF (S (t + 1) ω).X) - sumCols (S (t + 1) ω).M = A ω + B ω := by
    simp only [A, B, B₁, B₂, W_var, N_succ, N_curr, hM ω, sumCols_add, sumCols_sub, sumCols_smul]
    module
  have hortho : (∫ ω, ⟪A ω, B ω⟫_ℝ ∂μ) = 0 := by
    have hpt (ω : Ω) : ⟪A ω, B ω⟫_ℝ = (-lmb) * ⟪sumCols (W_var ω), sumCols (N_curr ω)⟫_ℝ +
        (-1) * (⟪sumCols (W_var ω), sumCols (N_succ ω)⟫_ℝ -
          ⟪sumCols (W_var ω), sumCols (N_curr ω)⟫_ℝ) := by
      dsimp only [A, B, B₁, B₂]
      rw [inner_add_right, inner_neg_right, inner_neg_right, real_inner_smul_right,
        real_inner_smul_right,
        show sumCols (N_succ ω - N_curr ω) = sumCols (N_succ ω) - sumCols (N_curr ω) from
          sumCols_sub _ _, inner_sub_right]; ring
    simp_rw [hpt]
    exact integral_lin_eq_zero (-lmb) (-1)
      (memLp_two_integrable_inner hW.sumCols hN_curr.sumCols)
      (memLp_two_integrable_inner hW.sumCols hN_succ.sumCols)
      (hG.integral_inner_sumCols_stochGradMatrix_sub_eq_zero t hS_t.X hW hdX hdW)
      (hG.integral_inner_sumCols_stochGradMatrix_sub_eq_zero t hX_succ hW hdX_succ hdW)
  have hA_le : (∫ ω, ‖A ω‖ ^ 2 ∂μ) ≤ (1 - lmb) * hatG_err gradF μ S t := by
    simp_rw [A, W_var, sumCols_smul, sumCols_sub, norm_smul_sq, integral_const_mul,
      ← hatG_err_def]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (hatG_err_nonneg gradF μ S t)
  have hint := integral_le_linear_comb (memLp_two_integrable_norm_sq (hB₁.add hB₂))
    (memLp_two_integrable_norm_sq hB₁) (memLp_two_integrable_norm_sq hB₂)
    fun ω ↦ hsplit_norm (B₁ ω) (B₂ ω)
  have hB1_le : (∫ ω, ‖B₁ ω‖ ^ 2 ∂μ) ≤ lmb ^ 2 * ((n : ℝ) * σ ^ 2) := by
    simp_rw [B₁, norm_neg, norm_smul_sq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (hG.integral_norm_sumCols_stochGradMatrix_sub_sq_le t hX_succ hdX_succ) (sq_nonneg lmb)
  have hB2_le : (∫ ω, ‖B₂ ω‖ ^ 2 ∂μ) ≤ ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ := by
    simp_rw [B₂, norm_neg, norm_smul_sq, integral_const_mul]
    have hc := hMS.integral_norm_sumCols_centered_sub_sq_le hG t hX_succ hS_t.X hdX_succ hdX
    have hc_nn : 0 ≤ ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ :=
      mul_nonneg (sq_nonneg ℓ)
        (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖(S (t + 1) ω).X - (S t ω).X‖)
    exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (by nlinarith : (1 - lmb) ^ 2 ≤ 1) hc_nn).trans_eq (one_mul _))
  rw [hatG_err_def]; simp_rw [hsplit]
  rw [integral_norm_add_sq_eq (A := A) (B := B) hW.sumCols (hB₁.add hB₂) hortho]
  change (∫ ω, ‖B ω‖ ^ 2 ∂μ) ≤ _ at hint
  nlinarith [mul_le_mul_of_nonneg_left hB1_le hc₁, mul_le_mul_of_nonneg_left hB2_le hc₂]

private lemma descent_tildeG_motefVR_aux {σ ℓ lmb c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsplit_norm : ∀ a b : Matrix (Fin d) (Fin n) ℝ, ‖a + b‖ ^ 2 ≤ c₁ * ‖a‖ ^ 2 + c₂ * ‖b‖ ^ 2)
    (hlmb₀ : 0 ≤ lmb) (hlmb₁ : lmb ≤ 1)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hX_succ : MatrixMemLp (fun ω ↦ (S (t + 1) ω).X) μ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hdX_succ : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X))
    (hM : ∀ ω, (S (t + 1) ω).M = stochGradMatrix (g t) ω (S (t + 1) ω).X +
      (1 - lmb) • ((S t ω).M - stochGradMatrix (g t) ω (S t ω).X)) :
    tildeG_err gradF μ S (t + 1) ≤ (1 - lmb) * tildeG_err gradF μ S t +
      c₁ * lmb ^ 2 * (n : ℝ) * σ ^ 2 +
      c₂ * ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ := by
  have hdX := hdS.comp MotefState.X
  let A : Ω → Matrix (Fin d) (Fin n) ℝ :=
    fun ω ↦ (1 - lmb) • (gradMatrix gradF (S t ω).X - (S t ω).M)
  have hA : MatrixMemLp A μ :=
    ((hG.matrixMemLp_gradMatrix t hS_t.X hdX).sub hS_t.M).smul (1 - lmb)
  have hdA : DependsOnHistory s₀ Ch Cg g t A :=
    hdS.comp fun s ↦ (1 - lmb) • (gradMatrix gradF s.X - s.M)
  let N_succ : Ω → Matrix (Fin d) (Fin n) ℝ :=
    fun ω ↦ stochGradMatrix (g t) ω (S (t + 1) ω).X - gradMatrix gradF (S (t + 1) ω).X
  let N_curr : Ω → Matrix (Fin d) (Fin n) ℝ :=
    fun ω ↦ stochGradMatrix (g t) ω (S t ω).X - gradMatrix gradF (S t ω).X
  have hN_succ := (hG.matrixMemLp_stochGradMatrix t hX_succ hdX_succ).sub
    (hG.matrixMemLp_gradMatrix t hX_succ hdX_succ)
  have hN_curr := (hG.matrixMemLp_stochGradMatrix t hS_t.X hdX).sub
    (hG.matrixMemLp_gradMatrix t hS_t.X hdX)
  let B₁ : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦ -(lmb • N_succ ω)
  let B₂ : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦ -((1 - lmb) • (N_succ ω - N_curr ω))
  let B : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦ B₁ ω + B₂ ω
  have hB₁ : MatrixMemLp B₁ μ := by simpa only [B₁, neg_one_smul] using (hN_succ.smul lmb).smul (-1)
  have hB₂ : MatrixMemLp B₂ μ := by
    simpa only [B₂, neg_one_smul] using ((hN_succ.sub hN_curr).smul (1 - lmb)).smul (-1)
  have hsplit (ω : Ω) : gradMatrix gradF (S (t + 1) ω).X - (S (t + 1) ω).M = A ω + B ω := by
    simp only [A, B, B₁, B₂, N_succ, N_curr, hM ω]; module
  have hortho : (∫ ω, ⟪A ω, B ω⟫_ℝ ∂μ) = 0 := by
    have hpt (ω : Ω) : ⟪A ω, B ω⟫_ℝ = (-lmb) * ⟪A ω, N_curr ω⟫_ℝ +
        (-1) * (⟪A ω, N_succ ω⟫_ℝ - ⟪A ω, N_curr ω⟫_ℝ) := by
      dsimp only [B, B₁, B₂]
      rw [inner_add_right, inner_neg_right, inner_neg_right, frobenius_real_inner_smul_right,
        frobenius_real_inner_smul_right,
        show ⟪A ω, N_succ ω - N_curr ω⟫_ℝ = ⟪A ω, N_succ ω⟫_ℝ - ⟪A ω, N_curr ω⟫_ℝ from
          inner_sub_right _ _ _]; ring
    simp_rw [hpt]
    exact integral_lin_eq_zero (-lmb) (-1)
      (hA.integrable_frobenius_inner hN_curr) (hA.integrable_frobenius_inner hN_succ)
      (hG.integral_frobenius_inner_stochGradMatrix_sub_eq_zero t hS_t.X hA hdX hdA)
      (hG.integral_frobenius_inner_stochGradMatrix_sub_eq_zero t hX_succ hA hdX_succ hdA)
  have hA_le : (∫ ω, ‖A ω‖ ^ 2 ∂μ) ≤ (1 - lmb) * tildeG_err gradF μ S t := by
    simp_rw [A, norm_smul_sq, integral_const_mul, ← tildeG_err_def]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (tildeG_err_nonneg gradF μ S t)
  have hint := integral_le_linear_comb (hB₁.add hB₂).integrable_frobenius_norm_sq
    hB₁.integrable_frobenius_norm_sq hB₂.integrable_frobenius_norm_sq
    fun ω ↦ hsplit_norm (B₁ ω) (B₂ ω)
  have hB1_le : (∫ ω, ‖B₁ ω‖ ^ 2 ∂μ) ≤ lmb ^ 2 * ((n : ℝ) * σ ^ 2) := by
    simp_rw [B₁, norm_neg, norm_smul_sq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (hG.integral_frobenius_norm_stochGradMatrix_sub_sq_le t hX_succ hdX_succ) (sq_nonneg lmb)
  have hB2_le : (∫ ω, ‖B₂ ω‖ ^ 2 ∂μ) ≤ ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ := by
    simp_rw [B₂, norm_neg, norm_smul_sq, integral_const_mul]
    have hc := hMS.integral_frobenius_norm_centered_sub_sq_le hG t hX_succ hS_t.X hdX_succ hdX
    have hc_nn : 0 ≤ ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ :=
      mul_nonneg (sq_nonneg ℓ)
        (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖(S (t + 1) ω).X - (S t ω).X‖)
    exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (by nlinarith : (1 - lmb) ^ 2 ≤ 1) hc_nn).trans_eq (one_mul _))
  rw [tildeG_err_def]; simp_rw [hsplit]
  rw [integral_frobenius_norm_add_sq_eq (A := A) (B := B) hA (hB₁.add hB₂) hortho]
  change (∫ ω, ‖B ω‖ ^ 2 ∂μ) ≤ _ at hint
  nlinarith [mul_le_mul_of_nonneg_left hB1_le hc₁, mul_le_mul_of_nonneg_left hB2_le hc₂]

/-- Sharp repaired Lemma 17 (`\label{lem:descent_Gt_hat_mvr}`, lines 1421–1454), `(3/2, 3)` form:
`Ĝ^{t+1} ≤ (1 - λ) Ĝ^t + (3 / 2) λ^2 n σ^2 + 3 ℓ^2 𝔼[‖X^{t+1} - X^t‖_F^2]`. -/
theorem descent_hatG_motefVR_sharp {σ ℓ lmb : ℝ} (hlmb₀ : 0 ≤ lmb) (hlmb₁ : lmb ≤ 1)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hX_succ : MatrixMemLp (fun ω ↦ (S (t + 1) ω).X) μ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hdX_succ : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X))
    (hM : ∀ ω, (S (t + 1) ω).M = stochGradMatrix (g t) ω (S (t + 1) ω).X +
      (1 - lmb) • ((S t ω).M - stochGradMatrix (g t) ω (S t ω).X)) :
    hatG_err gradF μ S (t + 1) ≤ (1 - lmb) * hatG_err gradF μ S t +
      (3 / 2) * lmb ^ 2 * (n : ℝ) * σ ^ 2 +
      3 * ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ :=
  descent_hatG_motefVR_aux (by positivity) (by positivity) norm_add_sq_le_sharp hlmb₀ hlmb₁ hG
    hMS t hS_t hX_succ hdS hdX_succ hM

/-- Repaired Lemma 17 (`\label{lem:descent_Gt_hat_mvr}`, lines 1421–1454) in the `(2, 2)` form:
`Ĝ^{t+1} ≤ (1 - λ) Ĝ^t + 2 λ^2 n σ^2 + 2 ℓ^2 𝔼[‖X^{t+1} - X^t‖_F^2]`. -/
theorem descent_hatG_motefVR {σ ℓ lmb : ℝ} (hlmb₀ : 0 ≤ lmb) (hlmb₁ : lmb ≤ 1)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hX_succ : MatrixMemLp (fun ω ↦ (S (t + 1) ω).X) μ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hdX_succ : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X))
    (hM : ∀ ω, (S (t + 1) ω).M = stochGradMatrix (g t) ω (S (t + 1) ω).X +
      (1 - lmb) • ((S t ω).M - stochGradMatrix (g t) ω (S t ω).X)) :
    hatG_err gradF μ S (t + 1) ≤ (1 - lmb) * hatG_err gradF μ S t +
      2 * lmb ^ 2 * (n : ℝ) * σ ^ 2 +
      2 * ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ :=
  descent_hatG_motefVR_aux zero_le_two zero_le_two norm_add_sq_le_two hlmb₀ hlmb₁ hG hMS t hS_t
    hX_succ hdS hdX_succ hM

/-- Sharp repaired Lemma 18 (`\label{lem:descent_Gt_tilde_mvr}`, lines 1456–1464), `(3/2, 3)`:
`G̃^{t+1} ≤ (1 - λ) G̃^t + (3 / 2) λ^2 n σ^2 + 3 ℓ^2 𝔼[‖X^{t+1} - X^t‖_F^2]`. -/
theorem descent_tildeG_motefVR_sharp {σ ℓ lmb : ℝ} (hlmb₀ : 0 ≤ lmb) (hlmb₁ : lmb ≤ 1)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hX_succ : MatrixMemLp (fun ω ↦ (S (t + 1) ω).X) μ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hdX_succ : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X))
    (hM : ∀ ω, (S (t + 1) ω).M = stochGradMatrix (g t) ω (S (t + 1) ω).X +
      (1 - lmb) • ((S t ω).M - stochGradMatrix (g t) ω (S t ω).X)) :
    tildeG_err gradF μ S (t + 1) ≤ (1 - lmb) * tildeG_err gradF μ S t +
      (3 / 2) * lmb ^ 2 * (n : ℝ) * σ ^ 2 +
      3 * ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ :=
  descent_tildeG_motefVR_aux (by positivity) (by positivity) norm_add_sq_le_sharp hlmb₀ hlmb₁ hG
    hMS t hS_t hX_succ hdS hdX_succ hM

/-- Repaired Lemma 18 (`\label{lem:descent_Gt_tilde_mvr}`, lines 1456–1464) in the `(2, 2)` form:
`G̃^{t+1} ≤ (1 - λ) G̃^t + 2 λ^2 n σ^2 + 2 ℓ^2 𝔼[‖X^{t+1} - X^t‖_F^2]`. -/
theorem descent_tildeG_motefVR {σ ℓ lmb : ℝ} (hlmb₀ : 0 ≤ lmb) (hlmb₁ : lmb ≤ 1)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hX_succ : MatrixMemLp (fun ω ↦ (S (t + 1) ω).X) μ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hdX_succ : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X))
    (hM : ∀ ω, (S (t + 1) ω).M = stochGradMatrix (g t) ω (S (t + 1) ω).X +
      (1 - lmb) • ((S t ω).M - stochGradMatrix (g t) ω (S t ω).X)) :
    tildeG_err gradF μ S (t + 1) ≤ (1 - lmb) * tildeG_err gradF μ S t +
      2 * lmb ^ 2 * (n : ℝ) * σ ^ 2 +
      2 * ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ :=
  descent_tildeG_motefVR_aux zero_le_two zero_le_two norm_add_sq_le_two hlmb₀ hlmb₁ hG hMS t hS_t
    hX_succ hdS hdX_succ hM

end MomentumErrorDescent

/-! ### Repaired Lemma 19 and orthogonal `Ω_4` descent for `MoTEF-VR` -/

section MomentumDiffDefs

variable {d n : ℕ} {Ω : Type*}
  (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))

/-- Step-`t`-adapted deterministic component `Δ_det` of `M^{t+1} - M^t = Δ_det + Δ_noise`. -/
def motefVRDeltaDet (lmb : ℝ) (X' : Matrix (Fin d) (Fin n) ℝ) (s : MotefState d n) :
    Matrix (Fin d) (Fin n) ℝ :=
  lmb • (gradMatrix gradF s.X - s.M) + (gradMatrix gradF X' - gradMatrix gradF s.X)

/-- Defining formula for `motefVRDeltaDet`. -/
theorem motefVRDeltaDet_def (lmb : ℝ) (X' : Matrix (Fin d) (Fin n) ℝ) (s : MotefState d n) :
    motefVRDeltaDet gradF lmb X' s =
      lmb • (gradMatrix gradF s.X - s.M) + (gradMatrix gradF X' - gradMatrix gradF s.X) := by rfl

/-- Conditionally mean-zero noise component `Δ_noise` of `M^{t+1} - M^t = Δ_det + Δ_noise`. -/
def motefVRDeltaNoise (g₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lmb : ℝ) (ω : Ω) (X X' : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  lmb • (stochGradMatrix g₀ ω X - gradMatrix gradF X) +
    ((stochGradMatrix g₀ ω X' - gradMatrix gradF X') -
      (stochGradMatrix g₀ ω X - gradMatrix gradF X))

/-- Defining formula for `motefVRDeltaNoise`. -/
theorem motefVRDeltaNoise_def
    (g₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lmb : ℝ) (ω : Ω) (X X' : Matrix (Fin d) (Fin n) ℝ) :
    motefVRDeltaNoise gradF g₀ lmb ω X X' =
      lmb • (stochGradMatrix g₀ ω X - gradMatrix gradF X) +
        ((stochGradMatrix g₀ ω X' - gradMatrix gradF X') -
          (stochGradMatrix g₀ ω X - gradMatrix gradF X)) := by rfl

/-- Algebraic decomposition of the `MoTEF-VR` momentum increment into `Δ_det + Δ_noise`. -/
theorem motefVR_M_sub_eq (g₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (lmb : ℝ) (ω : Ω) (X' M' : Matrix (Fin d) (Fin n) ℝ) (s : MotefState d n)
    (hM : M' = stochGradMatrix g₀ ω X' + (1 - lmb) • (s.M - stochGradMatrix g₀ ω s.X)) :
    M' - s.M = motefVRDeltaDet gradF lmb X' s + motefVRDeltaNoise gradF g₀ lmb ω s.X X' := by
  simp only [hM, motefVRDeltaDet_def, motefVRDeltaNoise_def]; module

/-- History adaptedness of `motefVRDeltaDet` at step `t`. -/
theorem dependsOnHistory_motefVRDeltaDet {s₀ : Ω → MotefState d n}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : ℕ → Ω → MotefState d n} (t : ℕ) (lmb : ℝ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hdX_succ : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X)) :
    DependsOnHistory s₀ Ch Cg g t
      (fun ω ↦ motefVRDeltaDet gradF lmb (S (t + 1) ω).X (S t ω)) := by
  simp_rw [motefVRDeltaDet_def]
  exact hdX_succ.comp₂ hdS fun X' s ↦
    lmb • (gradMatrix gradF s.X - s.M) + (gradMatrix gradF X' - gradMatrix gradF s.X)

end MomentumDiffDefs

section MomentumDiffAndOmega4

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {s₀ : Ω → MotefState d n}
  {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- `MatrixMemLp` preservation for `motefVRDeltaDet`. -/
theorem matrixMemLp_motefVRDeltaDet {σ : ℝ}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    {S : ℕ → Ω → MotefState d n} (t : ℕ) (lmb : ℝ)
    (hS_t : StateMemLp (S t) μ) (hX_succ : MatrixMemLp (fun ω ↦ (S (t + 1) ω).X) μ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hdX_succ : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X)) :
    MatrixMemLp (fun ω ↦ motefVRDeltaDet gradF lmb (S (t + 1) ω).X (S t ω)) μ := by
  simp_rw [motefVRDeltaDet_def]
  have hGX := hG.matrixMemLp_gradMatrix t hS_t.X (hdS.comp MotefState.X)
  exact ((hGX.sub hS_t.M).smul lmb).add ((hG.matrixMemLp_gradMatrix t hX_succ hdX_succ).sub hGX)

/-- `MatrixMemLp` preservation for `motefVRDeltaNoise`. -/
theorem matrixMemLp_motefVRDeltaNoise {σ : ℝ}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    {S : ℕ → Ω → MotefState d n} (t : ℕ) (lmb : ℝ)
    (hS_t : StateMemLp (S t) μ) (hX_succ : MatrixMemLp (fun ω ↦ (S (t + 1) ω).X) μ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hdX_succ : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X)) :
    MatrixMemLp (fun ω ↦ motefVRDeltaNoise gradF (g t) lmb ω (S t ω).X (S (t + 1) ω).X) μ := by
  simp_rw [motefVRDeltaNoise_def]
  have hdX := hdS.comp MotefState.X
  have hNX := (hG.matrixMemLp_stochGradMatrix t hS_t.X hdX).sub
    (hG.matrixMemLp_gradMatrix t hS_t.X hdX)
  have hNX' := (hG.matrixMemLp_stochGradMatrix t hX_succ hdX_succ).sub
    (hG.matrixMemLp_gradMatrix t hX_succ hdX_succ)
  exact (hNX.smul lmb).add (hNX'.sub hNX)

/-- `L^2(μ)` Frobenius orthogonality of `motefVRDeltaNoise` to all step-`t` history-adapted
matrices. -/
theorem integral_frobenius_inner_motefVRDeltaNoise_eq_zero {σ : ℝ}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    {S : ℕ → Ω → MotefState d n} (t : ℕ) (lmb : ℝ)
    (hS_t : StateMemLp (S t) μ) (hX_succ : MatrixMemLp (fun ω ↦ (S (t + 1) ω).X) μ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hdX_succ : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X))
    (W_var : Ω → Matrix (Fin d) (Fin n) ℝ)
    (hW : MatrixMemLp W_var μ) (hdW : DependsOnHistory s₀ Ch Cg g t W_var) :
    (∫ ω, ⟪W_var ω, motefVRDeltaNoise gradF (g t) lmb ω (S t ω).X (S (t + 1) ω).X⟫_ℝ ∂μ) = 0 := by
  have hdX := hdS.comp MotefState.X
  let N_curr : Ω → Matrix (Fin d) (Fin n) ℝ :=
    fun ω ↦ stochGradMatrix (g t) ω (S t ω).X - gradMatrix gradF (S t ω).X
  let N_succ : Ω → Matrix (Fin d) (Fin n) ℝ :=
    fun ω ↦ stochGradMatrix (g t) ω (S (t + 1) ω).X - gradMatrix gradF (S (t + 1) ω).X
  have hN_curr := (hG.matrixMemLp_stochGradMatrix t hS_t.X hdX).sub
    (hG.matrixMemLp_gradMatrix t hS_t.X hdX)
  have hN_succ := (hG.matrixMemLp_stochGradMatrix t hX_succ hdX_succ).sub
    (hG.matrixMemLp_gradMatrix t hX_succ hdX_succ)
  have hpt (ω : Ω) :
      ⟪W_var ω, motefVRDeltaNoise gradF (g t) lmb ω (S t ω).X (S (t + 1) ω).X⟫_ℝ =
        lmb * ⟪W_var ω, N_curr ω⟫_ℝ + 1 * (⟪W_var ω, N_succ ω⟫_ℝ - ⟪W_var ω, N_curr ω⟫_ℝ) := by
    rw [motefVRDeltaNoise_def, inner_add_right, frobenius_real_inner_smul_right, one_mul]
    exact congrArg (lmb * ⟪W_var ω, N_curr ω⟫_ℝ + ·) (inner_sub_right _ _ _)
  simp_rw [hpt]
  exact integral_lin_eq_zero lmb 1
    (hW.integrable_frobenius_inner hN_curr) (hW.integrable_frobenius_inner hN_succ)
    (hG.integral_frobenius_inner_stochGradMatrix_sub_eq_zero t hS_t.X hW hdX hdW)
    (hG.integral_frobenius_inner_stochGradMatrix_sub_eq_zero t hX_succ hW hdX_succ hdW)

/-- Expected squared Frobenius norm bound on `motefVRDeltaDet` using `ℓ`-Lipschitzness of
`gradF` derived from `IsAdaptedMeanSquaredSmooth` and `IsAdaptedStochasticGradOracle`. -/
theorem integral_norm_motefVRDeltaDet_sq_le [IsProbabilityMeasure μ] {σ ℓ : ℝ}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (lmb : ℝ) (hS_t : StateMemLp (S t) μ) (hX_succ : MatrixMemLp (fun ω ↦ (S (t + 1) ω).X) μ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hdX_succ : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X)) :
    (∫ ω, ‖motefVRDeltaDet gradF lmb (S (t + 1) ω).X (S t ω)‖ ^ 2 ∂μ) ≤
      2 * lmb ^ 2 * tildeG_err gradF μ S t +
        2 * ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ := by
  have hdX := hdS.comp MotefState.X
  have hlip := (hMS.isMeanSquaredSmooth hG 0).lipschitz_of_isStochasticGradOracle
    (hG.isStochasticGradOracle 0)
  have hdet := matrixMemLp_motefVRDeltaDet hG t lmb hS_t hX_succ hdS hdX_succ
  have hint := integral_le_linear_comb hdet.integrable_frobenius_norm_sq
    ((hG.matrixMemLp_gradMatrix t hS_t.X hdX).sub hS_t.M).integrable_frobenius_norm_sq
    (hX_succ.sub hS_t.X).integrable_frobenius_norm_sq (a := 2 * lmb ^ 2) (b := 2 * ℓ ^ 2)
    fun ω ↦ by
      rw [motefVRDeltaDet_def]
      have htwo := norm_add_sq_le_two (lmb • (gradMatrix gradF (S t ω).X - (S t ω).M))
        (gradMatrix gradF (S (t + 1) ω).X - gradMatrix gradF (S t ω).X)
      rw [norm_smul_sq] at htwo
      linarith [frobenius_norm_gradMatrix_sub_sq_le_of_lipschitz hlip (S (t + 1) ω).X (S t ω).X]
  rwa [← tildeG_err_def] at hint

/-- Expected squared Frobenius norm bound on `motefVRDeltaNoise`. -/
theorem integral_norm_motefVRDeltaNoise_sq_le {σ ℓ : ℝ}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (lmb : ℝ) (hS_t : StateMemLp (S t) μ) (hX_succ : MatrixMemLp (fun ω ↦ (S (t + 1) ω).X) μ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hdX_succ : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X)) :
    (∫ ω, ‖motefVRDeltaNoise gradF (g t) lmb ω (S t ω).X (S (t + 1) ω).X‖ ^ 2 ∂μ) ≤
      2 * lmb ^ 2 * (n : ℝ) * σ ^ 2 +
        2 * ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ := by
  have hdX := hdS.comp MotefState.X
  let N_curr : Ω → Matrix (Fin d) (Fin n) ℝ :=
    fun ω ↦ stochGradMatrix (g t) ω (S t ω).X - gradMatrix gradF (S t ω).X
  let N_succ : Ω → Matrix (Fin d) (Fin n) ℝ :=
    fun ω ↦ stochGradMatrix (g t) ω (S (t + 1) ω).X - gradMatrix gradF (S (t + 1) ω).X
  have hN_curr := (hG.matrixMemLp_stochGradMatrix t hS_t.X hdX).sub
    (hG.matrixMemLp_gradMatrix t hS_t.X hdX)
  have hN_succ := (hG.matrixMemLp_stochGradMatrix t hX_succ hdX_succ).sub
    (hG.matrixMemLp_gradMatrix t hX_succ hdX_succ)
  have hnoise := matrixMemLp_motefVRDeltaNoise hG t lmb hS_t hX_succ hdS hdX_succ
  have hint := integral_le_linear_comb hnoise.integrable_frobenius_norm_sq
    hN_curr.integrable_frobenius_norm_sq (hN_succ.sub hN_curr).integrable_frobenius_norm_sq
    (a := 2 * lmb ^ 2) (b := 2) fun ω ↦ by
      rw [motefVRDeltaNoise_def]
      have htwo := norm_add_sq_le_two (lmb • N_curr ω) (N_succ ω - N_curr ω)
      rw [norm_smul_sq] at htwo; linarith [htwo]
  have h1 := hG.integral_frobenius_norm_stochGradMatrix_sub_sq_le t hS_t.X hdX
  have h2 := hMS.integral_frobenius_norm_centered_sub_sq_le hG t hX_succ hS_t.X hdX_succ hdX
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * lmb ^ 2),
    mul_le_mul_of_nonneg_left h2 zero_le_two]

/-- Repaired Lemma 19 (`\label{lem:mom_bound_mvr}`, lines 1468–1491):
`𝔼[‖M^{t+1} - M^t‖_F^2] ≤ 2 λ^2 G̃^t + 2 λ^2 n σ^2 + 4 ℓ^2 𝔼[‖X^{t+1} - X^t‖_F^2]`. -/
theorem integral_norm_motefVR_M_sub_sq_le [IsProbabilityMeasure μ] {σ ℓ : ℝ}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (lmb : ℝ) (hS_t : StateMemLp (S t) μ) (hX_succ : MatrixMemLp (fun ω ↦ (S (t + 1) ω).X) μ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hdX_succ : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X))
    (hM : ∀ ω, (S (t + 1) ω).M = stochGradMatrix (g t) ω (S (t + 1) ω).X +
      (1 - lmb) • ((S t ω).M - stochGradMatrix (g t) ω (S t ω).X)) :
    (∫ ω, ‖(S (t + 1) ω).M - (S t ω).M‖ ^ 2 ∂μ) ≤
      2 * lmb ^ 2 * tildeG_err gradF μ S t + 2 * lmb ^ 2 * (n : ℝ) * σ ^ 2 +
        4 * ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ := by
  let Δ_det : Ω → Matrix (Fin d) (Fin n) ℝ :=
    fun ω ↦ motefVRDeltaDet gradF lmb (S (t + 1) ω).X (S t ω)
  let Δ_noise : Ω → Matrix (Fin d) (Fin n) ℝ :=
    fun ω ↦ motefVRDeltaNoise gradF (g t) lmb ω (S t ω).X (S (t + 1) ω).X
  have hdet := matrixMemLp_motefVRDeltaDet hG t lmb hS_t hX_succ hdS hdX_succ
  have hnoise := matrixMemLp_motefVRDeltaNoise hG t lmb hS_t hX_succ hdS hdX_succ
  have hortho := integral_frobenius_inner_motefVRDeltaNoise_eq_zero hG t lmb hS_t hX_succ hdS
    hdX_succ Δ_det hdet (dependsOnHistory_motefVRDeltaDet gradF t lmb hdS hdX_succ)
  have hpyth : (∫ ω, ‖(S (t + 1) ω).M - (S t ω).M‖ ^ 2 ∂μ) =
      (∫ ω, ‖Δ_det ω‖ ^ 2 ∂μ) + ∫ ω, ‖Δ_noise ω‖ ^ 2 ∂μ := by
    simp_rw [fun ω ↦ motefVR_M_sub_eq gradF (g t) lmb ω (S (t + 1) ω).X (S (t + 1) ω).M
      (S t ω) (hM ω)]
    exact integral_frobenius_norm_add_sq_eq hdet hnoise hortho
  have h1 := integral_norm_motefVRDeltaDet_sq_le hG hMS t lmb hS_t hX_succ hdS hdX_succ
  have h2 := integral_norm_motefVRDeltaNoise_sq_le hG hMS t lmb hS_t hX_succ hdS hdX_succ
  linarith

/-- Orthogonal `Ω_4` one-step descent for `MoTEF-VR` combining
`TrackingDescent.descent_Omega4_orthogonal` with `motefVRDeltaDet` and `motefVRDeltaNoise`,
avoiding the `1 / (γ * ρ)` blowup on the stochastic gradient variance term `2 λ^2 n σ^2`. -/
theorem descent_Omega4_motefVR [NeZero n] [IsProbabilityMeasure μ]
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ γ lmb : ℝ} (hW : IsMixingMatrix W ρ)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {σ ℓ : ℝ}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) {S : ℕ → Ω → MotefState d n} (t : ℕ)
    (hS_t : StateMemLp (S t) μ) (hS_succ : StateMemLp (S (t + 1)) μ)
    (hdS : DependsOnHistory s₀ Ch Cg g t (S t))
    (hdX_succ : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X))
    (hM : ∀ ω, (S (t + 1) ω).M = stochGradMatrix (g t) ω (S (t + 1) ω).X +
      (1 - lmb) • ((S t ω).M - stochGradMatrix (g t) ω (S t ω).X))
    (hV : ∀ ω, (S (t + 1) ω).V =
      (S t ω).V + γ • ((S t ω).G * (W - 1)) + (S (t + 1) ω).M - (S t ω).M) :
    Omega4_err μ S (t + 1) ≤ (1 - γ * ρ / 2) * Omega4_err μ S t +
      (24 * γ / ρ) * Omega2_err μ S t + (12 * lmb ^ 2 / (γ * ρ)) * tildeG_err gradF μ S t +
      2 * lmb ^ 2 * (n : ℝ) * σ ^ 2 +
      (14 * ℓ ^ 2 / (γ * ρ)) * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ := by
  let Δ_det : Ω → Matrix (Fin d) (Fin n) ℝ :=
    fun ω ↦ motefVRDeltaDet gradF lmb (S (t + 1) ω).X (S t ω)
  let Δ_noise : Ω → Matrix (Fin d) (Fin n) ℝ :=
    fun ω ↦ motefVRDeltaNoise gradF (g t) lmb ω (S t ω).X (S (t + 1) ω).X
  have hdet := matrixMemLp_motefVRDeltaDet hG t lmb hS_t hS_succ.X hdS hdX_succ
  have hnoise := matrixMemLp_motefVRDeltaNoise hG t lmb hS_t hS_succ.X hdS hdX_succ
  have h4 := descent_Omega4_orthogonal hW hγ₀ hγ₁ t hS_t hS_succ hV Δ_det Δ_noise
    (fun ω ↦ motefVR_M_sub_eq gradF (g t) lmb ω (S (t + 1) ω).X (S (t + 1) ω).M (S t ω) (hM ω))
    hdet hnoise hdS (dependsOnHistory_motefVRDeltaDet gradF t lmb hdS hdX_succ)
    (integral_frobenius_inner_motefVRDeltaNoise_eq_zero hG t lmb hS_t hS_succ.X hdS hdX_succ)
  have hdet_le := integral_norm_motefVRDeltaDet_sq_le hG hMS t lmb hS_t hS_succ.X hdS hdX_succ
  have hnoise_le := integral_norm_motefVRDeltaNoise_sq_le hG hMS t lmb hS_t hS_succ.X hdS hdX_succ
  have hgr₀ : 0 < γ * ρ := mul_pos hγ₀ hW.rho_pos
  have hone_div : 1 ≤ 1 / (γ * ρ) :=
    (one_le_div hgr₀).2 (mul_le_one_of_nonneg hγ₁ hW.rho_pos.le hW.rho_le_one)
  have hmul1 := mul_le_mul_of_nonneg_right
    (by linarith [show (3 : ℝ) / (γ * ρ) = 1 / (γ * ρ) + 2 / (γ * ρ) by ring] :
      1 + 2 / (γ * ρ) ≤ 3 / (γ * ρ))
    (add_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * γ ^ 2 * 4) (Omega2_err_nonneg μ S t))
      (mul_nonneg zero_le_two (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖Δ_det ω‖)))
  have hmul2 := mul_le_mul_of_nonneg_left hdet_le (by positivity : 0 ≤ 3 / (γ * ρ) * 2)
  have hX_le := mul_le_mul_of_nonneg_right
    (by linarith [show (14 : ℝ) / (γ * ρ) = 12 / (γ * ρ) + 2 * (1 / (γ * ρ)) by ring] :
      12 / (γ * ρ) + 2 ≤ 14 / (γ * ρ))
    (mul_nonneg (sq_nonneg ℓ)
      (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖(S (t + 1) ω).X - (S t ω).X‖) :
      0 ≤ ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ)
  dsimp only [Δ_det, Δ_noise] at h4 hmul1
  linarith [show 3 / (γ * ρ) * (2 * γ ^ 2 * 4 * Omega2_err μ S t) =
      (24 * γ / ρ) * Omega2_err μ S t by field_simp [hγ₀.ne', hW.rho_pos.ne']; ring,
    show 3 / (γ * ρ) * 2 * (2 * lmb ^ 2 * tildeG_err gradF μ S t) =
      (12 * lmb ^ 2 / (γ * ρ)) * tildeG_err gradF μ S t by field_simp [hgr₀.ne']; ring,
    show (12 / (γ * ρ) + 2) * (ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ) =
      (3 / (γ * ρ) * 2 * (2 * ℓ ^ 2) + 2 * ℓ ^ 2) *
        ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ by ring,
    show (14 / (γ * ρ)) * (ℓ ^ 2 * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ) =
      (14 * ℓ ^ 2 / (γ * ρ)) * ∫ ω, ‖(S (t + 1) ω).X - (S t ω).X‖ ^ 2 ∂μ by ring]

end MomentumDiffAndOmega4

/-! ### `MoTEF-VR` Lyapunov potential and standard constants -/

section LyapunovConstants

/-- Absolute momentum stepsize constant `c_λ = 1 / 200`. -/
def motefVRConstCLmb : ℝ := 1 / 200
/-- Defining formula for `motefVRConstCLmb`. -/
theorem motefVRConstCLmb_def : motefVRConstCLmb = 1 / 200 := by rfl

/-- Absolute gossip stepsize constant `c_γ = 1 / 200`. -/
def motefVRConstCGam : ℝ := 1 / 200
/-- Defining formula for `motefVRConstCGam`. -/
theorem motefVRConstCGam_def : motefVRConstCGam = 1 / 200 := by rfl

/-- Absolute primal stepsize constant `c_η = 1 / 100000`. -/
def motefVRConstCEta : ℝ := 1 / 100000
/-- Defining formula for `motefVRConstCEta`. -/
theorem motefVRConstCEta_def : motefVRConstCEta = 1 / 100000 := by rfl

/-- Absolute Lyapunov weight `d_1 = 0.0020 = 1 / 500`. -/
def motefVRConstD1 : ℝ := 1 / 500
/-- Defining formula for `motefVRConstD1`. -/
theorem motefVRConstD1_def : motefVRConstD1 = 1 / 500 := by rfl

/-- Absolute Lyapunov weight `d_2 = 13 / 200000`. -/
def motefVRConstD2 : ℝ := 13 / 200000
/-- Defining formula for `motefVRConstD2`. -/
theorem motefVRConstD2_def : motefVRConstD2 = 13 / 200000 := by rfl

/-- Absolute Lyapunov weight `d_3 = 0.005 = 1 / 200`. -/
def motefVRConstD3 : ℝ := 1 / 200
/-- Defining formula for `motefVRConstD3`. -/
theorem motefVRConstD3_def : motefVRConstD3 = 1 / 200 := by rfl

/-- Absolute Lyapunov weight `d_4 = 1 / 400000`. -/
def motefVRConstD4 : ℝ := 1 / 400000
/-- Defining formula for `motefVRConstD4`. -/
theorem motefVRConstD4_def : motefVRConstD4 = 1 / 400000 := by rfl

/-- Absolute Lyapunov weight `d_5 = 0.01 = 1 / 100`. -/
def motefVRConstD5 : ℝ := 1 / 100
/-- Defining formula for `motefVRConstD5`. -/
theorem motefVRConstD5_def : motefVRConstD5 = 1 / 100 := by rfl

/-- Absolute Lyapunov weight `d_6 = 1 / 200000`. -/
def motefVRConstD6 : ℝ := 1 / 200000
/-- Defining formula for `motefVRConstD6`. -/
theorem motefVRConstD6_def : motefVRConstD6 = 1 / 200000 := by rfl

end LyapunovConstants

section LyapunovDefs

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- `MoTEF-VR` Lyapunov potential `Ψ^t` (lines 1566–1573). -/
def motefVRLyapunov (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fStar ℓ α ρ τ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) : ℝ :=
  F_err f fStar μ S t + (d₁ / (α * ρ ^ 3 * (n : ℝ) * τ * ℓ)) * hatG_err gradF μ S t +
    (d₂ / ((n : ℝ) * ℓ)) * tildeG_err gradF μ S t +
    (d₃ * ℓ / (ρ ^ 3 * (n : ℝ) * τ)) * Omega1_err μ S t +
    (d₄ / (ρ * (n : ℝ) * ℓ)) * Omega2_err μ S t +
    (d₅ * ℓ / (ρ ^ 3 * (n : ℝ) * τ)) * Omega3_err μ S t +
    (d₆ / (ρ * (n : ℝ) * ℓ)) * Omega4_err μ S t

/-- Defining formula for `motefVRLyapunov`. -/
theorem motefVRLyapunov_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fStar ℓ α ρ τ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    motefVRLyapunov f gradF fStar ℓ α ρ τ d₁ d₂ d₃ d₄ d₅ d₆ μ S t =
      F_err f fStar μ S t + (d₁ / (α * ρ ^ 3 * (n : ℝ) * τ * ℓ)) * hatG_err gradF μ S t +
        (d₂ / ((n : ℝ) * ℓ)) * tildeG_err gradF μ S t +
        (d₃ * ℓ / (ρ ^ 3 * (n : ℝ) * τ)) * Omega1_err μ S t +
        (d₄ / (ρ * (n : ℝ) * ℓ)) * Omega2_err μ S t +
        (d₅ * ℓ / (ρ ^ 3 * (n : ℝ) * τ)) * Omega3_err μ S t +
        (d₆ / (ρ * (n : ℝ) * ℓ)) * Omega4_err μ S t := by rfl

/-- Standard `MoTEF-VR` Lyapunov potential `Ψ^t` instantiated with `motefVRConstD1`–`D6`. -/
def motefVRStdLyapunov (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fStar ℓ α ρ τ : ℝ) (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) : ℝ :=
  motefVRLyapunov f gradF fStar ℓ α ρ τ motefVRConstD1 motefVRConstD2 motefVRConstD3
    motefVRConstD4 motefVRConstD5 motefVRConstD6 μ S t

/-- Defining formula for `motefVRStdLyapunov`. -/
theorem motefVRStdLyapunov_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fStar ℓ α ρ τ : ℝ) (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S t =
      motefVRLyapunov f gradF fStar ℓ α ρ τ motefVRConstD1 motefVRConstD2 motefVRConstD3
        motefVRConstD4 motefVRConstD5 motefVRConstD6 μ S t := by rfl

/-- Lower bound `F^t ≤ Ψ^t` for nonnegative parameters and weights. -/
theorem F_err_le_motefVRLyapunov (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {fStar ℓ α ρ τ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ}
    (hℓ : 0 ≤ ℓ) (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hd₃ : 0 ≤ d₃) (hd₄ : 0 ≤ d₄) (hd₅ : 0 ≤ d₅) (hd₆ : 0 ≤ d₆)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    F_err f fStar μ S t ≤
      motefVRLyapunov f gradF fStar ℓ α ρ τ d₁ d₂ d₃ d₄ d₅ d₆ μ S t := by
  rw [motefVRLyapunov_def]
  have := hatG_err_nonneg gradF μ S t; have := tildeG_err_nonneg gradF μ S t
  have := Omega1_err_nonneg μ S t; have := Omega2_err_nonneg μ S t
  have := Omega3_err_nonneg μ S t; have := Omega4_err_nonneg μ S t
  linarith [show 0 ≤ (d₁ / (α * ρ ^ 3 * (n : ℝ) * τ * ℓ)) * hatG_err gradF μ S t by positivity,
    show 0 ≤ (d₂ / ((n : ℝ) * ℓ)) * tildeG_err gradF μ S t by positivity,
    show 0 ≤ (d₃ * ℓ / (ρ ^ 3 * (n : ℝ) * τ)) * Omega1_err μ S t by positivity,
    show 0 ≤ (d₄ / (ρ * (n : ℝ) * ℓ)) * Omega2_err μ S t by positivity,
    show 0 ≤ (d₅ * ℓ / (ρ ^ 3 * (n : ℝ) * τ)) * Omega3_err μ S t by positivity,
    show 0 ≤ (d₆ / (ρ * (n : ℝ) * ℓ)) * Omega4_err μ S t by positivity]

/-- Lower bound `F^t ≤ Ψ^t` for the standard `MoTEF-VR` Lyapunov potential. -/
theorem F_err_le_motefVRStdLyapunov (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {fStar ℓ α ρ τ : ℝ} (hℓ : 0 ≤ ℓ) (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    F_err f fStar μ S t ≤ motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S t := by
  rw [motefVRStdLyapunov_def]
  exact F_err_le_motefVRLyapunov f gradF hℓ hα hρ hτ
    (by rw [motefVRConstD1_def]; norm_num) (by rw [motefVRConstD2_def]; norm_num)
    (by rw [motefVRConstD3_def]; norm_num) (by rw [motefVRConstD4_def]; norm_num)
    (by rw [motefVRConstD5_def]; norm_num) (by rw [motefVRConstD6_def]; norm_num) μ S t

/-- Nonnegativity of `motefVRStdLyapunov` when `fStar` lower-bounds `globalObj f`. -/
theorem motefVRStdLyapunov_nonneg {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {fStar ℓ α ρ τ : ℝ} (hfStar : ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ globalObj f x)
    (hℓ : 0 ≤ ℓ) (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (μ : Measure Ω) (S : ℕ → Ω → MotefState d n) (t : ℕ) :
    0 ≤ motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S t :=
  (F_err_nonneg hfStar μ S t).trans (F_err_le_motefVRStdLyapunov f gradF hℓ hα hρ hτ μ S t)

end LyapunovDefs

/-! ### General linear-system step and Lemma 20 -/

section LyapunovDescent

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- General one-step linear-system inequality for `MoTEF-VR` iterates with arbitrary nonnegative
Lyapunov weights `w₁..w₆` and target coefficients `t₁..t₆`. -/
theorem motefVRLyapunov_step_le [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℓ α ρ σ γ η lmb : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hlmb₀ : 0 ≤ lmb) (hlmb₁ : lmb ≤ 1) (hη₀ : 0 ≤ η)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W ρ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (fStar : ℝ)
    (hderiv : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (f i) (innerSL ℝ (gradF i x)) x)
    {s₀ : Ω → MotefState d n}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ)
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hs₀ : StateMemLp s₀ μ) (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M)
    (t : ℕ) {w₁ w₂ w₃ w₄ w₅ w₆ t₁ t₂ t₃ t₄ t₅ t₆ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄) (hw₅ : 0 ≤ w₅) (hw₆ : 0 ≤ w₆)
    (hcol1 : (1 - lmb) * w₁ + η / (n : ℝ) ^ 2 ≤ t₁)
    (hcol2 : (1 - lmb) * w₂ + (12 * lmb ^ 2 / α) * w₄ + (12 * lmb ^ 2 / (γ * ρ)) * w₆ ≤ t₂)
    (hcol3 : (36 * γ ^ 2 * ℓ ^ 2) * w₁ + (36 * γ ^ 2 * ℓ ^ 2) * w₂ +
      (1 - α / 2 + 24 * γ ^ 2 / α) * w₃ + (288 * γ ^ 2 * ℓ ^ 2 / α) * w₄ +
      (24 * γ / ρ) * w₅ + (168 * γ * ℓ ^ 2 / ρ) * w₆ ≤ t₃)
    (hcol4 : (1 - α / 2 + 24 * γ ^ 2 / α) * w₄ + (24 * γ / ρ) * w₆ ≤ t₄)
    (hcol5 : η * ℓ ^ 2 / (n : ℝ) + (36 * γ ^ 2 * ℓ ^ 2) * w₁ +
      (36 * γ ^ 2 * ℓ ^ 2) * w₂ + (24 * γ ^ 2 / α) * w₃ +
      (288 * γ ^ 2 * ℓ ^ 2 / α) * w₄ + (1 - γ * ρ / 2) * w₅ +
      (168 * γ * ℓ ^ 2 / ρ) * w₆ ≤ t₅)
    (hcol6 : (9 * η ^ 2 * ℓ ^ 2) * w₁ + (9 * η ^ 2 * ℓ ^ 2) * w₂ + (6 * η ^ 2 / α) * w₃ +
      (24 * γ ^ 2 / α + 72 * η ^ 2 * ℓ ^ 2 / α) * w₄ + (6 * η ^ 2 / (γ * ρ)) * w₅ +
      (1 - γ * ρ / 2 + 42 * η ^ 2 * ℓ ^ 2 / (γ * ρ)) * w₆ ≤ t₆)
    (hcol7 : (9 * (n : ℝ) * η ^ 2 * ℓ ^ 2) * w₁ + (9 * (n : ℝ) * η ^ 2 * ℓ ^ 2) * w₂ +
      (6 * (n : ℝ) * η ^ 2 / α) * w₃ + (72 * (n : ℝ) * η ^ 2 * ℓ ^ 2 / α) * w₄ +
      (42 * (n : ℝ) * η ^ 2 * ℓ ^ 2 / (γ * ρ)) * w₆ ≤ η / 2 - η ^ 2 * ℓ / 2) :
    let S := motefVRIter γ η lmb W Ch Cg g s₀
    F_err f fStar μ S (t + 1) + w₁ * hatG_err gradF μ S (t + 1) +
      w₂ * tildeG_err gradF μ S (t + 1) + w₃ * Omega1_err μ S (t + 1) +
      w₄ * Omega2_err μ S (t + 1) + w₅ * Omega3_err μ S (t + 1) +
      w₆ * Omega4_err μ S (t + 1) ≤
      F_err f fStar μ S t - (η / 2) * expectedGradSq gradF μ S t +
        (t₁ * hatG_err gradF μ S t + t₂ * tildeG_err gradF μ S t +
          t₃ * Omega1_err μ S t + t₄ * Omega2_err μ S t +
          t₅ * Omega3_err μ S t + t₆ * Omega4_err μ S t) +
        ((3 / 2) * w₁ + (3 / 2) * w₂ + (12 / α) * w₄ + 2 * w₆) *
          lmb ^ 2 * (n : ℝ) * σ ^ 2 := by
  intro S
  have hα₀ := hCh.alpha_pos; have hρ₀ := hW.rho_pos
  have hS_t := stateMemLp_motefVRIter hCh hCg hG hs₀ γ η lmb W t
  have hS_succ := stateMemLp_motefVRIter hCh hCg hG hs₀ γ η lmb W (t + 1)
  have hdS := dependsOnHistory_motefVRIter γ η lmb W Ch Cg g s₀ t
  have hX (ω : Ω) : (S (t + 1) ω).X = nextX γ η W (S t ω) := by
    simp only [S, motefVRIter_succ, motefVRStep_def, trackingStep_X]
  have hdX_succ : DependsOnHistory s₀ Ch Cg g t (fun ω ↦ (S (t + 1) ω).X) := by
    simp_rw [hX]; exact hdS.comp (nextX γ η W)
  have hH (ω : Ω) : (S (t + 1) ω).H =
      (S t ω).H + compressMatrix (Ch t) ω ((S (t + 1) ω).X - (S t ω).H) := by
    simp only [S, motefVRIter_succ, motefVRStep_def, trackingStep_H, trackingStep_X]
  have hM (ω : Ω) : (S (t + 1) ω).M = stochGradMatrix (g t) ω (S (t + 1) ω).X +
      (1 - lmb) • ((S t ω).M - stochGradMatrix (g t) ω (S t ω).X) := by
    simp only [S, motefVRIter_succ, motefVRStep_def, trackingStep_M, trackingStep_X]
  have hV (ω : Ω) : (S (t + 1) ω).V =
      (S t ω).V + γ • ((S t ω).G * (W - 1)) + (S (t + 1) ω).M - (S t ω).M := by
    simp only [S, motefVRIter_succ, motefVRStep_def, trackingStep_V, trackingStep_M]
  have hG_upd (ω : Ω) : (S (t + 1) ω).G =
      (S t ω).G + compressMatrix (Cg t) ω ((S (t + 1) ω).V - (S t ω).G) := by
    simp only [S, motefVRIter_succ, motefVRStep_def, trackingStep_G, trackingStep_V]
  have haH : ∀ i : Fin n, DependsOnHistory s₀ Ch Cg g t
      (fun ω ↦ colVec ((S (t + 1) ω).X - (S t ω).H) i) := fun i ↦ by
    simp_rw [hX]
    exact ((hdS.comp (nextX γ η W)).comp₂ (hdS.comp MotefState.H) (· - ·)).comp
      fun M ↦ colVec M i
  have haG : ∀ i : Fin n, DependsOnPostGradHistory s₀ Ch Cg g t
      (fun ω ↦ colVec ((S (t + 1) ω).V - (S t ω).G) i) := fun i ↦ by
    have hV_eq (ω : Ω) : (S (t + 1) ω).V - (S t ω).G =
        ((S t ω).V + γ • ((S t ω).G * (W - 1)) +
          (stochGradMatrix (g t) ω (nextX γ η W (S t ω)) +
            (1 - lmb) • ((S t ω).M - stochGradMatrix (g t) ω (S t ω).X)) -
          (S t ω).M) - (S t ω).G := by rw [hV ω, hM ω, hX ω]
    simp_rw [hV_eq]
    exact (dependsOnPostGradHistory_motefVRIter_V_succ_sub_G γ η lmb W Ch Cg g s₀ t).comp
      fun M ↦ colVec M i
  have hFt := descent_Ft hη₀ fStar (hMS.isLocalSmooth hderiv hG) t hS_t hS_succ
    (avgCol_motefVRIter_V hW γ η lmb Ch Cg g hinit t) fun ω ↦ by rw [hX ω, avgCol_nextX hW]
  have hEX := integral_norm_nextX_sub_sq_le hW t hS_t hX
  have hEM := integral_norm_motefVR_M_sub_sq_le hG hMS t lmb hS_t hS_succ.X hdS hdX_succ hM
  have hEV_base := integral_norm_tracking_V_sub_sq_le hW t hS_t hS_succ hV
  have hhatG_base := descent_hatG_motefVR_sharp hlmb₀ hlmb₁ hG hMS t hS_t hS_succ.X hdS
    hdX_succ hM
  have htildeG_base := descent_tildeG_motefVR_sharp hlmb₀ hlmb₁ hG hMS t hS_t hS_succ.X hdS
    hdX_succ hM
  have hO1_base := descent_Omega1 hCh t hS_t hS_succ hH haH
  have hO2_base := descent_Omega2 hCg t hS_t hS_succ hG_upd haG
  have hO3 := descent_Omega3_simplified hW hγ₀ hγ₁ t hS_t hX
  have hO4_base := descent_Omega4_motefVR hW hγ₀ hγ₁ hG hMS t hS_t hS_succ hdS hdX_succ hM hV
  have hhatG : hatG_err gradF μ S (t + 1) ≤ (1 - lmb) * hatG_err gradF μ S t +
      (3 / 2) * lmb ^ 2 * (n : ℝ) * σ ^ 2 + 36 * γ ^ 2 * ℓ ^ 2 * Omega1_err μ S t +
      36 * γ ^ 2 * ℓ ^ 2 * Omega3_err μ S t + 9 * η ^ 2 * ℓ ^ 2 * Omega4_err μ S t +
      9 * (n : ℝ) * η ^ 2 * ℓ ^ 2 * Omega5_err μ S t := by
    linarith [mul_le_mul_of_nonneg_left hEX (by positivity : 0 ≤ 3 * ℓ ^ 2)]
  have htildeG : tildeG_err gradF μ S (t + 1) ≤ (1 - lmb) * tildeG_err gradF μ S t +
      (3 / 2) * lmb ^ 2 * (n : ℝ) * σ ^ 2 + 36 * γ ^ 2 * ℓ ^ 2 * Omega1_err μ S t +
      36 * γ ^ 2 * ℓ ^ 2 * Omega3_err μ S t + 9 * η ^ 2 * ℓ ^ 2 * Omega4_err μ S t +
      9 * (n : ℝ) * η ^ 2 * ℓ ^ 2 * Omega5_err μ S t := by
    linarith [mul_le_mul_of_nonneg_left hEX (by positivity : 0 ≤ 3 * ℓ ^ 2)]
  have hO1 : Omega1_err μ S (t + 1) ≤ (1 - α / 2 + 24 * γ ^ 2 / α) * Omega1_err μ S t +
      (24 * γ ^ 2 / α) * Omega3_err μ S t + (6 * η ^ 2 / α) * Omega4_err μ S t +
      (6 * (n : ℝ) * η ^ 2 / α) * Omega5_err μ S t := by
    have hm := mul_le_mul_of_nonneg_left hEX (by positivity : 0 ≤ 2 / α)
    linarith [show 2 / α * (3 * γ ^ 2 * 4 * Omega1_err μ S t +
        3 * γ ^ 2 * 4 * Omega3_err μ S t + 3 * η ^ 2 * Omega4_err μ S t +
        3 * η ^ 2 * (n : ℝ) * Omega5_err μ S t) =
        (24 * γ ^ 2 / α) * Omega1_err μ S t + (24 * γ ^ 2 / α) * Omega3_err μ S t +
        (6 * η ^ 2 / α) * Omega4_err μ S t + (6 * (n : ℝ) * η ^ 2 / α) * Omega5_err μ S t by
      field_simp [hα₀.ne']; ring]
  have hEV : (∫ ω, ‖(S (t + 1) ω).V - (S t ω).V‖ ^ 2 ∂μ) ≤
      6 * lmb ^ 2 * (n : ℝ) * σ ^ 2 + 6 * lmb ^ 2 * tildeG_err gradF μ S t +
      144 * γ ^ 2 * ℓ ^ 2 * Omega1_err μ S t + 12 * γ ^ 2 * Omega2_err μ S t +
      144 * γ ^ 2 * ℓ ^ 2 * Omega3_err μ S t +
      (12 * γ ^ 2 + 36 * η ^ 2 * ℓ ^ 2) * Omega4_err μ S t +
      36 * (n : ℝ) * η ^ 2 * ℓ ^ 2 * Omega5_err μ S t := by
    linarith [mul_le_mul_of_nonneg_left hEX (by positivity : 0 ≤ 4 * ℓ ^ 2)]
  have hO2 : Omega2_err μ S (t + 1) ≤ (12 * (n : ℝ) * lmb ^ 2 / α) * σ ^ 2 +
      (12 * lmb ^ 2 / α) * tildeG_err gradF μ S t + (288 * γ ^ 2 * ℓ ^ 2 / α) * Omega1_err μ S t +
      (1 - α / 2 + 24 * γ ^ 2 / α) * Omega2_err μ S t +
      (288 * γ ^ 2 * ℓ ^ 2 / α) * Omega3_err μ S t +
      (24 * γ ^ 2 / α + 72 * η ^ 2 * ℓ ^ 2 / α) * Omega4_err μ S t +
      (72 * (n : ℝ) * η ^ 2 * ℓ ^ 2 / α) * Omega5_err μ S t := by
    have hm := mul_le_mul_of_nonneg_left hEV (by positivity : 0 ≤ 2 / α)
    linarith [show 2 / α * (6 * lmb ^ 2 * (n : ℝ) * σ ^ 2 + 6 * lmb ^ 2 * tildeG_err gradF μ S t +
        144 * γ ^ 2 * ℓ ^ 2 * Omega1_err μ S t + 12 * γ ^ 2 * Omega2_err μ S t +
        144 * γ ^ 2 * ℓ ^ 2 * Omega3_err μ S t +
        (12 * γ ^ 2 + 36 * η ^ 2 * ℓ ^ 2) * Omega4_err μ S t +
        36 * (n : ℝ) * η ^ 2 * ℓ ^ 2 * Omega5_err μ S t) =
        (12 * (n : ℝ) * lmb ^ 2 / α) * σ ^ 2 + (12 * lmb ^ 2 / α) * tildeG_err gradF μ S t +
        (288 * γ ^ 2 * ℓ ^ 2 / α) * Omega1_err μ S t + (24 * γ ^ 2 / α) * Omega2_err μ S t +
        (288 * γ ^ 2 * ℓ ^ 2 / α) * Omega3_err μ S t +
        (24 * γ ^ 2 / α + 72 * η ^ 2 * ℓ ^ 2 / α) * Omega4_err μ S t +
        (72 * (n : ℝ) * η ^ 2 * ℓ ^ 2 / α) * Omega5_err μ S t by
      field_simp [hα₀.ne']; ring]
  have hO4 : Omega4_err μ S (t + 1) ≤ 2 * (n : ℝ) * lmb ^ 2 * σ ^ 2 +
      (12 * lmb ^ 2 / (γ * ρ)) * tildeG_err gradF μ S t +
      (168 * γ * ℓ ^ 2 / ρ) * Omega1_err μ S t + (24 * γ / ρ) * Omega2_err μ S t +
      (168 * γ * ℓ ^ 2 / ρ) * Omega3_err μ S t +
      (1 - γ * ρ / 2 + 42 * η ^ 2 * ℓ ^ 2 / (γ * ρ)) * Omega4_err μ S t +
      (42 * (n : ℝ) * η ^ 2 * ℓ ^ 2 / (γ * ρ)) * Omega5_err μ S t := by
    have hm := mul_le_mul_of_nonneg_left hEX (by positivity : 0 ≤ 14 * ℓ ^ 2 / (γ * ρ))
    linarith [show 14 * ℓ ^ 2 / (γ * ρ) * (3 * γ ^ 2 * 4 * Omega1_err μ S t +
        3 * γ ^ 2 * 4 * Omega3_err μ S t + 3 * η ^ 2 * Omega4_err μ S t +
        3 * η ^ 2 * (n : ℝ) * Omega5_err μ S t) =
        (168 * γ * ℓ ^ 2 / ρ) * Omega1_err μ S t + (168 * γ * ℓ ^ 2 / ρ) * Omega3_err μ S t +
        (42 * η ^ 2 * ℓ ^ 2 / (γ * ρ)) * Omega4_err μ S t +
        (42 * (n : ℝ) * η ^ 2 * ℓ ^ 2 / (γ * ρ)) * Omega5_err μ S t by
      field_simp [hγ₀.ne', hρ₀.ne']; ring]
  have hsig : w₁ * ((3 / 2) * lmb ^ 2 * (n : ℝ) * σ ^ 2) +
      w₂ * ((3 / 2) * lmb ^ 2 * (n : ℝ) * σ ^ 2) +
      w₄ * ((12 * (n : ℝ) * lmb ^ 2 / α) * σ ^ 2) + w₆ * (2 * (n : ℝ) * lmb ^ 2 * σ ^ 2) =
      ((3 / 2) * w₁ + (3 / 2) * w₂ + (12 / α) * w₄ + 2 * w₆) * lmb ^ 2 * (n : ℝ) * σ ^ 2 := by
    field_simp [hα₀.ne']
  linarith [mul_le_mul_of_nonneg_left hhatG hw₁, mul_le_mul_of_nonneg_left htildeG hw₂,
    mul_le_mul_of_nonneg_left hO1 hw₃, mul_le_mul_of_nonneg_left hO2 hw₄,
    mul_le_mul_of_nonneg_left hO3 hw₅, mul_le_mul_of_nonneg_left hO4 hw₆,
    mul_le_mul_of_nonneg_right hcol1 (hatG_err_nonneg gradF μ S t),
    mul_le_mul_of_nonneg_right hcol2 (tildeG_err_nonneg gradF μ S t),
    mul_le_mul_of_nonneg_right hcol3 (Omega1_err_nonneg μ S t),
    mul_le_mul_of_nonneg_right hcol4 (Omega2_err_nonneg μ S t),
    mul_le_mul_of_nonneg_right hcol5 (Omega3_err_nonneg μ S t),
    mul_le_mul_of_nonneg_right hcol6 (Omega4_err_nonneg μ S t),
    mul_le_mul_of_nonneg_right hcol7 (Omega5_err_nonneg μ S t)]

/-- Verbatim Lemma 20 (`\label{lem:descent_lyapunov_beermvr}`, lines 1576–1585): one-step
descent of the `MoTEF-VR` Lyapunov potential `Ψ^t` under the standard constants
`\label{eq:absolute_constants_mvr}` (with the `n^3` denominators of lines 1582–1583). -/
theorem descent_motefVRStdLyapunov [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ α τ σ ℓ fStar : ℝ}
    (hW : IsMixingMatrix W ρ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hderiv : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (f i) (innerSL ℝ (gradF i x)) x)
    {s₀ : Ω → MotefState d n}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ)
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hs₀ : StateMemLp s₀ μ) (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M) (t : ℕ) :
    let γ := motefVRConstCGam * α * ρ
    let lmb := motefVRConstCLmb * α ^ 2 * ρ ^ 6 * τ ^ 2 / (n : ℝ)
    let η := motefVRConstCEta * α * ρ ^ 3 * τ / ℓ
    let S := motefVRIter γ η lmb W Ch Cg g s₀
    motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S (t + 1) ≤
      motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S t -
        (motefVRConstCEta * α * ρ ^ 3 / (2 * ℓ)) * τ * expectedGradSq gradF μ S t +
        (2 * motefVRConstD1 * motefVRConstCLmb ^ 2 / ((n : ℝ) ^ 2 * ℓ)) *
          α ^ 3 * ρ ^ 9 * τ ^ 3 * σ ^ 2 +
        (2 * motefVRConstD2 * motefVRConstCLmb ^ 2 * α ^ 4 * ρ ^ 12 / ((n : ℝ) ^ 2 * ℓ) +
          12 * motefVRConstD4 * motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 11 / ((n : ℝ) ^ 3 * ℓ) +
          6 * motefVRConstD6 * motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 10 / ((n : ℝ) ^ 3 * ℓ)) *
          τ ^ 4 * σ ^ 2 := by
  intro γ lmb η S
  have hα₀ := hCh.alpha_pos; have hα₁ := hCh.alpha_le_one
  have hρ₀ := hW.rho_pos; have hρ₁ := hW.rho_le_one; have hℓ₀ := hMS.ell_pos
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (NeZero.pos n)
  have hn₀ : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn₁
  have hγ₀ : 0 < γ := by dsimp only [γ]; rw [motefVRConstCGam_def]; positivity
  have hγ₁ : γ ≤ 1 := by
    dsimp only [γ]; rw [motefVRConstCGam_def]; nlinarith [mul_le_one_of_nonneg hα₁ hρ₀.le hρ₁]
  have hlmb₀ : 0 ≤ lmb := by dsimp only [lmb]; rw [motefVRConstCLmb_def]; positivity
  have hlmb₁ : lmb ≤ 1 := by
    dsimp only [lmb]; rw [motefVRConstCLmb_def, div_eq_mul_inv]
    have hm : α ^ 2 * ρ ^ 6 * τ ^ 2 * (n : ℝ)⁻¹ ≤ 1 := mul_le_one_of_nonneg
      (mul_le_one_of_nonneg (mul_le_one_of_nonneg (pow_le_one₀ hα₀.le hα₁) (by positivity)
        (pow_le_one₀ hρ₀.le hρ₁)) (by positivity) (pow_le_one₀ hτ₀.le hτ₁))
      (by positivity) (inv_le_one_of_one_le₀ hn₁)
    nlinarith
  have hη₀ : 0 ≤ η := by dsimp only [η]; rw [motefVRConstCEta_def]; positivity
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ₀.le hρ₁
  have hm_r2t : ρ ^ 2 * τ ≤ 1 := mul_le_one_of_nonneg hρ2 hτ₀.le hτ₁
  have hm_r4t : ρ ^ 4 * τ ≤ 1 := mul_le_one_of_nonneg (pow_le_one₀ hρ₀.le hρ₁) hτ₀.le hτ₁
  have hm_r2t2 : ρ ^ 2 * τ ^ 2 ≤ 1 :=
    mul_le_one_of_nonneg hρ2 (by positivity) (pow_le_one₀ hτ₀.le hτ₁)
  have hm_r4t2 : ρ ^ 4 * τ ^ 2 ≤ 1 :=
    mul_le_one_of_nonneg (pow_le_one₀ hρ₀.le hρ₁) (by positivity) (pow_le_one₀ hτ₀.le hτ₁)
  have hm_ar3t : α * ρ ^ 3 * τ ≤ 1 := mul_le_one_of_nonneg
    (mul_le_one_of_nonneg hα₁ (by positivity) (pow_le_one₀ hρ₀.le hρ₁)) hτ₀.le hτ₁
  have hm_ar5t : α * ρ ^ 5 * τ ≤ 1 := mul_le_one_of_nonneg
    (mul_le_one_of_nonneg hα₁ (by positivity) (pow_le_one₀ hρ₀.le hρ₁)) hτ₀.le hτ₁
  have hm_ar5t2 : α * ρ ^ 5 * τ ^ 2 ≤ 1 := by
    rw [show α * ρ ^ 5 * τ ^ 2 = α * ρ ^ 5 * τ * τ by ring]
    exact mul_le_one_of_nonneg hm_ar5t hτ₀.le hτ₁
  have hm_ar2t : α * ρ ^ 2 * τ ≤ 1 :=
    mul_le_one_of_nonneg (mul_le_one_of_nonneg hα₁ (by positivity) hρ2) hτ₀.le hτ₁
  have hm_ar5t2n : α * ρ ^ 5 * τ ^ 2 * (n : ℝ)⁻¹ ≤ 1 :=
    mul_le_one_of_nonneg hm_ar5t2 (by positivity) (inv_le_one_of_one_le₀ hn₁)
  have hm_ar3t2n : α * ρ ^ 3 * τ ^ 2 * (n : ℝ)⁻¹ ≤ 1 := by
    rw [show α * ρ ^ 3 * τ ^ 2 * (n : ℝ)⁻¹ = α * ρ ^ 3 * τ * τ * (n : ℝ)⁻¹ by ring]
    exact mul_le_one_of_nonneg (mul_le_one_of_nonneg hm_ar3t hτ₀.le hτ₁) (by positivity)
      (inv_le_one_of_one_le₀ hn₁)
  let w₁ := motefVRConstD1 / (α * ρ ^ 3 * (n : ℝ) * τ * ℓ)
  let w₂ := motefVRConstD2 / ((n : ℝ) * ℓ)
  let w₃ := motefVRConstD3 * ℓ / (ρ ^ 3 * (n : ℝ) * τ)
  let w₄ := motefVRConstD4 / (ρ * (n : ℝ) * ℓ)
  let w₅ := motefVRConstD5 * ℓ / (ρ ^ 3 * (n : ℝ) * τ)
  let w₆ := motefVRConstD6 / (ρ * (n : ℝ) * ℓ)
  have hstep := motefVRLyapunov_step_le (w₁ := w₁) (w₂ := w₂) (w₃ := w₃) (w₄ := w₄) (w₅ := w₅)
    (w₆ := w₆) (t₁ := w₁) (t₂ := w₂) (t₃ := w₃) (t₄ := w₄) (t₅ := w₅) (t₆ := w₆)
    hγ₀ hγ₁ hlmb₀ hlmb₁ hη₀ hW fStar hderiv hG hMS hCh hCg hs₀ hinit t
    (by dsimp only [w₁]; rw [motefVRConstD1_def]; positivity)
    (by dsimp only [w₂]; rw [motefVRConstD2_def]; positivity)
    (by dsimp only [w₃]; rw [motefVRConstD3_def]; positivity)
    (by dsimp only [w₄]; rw [motefVRConstD4_def]; positivity)
    (by dsimp only [w₅]; rw [motefVRConstD5_def]; positivity)
    (by dsimp only [w₆]; rw [motefVRConstD6_def]; positivity)
    (by
      rw [← sub_nonpos]; apply le_of_eq; dsimp only [lmb, η, w₁]
      rw [motefVRConstCEta_def, motefVRConstD1_def, motefVRConstCLmb_def]
      field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hℓ₀.ne', hn₀.ne']; ring)
    (le_of_sub_eq_mul_nonpos (s := α ^ 2 * ρ ^ 6 * τ ^ 2 / ((n : ℝ) ^ 2 * ℓ))
      (e := -(motefVRConstD2 * motefVRConstCLmb) +
        12 * motefVRConstD4 * motefVRConstCLmb ^ 2 * (α * ρ ^ 5 * τ ^ 2 * (n : ℝ)⁻¹) +
        (12 * motefVRConstD6 * motefVRConstCLmb ^ 2 / motefVRConstCGam) *
          (α * ρ ^ 3 * τ ^ 2 * (n : ℝ)⁻¹))
      (by dsimp only [γ, lmb, w₂, w₄, w₆]; rw [motefVRConstCGam_def]
          field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hℓ₀.ne', hn₀.ne']; ring) (by positivity)
      (by rw [motefVRConstD2_def, motefVRConstCLmb_def, motefVRConstD4_def, motefVRConstD6_def,
            motefVRConstCGam_def]; linarith))
    (le_of_sub_eq_mul_nonpos (s := α * ℓ / (ρ ^ 3 * (n : ℝ) * τ))
      (e := 36 * motefVRConstD1 * motefVRConstCGam ^ 2 * ρ ^ 2 +
        36 * motefVRConstD2 * motefVRConstCGam ^ 2 * (α * ρ ^ 5 * τ) +
        motefVRConstD3 * (-(1 / 2) + 24 * motefVRConstCGam ^ 2 * ρ ^ 2) +
        288 * motefVRConstD4 * motefVRConstCGam ^ 2 * (ρ ^ 4 * τ) +
        24 * motefVRConstD5 * motefVRConstCGam +
        168 * motefVRConstD6 * motefVRConstCGam * (ρ ^ 2 * τ))
      (by dsimp only [γ, w₁, w₂, w₃, w₄, w₅, w₆]
          field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hℓ₀.ne', hn₀.ne']; ring) (by positivity)
      (by rw [motefVRConstD1_def, motefVRConstD2_def, motefVRConstD3_def, motefVRConstD4_def,
            motefVRConstD5_def, motefVRConstD6_def, motefVRConstCGam_def]; linarith))
    (le_of_sub_eq_mul_nonpos (s := α / (ρ * (n : ℝ) * ℓ))
      (e := motefVRConstD4 * (-(1 / 2) + 24 * motefVRConstCGam ^ 2 * ρ ^ 2) +
        24 * motefVRConstD6 * motefVRConstCGam)
      (by dsimp only [γ, w₄, w₆]; field_simp [hα₀.ne', hρ₀.ne', hℓ₀.ne', hn₀.ne']; ring)
      (by positivity)
      (by rw [motefVRConstD4_def, motefVRConstD6_def, motefVRConstCGam_def]; linarith))
    (le_of_sub_eq_mul_nonpos (s := α * ℓ / (ρ * (n : ℝ) * τ))
      (e := motefVRConstCEta * (ρ ^ 4 * τ ^ 2) + 36 * motefVRConstD1 * motefVRConstCGam ^ 2 +
        36 * motefVRConstD2 * motefVRConstCGam ^ 2 * (α * ρ ^ 3 * τ) +
        24 * motefVRConstD3 * motefVRConstCGam ^ 2 +
        288 * motefVRConstD4 * motefVRConstCGam ^ 2 * (ρ ^ 2 * τ) -
        (1 / 2) * motefVRConstD5 * motefVRConstCGam + 168 * motefVRConstD6 * motefVRConstCGam * τ)
      (by dsimp only [γ, η, w₁, w₂, w₃, w₄, w₅, w₆]
          field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hℓ₀.ne', hn₀.ne']; ring) (by positivity)
      (by rw [motefVRConstCEta_def, motefVRConstD1_def, motefVRConstD2_def, motefVRConstD3_def,
            motefVRConstD4_def, motefVRConstD5_def, motefVRConstD6_def, motefVRConstCGam_def]
          linarith))
    (le_of_sub_eq_mul_nonpos (s := α * ρ / ((n : ℝ) * ℓ))
      (e := 9 * motefVRConstD1 * motefVRConstCEta ^ 2 * (ρ ^ 2 * τ) +
        9 * motefVRConstD2 * motefVRConstCEta ^ 2 * (α * ρ ^ 5 * τ ^ 2) +
        6 * motefVRConstD3 * motefVRConstCEta ^ 2 * (ρ ^ 2 * τ) +
        motefVRConstD4 * (24 * motefVRConstCGam ^ 2 +
          72 * motefVRConstCEta ^ 2 * (ρ ^ 4 * τ ^ 2)) +
        (6 * motefVRConstD5 * motefVRConstCEta ^ 2 / motefVRConstCGam) * τ +
        motefVRConstD6 * (-(1 / 2) * motefVRConstCGam +
          (42 * motefVRConstCEta ^ 2 / motefVRConstCGam) * (ρ ^ 2 * τ ^ 2)))
      (by dsimp only [γ, η, w₁, w₂, w₃, w₄, w₅, w₆]; rw [motefVRConstCGam_def]
          field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hℓ₀.ne', hn₀.ne']; ring) (by positivity)
      (by rw [motefVRConstD1_def, motefVRConstD2_def, motefVRConstD3_def, motefVRConstD4_def,
            motefVRConstD5_def, motefVRConstD6_def, motefVRConstCGam_def, motefVRConstCEta_def]
          linarith))
    (le_of_sub_eq_mul_nonpos (s := α * ρ ^ 3 * τ / ℓ)
      (e := 9 * motefVRConstD1 * motefVRConstCEta ^ 2 +
        9 * motefVRConstD2 * motefVRConstCEta ^ 2 * (α * ρ ^ 3 * τ) +
        6 * motefVRConstD3 * motefVRConstCEta ^ 2 +
        72 * motefVRConstD4 * motefVRConstCEta ^ 2 * (ρ ^ 2 * τ) +
        (42 * motefVRConstD6 * motefVRConstCEta ^ 2 / motefVRConstCGam) * τ -
        motefVRConstCEta / 2 + (motefVRConstCEta ^ 2 / 2) * (α * ρ ^ 3 * τ))
      (by dsimp only [γ, η, w₁, w₂, w₃, w₄, w₆]; rw [motefVRConstCGam_def]
          field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hℓ₀.ne', hn₀.ne']; ring) (by positivity)
      (by rw [motefVRConstD1_def, motefVRConstD2_def, motefVRConstD3_def, motefVRConstD4_def,
            motefVRConstD6_def, motefVRConstCGam_def, motefVRConstCEta_def]; linarith))
  have h_sig_in : (3 / 2) * motefVRConstD1 + (3 / 2) * motefVRConstD2 * (α * ρ ^ 3 * τ) +
      12 * motefVRConstD4 * (ρ ^ 2 * τ) + 2 * motefVRConstD6 * (α * ρ ^ 2 * τ) ≤
      2 * motefVRConstD1 + 2 * motefVRConstD2 * (α * ρ ^ 3 * τ) := by
    have hαrt : 0 ≤ α * ρ ^ 3 * τ := by positivity
    rw [motefVRConstD1_def, motefVRConstD2_def, motefVRConstD4_def, motefVRConstD6_def] at *
    linarith
  have hsc : 0 ≤ motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 9 * τ ^ 3 * σ ^ 2 / ((n : ℝ) ^ 2 * ℓ) := by
    rw [motefVRConstCLmb_def]; positivity
  have hN1 : ((3 / 2) * w₁ + (3 / 2) * w₂ + (12 / α) * w₄ + 2 * w₆) *
      lmb ^ 2 * (n : ℝ) * σ ^ 2 ≤
      (2 * motefVRConstD1 * motefVRConstCLmb ^ 2 / ((n : ℝ) ^ 2 * ℓ)) *
        α ^ 3 * ρ ^ 9 * τ ^ 3 * σ ^ 2 +
      (2 * motefVRConstD2 * motefVRConstCLmb ^ 2 * α ^ 4 * ρ ^ 12 / ((n : ℝ) ^ 2 * ℓ)) *
        τ ^ 4 * σ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left h_sig_in hsc
    have hL_eq : ((3 / 2) * w₁ + (3 / 2) * w₂ + (12 / α) * w₄ + 2 * w₆) *
        lmb ^ 2 * (n : ℝ) * σ ^ 2 =
        (motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 9 * τ ^ 3 * σ ^ 2 / ((n : ℝ) ^ 2 * ℓ)) *
          ((3 / 2) * motefVRConstD1 + (3 / 2) * motefVRConstD2 * (α * ρ ^ 3 * τ) +
            12 * motefVRConstD4 * (ρ ^ 2 * τ) + 2 * motefVRConstD6 * (α * ρ ^ 2 * τ)) := by
      dsimp only [lmb, w₁, w₂, w₄, w₆]
      field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hℓ₀.ne', hn₀.ne']
    have hR_eq : (motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 9 * τ ^ 3 * σ ^ 2 / ((n : ℝ) ^ 2 * ℓ)) *
        (2 * motefVRConstD1 + 2 * motefVRConstD2 * (α * ρ ^ 3 * τ)) =
        (2 * motefVRConstD1 * motefVRConstCLmb ^ 2 / ((n : ℝ) ^ 2 * ℓ)) *
          α ^ 3 * ρ ^ 9 * τ ^ 3 * σ ^ 2 +
        (2 * motefVRConstD2 * motefVRConstCLmb ^ 2 * α ^ 4 * ρ ^ 12 / ((n : ℝ) ^ 2 * ℓ)) *
          τ ^ 4 * σ ^ 2 := by
      field_simp [hα₀.ne', hρ₀.ne', hτ₀.ne', hℓ₀.ne', hn₀.ne']
    linarith
  have hextra : 0 ≤ (12 * motefVRConstD4 * motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 11 /
      ((n : ℝ) ^ 3 * ℓ) + 6 * motefVRConstD6 * motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 10 /
      ((n : ℝ) ^ 3 * ℓ)) * τ ^ 4 * σ ^ 2 := by
    rw [motefVRConstD4_def, motefVRConstD6_def, motefVRConstCLmb_def]; positivity
  have h_eta_eq : η / 2 * expectedGradSq gradF μ S t =
      (motefVRConstCEta * α * ρ ^ 3 / (2 * ℓ)) * τ * expectedGradSq gradF μ S t := by
    dsimp only [η]; ring
  simp only [motefVRStdLyapunov_def, motefVRLyapunov_def]
  change _ ≤ _ + _ at hstep
  dsimp only [S]
  dsimp only [w₁, w₂, w₃, w₄, w₅, w₆] at hstep hN1
  linarith [hstep, hN1, hextra, h_eta_eq]

/-- Verbatim Lemma 20 (`\label{lem:descent_lyapunov_beermvr}`, lines 1793–1796) in the `n^2`
denominator form for the `d_4` and `d_6` noise terms. -/
theorem descent_motefVRStdLyapunov_nSq [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Matrix (Fin n) (Fin n) ℝ} {ρ α τ σ ℓ fStar : ℝ}
    (hW : IsMixingMatrix W ρ) (hτ₀ : 0 < τ) (hτ₁ : τ ≤ 1)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hderiv : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (f i) (innerSL ℝ (gradF i x)) x)
    {s₀ : Ω → MotefState d n}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ)
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hs₀ : StateMemLp s₀ μ) (hinit : ∀ ω, avgCol (s₀ ω).V = avgCol (s₀ ω).M) (t : ℕ) :
    let γ := motefVRConstCGam * α * ρ
    let lmb := motefVRConstCLmb * α ^ 2 * ρ ^ 6 * τ ^ 2 / (n : ℝ)
    let η := motefVRConstCEta * α * ρ ^ 3 * τ / ℓ
    let S := motefVRIter γ η lmb W Ch Cg g s₀
    motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S (t + 1) ≤
      motefVRStdLyapunov f gradF fStar ℓ α ρ τ μ S t -
        (motefVRConstCEta * α * ρ ^ 3 / (2 * ℓ)) * τ * expectedGradSq gradF μ S t +
        (2 * motefVRConstD1 * motefVRConstCLmb ^ 2 / ((n : ℝ) ^ 2 * ℓ)) *
          α ^ 3 * ρ ^ 9 * τ ^ 3 * σ ^ 2 +
        (2 * motefVRConstD2 * motefVRConstCLmb ^ 2 * α ^ 4 * ρ ^ 12 / ((n : ℝ) ^ 2 * ℓ) +
          12 * motefVRConstD4 * motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 11 / ((n : ℝ) ^ 2 * ℓ) +
          6 * motefVRConstD6 * motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 10 / ((n : ℝ) ^ 2 * ℓ)) *
          τ ^ 4 * σ ^ 2 := by
  have hmain := descent_motefVRStdLyapunov (f := f) (fStar := fStar) hW hτ₀ hτ₁ hderiv hG hMS
    hCh hCg hs₀ hinit t
  have hα₀ := hCh.alpha_pos; have hρ₀ := hW.rho_pos; have hℓ₀ := hMS.ell_pos
  have hn₁ : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (NeZero.pos n)
  have hpow : (n : ℝ) ^ 2 * ℓ ≤ (n : ℝ) ^ 3 * ℓ :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (n : ℝ)]) hℓ₀.le
  have h4_le : 12 * motefVRConstD4 * motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 11 / ((n : ℝ) ^ 3 * ℓ) ≤
      12 * motefVRConstD4 * motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 11 / ((n : ℝ) ^ 2 * ℓ) :=
    div_le_div_of_nonneg_left (by rw [motefVRConstD4_def, motefVRConstCLmb_def]; positivity)
      (by positivity) hpow
  have h6_le : 6 * motefVRConstD6 * motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 10 / ((n : ℝ) ^ 3 * ℓ) ≤
      6 * motefVRConstD6 * motefVRConstCLmb ^ 2 * α ^ 3 * ρ ^ 10 / ((n : ℝ) ^ 2 * ℓ) :=
    div_le_div_of_nonneg_left (by rw [motefVRConstD6_def, motefVRConstCLmb_def]; positivity)
      (by positivity) hpow
  exact hmain.trans (by gcongr)

end LyapunovDescent

end Papers.arxiv_2405_20114
