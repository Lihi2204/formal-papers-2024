module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Lin Chen, Vahab Mirrokni,
   Ashwinkumar Badanidiyuru, Gang Fu, "Learning from Aggregate responses: Instance Level versus
   Bag Level Loss Functions", arXiv:2401.11081 (v1), https://arxiv.org/abs/2401.11081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11081.Defs
public import Papers.arxiv_2401_11081.FixedPoints
public import Papers.arxiv_2401_11081.Regularization
public import Papers.arxiv_2401_11081.ResolventTraceLimits
public import Papers.arxiv_2401_11081.VarianceAsymptotics
public import Papers.arxiv_2401_11081.WishartAndBlocks

import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Asymptotic Bias Analysis via Schur-Complement Decomposition

This module proves the asymptotic bias Frobenius-norm limit in Lemma B.1 (`\label{lem:bias}`,
`lemma_bias_frobenius_tendstoInMeasure`) and its column-0 counterpart
(`lemma_bias_col0_tendstoInMeasure`) for `arXiv:2401.11081v1` under standard Lean axioms:

1. **Deterministic operator and trace bounds**: spectral quadratic inequalities for
   `interpWeightMatrix`, `interpLambdaMatrix`, Schur complements $Q_0, R_0$, and the residual bias
   matrix $C_0$, together with the exact trace decomposition of $C_0$ into
   `tr(B_est₀ᵀ B_est₀)` and `tr(A₀⁻¹)`.
2. **Block normal equation reduction**: decomposing $M \Lambda x_0$ across column 0 (`a`) and the
   remaining $d - 1$ columns (`β`) via $(x_0^\top Q_0 x_0)\, a = x_0^\top R_0 x_0$ and
   $\beta = M_0 (\Lambda - \alpha_* E) x_0 + (\alpha_* - a) M_0 E x_0$.
3. **Convergence in probability**: proving column-0 convergence (`lemma_bias_col0_tendstoInMeasure`)
   by quadratic-form concentration independent of $(x_0, X_0)$ plus the Schur-complement trace
   limits, then averaging across columns via right-orthogonal invariance
   (`lemma_bias_frobenius_tendstoInMeasure`).

## Main declarations

* `Papers.«arxiv-2401.11081».lemma_bias_col0_tendstoInMeasure`,
  `Papers.«arxiv-2401.11081».lemma_bias_frobenius_tendstoInMeasure`

## Source correspondence

* `ICLR.tex` (`arXiv:2401.11081v1`):
  `\label{lem:bias}`, `\label{proof:lem:bias}` (lines 503–591).
* `main_thm_proof.tex`: `\label{lem:bias}` (lines 48–78).
-/

public section

namespace Papers.arxiv_2401_11081

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix ENNReal
open TauCeti.Probability (stdGaussianMatrix)

/-! ### 1. Deterministic operator bounds and block normal equations -/

section BiasAlgebraAndBounds

private lemma norm_toLp_sq_eq_dot {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, Real.norm_eq_abs, sq]

private lemma mulVec_dot_eq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (u : Fin q → ℝ) (w : Fin p → ℝ) :
    (A *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma mulVec_dot_mulVec {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin p) (Fin r) ℝ) (u : Fin q → ℝ) (v : Fin r → ℝ) :
    (A *ᵥ u) ⬝ᵥ (B *ᵥ v) = u ⬝ᵥ ((Aᵀ * B) *ᵥ v) := by
  rw [mulVec_dot_eq, Matrix.mulVec_mulVec]

private lemma bagProj_dot_bounds {m n k : ℕ} {B : Fin m → Finset (Fin n)}
    (hB : IsBagPartition B k) (hk : 0 < k) (w : Fin n → ℝ) :
    0 ≤ w ⬝ᵥ (((baggingMatrix B k)ᵀ * baggingMatrix B k) *ᵥ w) ∧
      w ⬝ᵥ (((baggingMatrix B k)ᵀ * baggingMatrix B k) *ᵥ w) ≤ w ⬝ᵥ w := by
  set S := baggingMatrix B k; set P := Sᵀ * S
  have hP_dot : w ⬝ᵥ (P *ᵥ w) = (S *ᵥ w) ⬝ᵥ (S *ᵥ w) :=
    (mulVec_dot_mulVec S S w w).symm
  have hQ_dot : w ⬝ᵥ ((1 - P) *ᵥ w) = ((1 - P) *ᵥ w) ⬝ᵥ ((1 - P) *ᵥ w) := by
    have hPt : Pᵀ = P := transpose_baggingMatrix_mul_isSymm B k
    have hP2 : P * P = P := transpose_baggingMatrix_mul_idem hB hk
    have hQt : (1 - P)ᵀ = 1 - P := by simp [hPt]
    have hQ2 : (1 - P) * (1 - P) = 1 - P := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]; abel
    rw [mulVec_dot_mulVec (1 - P) (1 - P) w w, hQt, hQ2]
  have h1 : 0 ≤ (S *ᵥ w) ⬝ᵥ (S *ᵥ w) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have h2 : 0 ≤ ((1 - P) *ᵥ w) ⬝ᵥ ((1 - P) *ᵥ w) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hQ_dot
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h2
  exact ⟨hP_dot ▸ h1, by linarith⟩

private lemma weight_and_alphaRes_mulVec_bounds {m n k : ℕ} {B : Fin m → Finset (Fin n)}
    (hB : IsBagPartition B k) (hk : 0 < k) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (w : Fin n → ℝ) :
    let E := interpWeightMatrix B k ρ
    let Λ := interpLambdaMatrix B k ρ
    let K := Λ - α • E
    ‖WithLp.toLp 2 (E *ᵥ w)‖ ^ 2 ≤ w ⬝ᵥ (E *ᵥ w) ∧ w ⬝ᵥ (E *ᵥ w) ≤ w ⬝ᵥ w ∧
      ‖WithLp.toLp 2 (Λ *ᵥ w)‖ ^ 2 ≤ w ⬝ᵥ w ∧
      ‖WithLp.toLp 2 (K *ᵥ w)‖ ^ 2 ≤ w ⬝ᵥ w ∧
      K * K = (α ^ 2 - ρ * (1 - α) ^ 2) • ((baggingMatrix B k)ᵀ * baggingMatrix B k) +
        (ρ * (1 - α) ^ 2) • E := by
  intro E Λ K
  set S := baggingMatrix B k; set P := Sᵀ * S; set Q := (1 : Matrix (Fin n) (Fin n) ℝ) - P
  have hP2 : P * P = P := transpose_baggingMatrix_mul_idem hB hk
  have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hP2]
  have hQP : Q * P = 0 := by simp [Q, Matrix.sub_mul, hP2]
  have hQ2 : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2,
      sub_self, sub_zero]
  have hE_eq : E = P + ρ • Q := by
    dsimp [E, P, Q]; rw [interpWeightMatrix_def, smul_sub]
    ext i j; simp; ring
  have hL_eq : Λ = ρ • Q := by dsimp [Λ, P, Q]; rw [interpLambdaMatrix_def]
  have hK_eq : K = (-α) • P + (ρ * (1 - α)) • Q := by
    dsimp [K]; rw [hE_eq, hL_eq]; ext i j; simp; ring
  have hKK : K * K = α ^ 2 • P + (ρ * (1 - α)) ^ 2 • Q := by
    rw [hK_eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hP2, hPQ, hQP, hQ2, smul_zero, add_zero, zero_add]
    ext i j; simp; ring
  have hK_alg : K * K = (α ^ 2 - ρ * (1 - α) ^ 2) • P + (ρ * (1 - α) ^ 2) • E := by
    rw [hKK, hE_eq]; ext i j; simp; ring
  have hEt : Eᵀ = E := transpose_interpWeightMatrix B k ρ
  have hLt : Λᵀ = Λ := transpose_interpLambdaMatrix B k ρ
  have hKt : Kᵀ = K := by simp [K, Matrix.transpose_sub, Matrix.transpose_smul, hEt, hLt]
  have ⟨hP_nn, hP_le⟩ := bagProj_dot_bounds hB hk w
  have hQ_dot : w ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w - w ⬝ᵥ (P *ᵥ w) := by
    simp [Q, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  have hQ_nn : 0 ≤ w ⬝ᵥ (Q *ᵥ w) := by linarith
  have hPw_nn := hP_nn
  have hPw_le := hP_le
  have hE_dot : w ⬝ᵥ (E *ᵥ w) = w ⬝ᵥ (P *ᵥ w) + ρ * (w ⬝ᵥ (Q *ᵥ w)) := by
    rw [hE_eq, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hEE_dot : ‖WithLp.toLp 2 (E *ᵥ w)‖ ^ 2 = w ⬝ᵥ (P *ᵥ w) + ρ ^ 2 * (w ⬝ᵥ (Q *ᵥ w)) := by
    rw [norm_toLp_sq_eq_dot, mulVec_dot_mulVec E E w w, hEt,
      show E * E = P + ρ ^ 2 • Q by
        rw [hE_eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        simp only [Matrix.smul_mul, Matrix.mul_smul, hP2, hPQ, hQP, hQ2, smul_zero, add_zero,
          zero_add, smul_smul]
        rw [← sq],
      Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hLL_dot : ‖WithLp.toLp 2 (Λ *ᵥ w)‖ ^ 2 = ρ ^ 2 * (w ⬝ᵥ (Q *ᵥ w)) := by
    rw [norm_toLp_sq_eq_dot, mulVec_dot_mulVec Λ Λ w w, hLt,
      show Λ * Λ = ρ ^ 2 • Q by
        rw [hL_eq, Matrix.smul_mul, Matrix.mul_smul, hQ2, smul_smul, ← sq],
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hKK_dot : ‖WithLp.toLp 2 (K *ᵥ w)‖ ^ 2 =
      α ^ 2 * (w ⬝ᵥ (P *ᵥ w)) + (ρ * (1 - α)) ^ 2 * (w ⬝ᵥ (Q *ᵥ w)) := by
    rw [norm_toLp_sq_eq_dot, mulVec_dot_mulVec K K w w, hKt, hKK, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
  have hρ_sq : ρ ^ 2 ≤ ρ := by nlinarith
  have hρ_sq1 : ρ ^ 2 ≤ 1 := by nlinarith
  have hα_sq1 : α ^ 2 ≤ 1 := by nlinarith
  have hρα_sq1 : (ρ * (1 - α)) ^ 2 ≤ 1 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, hK_alg⟩
  · rw [hEE_dot, hE_dot]; nlinarith
  · rw [hE_dot, hQ_dot]; nlinarith
  · rw [hLL_dot, hQ_dot]; nlinarith
  · rw [hKK_dot, hQ_dot]; nlinarith

private lemma quad_gain_le_weight_quad_local {m n d k : ℕ} {B : Fin m → Finset (Fin n)}
    {ρ : ℝ} {X : Matrix (Fin n) (Fin d) ℝ} (hρ0 : 0 < ρ) (_hρ1 : ρ ≤ 1)
    (hB : IsBagPartition B k) (hk : 0 < k)
    (hA : (Xᵀ * interpWeightMatrix B k ρ * X).PosDef) (y : Fin n → ℝ) :
    let z := interpGainMatrix B k ρ X *ᵥ (interpWeightMatrix B k ρ *ᵥ y)
    z ⬝ᵥ ((Xᵀ * interpWeightMatrix B k ρ * X) *ᵥ z) ≤
      y ⬝ᵥ (interpWeightMatrix B k ρ *ᵥ y) := by
  intro z; set E := interpWeightMatrix B k ρ; set A := Xᵀ * E * X
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hA).ne'
  have hAz : A *ᵥ z = Xᵀ *ᵥ (E *ᵥ y) := by
    dsimp only [z]; rw [interpGainMatrix_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hEt : Eᵀ = E := transpose_interpWeightMatrix B k ρ
  have hE_nn : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ (E *ᵥ w) := fun w ↦ by
    have ⟨hP_nn, hP_le⟩ := bagProj_dot_bounds hB hk w
    rw [show E = interpWeightMatrix B k ρ from rfl, interpWeightMatrix_def, Matrix.add_mulVec,
      dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    nlinarith
  have hnn := hE_nn (X *ᵥ z - y)
  have hexp : (X *ᵥ z - y) ⬝ᵥ (E *ᵥ (X *ᵥ z - y)) = y ⬝ᵥ (E *ᵥ y) - z ⬝ᵥ (A *ᵥ z) := by
    have hXz_adj : ∀ u : Fin n → ℝ, (X *ᵥ z) ⬝ᵥ u = z ⬝ᵥ (Xᵀ *ᵥ u) :=
      fun u ↦ mulVec_dot_eq X z u
    have hXz : (X *ᵥ z) ⬝ᵥ (E *ᵥ (X *ᵥ z)) = z ⬝ᵥ (A *ᵥ z) := by
      rw [mulVec_dot_mulVec]; simp [A, Matrix.mul_assoc]
    have hcross1 : (X *ᵥ z) ⬝ᵥ (E *ᵥ y) = z ⬝ᵥ (A *ᵥ z) := by rw [hXz_adj, hAz]
    have hcross2 : y ⬝ᵥ (E *ᵥ (X *ᵥ z)) = z ⬝ᵥ (A *ᵥ z) := by
      rw [dotProduct_comm y _, mulVec_dot_eq E (X *ᵥ z) y, hEt, hcross1]
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hXz, hcross1, hcross2]
    ring
  linarith

private lemma trace_transpose_mul_self_le_of_mulVec_bound {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {K : ℝ}
    (hK : ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 (M *ᵥ w)‖ ^ 2 ≤ K * (w ⬝ᵥ w)) :
    (Mᵀ * M).trace ≤ (n : ℝ) * K := by
  calc (Mᵀ * M).trace
      = ∑ i : Fin n, ∑ j : Fin n, (M j i) ^ 2 := by
          rw [trace_transpose_mul_self_eq_sum_sq, Finset.sum_comm]
    _ ≤ ∑ _i : Fin n, K := Finset.sum_le_sum fun i _ ↦ by
          have h1 := hK (Pi.single i (1 : ℝ))
          have hdot : (Pi.single i (1 : ℝ) : Fin n → ℝ) ⬝ᵥ Pi.single i (1 : ℝ) = 1 := by
            simp [dotProduct, Pi.single_apply]
          have hnorm : ‖WithLp.toLp 2 (M *ᵥ Pi.single i (1 : ℝ))‖ ^ 2 =
              ∑ j : Fin n, (M j i) ^ 2 := by
            rw [norm_toLp_sq_eq_dot, dotProduct]
            exact Finset.sum_congr rfl fun j _ ↦ by
              simp [Matrix.mulVec, dotProduct, Pi.single_apply, sq]
          rw [hnorm, hdot, mul_one] at h1
          exact h1
    _ = (n : ℝ) * K := by simp

private lemma schurQ_schurR_trace_frob_le {m n d k : ℕ} {B : Fin m → Finset (Fin n)}
    (hB : IsBagPartition B k) (hk : 0 < k) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {X : Matrix (Fin n) (Fin d) ℝ} (hA : (Xᵀ * interpWeightMatrix B k ρ * X).PosDef) :
    let E := interpWeightMatrix B k ρ
    let Λ := interpLambdaMatrix B k ρ
    let M := interpGainMatrix B k ρ X
    let Q := E - E * X * M * E
    let R := Λ - E * X * M * Λ
    (Qᵀ * Q).trace ≤ 4 * (n : ℝ) ∧ (Rᵀ * R).trace ≤ 4 * (n : ℝ) := by
  intro E Λ M Q R
  have hsub_le : ∀ (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ),
      (∀ w, ‖WithLp.toLp 2 (A₁ *ᵥ w)‖ ^ 2 ≤ w ⬝ᵥ w) →
      (∀ w, ‖WithLp.toLp 2 (A₂ *ᵥ w)‖ ^ 2 ≤ w ⬝ᵥ w) →
      ((A₁ - A₂)ᵀ * (A₁ - A₂)).trace ≤ 4 * (n : ℝ) := fun A₁ A₂ h1 h2 ↦ by
    refine (trace_transpose_mul_self_le_of_mulVec_bound (A₁ - A₂) (K := 4) fun w ↦ ?_).trans_eq
      (by ring)
    have htri : ‖WithLp.toLp 2 ((A₁ - A₂) *ᵥ w)‖ ^ 2 ≤
        2 * ‖WithLp.toLp 2 (A₁ *ᵥ w)‖ ^ 2 + 2 * ‖WithLp.toLp 2 (A₂ *ᵥ w)‖ ^ 2 := by
      have heq : WithLp.toLp 2 ((A₁ - A₂) *ᵥ w) =
          WithLp.toLp 2 (A₁ *ᵥ w) - WithLp.toLp 2 (A₂ *ᵥ w) := by
        ext i; simp [Matrix.sub_mulVec]
      rw [heq, norm_sub_sq_real]
      have hcs : -⟪WithLp.toLp 2 (A₁ *ᵥ w), WithLp.toLp 2 (A₂ *ᵥ w)⟫_ℝ ≤
          ‖WithLp.toLp 2 (A₁ *ᵥ w)‖ * ‖WithLp.toLp 2 (A₂ *ᵥ w)‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      nlinarith [sq_nonneg (‖WithLp.toLp 2 (A₁ *ᵥ w)‖ - ‖WithLp.toLp 2 (A₂ *ᵥ w)‖)]
    linarith [h1 w, h2 w]
  have hE_bd : ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 (E *ᵥ w)‖ ^ 2 ≤ w ⬝ᵥ w := fun w ↦ by
    have h := weight_and_alphaRes_mulVec_bounds hB hk hρ0 hρ1 zero_le_one le_rfl w
    exact h.1.trans h.2.1
  have hL_bd : ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 (Λ *ᵥ w)‖ ^ 2 ≤ w ⬝ᵥ w := fun w ↦
    (weight_and_alphaRes_mulVec_bounds hB hk hρ0 hρ1 zero_le_one le_rfl w).2.2.1
  have hProj_bd : ∀ y : Fin n → ℝ,
      ‖WithLp.toLp 2 ((E * X * M * E) *ᵥ y)‖ ^ 2 ≤ y ⬝ᵥ (E *ᵥ y) := fun y ↦ by
    set z := M *ᵥ (E *ᵥ y)
    have h1 : (E * X * M * E) *ᵥ y = E *ᵥ (X *ᵥ z) := by
      simp only [z, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h2 := (weight_and_alphaRes_mulVec_bounds hB hk hρ0 hρ1 zero_le_one le_rfl (X *ᵥ z)).1
    have h3 : (X *ᵥ z) ⬝ᵥ (E *ᵥ (X *ᵥ z)) = z ⬝ᵥ ((Xᵀ * E * X) *ᵥ z) := by
      rw [mulVec_dot_mulVec]; simp [Matrix.mul_assoc]
    rw [h1]
    exact h2.trans (h3.trans_le (quad_gain_le_weight_quad_local hρ0 hρ1 hB hk hA y))
  have hEXME : ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 ((E * X * M * E) *ᵥ w)‖ ^ 2 ≤ w ⬝ᵥ w :=
    fun w ↦ (hProj_bd w).trans
      (weight_and_alphaRes_mulVec_bounds hB hk hρ0 hρ1 zero_le_one le_rfl w).2.1
  have hEXML : ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 ((E * X * M * Λ) *ᵥ w)‖ ^ 2 ≤ w ⬝ᵥ w := by
    intro w
    set Pperp := (1 : Matrix (Fin n) (Fin n) ℝ) - (baggingMatrix B k)ᵀ * baggingMatrix B k
    set y := Pperp *ᵥ w
    have hSSt := baggingMatrix_mul_transpose hB hk
    have hEP : E * Pperp = Λ := by
      have hSP : (baggingMatrix B k)ᵀ * baggingMatrix B k * Pperp = 0 := by
        simp only [Pperp, Matrix.mul_sub, Matrix.mul_one]
        rw [Matrix.mul_assoc ((baggingMatrix B k)ᵀ) (baggingMatrix B k),
          ← Matrix.mul_assoc (baggingMatrix B k), hSSt, Matrix.one_mul, sub_self]
      rw [show E = interpWeightMatrix B k ρ from rfl, interpWeightMatrix_def,
        show Λ = interpLambdaMatrix B k ρ from rfl, interpLambdaMatrix_def, Matrix.add_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, hSP, smul_zero, add_zero]
    have hLw : Λ *ᵥ w = E *ᵥ y := by simp [y, Matrix.mulVec_mulVec, hEP]
    have hEq : (E * X * M * Λ) *ᵥ w = (E * X * M * E) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, hLw, Matrix.mulVec_mulVec]
    have hyE : y ⬝ᵥ (E *ᵥ y) ≤ w ⬝ᵥ w := by
      have hy_le : y ⬝ᵥ y ≤ w ⬝ᵥ w := by
        have hP2 : Pperp * Pperp = Pperp := by
          simp only [Pperp, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
          rw [Matrix.mul_assoc ((baggingMatrix B k)ᵀ) (baggingMatrix B k),
            ← Matrix.mul_assoc (baggingMatrix B k), hSSt, Matrix.one_mul]; abel
        have hPt : Pperpᵀ = Pperp := by simp [Pperp]
        have hy_eq : y ⬝ᵥ y = w ⬝ᵥ (Pperp *ᵥ w) := by
          simp only [y]; rw [mulVec_dot_mulVec Pperp Pperp w w, hPt, hP2]
        rw [hy_eq, show Pperp *ᵥ w = w - ((baggingMatrix B k)ᵀ * baggingMatrix B k) *ᵥ w by
          simp [Pperp, Matrix.sub_mulVec, Matrix.one_mulVec], dotProduct_sub]
        linarith [(bagProj_dot_bounds hB hk w).1]
      exact (weight_and_alphaRes_mulVec_bounds hB hk hρ0 hρ1 zero_le_one le_rfl y).2.1.trans hy_le
    rw [hEq]; exact (hProj_bd y).trans hyE
  exact ⟨hsub_le E (E * X * M * E) hE_bd hEXME, hsub_le Λ (E * X * M * Λ) hL_bd hEXML⟩

private lemma gain_norm_sq_le_and_biasC_bounds {m n d k : ℕ} {B : Fin m → Finset (Fin n)}
    (hB : IsBagPartition B k) (hk : 0 < k) {ρ μ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hμ : 0 < μ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {X : Matrix (Fin n) (Fin d) ℝ}
    (hfloor : ∀ v : Fin d → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Xᵀ * X) *ᵥ v)) :
    let E := interpWeightMatrix B k ρ
    let Λ := interpLambdaMatrix B k ρ
    let M := interpGainMatrix B k ρ X
    let K := Λ - α • E
    let C := K * Mᵀ * M * K
    (∀ u : Fin n → ℝ, ‖WithLp.toLp 2 (M *ᵥ u)‖ ^ 2 ≤ (ρ ^ 2 * μ)⁻¹ * (u ⬝ᵥ u)) ∧
      (∀ u : Fin n → ℝ, ‖WithLp.toLp 2 (M *ᵥ (E *ᵥ u))‖ ^ 2 ≤ (ρ * μ)⁻¹ * (u ⬝ᵥ u)) ∧
      (Cᵀ * C).trace ≤ (n : ℝ) / (ρ ^ 4 * μ ^ 2) ∧
      C.trace = α ^ 2 * ((interpEstimatorMatrix B k ρ X)ᵀ * interpEstimatorMatrix B k ρ X).trace +
        ρ * (1 - α) ^ 2 *
          ((((Xᵀ * E * X)⁻¹).trace) -
            ((interpEstimatorMatrix B k ρ X)ᵀ * interpEstimatorMatrix B k ρ X).trace) := by
  intro E Λ M K C
  obtain ⟨hA_pd, hA_fl⟩ := posDef_quadWeight_of_quadFloor hB hk hρ0 hρ1 hμ hfloor
  have hdet : IsUnit (Xᵀ * E * X).det := isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hA_pd).ne'
  have hM_bd : ∀ u : Fin n → ℝ, ‖WithLp.toLp 2 (M *ᵥ u)‖ ^ 2 ≤ (ρ ^ 2 * μ)⁻¹ * (u ⬝ᵥ u) := by
    intro u; set v := M *ᵥ u
    have hAv : (Xᵀ * E * X) *ᵥ v = Xᵀ *ᵥ u := by
      dsimp only [v, M]; rw [interpGainMatrix_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    have hρXv : ρ * ((X *ᵥ v) ⬝ᵥ (X *ᵥ v)) ≤ (X *ᵥ v) ⬝ᵥ u := by
      have h1 : (X *ᵥ v) ⬝ᵥ (E *ᵥ (X *ᵥ v)) = v ⬝ᵥ ((Xᵀ * E * X) *ᵥ v) := by
        rw [mulVec_dot_mulVec]; simp [Matrix.mul_assoc]
      have h2 : ρ * ((X *ᵥ v) ⬝ᵥ (X *ᵥ v)) ≤ (X *ᵥ v) ⬝ᵥ (E *ᵥ (X *ᵥ v)) := by
        have ⟨hP_nn, _⟩ := bagProj_dot_bounds hB hk (X *ᵥ v)
        rw [show E = interpWeightMatrix B k ρ from rfl, interpWeightMatrix_def, Matrix.add_mulVec,
          dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; nlinarith
      rw [h1, hAv, ← mulVec_dot_eq X v u] at h2; exact h2
    have hcs : ((X *ᵥ v) ⬝ᵥ u) ^ 2 ≤ ((X *ᵥ v) ⬝ᵥ (X *ᵥ v)) * (u ⬝ᵥ u) := by
      simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (X *ᵥ v) u
    have hXv_le : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ ρ⁻¹ ^ 2 * (u ⬝ᵥ u) := by
      by_cases h0 : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = 0
      · rw [h0]; exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      · have hpos : 0 < (X *ᵥ v) ⬝ᵥ (X *ᵥ v) :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Ne.symm h0)
        have hsq : (ρ * ((X *ᵥ v) ⬝ᵥ (X *ᵥ v))) ^ 2 ≤ ((X *ᵥ v) ⬝ᵥ (X *ᵥ v)) * (u ⬝ᵥ u) :=
          (pow_le_pow_left₀ (by positivity) hρXv 2).trans hcs
        have h1 : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) * (ρ ^ 2 * ((X *ᵥ v) ⬝ᵥ (X *ᵥ v))) ≤
            (X *ᵥ v) ⬝ᵥ (X *ᵥ v) * (u ⬝ᵥ u) := by linarith
        have h2 := le_of_mul_le_mul_left h1 hpos
        rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hρ0 2)]; linarith
    have hvu_le : (X *ᵥ v) ⬝ᵥ u ≤ ρ⁻¹ * (u ⬝ᵥ u) := by
      by_cases h0 : (X *ᵥ v) ⬝ᵥ u ≤ 0
      · exact h0.trans (mul_nonneg (inv_nonneg.mpr hρ0.le)
          (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
      · push Not at h0
        have hsq : ((X *ᵥ v) ⬝ᵥ u) ^ 2 ≤ (ρ⁻¹ * (u ⬝ᵥ u)) ^ 2 := by
          calc ((X *ᵥ v) ⬝ᵥ u) ^ 2 ≤ ((X *ᵥ v) ⬝ᵥ (X *ᵥ v)) * (u ⬝ᵥ u) := hcs
            _ ≤ (ρ⁻¹ ^ 2 * (u ⬝ᵥ u)) * (u ⬝ᵥ u) :=
                mul_le_mul_of_nonneg_right hXv_le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
            _ = (ρ⁻¹ * (u ⬝ᵥ u)) ^ 2 := by ring
        have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (inv_nonneg.mpr hρ0.le) hu_nn) hsq
    have hv_le := hA_fl v
    rw [hAv, ← mulVec_dot_eq X v u] at hv_le
    rw [norm_toLp_sq_eq_dot, le_inv_mul_iff₀ (mul_pos (sq_pos_of_pos hρ0) hμ)]
    calc ρ ^ 2 * μ * (v ⬝ᵥ v) = ρ * (ρ * μ * (v ⬝ᵥ v)) := by ring
      _ ≤ ρ * (ρ⁻¹ * (u ⬝ᵥ u)) := mul_le_mul_of_nonneg_left (hv_le.trans hvu_le) hρ0.le
      _ = u ⬝ᵥ u := by rw [← mul_assoc, mul_inv_cancel₀ hρ0.ne', one_mul]
  have hME_bd : ∀ u : Fin n → ℝ, ‖WithLp.toLp 2 (M *ᵥ (E *ᵥ u))‖ ^ 2 ≤ (ρ * μ)⁻¹ * (u ⬝ᵥ u) := by
    intro u; have hle := hA_fl (M *ᵥ (E *ᵥ u))
    have hq := quad_gain_le_weight_quad_local hρ0 hρ1 hB hk hA_pd u
    have hEu := (weight_and_alphaRes_mulVec_bounds hB hk hρ0 hρ1 hα0 hα1 u).2.1
    rw [norm_toLp_sq_eq_dot, le_inv_mul_iff₀ (mul_pos hρ0 hμ)]; exact hle.trans (hq.trans hEu)
  have hC_frob : (Cᵀ * C).trace ≤ (n : ℝ) / (ρ ^ 4 * μ ^ 2) := by
    set L := (ρ ^ 2 * μ)⁻¹; have hL : 0 < L := by positivity
    have hMt_bd : ∀ v : Fin d → ℝ, ‖WithLp.toLp 2 (Mᵀ *ᵥ v)‖ ^ 2 ≤ L * (v ⬝ᵥ v) := by
      intro v; set z := Mᵀ *ᵥ v
      have h1 : z ⬝ᵥ z = v ⬝ᵥ (M *ᵥ z) := by
        dsimp only [z]; rw [mulVec_dot_eq Mᵀ v z, Matrix.transpose_transpose]
      have h2 : (v ⬝ᵥ (M *ᵥ z)) ^ 2 ≤ (v ⬝ᵥ v) * ((M *ᵥ z) ⬝ᵥ (M *ᵥ z)) := by
        simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (M *ᵥ z)
      have h3 : (M *ᵥ z) ⬝ᵥ (M *ᵥ z) ≤ L * (z ⬝ᵥ z) := by
        simpa [norm_toLp_sq_eq_dot] using hM_bd z
      by_cases hz : z ⬝ᵥ z = 0
      · rw [norm_toLp_sq_eq_dot, hz]; exact mul_nonneg hL.le (Finset.sum_nonneg fun _ _ ↦
          mul_self_nonneg _)
      · have hz_pos : 0 < z ⬝ᵥ z :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Ne.symm hz)
        rw [norm_toLp_sq_eq_dot]
        have h4 : (z ⬝ᵥ z) ^ 2 ≤ (v ⬝ᵥ v) * (L * (z ⬝ᵥ z)) :=
          (h1 ▸ h2).trans (mul_le_mul_of_nonneg_left h3 (Finset.sum_nonneg fun _ _ ↦
            mul_self_nonneg _))
        have h5 : (z ⬝ᵥ z) * (z ⬝ᵥ z) ≤ (z ⬝ᵥ z) * (L * (v ⬝ᵥ v)) := by linarith
        exact le_of_mul_le_mul_left h5 hz_pos
    refine (trace_transpose_mul_self_le_of_mulVec_bound C (K := L ^ 2) fun w ↦ ?_).trans_eq ?_
    · have hK1 := (weight_and_alphaRes_mulVec_bounds hB hk hρ0 hρ1 hα0 hα1 w).2.2.2.1
      have hM1 := hM_bd (K *ᵥ w)
      have hMt1 := hMt_bd (M *ᵥ (K *ᵥ w))
      have hK2 := (weight_and_alphaRes_mulVec_bounds hB hk hρ0 hρ1 hα0 hα1
        (Mᵀ *ᵥ (M *ᵥ (K *ᵥ w)))).2.2.2.1
      simp only [C, ← Matrix.mulVec_mulVec]
      rw [norm_toLp_sq_eq_dot] at hK1 hM1 hMt1 hK2 ⊢
      exact hK2.trans (hMt1.trans (mul_le_mul_of_nonneg_left (hM1.trans (mul_le_mul_of_nonneg_left
        hK1 hL.le)) hL.le)) |>.trans_eq (by ring)
    · dsimp only [L]; rw [inv_pow, mul_pow, ← pow_mul]; ring
  have hC_tr : C.trace =
      α ^ 2 * ((interpEstimatorMatrix B k ρ X)ᵀ * interpEstimatorMatrix B k ρ X).trace +
        ρ * (1 - α) ^ 2 * ((((Xᵀ * E * X)⁻¹).trace) -
          ((interpEstimatorMatrix B k ρ X)ᵀ * interpEstimatorMatrix B k ρ X).trace) := by
    have hKK := (weight_and_alphaRes_mulVec_bounds hB hk hρ0 hρ1 hα0 hα1 0).2.2.2.2
    have hMPM : (M * ((baggingMatrix B k)ᵀ * baggingMatrix B k) * Mᵀ).trace =
        ((interpEstimatorMatrix B k ρ X)ᵀ * interpEstimatorMatrix B k ρ X).trace := by
      rw [trace_transpose_interpEstimatorMatrix_mul_self ρ X hB hk]
      simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [Matrix.trace_mul_comm (baggingMatrix B k * (interpGainMatrix B k ρ X)ᵀ)
        (interpGainMatrix B k ρ X * (baggingMatrix B k)ᵀ)]
      simp only [Matrix.mul_assoc]
    have hMEM : (M * E * Mᵀ).trace = ((Xᵀ * E * X)⁻¹).trace := by
      have h1 : M * E * Mᵀ = (Xᵀ * E * X)⁻¹ := by
        have hsym : ((Xᵀ * E * X)⁻¹)ᵀ = (Xᵀ * E * X)⁻¹ := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA_pd.inv.isHermitian.eq
        simp only [M, interpGainMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]
        change (Xᵀ * E * X)⁻¹ * Xᵀ * E * (X * ((Xᵀ * E * X)⁻¹)ᵀ) = (Xᵀ * E * X)⁻¹
        rw [hsym]
        calc ((Xᵀ * E * X)⁻¹ * Xᵀ) * E * (X * (Xᵀ * E * X)⁻¹)
            = ((Xᵀ * E * X)⁻¹ * (Xᵀ * E * X)) * (Xᵀ * E * X)⁻¹ := by simp only [Matrix.mul_assoc]
          _ = (Xᵀ * E * X)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      rw [h1]
    calc C.trace = ((K * Mᵀ) * (M * K)).trace := by simp only [C, Matrix.mul_assoc]
      _ = (M * (K * K) * Mᵀ).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (α ^ 2 - ρ * (1 - α) ^ 2) * (M * ((baggingMatrix B k)ᵀ * baggingMatrix B k) * Mᵀ).trace +
          ρ * (1 - α) ^ 2 * (M * E * Mᵀ).trace := by
          rw [hKK, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
            smul_eq_mul, smul_eq_mul]
      _ = _ := by rw [hMPM, hMEM]; ring
  exact ⟨hM_bd, hME_bd, hC_frob, hC_tr⟩

private lemma block_normal_eq_bias {m n d' k : ℕ} {B : Fin m → Finset (Fin n)} (ρ : ℝ)
    {X' : Matrix (Fin n) (Fin (1 + d')) ℝ} {X₀ : Matrix (Fin n) (Fin d') ℝ} {x : Fin n → ℝ}
    (hx_col : ∀ i, X' i 0 = x i) (hX₀_sub : ∀ i j, X' i (Fin.natAdd 1 j) = X₀ i j)
    (hDet : IsUnit (X'ᵀ * interpWeightMatrix B k ρ * X').det)
    (hDet₀ : IsUnit (X₀ᵀ * interpWeightMatrix B k ρ * X₀).det) :
    let E := interpWeightMatrix B k ρ
    let Λ := interpLambdaMatrix B k ρ
    let M₀ := interpGainMatrix B k ρ X₀
    let Q₀ := E - E * X₀ * M₀ * E
    let R₀ := Λ - E * X₀ * M₀ * Λ
    let αVec := (interpGainMatrix B k ρ X' * Λ) *ᵥ x
    let a := αVec 0
    let β : Fin d' → ℝ := fun j ↦ αVec (Fin.natAdd 1 j)
    ‖WithLp.toLp 2 αVec‖ ^ 2 = a ^ 2 + ‖WithLp.toLp 2 β‖ ^ 2 ∧
      β = M₀ *ᵥ (Λ *ᵥ x) - a • (M₀ *ᵥ (E *ᵥ x)) ∧
      a * (x ⬝ᵥ (Q₀ *ᵥ x)) = x ⬝ᵥ (R₀ *ᵥ x) := by
  intro E Λ M₀ Q₀ R₀ αVec a β
  have hnorm : ‖WithLp.toLp 2 αVec‖ ^ 2 = a ^ 2 + ‖WithLp.toLp 2 β‖ ^ 2 := by
    rw [norm_toLp_sq_eq_dot, norm_toLp_sq_eq_dot, dotProduct, dotProduct,
      Fin.sum_univ_add, Fin.sum_univ_one]
    have hca : (Fin.castAdd d' 0 : Fin (1 + d')) = 0 := Fin.ext rfl
    simp [hca, a, β, sq]
  have hnormal : (X'ᵀ * E * X') *ᵥ αVec = X'ᵀ *ᵥ (Λ *ᵥ x) := by
    dsimp only [αVec]; rw [interpGainMatrix_def, Matrix.mul_assoc _ _ Λ, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc (X'ᵀ * E * X'), Matrix.mul_nonsing_inv _ hDet, Matrix.one_mul,
      Matrix.mulVec_mulVec]
  have hX'v : X' *ᵥ αVec = a • x + X₀ *ᵥ β := by
    ext i; simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_add, Fin.sum_univ_one]
    have hca : (Fin.castAdd d' 0 : Fin (1 + d')) = 0 := Fin.ext rfl
    rw [hca, hx_col i]; simp only [hX₀_sub, a, β]; ring
  have hEV : E *ᵥ (X' *ᵥ αVec) = a • (E *ᵥ x) + E *ᵥ (X₀ *ᵥ β) := by
    rw [hX'v, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hX'T0 : ∀ v : Fin n → ℝ, (X'ᵀ *ᵥ v) 0 = x ⬝ᵥ v := fun v ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hx_col i]
  have hX'T_bot : ∀ (v : Fin n → ℝ) (j : Fin d'), (X'ᵀ *ᵥ v) (Fin.natAdd 1 j) = (X₀ᵀ *ᵥ v) j :=
    fun v j ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hX₀_sub i j]
  have hbot_eq : a • (X₀ᵀ *ᵥ (E *ᵥ x)) + (X₀ᵀ * E * X₀) *ᵥ β = X₀ᵀ *ᵥ (Λ *ᵥ x) := by
    ext j
    have h := congrFun hnormal (Fin.natAdd 1 j)
    rw [Matrix.mul_assoc X'ᵀ E X', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hEV,
      Matrix.mulVec_add, Matrix.mulVec_smul] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hX'T_bot] at h
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      using h
  have hβ : β = M₀ *ᵥ (Λ *ᵥ x) - a • (M₀ *ᵥ (E *ᵥ x)) := by
    have h2 := congrArg ((X₀ᵀ * E * X₀)⁻¹ *ᵥ ·) hbot_eq
    rw [Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec β (X₀ᵀ * E * X₀)⁻¹ (X₀ᵀ * E * X₀),
      Matrix.nonsing_inv_mul _ hDet₀, Matrix.one_mulVec,
      Matrix.mulVec_mulVec (E *ᵥ x) (X₀ᵀ * E * X₀)⁻¹ X₀ᵀ,
      Matrix.mulVec_mulVec (Λ *ᵥ x) (X₀ᵀ * E * X₀)⁻¹ X₀ᵀ] at h2
    simp only [M₀, interpGainMatrix_def]
    exact eq_sub_of_add_eq' h2
  have htop_eq : a * (x ⬝ᵥ (E *ᵥ x)) + x ⬝ᵥ (E *ᵥ (X₀ *ᵥ β)) = x ⬝ᵥ (Λ *ᵥ x) := by
    have h := congrFun hnormal 0
    rw [Matrix.mul_assoc X'ᵀ E X', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hEV,
      Matrix.mulVec_add, Matrix.mulVec_smul] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hX'T0] at h
    exact h
  have ha_eq : a * (x ⬝ᵥ (Q₀ *ᵥ x)) = x ⬝ᵥ (R₀ *ᵥ x) := by
    rw [hβ, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at htop_eq
    simp only [Q₀, R₀, Matrix.sub_mulVec, dotProduct_sub, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    linarith
  exact ⟨hnorm, hβ, ha_eq⟩

end BiasAlgebraAndBounds

/-! ### 2. Column-0 convergence and Lemma B.1 (`\label{lem:bias}`) -/

section BiasConvergence

private noncomputable def colSwapPermMat {d : ℕ} (j₀ j : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i₁ i₂ ↦ if i₁ = Equiv.swap j₀ j i₂ then 1 else 0

private lemma colSwapPermMat_orth {d : ℕ} (j₀ j : Fin d) :
    (colSwapPermMat j₀ j)ᵀ * colSwapPermMat j₀ j = 1 ∧
      colSwapPermMat j₀ j * (colSwapPermMat j₀ j)ᵀ = 1 := by
  set R := colSwapPermMat j₀ j
  have hRtR : Rᵀ * R = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (Equiv.swap j₀ j a)
      (fun _ _ hi ↦ by simp [R, colSwapPermMat, hi])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hab : a = b <;> simp [R, colSwapPermMat, hab]
  exact ⟨hRtR, mul_eq_one_comm.mp hRtR⟩

private lemma colSwapPermMat_mul_col {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) (j₀ j : Fin d) :
    (M * colSwapPermMat j₀ j)ᵀ j₀ = Mᵀ j := by
  ext i; simp only [Matrix.transpose_apply, Matrix.mul_apply, colSwapPermMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (Equiv.swap j₀ j j₀)
    (fun _ _ hi ↦ by rw [ite_eq_right hi, mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma identDistrib_indicator_of_right_orthogonal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} {c₀ : ℝ} {Z : Ω → Matrix (Fin n) (Fin d) ℝ}
    (hZ : HasLaw Z (stdGaussianMatrix n d) P) {R : Matrix (Fin d) (Fin d) ℝ} (hRtR : Rᵀ * R = 1)
    {φb φ₀ : Matrix (Fin n) (Fin d) ℝ → ℝ} (hφ₀_meas : Measurable φ₀)
    (hconj : ∀ M ∈ wishartFloorSet n d c₀, φb M = φ₀ (M * R)) {Yb Y₀ : Ω → ℝ}
    (hYb_ae : Yb =ᵐ[P] fun ω ↦ φb (Z ω)) (hY₀_ae : Y₀ =ᵐ[P] fun ω ↦ φ₀ (Z ω)) :
    let Zm := hZ.aemeasurable.mk Z; let G := Zm ⁻¹' wishartFloorSet n d c₀
    IdentDistrib (G.indicator Yb) (G.indicator Y₀) P P := by
  intro Zm G; have hZm_m := hZ.aemeasurable.measurable_mk; have hZm_ae := hZ.aemeasurable.ae_eq_mk
  have hZm_law := hZ.congr hZm_ae.symm
  let ψ₀ : Matrix (Fin n) (Fin d) ℝ → ℝ := (wishartFloorSet n d c₀).indicator φ₀
  have hψ₀_m := hφ₀_meas.indicator (measurableSet_wishartFloorSet n d c₀)
  have hae_b : G.indicator Yb =ᵐ[P] fun ω ↦ ψ₀ (Zm ω * R) := by
    filter_upwards [hYb_ae, hZm_ae] with ω hYb hZm
    by_cases hG : ω ∈ G
    · have hG' : Zm ω * R ∈ wishartFloorSet n d c₀ :=
        (mul_right_mem_wishartFloorSet_iff hRtR (Zm ω)).mpr hG
      dsimp only [ψ₀]; rw [Set.indicator_of_mem hG, Set.indicator_of_mem hG', hYb, hZm, hconj _ hG]
    · have hG' : Zm ω * R ∉ wishartFloorSet n d c₀ := by
        rwa [mul_right_mem_wishartFloorSet_iff hRtR (Zm ω)]
      dsimp only [ψ₀]; rw [Set.indicator_of_notMem hG, Set.indicator_of_notMem hG']
  have hae_0 : G.indicator Y₀ =ᵐ[P] fun ω ↦ ψ₀ (Zm ω) := by
    filter_upwards [hY₀_ae, hZm_ae] with ω hY₀ hZm
    by_cases hG : ω ∈ G
    · dsimp only [ψ₀]
      rw [Set.indicator_of_mem hG, Set.indicator_of_mem (hG : Zm ω ∈ _), hY₀, hZm]
    · dsimp only [ψ₀]; rw [Set.indicator_of_notMem hG, Set.indicator_of_notMem (hG : Zm ω ∉ _)]
  exact (IdentDistrib.of_ae_eq (hψ₀_m.comp ((continuous_id.matrix_mul
    continuous_const).measurable.comp hZm_m)).aemeasurable hae_b.symm).symm.trans
    ((((hasLaw_mul_right_orthogonal_stdGaussianMatrix hZm_law hRtR).identDistrib hZm_law).comp
      hψ₀_m).trans (IdentDistrib.of_ae_eq (hψ₀_m.comp hZm_m).aemeasurable hae_0.symm))

private lemma interpGainMatrix_mul_right_orth {m n d₁ d₂ k : ℕ} (B : Fin m → Finset (Fin n))
    (ρ : ℝ) (M : Matrix (Fin n) (Fin d₁) ℝ) (R : Matrix (Fin d₁) (Fin d₂) ℝ)
    (hRtR : Rᵀ * R = 1) (hRRt : R * Rᵀ = 1)
    (hDet : IsUnit (Mᵀ * interpWeightMatrix B k ρ * M).det) :
    interpGainMatrix B k ρ (M * R) = Rᵀ * interpGainMatrix B k ρ M := by
  set E := interpWeightMatrix B k ρ; set A := Mᵀ * E * M
  have hAR : (M * R)ᵀ * E * (M * R) = Rᵀ * A * R := by
    simp only [A, Matrix.transpose_mul, Matrix.mul_assoc]
  have hinv : (Rᵀ * A * R)⁻¹ = Rᵀ * A⁻¹ * R := Matrix.inv_eq_right_inv <| by
    calc (Rᵀ * A * R) * (Rᵀ * A⁻¹ * R)
        = Rᵀ * A * (R * Rᵀ) * A⁻¹ * R := by simp only [Matrix.mul_assoc]
      _ = Rᵀ * (A * A⁻¹) * R := by rw [hRRt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hDet, Matrix.mul_one, hRtR]
  rw [interpGainMatrix_def, hAR, hinv, interpGainMatrix_def]
  calc (Rᵀ * A⁻¹ * R) * (M * R)ᵀ = Rᵀ * A⁻¹ * (R * Rᵀ) * Mᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Rᵀ * (A⁻¹ * Mᵀ) := by rw [hRRt, Matrix.mul_one, Matrix.mul_assoc]

private lemma norm_sq_col0_right_orth_eq {m n d₁ d₂ k : ℕ} (B : Fin m → Finset (Fin n)) (ρ : ℝ)
    (M : Matrix (Fin n) (Fin d₁) ℝ) (R : Matrix (Fin d₁) (Fin d₂) ℝ)
    (hRtR : Rᵀ * R = 1) (hRRt : R * Rᵀ = 1)
    (hDet : IsUnit (Mᵀ * interpWeightMatrix B k ρ * M).det) (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 ((interpGainMatrix B k ρ (M * R) * interpLambdaMatrix B k ρ) *ᵥ x)‖ ^ 2 =
      ‖WithLp.toLp 2 ((interpGainMatrix B k ρ M * interpLambdaMatrix B k ρ) *ᵥ x)‖ ^ 2 := by
  rw [interpGainMatrix_mul_right_orth B ρ M R hRtR hRRt hDet, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, norm_toLp_sq_eq_dot, norm_toLp_sq_eq_dot]
  set v := (interpGainMatrix B k ρ M * interpLambdaMatrix B k ρ) *ᵥ x
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, hRRt, Matrix.one_mulVec]

private lemma splitCols_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d' : ℕ} {d : ℕ} (h1d : 1 + d' = d)
    {Xm : Ω → Matrix (Fin n) (Fin d) ℝ} (hXm_m : Measurable Xm)
    (hXm_law : HasLaw Xm (stdGaussianMatrix n d) P) :
    let e := finCongr h1d
    let Pcol : Matrix (Fin d) (Fin (1 + d')) ℝ := Matrix.of fun i j ↦ if i = e j then 1 else 0
    let X' : Ω → Matrix (Fin n) (Fin (1 + d')) ℝ := fun ω ↦ Xm ω * Pcol
    let x : Ω → Fin n → ℝ := fun ω i ↦ Xm ω i ⟨0, by omega⟩
    let X₀ : Ω → Matrix (Fin n) (Fin d') ℝ := fun ω ↦ (X' ω).submatrix id (Fin.natAdd 1)
    Pcolᵀ * Pcol = 1 ∧ Pcol * Pcolᵀ = 1 ∧
      (∀ ω i, X' ω i 0 = x ω i) ∧ (∀ ω i j, X' ω i (Fin.natAdd 1 j) = X₀ ω i j) ∧
      Measurable x ∧ Measurable X₀ ∧
      HasLaw (fun ω ↦ Matrix.of fun (_ : Fin 1) j ↦ x ω j) (stdGaussianMatrix 1 n) P ∧
      HasLaw X₀ (stdGaussianMatrix n d') P ∧ IndepFun X₀ x P := by
  intro e Pcol X' x X₀
  have hPtP : Pcolᵀ * Pcol = 1 := by
    ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e j₂)
      (fun _ _ hi ↦ by simp only [Pcol, Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦
        absurd h hi, mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases h : j₁ = j₂ <;> simp [Pcol, h, eq_comm]
  have hPPt : Pcol * Pcolᵀ = 1 := by
    ext i₁ i₂; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e.symm i₂)
      (fun k _ hj ↦ by
        simp only [Pcol, Matrix.transpose_apply, Matrix.of_apply]
        rw [ite_eq_right
          (fun h : i₂ = e k ↦ hj ((congrArg e.symm h).trans (e.symm_apply_apply k)).symm),
          mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases h : i₁ = i₂ <;> simp [Pcol, h, e.apply_symm_apply]
  have hX'_col : ∀ ω i, X' ω i 0 = x ω i := fun ω i ↦ by
    simp only [X', Matrix.mul_apply, Pcol, Matrix.of_apply]
    rw [Finset.sum_eq_single (e 0) (fun _ _ hi ↦ by rw [ite_eq_right hi, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have he0 : e 0 = ⟨0, by omega⟩ := Fin.ext rfl
    simp [he0, x]
  have hX'_sub : ∀ ω i j, X' ω i (Fin.natAdd 1 j) = X₀ ω i j := fun _ _ _ ↦ rfl
  have hx_m : Measurable x := by
    dsimp only [x]
    exact measurable_pi_iff.mpr fun i ↦
      (Matrix.measurable_apply (i := i) (j := (⟨0, by omega⟩ : Fin d))).comp hXm_m
  have hX'_m : Measurable X' := (continuous_id.matrix_mul continuous_const).measurable.comp hXm_m
  have hX₀_m : Measurable X₀ := measurable_matrix_of_eval fun i j ↦
    (Matrix.measurable_apply (i := i) (j := Fin.natAdd 1 j)).comp hX'_m
  have hXt_law : HasLaw (fun ω ↦ (X' ω)ᵀ) (stdGaussianMatrix (1 + d') n) P := by
    have hT : HasLaw (fun ω ↦ (Xm ω)ᵀ) (stdGaussianMatrix d n) P :=
      ⟨((Continuous.matrix_transpose continuous_id).measurable.comp hXm_m).aemeasurable, by
        have ht : Measurable (Matrix.transpose : Matrix (Fin n) (Fin d) ℝ → _) :=
          (Continuous.matrix_transpose continuous_id).measurable
        change Measure.map (Matrix.transpose ∘ Xm) P = stdGaussianMatrix d n
        rw [← Measure.map_map ht hXm_m,
          hXm_law.map_eq, TauCeti.Probability.map_transpose_stdGaussianMatrix]⟩
    simpa [X', Matrix.transpose_mul] using hasLaw_mul_orthogonal_stdGaussianMatrix hT hPtP
  have hXt_m : Measurable (fun ω ↦ (X' ω)ᵀ) :=
    (Continuous.matrix_transpose continuous_id).measurable.comp hX'_m
  have hTop_law : HasLaw (fun ω ↦ (X' ω)ᵀ.submatrix (Fin.castAdd d') id)
      (stdGaussianMatrix 1 n) P :=
    (measurePreserving_fst.comp
      (TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix 1 d' n)).fun_comp_hasLaw
      hXt_law
  have hx_mat : (fun ω ↦ Matrix.of fun (_ : Fin 1) j ↦ x ω j) =
      fun ω ↦ (X' ω)ᵀ.submatrix (Fin.castAdd d') id := by
    ext ω i j; rw [Fin.eq_zero i]
    simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
    have hca : (Fin.castAdd d' 0 : Fin (1 + d')) = 0 := Fin.ext rfl
    rw [hca, hX'_col]
  have hBot_law : HasLaw (fun ω ↦ (X' ω)ᵀ.submatrix (Fin.natAdd 1) id)
      (stdGaussianMatrix d' n) P :=
    (measurePreserving_snd.comp
      (TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix 1 d' n)).fun_comp_hasLaw
      hXt_law
  have hX₀_law : HasLaw X₀ (stdGaussianMatrix n d') P := by
    have h1 : X₀ = fun ω ↦ ((X' ω)ᵀ.submatrix (Fin.natAdd 1) id)ᵀ := by ext ω i j; rfl
    rw [h1]
    have hbot_m : Measurable fun ω ↦ (X' ω)ᵀ.submatrix (Fin.natAdd 1) id :=
      measurable_matrix_of_eval fun i j ↦
        (Matrix.measurable_apply (i := Fin.natAdd 1 i) (j := j)).comp hXt_m
    refine ⟨((Continuous.matrix_transpose continuous_id).measurable.comp hbot_m).aemeasurable, ?_⟩
    have ht : Measurable (Matrix.transpose : Matrix (Fin d') (Fin n) ℝ → _) :=
      (Continuous.matrix_transpose continuous_id).measurable
    change Measure.map (Matrix.transpose ∘ fun ω ↦ (X' ω)ᵀ.submatrix (Fin.natAdd 1) id) P =
      stdGaussianMatrix n d'
    rw [← Measure.map_map ht hbot_m,
      hBot_law.map_eq, TauCeti.Probability.map_transpose_stdGaussianMatrix]
  have hInd_raw := indepFun_comp_law hXt_m hXt_law.map_eq
    (measurable_matrix_of_eval fun i j ↦ Matrix.measurable_apply (i := Fin.natAdd 1 i) (j := j))
    (measurable_matrix_of_eval fun i j ↦ Matrix.measurable_apply (i := Fin.castAdd d' i) (j := j))
    (TauCeti.Probability.indepFun_splitRows_stdGaussianMatrix 1 d' n).symm
  have hInd : IndepFun X₀ x P := by
    let f₁ : Matrix (Fin d') (Fin n) ℝ → Matrix (Fin n) (Fin d') ℝ := Matrix.transpose
    let f₂ : Matrix (Fin 1) (Fin n) ℝ → Fin n → ℝ := fun M j ↦ M 0 j
    have hf₁ : Measurable f₁ := (Continuous.matrix_transpose continuous_id).measurable
    have hf₂ : Measurable f₂ := measurable_pi_iff.mpr fun j ↦ Matrix.measurable_apply
    have hcomp := hInd_raw.comp hf₁ hf₂
    have hf1_eq : (f₁ ∘ (fun M : Matrix (Fin (1 + d')) (Fin n) ℝ ↦
        fun i j ↦ M (Fin.natAdd 1 i) j) ∘ fun ω ↦ (X' ω)ᵀ) = X₀ := by
      ext ω i j; rfl
    have hf2_eq : (f₂ ∘ (fun M : Matrix (Fin (1 + d')) (Fin n) ℝ ↦
        fun i j ↦ M (Fin.castAdd d' i) j) ∘ fun ω ↦ (X' ω)ᵀ) = x := by
      ext ω i
      change (X' ω)ᵀ (Fin.castAdd d' 0) i = x ω i
      have hca : (Fin.castAdd d' 0 : Fin (1 + d')) = 0 := Fin.ext rfl
      rw [Matrix.transpose_apply, hca, hX'_col]
    rwa [hf1_eq, hf2_eq] at hcomp
  exact ⟨hPtP, hPPt, hX'_col, hX'_sub, hx_m, hX₀_m, hx_mat ▸ hTop_law, hX₀_law, hInd⟩

private lemma tendstoInMeasure_of_abs_le_goodEvent_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {G : ℕ → Set Ω}
    (hG : Tendsto (fun r ↦ P (G r)ᶜ) atTop (𝓝 0)) {f g : ℕ → Ω → ℝ}
    (hg : TendstoInMeasure P g atTop (fun _ ↦ (0 : ℝ)))
    (hle : ∀ r, ∀ᵐ ω ∂P, ω ∈ G r → |f r ω| ≤ g r ω) :
    TendstoInMeasure P f atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hg ⊢; intro ε hε
  have hG_real : Tendsto (fun r ↦ P.real (G r)ᶜ) atTop (𝓝 0) := by
    simpa [measureReal_def, ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top P _)] using hG
  have hg' : Tendsto (fun r ↦ P.real {ω | ε ≤ |g r ω|}) atTop (𝓝 0) := by
    simpa only [sub_zero, Real.norm_eq_abs] using hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hg'.add hG_real) (fun _ ↦ measureReal_nonneg) fun r ↦ ?_
  have hN : P {ω | ω ∈ G r ∧ ¬ (|f r ω| ≤ g r ω)} = 0 :=
    measure_mono_null (fun _ hω ↦ not_imp.mpr hω) (ae_iff.mp (hle r))
  have h1 : P.real ({ω | ε ≤ |g r ω|} ∪ (G r)ᶜ) ≤
      P.real {ω | ε ≤ |g r ω|} + P.real (G r)ᶜ := measureReal_union_le _ _
  have h2 : P.real {ω | ω ∈ G r ∧ ¬ (|f r ω| ≤ g r ω)} = 0 := by
    rw [measureReal_def, hN, ENNReal.toReal_zero]
  have h3 : P.real {ω | ε ≤ |f r ω|} ≤ P.real (({ω | ε ≤ |g r ω|} ∪ (G r)ᶜ) ∪
      {ω | ω ∈ G r ∧ ¬ (|f r ω| ≤ g r ω)}) := measureReal_mono fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω
    by_cases hmem : ω ∈ G r
    · by_cases hbd : |f r ω| ≤ g r ω
      · left; left; simp only [Set.mem_ofPred_eq]
        exact (hω.trans hbd).trans (le_abs_self _)
      · right; exact ⟨hmem, hbd⟩
    · left; right; exact hmem
  have h0 : P.real {ω | ε ≤ ‖f r ω - 0‖} = P.real {ω | ε ≤ |f r ω|} := by
    simp only [sub_zero, Real.norm_eq_abs]
  rw [h0]
  exact h3.trans ((measureReal_union_le _ _).trans (by linarith))

private lemma measurable_matrix_mul {Ω : Type*} [MeasurableSpace Ω] {p q r : ℕ}
    {A : Ω → Matrix (Fin p) (Fin q) ℝ} {B : Ω → Matrix (Fin q) (Fin r) ℝ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun ω ↦ A ω * B ω) :=
  measurable_matrix_of_eval fun i j ↦ Finset.measurable_sum Finset.univ fun k _ ↦
    ((Matrix.measurable_apply (i := i) (j := k)).comp hA).mul
      ((Matrix.measurable_apply (i := k) (j := j)).comp hB)

private lemma measurable_matrix_sub {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {A B : Ω → Matrix (Fin p) (Fin q) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω - B ω) :=
  measurable_matrix_of_eval fun i j ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hA).sub
      ((Matrix.measurable_apply (i := i) (j := j)).comp hB)

private lemma lemma_bias_col0_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hk : 1 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hψ : 1 < ψ)
    (hd2 : ∀ r, 2 ≤ d r) (hd_top : Tendsto d atTop atTop) (hn_pos : ∀ r, 0 < n r)
    (hrat : Tendsto (fun r ↦ (n r : ℝ) / (d r : ℝ)) atTop (𝓝 ψ))
    (hB : ∀ r, IsBagPartition (B r) k) (hX : ∀ r, HasLaw (X r) (stdGaussianMatrix (n r) (d r)) P) :
    TendstoInMeasure P
      (fun r ω ↦ ‖WithLp.toLp 2 ((interpGainMatrix (B r) k ρ (X r ω) *
          interpLambdaMatrix (B r) k ρ * X r ω) *ᵥ
        (Pi.single ⟨0, Nat.zero_lt_of_lt (hd2 r)⟩ (1 : ℝ)))‖ ^ 2)
      atTop (fun _ ↦ asymptoticBiasFormula ψ k (biasFixedPoint ψ k ρ)) := by
  have hk0 : 0 < k := Nat.zero_lt_of_lt hk
  have hd_pos : ∀ r, 0 < d r := fun r ↦ Nat.zero_lt_of_lt (hd2 r)
  let d' : ℕ → ℕ := fun r ↦ d r - 1
  have h1d : ∀ r, 1 + d' r = d r := fun r ↦ Nat.add_sub_of_le (le_trans one_le_two (hd2 r))
  have hd'_pos : ∀ r, 0 < d' r := fun r ↦ Nat.sub_pos_of_lt (hd2 r)
  have hd'_top : Tendsto d' atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hd_top (b + 1)
      exact ⟨N, fun r hr ↦ Nat.le_sub_of_add_le (hN r hr)⟩
  have hrat' : Tendsto (fun r ↦ (n r : ℝ) / (d' r : ℝ)) atTop (𝓝 ψ) := by
    have hinv : Tendsto (fun r ↦ (d r : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hd_top)
    have hden : Tendsto (fun r ↦ 1 - (d r : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    refine (by simpa [Pi.div_def] using hrat.div hden one_ne_zero :
        Tendsto (fun r ↦ ((n r : ℝ) / (d r : ℝ)) / (1 - (d r : ℝ)⁻¹)) atTop (𝓝 ψ)).congr
      fun r ↦ ?_
    have hd_r : (d r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hd_pos r)).ne'
    have hd'_r : (d' r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hd'_pos r)).ne'
    dsimp only [d']; rw [Nat.cast_sub (le_trans one_le_two (hd2 r)), Nat.cast_one]
    field_simp [hd_r, hd'_r]
  let Xm : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ := fun r ↦ (hX r).aemeasurable.mk (X r)
  have hXm_m := fun r ↦ (hX r).aemeasurable.measurable_mk
  have hXm_ae := fun r ↦ (hX r).aemeasurable.ae_eq_mk
  have hXm_law := fun r ↦ (hX r).congr (hXm_ae r).symm
  let e := fun r ↦ finCongr (h1d r)
  let Pcol : ∀ r, Matrix (Fin (d r)) (Fin (1 + d' r)) ℝ :=
    fun r ↦ Matrix.of fun i j ↦ if i = e r j then 1 else 0
  let X' : ∀ r, Ω → Matrix (Fin (n r)) (Fin (1 + d' r)) ℝ := fun r ω ↦ Xm r ω * Pcol r
  let x : ∀ r, Ω → Fin (n r) → ℝ := fun r ω i ↦ Xm r ω i ⟨0, hd_pos r⟩
  let X₀ : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d' r)) ℝ :=
    fun r ω ↦ (X' r ω).submatrix id (Fin.natAdd 1)
  have hS := fun r ↦ splitCols_measurable (h1d r) (hXm_m r) (hXm_law r)
  obtain ⟨cF, G_full, hcF, _, hGF_lim, _, hGF_on, _⟩ :=
    exists_wishart_quadratic_floor hd_pos hd_top hψ hrat hXm_law
  obtain ⟨c₀, G₀, hc₀, hG₀_m, hG₀_lim, _, hG₀_on, hG₀_ae⟩ :=
    exists_wishart_quadratic_floor hd'_pos hd'_top hψ hrat' (fun r ↦ (hS r).2.2.2.2.2.2.2.1)
  let F₀ : ℕ → Set Ω := fun r ↦ X₀ r ⁻¹' wishartFloorSet (n r) (d' r) c₀
  have hF₀_lim : Tendsto (fun r ↦ P (F₀ r)ᶜ) atTop (𝓝 0) := hG₀_lim.congr fun r ↦
    measure_congr ((hG₀_ae r).mono fun _ h ↦ not_congr h)
  let E := fun r ↦ interpWeightMatrix (B r) k ρ
  let Λ := fun r ↦ interpLambdaMatrix (B r) k ρ
  let A₀ := fun r ω ↦ (X₀ r ω)ᵀ * E r * X₀ r ω
  let M₀ := fun r ω ↦ interpGainMatrix (B r) k ρ (X₀ r ω)
  let Q₀ := fun r ω ↦ E r - E r * X₀ r ω * M₀ r ω * E r
  let R₀ := fun r ω ↦ Λ r - E r * X₀ r ω * M₀ r ω * Λ r
  set αs := biasFixedPoint ψ k ρ; set u := varFixedPointU ψ k ρ; set v := varFixedPointV ψ k ρ
  have hαs_spec := biasFixedPoint_spec hk hρ0 hψ
  have hαs0 : 0 < αs := biasFixedPoint_pos hk hρ0 hψ
  have hαs1 : αs < 1 := biasFixedPoint_lt_one hk hρ0 hψ
  have hvu_spec := varFixedPoint_spec hk0 (Or.inl ⟨hρ0, hψ⟩)
  have hu_pos : 0 < u := varFixedPointU_pos hk0 (Or.inl ⟨hρ0, hψ⟩)
  have hv_pos : 0 < v := varFixedPointV_pos hk0 (Or.inl ⟨hρ0, hψ⟩)
  let Kmat := fun r ↦ Λ r - αs • E r
  let C₀ := fun r ω ↦ Kmat r * (M₀ r ω)ᵀ * M₀ r ω * Kmat r
  have hMat_m : ∀ r, Measurable (fun M : Matrix (Fin (n r)) (Fin (d' r)) ℝ ↦
      interpGainMatrix (B r) k ρ M) := fun r ↦ by
    simp_rw [interpGainMatrix_def]
    exact measurable_matrix_mul
      (TauCeti.measurable_matrix_inv.comp
        (measurable_matrix_mul
          (measurable_matrix_mul
            (Continuous.matrix_transpose continuous_id).measurable measurable_const)
          measurable_id))
      (Continuous.matrix_transpose continuous_id).measurable
  have hQuad_gen :
      ∀ (Mmat : ∀ r, Matrix (Fin (n r)) (Fin (d' r)) ℝ → Matrix (Fin (n r)) (Fin (n r)) ℝ),
      (∀ r, Measurable (Mmat r)) →
      (∀ r M, M ∈ wishartFloorSet (n r) (d' r) c₀ →
        ((Mmat r M)ᵀ * Mmat r M).trace ≤ 4 * (n r : ℝ)) →
      TendstoInMeasure P (fun r ω ↦ (d' r : ℝ)⁻¹ * (x r ω ⬝ᵥ (Mmat r (X₀ r ω) *ᵥ x r ω) -
        (Mmat r (X₀ r ω)).trace)) atTop (fun _ ↦ (0 : ℝ)) := by
    intro Mmat hMm hbd
    let φ : ∀ r, Matrix (Fin (n r)) (Fin (d' r)) ℝ → Matrix (Fin (n r)) (Fin (n r)) ℝ :=
      fun r ↦ (wishartFloorSet (n r) (d' r) c₀).indicator fun M ↦ (d' r : ℝ)⁻¹ • Mmat r M
    let C : ℕ → ℝ := fun r ↦ 4 * (n r : ℝ) / (d' r : ℝ) ^ 2
    have hC_lim : Tendsto C atTop (𝓝 0) := by
      have h1 := ((hrat'.const_mul 4).mul (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp hd'_top)))
      rw [mul_zero] at h1; exact h1.congr fun r ↦ by
        dsimp only [C, Function.comp_apply]; ring
    have hFrob : ∀ r, ∀ᵐ ω ∂P, ((φ r (X₀ r ω))ᵀ * φ r (X₀ r ω)).trace ≤ C r := fun r ↦
      ae_of_all P fun ω ↦ by
        by_cases hmem : X₀ r ω ∈ wishartFloorSet (n r) (d' r) c₀
        · dsimp only [φ, C]; rw [Set.indicator_of_mem hmem, Matrix.transpose_smul,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, ← sq]
          exact (mul_le_mul_of_nonneg_left (hbd r (X₀ r ω) hmem) (sq_nonneg _)).trans_eq (by ring)
        · dsimp only [φ, C]; rw [Set.indicator_of_notMem hmem, Matrix.transpose_zero,
            Matrix.mul_zero, Matrix.trace_zero]; positivity
    have hφ_m : ∀ r, Measurable (φ r) := fun r ↦
      ((hMm r).const_smul (d' r : ℝ)⁻¹).indicator (measurableSet_wishartFloorSet (n r) (d' r) c₀)
    have hconc := tendstoInMeasure_dotProduct_mulVec_sub_trace (fun r ↦ by dsimp [C]; positivity)
      hC_lim (fun r ↦ (hS r).2.2.2.2.2.2.1)
      (fun r ↦ ((hφ_m r).comp (hS r).2.2.2.2.2.1).aemeasurable)
      (fun r ↦ (hS r).2.2.2.2.2.2.2.2.comp (hφ_m r) measurable_id) hFrob
    refine tendstoInMeasure_of_eqOn_goodEvent_ae hF₀_lim hconc fun r ↦ ae_of_all P fun ω hω ↦ ?_
    have hmem : X₀ r ω ∈ wishartFloorSet (n r) (d' r) c₀ := hω
    dsimp only [Function.comp_apply, φ]
    rw [Set.indicator_of_mem hmem, Matrix.smul_mulVec, dotProduct_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hQ_conc := hQuad_gen
    (fun r M ↦ E r - E r * M * interpGainMatrix (B r) k ρ M * E r)
    (fun r ↦ measurable_matrix_sub measurable_const (measurable_matrix_mul
      (measurable_matrix_mul (measurable_matrix_mul measurable_const measurable_id) (hMat_m r))
      measurable_const))
    (fun r M hM ↦ by
      have hpd := (posDef_quadWeight_of_quadFloor (hB r) hk0 hρ0 hρ1
        (mul_pos hc₀ (Nat.cast_pos.mpr (hd'_pos r)))
        (fun v ↦ by simpa [mul_assoc] using (mem_wishartFloorSet_iff.mp hM).2 v)).1
      exact (schurQ_schurR_trace_frob_le (hB r) hk0 hρ0 hρ1 hpd).1)
  have hR_conc := hQuad_gen
    (fun r M ↦ Λ r - E r * M * interpGainMatrix (B r) k ρ M * Λ r)
    (fun r ↦ measurable_matrix_sub measurable_const (measurable_matrix_mul
      (measurable_matrix_mul (measurable_matrix_mul measurable_const measurable_id) (hMat_m r))
      measurable_const))
    (fun r M hM ↦ by
      have hpd := (posDef_quadWeight_of_quadFloor (hB r) hk0 hρ0 hρ1
        (mul_pos hc₀ (Nat.cast_pos.mpr (hd'_pos r)))
        (fun v ↦ by simpa [mul_assoc] using (mem_wishartFloorSet_iff.mp hM).2 v)).1
      exact (schurQ_schurR_trace_frob_le (hB r) hk0 hρ0 hρ1 hpd).2)
  have hQ_lim : TendstoInMeasure P (fun r ω ↦ (d' r : ℝ)⁻¹ * (x r ω ⬝ᵥ (Q₀ r ω *ᵥ x r ω)))
      atTop (fun _ ↦ u) := by
    have hsum := tendstoInMeasure_add hQ_conc (tendstoInMeasure_div_trace_schurQ hk0 hρ0 hρ1 hψ
      hd'_pos hd'_top hn_pos hrat' hB (fun r ↦ (hS r).2.2.2.2.2.2.2.1))
    rw [zero_add] at hsum; exact hsum.congr_left fun r ↦ ae_of_all P fun ω ↦ by
      dsimp only [Q₀, M₀, E, X₀, X', Pcol, e]
      simp only [interpGainMatrix_def, Matrix.mul_assoc, mul_sub]; ring
  have hR_lim : TendstoInMeasure P (fun r ω ↦ (d' r : ℝ)⁻¹ * (x r ω ⬝ᵥ (R₀ r ω *ᵥ x r ω)))
      atTop (fun _ ↦ αs * u) := by
    have hsum := tendstoInMeasure_add hR_conc (tendstoInMeasure_div_trace_schurR_of_one_lt hk hρ0
      hρ1 hψ hd'_pos hd'_top hn_pos hrat' hB (fun r ↦ (hS r).2.2.2.2.2.2.2.1))
    rw [zero_add] at hsum; exact hsum.congr_left fun r ↦ ae_of_all P fun ω ↦ by
      dsimp only [R₀, M₀, E, Λ, X₀, X', Pcol, e]
      simp only [interpGainMatrix_def, Matrix.mul_assoc, mul_sub]; ring
  let μ := fun r ↦ ρ * (c₀ * (d' r : ℝ))
  let Cmat : ∀ r, Matrix (Fin (n r)) (Fin (d' r)) ℝ → Matrix (Fin (n r)) (Fin (n r)) ℝ :=
    fun r M ↦ Kmat r * (interpGainMatrix (B r) k ρ M)ᵀ * interpGainMatrix (B r) k ρ M * Kmat r
  have hCmat_m : ∀ r, Measurable (Cmat r) := fun r ↦
    measurable_matrix_mul
      (measurable_matrix_mul
        (measurable_matrix_mul measurable_const
          ((Continuous.matrix_transpose continuous_id).measurable.comp (hMat_m r)))
        (hMat_m r))
      measurable_const
  let φC : ∀ r, Matrix (Fin (n r)) (Fin (d' r)) ℝ → Matrix (Fin (n r)) (Fin (n r)) ℝ :=
    fun r ↦ (wishartFloorSet (n r) (d' r) c₀).indicator (Cmat r)
  have hφC_m : ∀ r, Measurable (φC r) := fun r ↦
    (hCmat_m r).indicator (measurableSet_wishartFloorSet (n r) (d' r) c₀)
  have hC_lim_bound : Tendsto (fun r ↦ (n r : ℝ) / (ρ ^ 4 * (c₀ * (d' r : ℝ)) ^ 2)) atTop (𝓝 0) :=
    by
      have h1 := ((hrat'.const_mul (ρ ^ 4 * c₀ ^ 2)⁻¹).mul (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp hd'_top)))
      rw [mul_zero] at h1; exact h1.congr fun r ↦ by
        dsimp only [Function.comp_apply]; field_simp
  have hC_conc : TendstoInMeasure P
      (fun r ω ↦ x r ω ⬝ᵥ (C₀ r ω *ᵥ x r ω) - (C₀ r ω).trace) atTop (fun _ ↦ (0 : ℝ)) := by
    have hFrob : ∀ r, ∀ᵐ ω ∂P, ((φC r (X₀ r ω))ᵀ * φC r (X₀ r ω)).trace ≤
        (n r : ℝ) / (ρ ^ 4 * (c₀ * (d' r : ℝ)) ^ 2) := fun r ↦ ae_of_all P fun ω ↦ by
      by_cases hmem : X₀ r ω ∈ wishartFloorSet (n r) (d' r) c₀
      · dsimp only [φC]; rw [Set.indicator_of_mem hmem]
        exact (gain_norm_sq_le_and_biasC_bounds (hB r) hk0 hρ0 hρ1
          (mul_pos hc₀ (Nat.cast_pos.mpr (hd'_pos r))) hαs0.le hαs1.le
          (fun v ↦ by simpa [mul_assoc] using (mem_wishartFloorSet_iff.mp hmem).2 v)).2.2.1
      · dsimp only [φC]; rw [Set.indicator_of_notMem hmem, Matrix.transpose_zero,
          Matrix.mul_zero, Matrix.trace_zero]; positivity
    have hconc := tendstoInMeasure_dotProduct_mulVec_sub_trace (fun r ↦ by positivity) hC_lim_bound
      (fun r ↦ (hS r).2.2.2.2.2.2.1) (fun r ↦ ((hφC_m r).comp (hS r).2.2.2.2.2.1).aemeasurable)
      (fun r ↦ (hS r).2.2.2.2.2.2.2.2.comp (hφC_m r) measurable_id) hFrob
    refine tendstoInMeasure_of_eqOn_goodEvent_ae hF₀_lim hconc fun r ↦ ae_of_all P fun ω hω ↦ ?_
    have hmem : X₀ r ω ∈ wishartFloorSet (n r) (d' r) c₀ := hω
    dsimp only [Function.comp_apply, φC, C₀, Cmat, M₀, x, X₀, X', Pcol, e]
    dsimp only [X₀, X', Pcol, e] at hmem
    rw [Set.indicator_of_mem hmem]
  have hCtr_lim : TendstoInMeasure P (fun r ω ↦ (C₀ r ω).trace) atTop
      (fun _ ↦ αs ^ 2 / v + ρ * (1 - αs) ^ 2 * (1 / u - 1 / v)) := by
    let θ₀' : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d' r)) :=
      fun r ↦ WithLp.toLp 2 (Pi.single ⟨0, hd'_pos r⟩ (1 : ℝ))
    have hθ' : Tendsto (fun r ↦ ‖θ₀' r‖) atTop (𝓝 1) :=
      tendsto_const_nhds.congr fun r ↦ by
        have hsq : ‖θ₀' r‖ ^ 2 = 1 := by
          dsimp only [θ₀']
          rw [norm_toLp_sq_eq_dot]
          simp [dotProduct, Pi.single_apply]
        nlinarith [norm_nonneg (θ₀' r)]
    have hEst := tendstoInMeasure_frobenius_interpEstimatorMatrix
      ((isProportionalAsymptoticRegime_iff d' n k ψ θ₀').mpr
        ⟨hk0, hψ, hd'_pos, hn_pos, hd'_top, hrat', hθ'⟩)
      hB (fun r ↦ (hS r).2.2.2.2.2.2.2.1) (Or.inl ⟨hρ0, hρ1⟩)
    have hAinv := tendstoInMeasure_trace_inv_quadWeight hk0 hρ0 hρ1 hψ hd'_pos hd'_top hn_pos hrat'
      hB (fun r ↦ (hS r).2.2.2.2.2.2.2.1)
    have hcomb := tendstoInMeasure_add (tendstoInMeasure_const_mul (αs ^ 2) hEst)
      (tendstoInMeasure_const_mul (ρ * (1 - αs) ^ 2) (tendstoInMeasure_sub hAinv hEst))
    rw [show αs ^ 2 * v⁻¹ + ρ * (1 - αs) ^ 2 * (u⁻¹ - v⁻¹) =
        αs ^ 2 / v + ρ * (1 - αs) ^ 2 * (1 / u - 1 / v) by simp [div_eq_mul_inv]] at hcomb
    refine tendstoInMeasure_of_eqOn_goodEvent_ae hF₀_lim hcomb fun r ↦ ae_of_all P fun ω hω ↦ ?_
    have htr := (gain_norm_sq_le_and_biasC_bounds (hB r) hk0 hρ0 hρ1
      (mul_pos hc₀ (Nat.cast_pos.mpr (hd'_pos r))) hαs0.le hαs1.le
      (fun v ↦ by simpa [mul_assoc] using (mem_wishartFloorSet_iff.mp hω).2 v)).2.2.2
    dsimp only [C₀, Kmat, M₀, E, Λ, X₀, X', Pcol, e, Xm] at htr ⊢
    exact htr
  have hβ1_lim : TendstoInMeasure P (fun r ω ↦ ‖WithLp.toLp 2 (M₀ r ω *ᵥ (Kmat r *ᵥ x r ω))‖ ^ 2)
      atTop (fun _ ↦ αs ^ 2 / v + ρ * (1 - αs) ^ 2 * (1 / u - 1 / v)) := by
    have hsum := tendstoInMeasure_add hC_conc hCtr_lim; rw [zero_add] at hsum
    refine hsum.congr_left fun r ↦ ae_of_all P fun ω ↦ ?_
    dsimp only [C₀]; rw [norm_toLp_sq_eq_dot, sub_add_cancel]
    have hKt : (Kmat r)ᵀ = Kmat r := by
      simp [Kmat, Λ, E, Matrix.transpose_sub, Matrix.transpose_smul,
        transpose_interpLambdaMatrix, transpose_interpWeightMatrix]
    rw [mulVec_dot_mulVec, mulVec_dot_eq (Kmat r), hKt]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hxnorm_lim : TendstoInMeasure P (fun r ω ↦ (d' r : ℝ)⁻¹ * (x r ω ⬝ᵥ x r ω))
      atTop (fun _ ↦ ψ) := by
    have hconc := tendstoInMeasure_dotProduct_mulVec_sub_trace
      (M := fun r _ ↦ (d' r : ℝ)⁻¹ • (1 : Matrix (Fin (n r)) (Fin (n r)) ℝ))
      (C := fun r ↦ (n r : ℝ) / (d' r : ℝ) ^ 2) (fun r ↦ by positivity)
      (by
        have h := (hrat'.mul (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp hd'_top)))
        rw [mul_zero] at h; exact h.congr fun r ↦ by
          dsimp only [Function.comp_apply]; ring)
      (fun r ↦ (hS r).2.2.2.2.2.2.1) (fun _ ↦ aemeasurable_const)
      (fun r ↦ indepFun_const_left _ _) (fun r ↦ ae_of_all P fun _ ↦ le_of_eq (by
        simp [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, div_eq_mul_inv]; ring))
    have hsum := tendstoInMeasure_add hconc (tendstoInMeasure_seq hrat')
    rw [zero_add] at hsum
    exact hsum.congr_left fun r ↦ ae_of_all P fun ω ↦ by
      dsimp only [x]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      rw [div_eq_mul_inv]; ring
  let G := fun r ↦ G_full r ∩ F₀ r
  have hG_lim : Tendsto (fun r ↦ P (G r)ᶜ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hGF_lim.add hF₀_lim) (fun _ ↦ bot_le) fun r ↦
      by rw [Set.compl_inter]; exact measure_union_le _ _
  let E_pos : ℕ → Set Ω := fun r ↦ {ω | 0 < (d' r : ℝ)⁻¹ * (x r ω ⬝ᵥ (Q₀ r ω *ᵥ x r ω))}
  have hE_pos_lim : Tendsto (fun r ↦ P (E_pos r)ᶜ) atTop (𝓝 0) := by
    have hball := (tendstoInMeasure_iff_measureReal_norm.mp hQ_lim) (u / 2) (half_pos hu_pos)
    rw [← ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top P _)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hball
      (fun _ ↦ ENNReal.toReal_nonneg) fun r ↦ ?_
    rw [← measureReal_def]
    exact measureReal_mono fun ω hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, E_pos] at hω
      rw [Set.mem_ofPred_eq, Real.norm_eq_abs]; exact (neg_le_abs _).trans' (by linarith)
  let G' : ℕ → Set Ω := fun r ↦ G r ∩ E_pos r
  have hG'_lim : Tendsto (fun r ↦ P (G' r)ᶜ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hG_lim.add hE_pos_lim) (fun _ ↦ bot_le) fun r ↦
      by rw [Set.compl_inter]; exact measure_union_le _ _
  let αVec : ∀ r, Ω → Fin (1 + d' r) → ℝ := fun r ω ↦
    (interpGainMatrix (B r) k ρ (X' r ω) * Λ r) *ᵥ x r ω
  let a : ∀ r, Ω → ℝ := fun r ω ↦ αVec r ω 0
  let β : ∀ r, Ω → Fin (d' r) → ℝ := fun r ω j ↦ αVec r ω (Fin.natAdd 1 j)
  have hBlk : ∀ r, ∀ ω ∈ G r, ‖WithLp.toLp 2 ((interpGainMatrix (B r) k ρ (Xm r ω) * Λ r) *ᵥ
        x r ω)‖ ^ 2 = (a r ω) ^ 2 + ‖WithLp.toLp 2 (β r ω)‖ ^ 2 ∧
      β r ω = M₀ r ω *ᵥ (Λ r *ᵥ x r ω) - a r ω • (M₀ r ω *ᵥ (E r *ᵥ x r ω)) ∧
      a r ω * (x r ω ⬝ᵥ (Q₀ r ω *ᵥ x r ω)) = x r ω ⬝ᵥ (R₀ r ω *ᵥ x r ω) := by
    intro r ω ⟨hGF, hF₀⟩
    have hfl_full : ∀ v : Fin (d r) → ℝ, cF * (d r : ℝ) * (v ⬝ᵥ v) ≤
        v ⬝ᵥ (((Xm r ω)ᵀ * Xm r ω) *ᵥ v) := fun v ↦ by simpa [mul_assoc] using (hGF_on r ω hGF).2 v
    have hpd_full := (posDef_quadWeight_of_quadFloor (hB r) hk0 hρ0 hρ1
      (mul_pos hcF (Nat.cast_pos.mpr (hd_pos r))) hfl_full).1
    have hdet_full : IsUnit ((Xm r ω)ᵀ * E r * Xm r ω).det :=
      isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hpd_full).ne'
    have hfl_rot : ∀ v : Fin (1 + d' r) → ℝ, cF * (d r : ℝ) * (v ⬝ᵥ v) ≤
        v ⬝ᵥ (((X' r ω)ᵀ * X' r ω) *ᵥ v) := fun v ↦ by
      have hvv : (Pcol r *ᵥ v) ⬝ᵥ (Pcol r *ᵥ v) = v ⬝ᵥ v := by
        rw [mulVec_dot_mulVec, (hS r).1, Matrix.one_mulVec]
      have hquad : (Pcol r *ᵥ v) ⬝ᵥ (((Xm r ω)ᵀ * Xm r ω) *ᵥ (Pcol r *ᵥ v)) =
          v ⬝ᵥ (((X' r ω)ᵀ * X' r ω) *ᵥ v) := by
        dsimp only [X']
        rw [mulVec_dot_eq (Pcol r) v _, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      have hle := (hGF_on r ω hGF).2 (Pcol r *ᵥ v)
      rw [hvv, hquad] at hle
      exact hle
    have hpd_rot := (posDef_quadWeight_of_quadFloor (hB r) hk0 hρ0 hρ1
      (mul_pos hcF (Nat.cast_pos.mpr (hd_pos r))) hfl_rot).1
    have hdet_rot : IsUnit ((X' r ω)ᵀ * E r * X' r ω).det :=
      isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hpd_rot).ne'
    have hpd₀ := (posDef_quadWeight_of_quadFloor (hB r) hk0 hρ0 hρ1
      (mul_pos hc₀ (Nat.cast_pos.mpr (hd'_pos r)))
      (fun v ↦ by simpa [mul_assoc] using (mem_wishartFloorSet_iff.mp hF₀).2 v)).1
    have hdet₀ : IsUnit ((X₀ r ω)ᵀ * E r * X₀ r ω).det :=
      isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hpd₀).ne'
    have hbm := block_normal_eq_bias ρ ((hS r).2.2.1 ω) ((hS r).2.2.2.1 ω) hdet_rot hdet₀
    have hnorm_eq := norm_sq_col0_right_orth_eq (B r) ρ (Xm r ω) (Pcol r) (hS r).1 (hS r).2.1
      hdet_full (x r ω)
    exact ⟨hnorm_eq.symm.trans hbm.1, hbm.2.1, hbm.2.2⟩
  have ha_lim : TendstoInMeasure P a atTop (fun _ ↦ αs) := by
    have hdiv := tendstoInMeasure_div hR_lim hQ_lim hu_pos.ne'
    rw [mul_div_cancel_right₀ αs hu_pos.ne'] at hdiv
    refine tendstoInMeasure_of_eqOn_goodEvent_ae hG'_lim hdiv
      fun r ↦ ae_of_all P fun ω ⟨hG_m, hE⟩ ↦ ?_
    have hEq := (hBlk r ω hG_m).2.2
    have hne : (d' r : ℝ)⁻¹ * (x r ω ⬝ᵥ (Q₀ r ω *ᵥ x r ω)) ≠ 0 := ne_of_gt hE
    have hdiv_eq : ((d' r : ℝ)⁻¹ * (x r ω ⬝ᵥ (R₀ r ω *ᵥ x r ω))) /
        ((d' r : ℝ)⁻¹ * (x r ω ⬝ᵥ (Q₀ r ω *ᵥ x r ω))) = a r ω := by
      have hd'_ne : (d' r : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_pos.mpr (hd'_pos r)).ne'
      have hq_ne : x r ω ⬝ᵥ (Q₀ r ω *ᵥ x r ω) ≠ 0 := fun h ↦ hne (by simp [h])
      rw [mul_div_mul_left _ _ hd'_ne, ← hEq, mul_div_cancel_right₀ _ hq_ne]
    exact hdiv_eq.symm
  have hβ_lim : TendstoInMeasure P (fun r ω ↦ ‖WithLp.toLp 2 (β r ω)‖ ^ 2) atTop
      (fun _ ↦ αs ^ 2 / v + ρ * (1 - αs) ^ 2 * (1 / u - 1 / v)) := by
    let err : ℕ → Ω → ℝ := fun r ω ↦
      (αs - a r ω) * Real.sqrt ((ρ * c₀)⁻¹ * ((d' r : ℝ)⁻¹ * (x r ω ⬝ᵥ x r ω)))
    have herr_lim : TendstoInMeasure P err atTop (fun _ ↦ (0 : ℝ)) := by
      have h1 := tendstoInMeasure_sub (tendstoInMeasure_const_fn αs) ha_lim
      rw [sub_self] at h1
      have h2 := tendstoInMeasure_comp (φ := fun t ↦ Real.sqrt ((ρ * c₀)⁻¹ * t))
        (Continuous.continuousAt (by fun_prop)) hxnorm_lim
      have hmul := tendstoInMeasure_mul h1 h2
      rw [zero_mul] at hmul
      exact hmul
    let δ : ℕ → Ω → ℝ := fun r ω ↦ |αs - a r ω| * ‖WithLp.toLp 2 (M₀ r ω *ᵥ (E r *ᵥ x r ω))‖
    have hδ_lim : TendstoInMeasure P δ atTop (fun _ ↦ (0 : ℝ)) := by
      have habs := tendstoInMeasure_comp continuous_abs.continuousAt herr_lim
      change TendstoInMeasure P (fun r ω ↦ |err r ω|) atTop (fun _ ↦ |(0 : ℝ)|) at habs
      rw [abs_zero] at habs
      refine tendstoInMeasure_of_abs_le_goodEvent_ae hF₀_lim habs fun r ↦ ae_of_all P fun ω hF₀ ↦ ?_
      have hME := (gain_norm_sq_le_and_biasC_bounds (hB r) hk0 hρ0 hρ1
        (mul_pos hc₀ (Nat.cast_pos.mpr (hd'_pos r))) hαs0.le hαs1.le
        (fun v ↦ by simpa [mul_assoc] using (mem_wishartFloorSet_iff.mp hF₀).2 v)).2.1 (x r ω)
      have hME' : ‖WithLp.toLp 2 (M₀ r ω *ᵥ (E r *ᵥ x r ω))‖ ≤
          Real.sqrt ((ρ * c₀)⁻¹ * ((d' r : ℝ)⁻¹ * (x r ω ⬝ᵥ x r ω))) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (hME.trans_eq (by ring))
      dsimp only [δ, err]
      rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left hME' (abs_nonneg _)
    let diff : ℕ → Ω → ℝ := fun r ω ↦
      ‖WithLp.toLp 2 (β r ω)‖ ^ 2 - ‖WithLp.toLp 2 (M₀ r ω *ᵥ (Kmat r *ᵥ x r ω))‖ ^ 2
    have hdiff_lim : TendstoInMeasure P diff atTop (fun _ ↦ (0 : ℝ)) := by
      have hmaj := tendstoInMeasure_add
        (tendstoInMeasure_const_mul 2 (tendstoInMeasure_mul
          (tendstoInMeasure_comp Real.continuous_sqrt.continuousAt hβ1_lim) hδ_lim))
        (tendstoInMeasure_comp (continuous_pow 2).continuousAt hδ_lim)
      rw [mul_zero, mul_zero, zero_pow two_ne_zero, add_zero] at hmaj
      refine tendstoInMeasure_of_abs_le_goodEvent_ae hG_lim hmaj fun r ↦
        ae_of_all P fun ω hG_m ↦ ?_
      have hβ_eq : WithLp.toLp 2 (β r ω) =
          WithLp.toLp 2 (M₀ r ω *ᵥ (Kmat r *ᵥ x r ω)) +
            (αs - a r ω) • WithLp.toLp 2 (M₀ r ω *ᵥ (E r *ᵥ x r ω)) := by
        ext i
        have h0 := congrFun (hBlk r ω hG_m).2.1 i
        simp only [Kmat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub,
          Matrix.mulVec_smul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul] at h0 ⊢
        linarith
      dsimp only [diff]; rw [hβ_eq, norm_add_sq_real]
      set u₁ := WithLp.toLp 2 (M₀ r ω *ᵥ (Kmat r *ᵥ x r ω))
      set u₂ := WithLp.toLp 2 (M₀ r ω *ᵥ (E r *ᵥ x r ω))
      rw [show ‖u₁‖ ^ 2 + 2 * ⟪u₁, (αs - a r ω) • u₂⟫_ℝ + ‖(αs - a r ω) • u₂‖ ^ 2 - ‖u₁‖ ^ 2 =
          2 * ((αs - a r ω) * ⟪u₁, u₂⟫_ℝ) + ‖(αs - a r ω) • u₂‖ ^ 2 by
        rw [real_inner_smul_right]; ring]
      have hcs : |⟪u₁, u₂⟫_ℝ| ≤ ‖u₁‖ * ‖u₂‖ := abs_real_inner_le_norm u₁ u₂
      have h1 : |2 * ((αs - a r ω) * ⟪u₁, u₂⟫_ℝ)| ≤ 2 * (Real.sqrt (‖u₁‖ ^ 2) * δ r ω) := by
        rw [Real.sqrt_sq (norm_nonneg _), abs_mul, abs_of_pos two_pos, abs_mul]
        dsimp only [δ]; calc 2 * (|αs - a r ω| * |⟪u₁, u₂⟫_ℝ|)
            ≤ 2 * (|αs - a r ω| * (‖u₁‖ * ‖u₂‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (abs_nonneg _)) (by norm_num)
          _ = 2 * (‖u₁‖ * (|αs - a r ω| * ‖u₂‖)) := by ring
      have h2 : ‖(αs - a r ω) • u₂‖ ^ 2 = (δ r ω) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow]
      exact (abs_add_le _ _).trans (by rw [h2, abs_of_nonneg (sq_nonneg (δ r ω))]; linarith)
    have hsum := tendstoInMeasure_add hdiff_lim hβ1_lim; rw [zero_add] at hsum
    exact hsum.congr_left fun r ↦ ae_of_all P fun ω ↦ by dsimp only [diff]; ring
  have hcomb := tendstoInMeasure_add (tendstoInMeasure_comp (continuous_pow 2).continuousAt ha_lim)
    hβ_lim
  rw [← asymptoticBiasFormula_eq_add_trace hk hρ0 hψ hvu_spec hαs_spec] at hcomb
  have hXm_lim := tendstoInMeasure_of_eqOn_goodEvent_ae
    (f := fun r ω ↦ ‖WithLp.toLp 2 ((interpGainMatrix (B r) k ρ (Xm r ω) * Λ r) *ᵥ
      x r ω)‖ ^ 2)
    hG_lim hcomb fun r ↦ ae_of_all P fun ω hω ↦ (hBlk r ω hω).1
  refine hXm_lim.congr_left fun r ↦ (hXm_ae r).mono fun ω hXeq ↦ ?_
  dsimp only [Λ, Xm]; rw [hXeq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hx_col : AEMeasurable.mk (X r) (hX r).aemeasurable ω *ᵥ
      Pi.single ⟨0, hd_pos r⟩ (1 : ℝ) = x r ω := by
    ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, x, Xm]
  rw [hx_col, Matrix.mulVec_mulVec]

/-- Convergence in probability of the column-0 bias norm squared
$\|(M_r \Lambda_r X_r) e_0\|_2^2 \xrightarrow{P} \mathrm{asymptoticBiasFormula}(\psi, k, \alpha_*)$
for $k > 1$, $0 < \rho \le 1$, and $\psi > 1$. -/
theorem lemma_bias_col0_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))} {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀)
    (hk : 1 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P) :
    TendstoInMeasure P
      (fun r ω ↦ ‖WithLp.toLp 2 ((interpGainMatrix (B r) k ρ (X r ω) *
          interpLambdaMatrix (B r) k ρ * X r ω) *ᵥ
        (Pi.single ⟨0, (isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hReg |>.2.2.1 r⟩
          (1 : ℝ)))‖ ^ 2)
      atTop (fun _ ↦ asymptoticBiasFormula ψ k (biasFixedPoint ψ k ρ)) := by
  obtain ⟨_, hψ, hd_pos, hn_pos, hd_top, hrat, _⟩ :=
    (isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hReg
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hd_top.eventually (eventually_ge_atTop 2))
  refine tendstoInMeasure_shift R₀ ?_
  simpa using lemma_bias_col0_ge hk hρ0 hρ1 hψ
    (fun r ↦ hR₀ _ (Nat.le_add_left R₀ r)) (hd_top.comp (tendsto_add_atTop_nat R₀))
    (fun r ↦ hn_pos (r + R₀)) (hrat.comp (tendsto_add_atTop_nat R₀))
    (fun r ↦ hB (r + R₀)) (fun r ↦ hX (r + R₀))

private lemma memLp_sq_two_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 P) : MemLp (fun ω ↦ (f ω) ^ 2) 2 P := by
  have h42 : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, div_eq_mul_inv, mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h := hf.norm_rpow_div 2
  rw [h42, h2] at h
  have heq : (fun ω ↦ ‖f ω‖ ^ (2 : ℝ)) = fun ω ↦ (f ω) ^ 2 := by
    ext ω; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rwa [heq] at h

/-- **Lemma B.1** (`\label{lem:bias}`, `main_thm_proof.tex:65-75`): in the proportional asymptotic
regime with $k > 1$, $0 < \rho \le 1$, and $\psi > 1$,
$\frac{1}{d_r} \|M_r \Lambda_r X_r\|_F^2 \xrightarrow{P}
\mathrm{asymptoticBiasFormula}(\psi, k, \alpha_*)$. -/
theorem lemma_bias_frobenius_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d n m : ℕ → ℕ} {k : ℕ} {ψ ρ : ℝ}
    {θ₀ : ∀ r : ℕ, EuclideanSpace ℝ (Fin (d r))} {B : ∀ r, Fin (m r) → Finset (Fin (n r))}
    {X : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ}
    (hReg : IsProportionalAsymptoticRegime d n k ψ θ₀)
    (hk : 1 < k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hB : ∀ r, IsBagPartition (B r) k)
    (hX : ∀ r, HasLaw (X r) (TauCeti.Probability.stdGaussianMatrix (n r) (d r)) P) :
    TendstoInMeasure P
      (fun r ω ↦ (d r : ℝ)⁻¹ *
        ((interpGainMatrix (B r) k ρ (X r ω) * interpLambdaMatrix (B r) k ρ * X r ω)ᵀ *
          (interpGainMatrix (B r) k ρ (X r ω) * interpLambdaMatrix (B r) k ρ * X r ω)).trace)
      atTop (fun _ ↦ asymptoticBiasFormula ψ k (biasFixedPoint ψ k ρ)) := by
  obtain ⟨_, hψ, hd_pos, hn_pos, hd_top, hrat, _⟩ :=
    (isProportionalAsymptoticRegime_iff d n k ψ θ₀).mp hReg
  obtain ⟨c₀, _, hc₀, _, hGtmp_c, _, _, hGtmp_ae⟩ :=
    exists_wishart_quadratic_floor hd_pos hd_top hψ hrat hX
  let Xm : ∀ r, Ω → Matrix (Fin (n r)) (Fin (d r)) ℝ := fun r ↦ (hX r).aemeasurable.mk (X r)
  have hXm_m := fun r ↦ (hX r).aemeasurable.measurable_mk
  have hXm_ae := fun r ↦ (hX r).aemeasurable.ae_eq_mk
  let G : ℕ → Set Ω := fun r ↦ Xm r ⁻¹' wishartFloorSet (n r) (d r) c₀
  have hG_m := fun r ↦ (measurableSet_wishartFloorSet (n r) (d r) c₀).preimage (hXm_m r)
  have hG_c : Tendsto (fun r ↦ P (G r)ᶜ) atTop (𝓝 0) := hGtmp_c.congr fun r ↦
    measure_congr (((hGtmp_ae r).and (hXm_ae r)).mono fun _ ⟨h1, h2⟩ ↦
      not_congr (by simpa [G, h2] using h1))
  let φ : ∀ r, Fin (d r) → Matrix (Fin (n r)) (Fin (d r)) ℝ → ℝ := fun r j M ↦
    ‖WithLp.toLp 2 ((interpGainMatrix (B r) k ρ M * interpLambdaMatrix (B r) k ρ) *ᵥ
      (Mᵀ j))‖ ^ 2
  have hφ_m : ∀ r j, Measurable (φ r j) := fun r j ↦ by
    have hM_m : Measurable (fun M : Matrix (Fin (n r)) (Fin (d r)) ℝ ↦
        interpGainMatrix (B r) k ρ M) := by
      simp_rw [interpGainMatrix_def]
      exact measurable_matrix_mul
        (TauCeti.measurable_matrix_inv.comp
          (measurable_matrix_mul
            (measurable_matrix_mul
              (Continuous.matrix_transpose continuous_id).measurable measurable_const)
            measurable_id))
        (Continuous.matrix_transpose continuous_id).measurable
    have hcol_m : Measurable (fun M : Matrix (Fin (n r)) (Fin (d r)) ℝ ↦ Mᵀ j) :=
      measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply
    exact (continuous_norm.pow 2).measurable.comp ((WithLp.measurable_toLp 2 _).comp
      (measurable_matrix_mulVec (measurable_matrix_mul hM_m measurable_const) hcol_m))
  let Y : ∀ r, Fin (d r) → Ω → ℝ := fun r j ω ↦ φ r j (Xm r ω)
  have hY_m : ∀ r j, AEStronglyMeasurable (Y r j) P :=
    fun r j ↦ ((hφ_m r j).comp (hXm_m r)).aestronglyMeasurable
  have hY0 : TendstoInMeasure P (fun r ω ↦ Y r ⟨0, hd_pos r⟩ ω) atTop
      (fun _ ↦ asymptoticBiasFormula ψ k (biasFixedPoint ψ k ρ)) :=
    (lemma_bias_col0_tendstoInMeasure hReg hk hρ0 hρ1 hB hX).congr_left fun r ↦
      (hXm_ae r).mono fun ω hXeq ↦ by
        dsimp only [Y, φ]
        rw [hXeq, ← Matrix.mulVec_mulVec]
        have hcol : Xm r ω *ᵥ Pi.single ⟨0, hd_pos r⟩ (1 : ℝ) = (Xm r ω)ᵀ ⟨0, hd_pos r⟩ := by
          ext i
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hcol]
  have hident : ∀ r (j : Fin (d r)), IdentDistrib (fun ω ↦ (G r).indicator (Y r j) ω)
      (fun ω ↦ (G r).indicator (Y r ⟨0, hd_pos r⟩) ω) P P := fun r j ↦ by
    set R := colSwapPermMat ⟨0, hd_pos r⟩ j
    obtain ⟨hRtR, hRRt⟩ := colSwapPermMat_orth ⟨0, hd_pos r⟩ j
    refine identDistrib_indicator_of_right_orthogonal (hX r) hRtR (hφ_m r ⟨0, hd_pos r⟩)
      (fun M hM ↦ ?_) ((hXm_ae r).mono fun _ h ↦ by dsimp only [Y]; rw [h])
      ((hXm_ae r).mono fun _ h ↦ by dsimp only [Y]; rw [h])
    have hpd := (posDef_quadWeight_of_quadFloor (hB r) (Nat.zero_lt_of_lt hk) hρ0 hρ1
      (mul_pos hc₀ (Nat.cast_pos.mpr (hd_pos r)))
      (fun v ↦ by simpa [mul_assoc] using (mem_wishartFloorSet_iff.mp hM).2 v)).1
    have hdet : IsUnit (Mᵀ * interpWeightMatrix (B r) k ρ * M).det :=
      isUnit_iff_ne_zero.mpr (Matrix.PosDef.det_pos hpd).ne'
    dsimp only [φ]
    rw [colSwapPermMat_mul_col M ⟨0, hd_pos r⟩ j,
      norm_sq_col0_right_orth_eq (B r) ρ M R hRtR hRRt hdet (Mᵀ j)]
  have hsq : ∀ᶠ r in atTop, Integrable (fun ω ↦ ((G r).indicator (Y r ⟨0, hd_pos r⟩) ω) ^ 2) P ∧
      ∫ ω, ((G r).indicator (Y r ⟨0, hd_pos r⟩) ω) ^ 2 ∂P ≤ 3 * (2 * ψ) ^ 2 / c₀ ^ 2 := by
    filter_upwards [hrat.eventually (gt_mem_nhds (by linarith : ψ < 2 * ψ))] with r hr
    have hdr : (0 : ℝ) < d r := Nat.cast_pos.mpr (hd_pos r)
    let f₀ : Ω → ℝ := fun ω ↦
      (c₀ * (d r : ℝ))⁻¹ * ∑ i : Fin (n r), (Xm r ω i ⟨0, hd_pos r⟩) ^ 2
    have hcol_law : ∀ i : Fin (n r),
        HasLaw (fun ω ↦ Xm r ω i ⟨0, hd_pos r⟩) (gaussianReal 0 1) P := fun i ↦
      ((measurePreserving_eval (fun _ ↦ gaussianReal 0 1) (i, ⟨0, hd_pos r⟩)).hasLaw).fun_comp
        ((TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix (n r) (d r)).hasLaw.fun_comp
          ((hX r).congr (hXm_ae r).symm))
    have hf4 : ∀ i : Fin (n r), MemLp (fun ω ↦ Xm r ω i ⟨0, hd_pos r⟩) 4 P :=
      fun i ↦ (hcol_law i).memLp (memLp_id_gaussianReal 4)
    have hmom4 : ∀ i : Fin (n r), ∫ ω, (Xm r ω i ⟨0, hd_pos r⟩) ^ 4 ∂P = 3 := fun i ↦ by
      have h := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
      simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h
      exact ((hcol_law i).integral_comp (f := fun t : ℝ ↦ t ^ 4) (by fun_prop)).trans h
    have hf2 : ∀ i : Fin (n r), MemLp (fun ω ↦ (Xm r ω i ⟨0, hd_pos r⟩) ^ 2) 2 P :=
      fun i ↦ memLp_sq_two_of_memLp_four (hf4 i)
    have hsum_mem : MemLp (fun ω ↦ ∑ i : Fin (n r), (Xm r ω i ⟨0, hd_pos r⟩) ^ 2) 2 P :=
      memLp_finsetSum Finset.univ fun i _ ↦ hf2 i
    have hf0_sq : MemLp f₀ 2 P := hsum_mem.const_mul _
    have hpw : ∀ ω, ((G r).indicator (Y r ⟨0, hd_pos r⟩) ω) ^ 2 ≤ (f₀ ω) ^ 2 := fun ω ↦ by
      by_cases hω : ω ∈ G r
      · rw [Set.indicator_of_mem hω]
        have hle := norm_interpGainMatrix_interpLambdaMatrix_mulVec_sq_le (hB r)
          (Nat.zero_lt_of_lt hk) hρ0 hρ1 (mul_pos hc₀ hdr)
          (fun v ↦ by simpa [mul_assoc] using (mem_wishartFloorSet_iff.mp hω).2 v)
          ((Xm r ω)ᵀ ⟨0, hd_pos r⟩)
        have hsum_eq : ‖WithLp.toLp 2 ((Xm r ω)ᵀ ⟨0, hd_pos r⟩)‖ ^ 2 =
            ∑ i : Fin (n r), (Xm r ω i ⟨0, hd_pos r⟩) ^ 2 := by
          rw [norm_toLp_sq_eq_dot, dotProduct]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
        have hy_nn : 0 ≤ Y r ⟨0, hd_pos r⟩ ω := sq_nonneg _
        have hle' : Y r ⟨0, hd_pos r⟩ ω ≤ f₀ ω := by
          simpa [Y, φ, f₀, hsum_eq] using hle
        exact pow_le_pow_left₀ hy_nn hle' 2
      · rw [Set.indicator_of_notMem hω, zero_pow two_ne_zero]; exact sq_nonneg _
    have hint : Integrable (fun ω ↦ ((G r).indicator (Y r ⟨0, hd_pos r⟩) ω) ^ 2) P :=
      hf0_sq.integrable_sq.mono' (((hY_m r ⟨0, hd_pos r⟩).indicator (hG_m r)).pow 2)
        (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw ω)
    have hint4 : ∀ i : Fin (n r), Integrable (fun ω ↦ (Xm r ω i ⟨0, hd_pos r⟩) ^ 4) P :=
      fun i ↦ by
        have h : (fun ω ↦ (Xm r ω i ⟨0, hd_pos r⟩) ^ 4) =
            fun ω ↦ ((Xm r ω i ⟨0, hd_pos r⟩) ^ 2) ^ 2 := funext fun _ ↦ by ring
        rw [h]
        exact (hf2 i).integrable_sq
    have hf0_int : ∫ ω, (f₀ ω) ^ 2 ∂P ≤ 3 * (2 * ψ) ^ 2 / c₀ ^ 2 := by
      have hsum4 : ∫ ω, (∑ i : Fin (n r), (Xm r ω i ⟨0, hd_pos r⟩) ^ 2) ^ 2 ∂P ≤
          (n r : ℝ) ^ 2 * 3 := by
        refine ((integral_mono hsum_mem.integrable_sq
          ((integrable_finsetSum Finset.univ fun i _ ↦ hint4 i).const_mul (n r : ℝ)) fun ω ↦ ?_)
          |>.trans_eq (by rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
            hint4 i])).trans_eq ?_
        · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n r)))
            (fun _ ↦ (1 : ℝ)) (fun i ↦ (Xm r ω i ⟨0, hd_pos r⟩) ^ 2)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at hcs
          simpa only [show ∀ t : ℝ, (t ^ 2) ^ 2 = t ^ 4 from fun t ↦ by ring] using hcs
        · simp_rw [hmom4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      have heq_f : (fun ω ↦ (f₀ ω) ^ 2) = fun ω ↦
          (c₀ * (d r : ℝ))⁻¹ ^ 2 * (∑ i : Fin (n r), (Xm r ω i ⟨0, hd_pos r⟩) ^ 2) ^ 2 :=
        funext fun ω ↦ by dsimp [f₀]; ring
      rw [heq_f, integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hsum4 (sq_nonneg _)).trans ?_
      have hrat2 : ((n r : ℝ) / (d r : ℝ)) ^ 2 ≤ (2 * ψ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hr.le 2
      calc (c₀ * (d r : ℝ))⁻¹ ^ 2 * ((n r : ℝ) ^ 2 * 3)
          = 3 * ((n r : ℝ) / (d r : ℝ)) ^ 2 / c₀ ^ 2 := by field_simp [hc₀.ne', hdr.ne']
        _ ≤ 3 * (2 * ψ) ^ 2 / c₀ ^ 2 := by gcongr
    exact ⟨hint, (integral_mono hint hf0_sq.integrable_sq hpw).trans hf0_int⟩
  refine (tendstoInMeasure_avg_of_identDistrib_on_goodEvent hd_pos hG_m hG_c hY_m hY0 hident
    hsq).congr_left fun r ↦ (hXm_ae r).mono fun ω hXeq ↦ ?_
  dsimp only [Y, φ]; rw [hXeq, trace_transpose_mul_self_eq_sum_sq, Finset.sum_comm]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [norm_toLp_sq_eq_dot, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sq]
  congr 1

end BiasConvergence

end Papers.arxiv_2401_11081
