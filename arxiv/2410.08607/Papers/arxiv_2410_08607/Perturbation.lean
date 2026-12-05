module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Xiang, Haifeng Wang, Jiayi Lv, Yujie
   Wang, Yuxue Wang, Yuxuan Ma, Jinchi Chen, "Riemannian Gradient Descent Method to Joint Blind
   Super-Resolution and Demixing in ISAC", arXiv:2410.08607 (v1),
   https://arxiv.org/abs/2410.08607. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08607.Assumptions
public import Mathlib.LinearAlgebra.Trace

/-!
# Tangent-Space Perturbation Bounds and Lemma VI.2

This module formalizes the tangent-space perturbation bounds and deterministic restricted-isometry
consequences of Section VI-A of `arXiv:2410.08607v1`
(`iccFIHT.tex`, lines 643–654, 685–756):

1. **Tangent-space perturbation bounds (`iccFIHT.tex`, lines 650, 716–723)**:
   - `IsPosCompactSVD.frobenius_norm_tangentComplProj_le`:
     $\|(\mathcal{I} - \mathcal{P}_{\mathcal{S}_{k,t}})(\bm{Z}_{k,\natural})\|_{\mathsf{F}} \le
     \frac{1}{\sigma_r(\bm{Z}_{k,\natural})}\|\bm{Z}_{k,t} - \bm{Z}_{k,\natural}\|_{\mathsf{F}}^2$.
   - `IsPosCompactSVD.frobenius_norm_tangentProj_sub_le` and `prodFrobNorm_tangentProj_sub_le`:
     $\|(\mathcal{P}_{\mathcal{S}_{k,t}} - \mathcal{P}_{\mathcal{S}_k})(\bm{Y}_k)\|_{\mathsf{F}} \le
     \frac{2\|\bm{Z}_{k,t} - \bm{Z}_{k,\natural}\|_{\mathsf{F}}}{\sigma_r(\bm{Z}_{k,\natural})}
     \|\bm{Y}_k\|_{\mathsf{F}}$ and the product-space bound
     $\|(\mathcal{P}_{\mathcal{S}_t} - \mathcal{P}_{\mathcal{S}})(\bm{Y})\|_{\mathsf{F}} \le
     2 \delta \|\bm{Y}\|_{\mathsf{F}}$.
2. **Tangent-space measurement operator, `HasTangentRIP`, and Lemma VI.2 (`iccFIHT.tex`,
   lines 686–756)**:
   - `riemannianMeasOp`: the tangent-space operator
     $\mathcal{P}_{\mathcal{S}}\widetilde{\mathcal{G}}(\mathcal{I} - \mathcal{A}^*\mathcal{A})
     \widetilde{\mathcal{G}}^*\mathcal{P}_{\mathcal{S}}$.
   - `HasTangentRIP`: deterministic tangent-space restricted isometry condition
     (proved with high probability under Assumptions IV.1–IV.2 in `TangentRIP.lean`).
   - Complete proof of **Lemma VI.2**:
     `vecL2Norm_jointMeasOp_tangentProj_nat_le` ($\le \sqrt{1+\varepsilon}\|\bm{Y}\|_{\mathsf{F}}$),
     `vecL2Norm_jointMeasOp_tangentProj_iter_le`
     ($\le 3\sqrt{1+\varepsilon}\|\bm{Y}\|_{\mathsf{F}}$),
     `prodFrobNorm_tangentProj_iter_jointMeasAdjoint_le`
     ($\le 3\sqrt{1+\varepsilon}\|\bm{y}\|_2$), and
     `prodFrobNorm_riemannianMeasOp_iter_le` ($\le 21\varepsilon\|\bm{Y}\|_{\mathsf{F}}$).
-/

@[expose] public section

namespace Papers.arxiv_2410_08607

open scoped BigOperators Matrix ComplexConjugate

/-! ### 1. Matrix Tangent-Space Perturbation Bounds (`iccFIHT.tex`, lines 650, 719) -/

section TangentPerturbation

open Matrix
open scoped Matrix.Norms.Frobenius

/-- Right-multiplying a matrix by $U^{\mathsf{H}}$ with $U^{\mathsf{H}} U = I_r$ preserves the
Frobenius norm. -/
private lemma frobenius_norm_mul_conjTranspose_of_isometry {m n : Type*} [Fintype m] [Fintype n]
    {r : ℕ} (M : Matrix m (Fin r) ℂ) {U : Matrix n (Fin r) ℂ} (hU : Uᴴ * U = 1) :
    ‖M * Uᴴ‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← frobInner_self_re, ← frobInner_self_re]
  congr 1
  rw [frobInner_def, frobInner_def, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (U * Mᴴ * (M * Uᴴ)).trace
      = (Uᴴ * (U * Mᴴ * M)).trace := by
        rw [← Matrix.mul_assoc (U * Mᴴ) M Uᴴ, Matrix.trace_mul_comm]
    _ = ((Uᴴ * U) * (Mᴴ * M)).trace := by simp only [Matrix.mul_assoc]
    _ = (Mᴴ * M).trace := by rw [hU, Matrix.one_mul]

/-- Right-multiplying a matrix by a diagonal matrix with entries bounded by $c \ge 0$ scales the
Frobenius norm by at most $c$. -/
private lemma frobenius_norm_mul_diagonal_le {m : Type*} [Fintype m] {r : ℕ}
    (M : Matrix m (Fin r) ℂ) {d : Fin r → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ i : Fin r, ‖d i‖ ≤ c) :
    ‖M * Matrix.diagonal d‖ ≤ c * ‖M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, norm_mul, mul_pow, mul_comm (c ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd j) 2) (sq_nonneg _)

/-- For any Hermitian idempotent matrix $P$ ($P^{\mathsf{H}} = P$, $P^2 = P$), left-multiplication
by $P$ and by $I - P$ decomposes the Frobenius norm orthogonally:
$\|A\|_{\mathsf{F}}^2 = \|P A\|_{\mathsf{F}}^2 + \|(I - P) A\|_{\mathsf{F}}^2$. -/
private lemma frobenius_norm_sq_eq_proj_mul_add_sub {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m]
    {P : Matrix m m ℂ} (hP_idem : P * P = P) (hP_herm : P.IsHermitian)
    (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 = ‖P * A‖ ^ 2 + ‖(1 - P) * A‖ ^ 2 := by
  have hsplit : A = P * A + (1 - P) * A := by
    rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
  have horth : (frobInner (P * A) ((1 - P) * A)).re = 0 := by
    have h0 : Pᴴ * (1 - P) = 0 := by
      rw [hP_herm.eq, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self]
    have hf : frobInner (P * A) ((1 - P) * A) = 0 := by
      rw [frobInner_def, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, h0,
        Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero]
    rw [hf, Complex.zero_re]
  conv_lhs => rw [hsplit]
  exact frobenius_norm_add_sq_of_re_frobInner_eq_zero horth

private lemma frobenius_norm_proj_mul_le {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m m ℂ} (hP_idem : P * P = P) (hP_herm : P.IsHermitian)
    (A : Matrix m n ℂ) :
    ‖P * A‖ ≤ ‖A‖ := by
  classical
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_proj_mul_add_sub hP_idem hP_herm A]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma frobenius_norm_one_sub_proj_mul_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m]
    {P : Matrix m m ℂ} (hP_idem : P * P = P) (hP_herm : P.IsHermitian)
    (A : Matrix m n ℂ) :
    ‖(1 - P) * A‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_proj_mul_add_sub hP_idem hP_herm A]
  exact le_add_of_nonneg_left (sq_nonneg _)

private lemma frobenius_norm_mul_proj_le {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix n n ℂ} (hP_idem : P * P = P) (hP_herm : P.IsHermitian)
    (A : Matrix m n ℂ) :
    ‖A * P‖ ≤ ‖A‖ := by
  rw [← Matrix.frobenius_norm_conjTranspose (A * P), conjTranspose_mul, hP_herm.eq,
    ← Matrix.frobenius_norm_conjTranspose A]
  exact frobenius_norm_proj_mul_le hP_idem hP_herm Aᴴ

private lemma frobenius_norm_mul_one_sub_proj_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n]
    {P : Matrix n n ℂ} (hP_idem : P * P = P) (hP_herm : P.IsHermitian)
    (A : Matrix m n ℂ) :
    ‖A * (1 - P)‖ ≤ ‖A‖ := by
  rw [← Matrix.frobenius_norm_conjTranspose (A * (1 - P)), conjTranspose_mul,
    conjTranspose_sub, conjTranspose_one, hP_herm.eq, ← Matrix.frobenius_norm_conjTranspose A]
  exact frobenius_norm_one_sub_proj_mul_le hP_idem hP_herm Aᴴ

/-- Right-multiplying a matrix $A$ by an isometric factor $V$ ($V^{\mathsf{H}} V = I_r$) does not
increase the Frobenius norm. -/
private lemma frobenius_norm_mul_isometry_le {m n : Type*} [Fintype m] [Fintype n] {r : ℕ}
    (A : Matrix m n ℂ) {V : Matrix n (Fin r) ℂ} (hV : Vᴴ * V = 1) :
    ‖A * V‖ ≤ ‖A‖ := by
  have hPV : ‖A * V‖ = ‖A * (V * Vᴴ)‖ := by
    rw [← Matrix.mul_assoc, frobenius_norm_mul_conjTranspose_of_isometry (A * V) hV]
  rw [hPV]
  have hidem : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
    calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hV, Matrix.mul_one]
  have hherm : (V * Vᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  exact frobenius_norm_mul_proj_le hidem hherm A

open scoped ComplexOrder in
/-- If $\bm{Z}_\natural = \bm{U}\bm{\Sigma}\bm{V}^{\mathsf{H}}$ is a positive compact SVD with
minimum singular value $\sigma_r > 0$ ($\forall i,\ \sigma_r \le \sigma_i$), then for every matrix
$\bm{A}$,
$$\|\bm{A}\bm{Z}_\natural^\dagger\|_{\mathsf{F}} \le
\frac{1}{\sigma_r}\|\bm{A}\|_{\mathsf{F}}.$$ -/
theorem IsPosCompactSVD.frobenius_norm_mul_pinv_le {m n l : Type*}
    [Fintype m] [Fintype n] [Fintype l] {r : ℕ}
    {U : Matrix m (Fin r) ℂ} {σ : Fin r → ℝ} {V : Matrix n (Fin r) ℂ} {Z_nat : Matrix m n ℂ}
    (hSVD : IsPosCompactSVD U σ V Z_nat)
    {σ_r : ℝ} (hσ_pos : 0 < σ_r) (hσ_le : ∀ i : Fin r, σ_r ≤ σ i)
    (A : Matrix l n ℂ) :
    ‖A * Z_nat.pinv‖ ≤ ‖A‖ / σ_r := by
  rw [IsPosCompactSVD.pinv_eq hSVD, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    frobenius_norm_mul_conjTranspose_of_isometry _ hSVD.1, div_eq_inv_mul]
  have hd : ∀ i : Fin r, ‖((σ i : ℂ))⁻¹‖ ≤ σ_r⁻¹ := by
    intro i
    have hσi : 0 < σ i := hSVD.2.2.1 i
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hσi.le]
    exact inv_anti₀ hσ_pos (hσ_le i)
  refine (frobenius_norm_mul_diagonal_le (A * V) (inv_nonneg.mpr hσ_pos.le) hd).trans ?_
  exact mul_le_mul_of_nonneg_left (frobenius_norm_mul_isometry_le A hSVD.2.1)
    (inv_nonneg.mpr hσ_pos.le)

open scoped ComplexOrder in
/-- Symmetric bound for left-multiplying by $\bm{Z}_\natural^\dagger$:
$$\|\bm{Z}_\natural^\dagger \bm{B}\|_{\mathsf{F}} \le
\frac{1}{\sigma_r}\|\bm{B}\|_{\mathsf{F}}.$$ -/
theorem IsPosCompactSVD.frobenius_norm_pinv_mul_le {m n l : Type*}
    [Fintype m] [Fintype n] [Fintype l] {r : ℕ}
    {U : Matrix m (Fin r) ℂ} {σ : Fin r → ℝ} {V : Matrix n (Fin r) ℂ} {Z_nat : Matrix m n ℂ}
    (hSVD : IsPosCompactSVD U σ V Z_nat)
    {σ_r : ℝ} (hσ_pos : 0 < σ_r) (hσ_le : ∀ i : Fin r, σ_r ≤ σ i)
    (B : Matrix m l ℂ) :
    ‖Z_nat.pinv * B‖ ≤ ‖B‖ / σ_r := by
  have hSVD' : IsPosCompactSVD V σ U Z_natᴴ := by
    refine ⟨hSVD.2.1, hSVD.1, hSVD.2.2.1, ?_⟩
    rw [hSVD.2.2.2, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  rw [← Matrix.frobenius_norm_conjTranspose (Z_nat.pinv * B), conjTranspose_mul,
    ← Matrix.pinv_conjTranspose, ← Matrix.frobenius_norm_conjTranspose B]
  exact IsPosCompactSVD.frobenius_norm_mul_pinv_le hSVD' hσ_pos hσ_le Bᴴ

open scoped ComplexOrder in
/-- Exact quadratic factorization of the normal-space projection of $\bm{Z}_\natural$ at $\bm{Z}_t$:
$$(\mathcal{I} - \mathcal{P}_{T_{\bm{Z}_t}})(\bm{Z}_\natural) =
(\bm{I} - \bm{P}_{\mathrm{col}(\bm{Z}_t)})(\bm{Z}_\natural - \bm{Z}_t)
\bm{Z}_\natural^\dagger (\bm{Z}_\natural - \bm{Z}_t)
(\bm{I} - \bm{P}_{\mathrm{row}(\bm{Z}_t)}).$$ -/
theorem tangentComplProj_eq_sub_mul_pinv_mul_sub {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (Z_t Z_nat : Matrix m n ℂ) :
    tangentComplProj Z_t Z_nat =
      ((1 - colProj Z_t) * (Z_nat - Z_t)) * Z_nat.pinv *
        ((Z_nat - Z_t) * (1 - rowProj Z_t)) := by
  have hL : (1 - colProj Z_t) * (Z_nat - Z_t) = (1 - colProj Z_t) * Z_nat := by
    rw [Matrix.mul_sub, one_sub_colProj_mul_matrix, sub_zero]
  have hR : (Z_nat - Z_t) * (1 - rowProj Z_t) = Z_nat * (1 - rowProj Z_t) := by
    rw [Matrix.sub_mul, matrix_mul_one_sub_rowProj, sub_zero]
  rw [hL, hR, tangentComplProj_eq_mul]
  conv_lhs => rw [← Matrix.mul_pinv_mul_self Z_nat]
  simp only [Matrix.mul_assoc]

/-- **Normal-space quadratic perturbation bound (`iccFIHT.tex`, line 650).**
If $\bm{Z}_\natural = \bm{U}\bm{\Sigma}\bm{V}^{\mathsf{H}}$ is a positive compact SVD with minimum
singular value $\sigma_r > 0$, then for every matrix $\bm{Z}_t$,
$$\|(\mathcal{I} - \mathcal{P}_{T_{\bm{Z}_t}})(\bm{Z}_\natural)\|_{\mathsf{F}} \le
\frac{1}{\sigma_r}\|\bm{Z}_t - \bm{Z}_\natural\|_{\mathsf{F}}^2.$$ -/
theorem IsPosCompactSVD.frobenius_norm_tangentComplProj_le {m n : Type*} [Fintype m] [Fintype n]
    {r : ℕ} {U : Matrix m (Fin r) ℂ} {σ : Fin r → ℝ} {V : Matrix n (Fin r) ℂ}
    {Z_nat : Matrix m n ℂ} (hSVD : IsPosCompactSVD U σ V Z_nat)
    {σ_r : ℝ} (hσ_pos : 0 < σ_r) (hσ_le : ∀ i : Fin r, σ_r ≤ σ i)
    (Z_t : Matrix m n ℂ) :
    ‖tangentComplProj Z_t Z_nat‖ ≤ ‖Z_t - Z_nat‖ ^ 2 / σ_r := by
  classical
  open scoped ComplexOrder in
  rw [tangentComplProj_eq_sub_mul_pinv_mul_sub]
  have hL : ‖(1 - colProj Z_t) * (Z_nat - Z_t)‖ ≤ ‖Z_t - Z_nat‖ := by
    rw [norm_sub_rev Z_t Z_nat]
    exact frobenius_norm_one_sub_proj_mul_le (colProj_mul_self Z_t) (colProj_isHermitian Z_t) _
  have hR : ‖(Z_nat - Z_t) * (1 - rowProj Z_t)‖ ≤ ‖Z_t - Z_nat‖ := by
    rw [norm_sub_rev Z_t Z_nat]
    exact frobenius_norm_mul_one_sub_proj_le (rowProj_mul_self Z_t) (rowProj_isHermitian Z_t) _
  calc ‖((1 - colProj Z_t) * (Z_nat - Z_t)) * Z_nat.pinv *
          ((Z_nat - Z_t) * (1 - rowProj Z_t))‖
      ≤ ‖((1 - colProj Z_t) * (Z_nat - Z_t)) * Z_nat.pinv‖ *
          ‖(Z_nat - Z_t) * (1 - rowProj Z_t)‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ (‖(1 - colProj Z_t) * (Z_nat - Z_t)‖ / σ_r) *
          ‖(Z_nat - Z_t) * (1 - rowProj Z_t)‖ :=
        mul_le_mul_of_nonneg_right
          (IsPosCompactSVD.frobenius_norm_mul_pinv_le hSVD hσ_pos hσ_le _)
          (norm_nonneg _)
    _ ≤ (‖Z_t - Z_nat‖ / σ_r) * ‖Z_t - Z_nat‖ :=
        mul_le_mul (div_le_div_of_nonneg_right hL hσ_pos.le) hR (norm_nonneg _)
          (div_nonneg (norm_nonneg _) hσ_pos.le)
    _ = ‖Z_t - Z_nat‖ ^ 2 / σ_r := by ring

/-- The trace of any idempotent complex matrix equals its rank. -/
private lemma trace_eq_rank_of_idempotent {m : Type*} [Fintype m]
    {Q : Matrix m m ℂ} (hQ : Q * Q = Q) :
    Q.trace = (Q.rank : ℂ) := by
  classical
  open LinearMap in
  have he : IsIdempotentElem Q.toLin' := by
    change Q.toLin'.comp Q.toLin' = Q.toLin'
    rw [← Matrix.toLin'_mul, hQ]
  have htr := he.isProj_range.trace
  rw [Matrix.trace_toLin'_eq, Matrix.toLin'_apply'] at htr
  exact htr

/-- For two Hermitian idempotent matrices $P, Q$ with $\mathrm{Re}\mathrm{tr}(Q) \le
\mathrm{Re}\mathrm{tr}(P)$, one has
$\|Q(I - P)\|_{\mathsf{F}} \le \|(I - Q)P\|_{\mathsf{F}}$. -/
private lemma frobenius_norm_proj_mul_one_sub_le {m : Type*} [Fintype m] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hP_idem : P * P = P) (hP_herm : P.IsHermitian)
    (hQ_idem : Q * Q = Q) (hQ_herm : Q.IsHermitian)
    (htr : Q.trace.re ≤ P.trace.re) :
    ‖Q * (1 - P)‖ ≤ ‖(1 - Q) * P‖ := by
  have h1Q_idem : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQ_idem, sub_self,
      sub_zero]
  have h1P_idem : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self,
      sub_zero]
  have hQP : ‖(1 - Q) * P‖ ^ 2 = P.trace.re - (Q * P).trace.re := by
    rw [← frobInner_self_re, frobInner_def, conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
      hP_herm.eq, hQ_herm.eq]
    have hmul : P * (1 - Q) * ((1 - Q) * P) = P * (1 - Q) * P := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (1 - Q) (1 - Q) P, h1Q_idem]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP_idem, Matrix.mul_sub,
      Matrix.mul_one, Matrix.trace_sub, Matrix.trace_mul_comm P Q, Complex.sub_re]
  have hPQ : ‖Q * (1 - P)‖ ^ 2 = Q.trace.re - (Q * P).trace.re := by
    rw [← frobInner_self_re, frobInner_def, conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
      hP_herm.eq, hQ_herm.eq]
    have hmul : (1 - P) * Q * (Q * (1 - P)) = (1 - P) * Q * (1 - P) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q Q (1 - P), hQ_idem]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1P_idem, Matrix.sub_mul,
      Matrix.one_mul, Matrix.trace_sub, Matrix.trace_mul_comm P Q, Complex.sub_re]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  linarith

/-- For two Hermitian idempotent matrices $P, Q$ with $\mathrm{Re}\mathrm{tr}(Q) \le
\mathrm{Re}\mathrm{tr}(P)$ and any matrix $Y$,
$\|(Q - P)Y\|_{\mathsf{F}} \le \|(I - Q)P\|_{\mathsf{F}} \|Y\|_{\mathsf{F}}$. -/
private lemma frobenius_norm_sub_proj_mul_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {P Q : Matrix m m ℂ} (hP_idem : P * P = P) (hP_herm : P.IsHermitian)
    (hQ_idem : Q * Q = Q) (hQ_herm : Q.IsHermitian)
    (htr : Q.trace.re ≤ P.trace.re) (Y : Matrix m n ℂ) :
    ‖(Q - P) * Y‖ ≤ ‖(1 - Q) * P‖ * ‖Y‖ := by
  have h1P_idem : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self,
      sub_zero]
  have hdecomp : (Q - P) * Y =
      (Q * (1 - P)) * ((1 - P) * Y) + (-(((1 - Q) * P) * (P * Y))) := by
    have hA : (Q * (1 - P)) * ((1 - P) * Y) = (Q - Q * P) * Y := by
      calc (Q * (1 - P)) * ((1 - P) * Y)
          = Q * ((1 - P) * (1 - P)) * Y := by simp only [Matrix.mul_assoc]
        _ = (Q - Q * P) * Y := by rw [h1P_idem, Matrix.mul_sub, Matrix.mul_one]
    have hB : ((1 - Q) * P) * (P * Y) = (P - Q * P) * Y := by
      calc ((1 - Q) * P) * (P * Y)
          = (1 - Q) * (P * P) * Y := by simp only [Matrix.mul_assoc]
        _ = (P - Q * P) * Y := by rw [hP_idem, Matrix.sub_mul, Matrix.one_mul]
    rw [hA, hB]
    simp only [Matrix.sub_mul]
    abel
  have horth : (frobInner ((Q * (1 - P)) * ((1 - P) * Y))
      (-(((1 - Q) * P) * (P * Y)))).re = 0 := by
    have hQ0 : Qᴴ * (1 - Q) = 0 := by
      rw [hQ_herm.eq, Matrix.mul_sub, Matrix.mul_one, hQ_idem, sub_self]
    have hzero : ((Q * (1 - P)) * ((1 - P) * Y))ᴴ * (-(((1 - Q) * P) * (P * Y))) = 0 := by
      rw [Matrix.mul_neg, conjTranspose_mul, conjTranspose_mul Q (1 - P)]
      have hmid : ((1 - P) * Y)ᴴ * ((1 - P)ᴴ * Qᴴ) * (((1 - Q) * P) * (P * Y)) = 0 := by
        calc ((1 - P) * Y)ᴴ * ((1 - P)ᴴ * Qᴴ) * (((1 - Q) * P) * (P * Y))
            = ((1 - P) * Y)ᴴ * (1 - P)ᴴ * (Qᴴ * (1 - Q)) * (P * (P * Y)) := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hQ0, Matrix.mul_zero, Matrix.zero_mul]
      rw [hmid, neg_zero]
    rw [frobInner_def, hzero, Matrix.trace_zero, Complex.zero_re]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  have hsq : ‖(Q - P) * Y‖ ^ 2 =
      ‖(Q * (1 - P)) * ((1 - P) * Y)‖ ^ 2 + ‖((1 - Q) * P) * (P * Y)‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [frobenius_norm_add_sq_of_re_frobInner_eq_zero horth, norm_neg]
  rw [hsq, mul_pow, frobenius_norm_sq_eq_proj_mul_add_sub hP_idem hP_herm Y, mul_add]
  have hle1 : ‖(Q * (1 - P)) * ((1 - P) * Y)‖ ^ 2 ≤ ‖(1 - Q) * P‖ ^ 2 * ‖(1 - P) * Y‖ ^ 2 := by
    have hm := Matrix.frobenius_norm_mul (Q * (1 - P)) ((1 - P) * Y)
    have hqp := frobenius_norm_proj_mul_one_sub_le hP_idem hP_herm hQ_idem hQ_herm htr
    calc ‖(Q * (1 - P)) * ((1 - P) * Y)‖ ^ 2
        ≤ (‖Q * (1 - P)‖ * ‖(1 - P) * Y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm 2
      _ = ‖Q * (1 - P)‖ ^ 2 * ‖(1 - P) * Y‖ ^ 2 := mul_pow _ _ 2
      _ ≤ ‖(1 - Q) * P‖ ^ 2 * ‖(1 - P) * Y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hqp 2) (sq_nonneg _)
  have hle2 : ‖((1 - Q) * P) * (P * Y)‖ ^ 2 ≤ ‖(1 - Q) * P‖ ^ 2 * ‖P * Y‖ ^ 2 := by
    have hm := Matrix.frobenius_norm_mul ((1 - Q) * P) (P * Y)
    calc ‖((1 - Q) * P) * (P * Y)‖ ^ 2
        ≤ (‖(1 - Q) * P‖ * ‖P * Y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm 2
      _ = ‖(1 - Q) * P‖ ^ 2 * ‖P * Y‖ ^ 2 := mul_pow _ _ 2
  linarith

/-- Symmetric right-multiplication bound for Hermitian idempotents $P, Q$:
$\|Y(Q - P)\|_{\mathsf{F}} \le \|P(I - Q)\|_{\mathsf{F}} \|Y\|_{\mathsf{F}}$. -/
private lemma frobenius_norm_mul_sub_proj_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP_idem : P * P = P) (hP_herm : P.IsHermitian)
    (hQ_idem : Q * Q = Q) (hQ_herm : Q.IsHermitian)
    (htr : Q.trace.re ≤ P.trace.re) (Y : Matrix m n ℂ) :
    ‖Y * (Q - P)‖ ≤ ‖P * (1 - Q)‖ * ‖Y‖ := by
  have h1 : ‖Y * (Q - P)‖ = ‖(Q - P) * Yᴴ‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose (Y * (Q - P)), conjTranspose_mul,
      conjTranspose_sub, hQ_herm.eq, hP_herm.eq]
  have h2 : ‖(1 - Q) * P‖ = ‖P * (1 - Q)‖ := by
    rw [← Matrix.frobenius_norm_conjTranspose ((1 - Q) * P), conjTranspose_mul,
      conjTranspose_sub, conjTranspose_one, hP_herm.eq, hQ_herm.eq]
  rw [h1, ← h2, ← Matrix.frobenius_norm_conjTranspose Y]
  exact frobenius_norm_sub_proj_mul_le hP_idem hP_herm hQ_idem hQ_herm htr Yᴴ

/-- **Tangent-space projection perturbation bound (`iccFIHT.tex`, line 719).**
If $\bm{Z}_\natural = \bm{U}\bm{\Sigma}\bm{V}^{\mathsf{H}}$ is a positive compact SVD of rank $r$
with minimum singular value $\sigma_r > 0$ and $\mathrm{rank}(\bm{Z}_t) \le r$, then for
every matrix $\bm{Y}$,
$$\|(\mathcal{P}_{T_{\bm{Z}_t}} - \mathcal{P}_{T_{\bm{Z}_\natural}})(\bm{Y})\|_{\mathsf{F}} \le
\frac{2\|\bm{Z}_t - \bm{Z}_\natural\|_{\mathsf{F}}}{\sigma_r}\|\bm{Y}\|_{\mathsf{F}}.$$ -/
theorem IsPosCompactSVD.frobenius_norm_tangentProj_sub_le {m n : Type*} [Fintype m] [Fintype n]
    {r : ℕ} {U : Matrix m (Fin r) ℂ} {σ : Fin r → ℝ} {V : Matrix n (Fin r) ℂ}
    {Z_nat : Matrix m n ℂ} (hSVD : IsPosCompactSVD U σ V Z_nat)
    {σ_r : ℝ} (hσ_pos : 0 < σ_r) (hσ_le : ∀ i : Fin r, σ_r ≤ σ i)
    {Z_t : Matrix m n ℂ} (hrank : Z_t.rank ≤ r) (Y : Matrix m n ℂ) :
    ‖tangentProj Z_t Y - tangentProj Z_nat Y‖ ≤
      (2 * ‖Z_t - Z_nat‖ / σ_r) * ‖Y‖ := by
  classical
  open scoped ComplexOrder in
  have hsplit : tangentProj Z_t Y - tangentProj Z_nat Y =
      ((colProj Z_t - colProj Z_nat) * Y) * (1 - rowProj Z_nat) +
        (1 - colProj Z_t) * (Y * (rowProj Z_t - rowProj Z_nat)) := by
    have h1 : tangentProj Z_t Y - tangentProj Z_nat Y =
        tangentComplProj Z_nat Y - tangentComplProj Z_t Y := by
      simp only [tangentComplProj_def]
      abel
    rw [h1, tangentComplProj_eq_mul, tangentComplProj_eq_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have htr_col : (colProj Z_t).trace.re ≤ (colProj Z_nat).trace.re := by
    rw [trace_eq_rank_of_idempotent (colProj_mul_self Z_t),
      trace_eq_rank_of_idempotent (colProj_mul_self Z_nat)]
    simp only [Complex.natCast_re, Nat.cast_le]
    have hcol_nat : (colProj Z_nat).rank = r := by
      rw [← IsPosCompactSVD.rank_eq hSVD]
      exact le_antisymm (Matrix.rank_mul_le_left Z_nat Z_nat.pinv)
        (by simpa only [colProj_mul_matrix] using
          Matrix.rank_mul_le_left (colProj Z_nat) Z_nat)
    rw [hcol_nat]
    exact (Matrix.rank_mul_le_left Z_t Z_t.pinv).trans hrank
  have htr_row : (rowProj Z_t).trace.re ≤ (rowProj Z_nat).trace.re := by
    rw [trace_eq_rank_of_idempotent (rowProj_mul_self Z_t),
      trace_eq_rank_of_idempotent (rowProj_mul_self Z_nat)]
    simp only [Complex.natCast_re, Nat.cast_le]
    have hrow_nat : (rowProj Z_nat).rank = r := by
      rw [← IsPosCompactSVD.rank_eq hSVD]
      exact le_antisymm (Matrix.rank_mul_le_right Z_nat.pinv Z_nat)
        (by simpa only [matrix_mul_rowProj] using
          Matrix.rank_mul_le_right Z_nat (rowProj Z_nat))
    rw [hrow_nat]
    exact (Matrix.rank_mul_le_right Z_t.pinv Z_t).trans hrank
  have hcol_gap : ‖(1 - colProj Z_t) * colProj Z_nat‖ ≤ ‖Z_t - Z_nat‖ / σ_r := by
    have hfac : (1 - colProj Z_t) * colProj Z_nat =
        ((1 - colProj Z_t) * (Z_nat - Z_t)) * Z_nat.pinv := by
      calc (1 - colProj Z_t) * colProj Z_nat
          = ((1 - colProj Z_t) * Z_nat) * Z_nat.pinv :=
            (Matrix.mul_assoc (1 - colProj Z_t) Z_nat Z_nat.pinv).symm
        _ = ((1 - colProj Z_t) * (Z_nat - Z_t)) * Z_nat.pinv := by
            rw [Matrix.mul_sub, one_sub_colProj_mul_matrix, sub_zero]
    rw [hfac]
    refine (IsPosCompactSVD.frobenius_norm_mul_pinv_le hSVD hσ_pos hσ_le _).trans ?_
    refine div_le_div_of_nonneg_right ?_ hσ_pos.le
    rw [norm_sub_rev Z_t Z_nat]
    exact frobenius_norm_one_sub_proj_mul_le (colProj_mul_self Z_t) (colProj_isHermitian Z_t) _
  have hrow_gap : ‖rowProj Z_nat * (1 - rowProj Z_t)‖ ≤ ‖Z_t - Z_nat‖ / σ_r := by
    have hfac : rowProj Z_nat * (1 - rowProj Z_t) =
        Z_nat.pinv * ((Z_nat - Z_t) * (1 - rowProj Z_t)) := by
      calc rowProj Z_nat * (1 - rowProj Z_t)
          = Z_nat.pinv * (Z_nat * (1 - rowProj Z_t)) :=
            Matrix.mul_assoc Z_nat.pinv Z_nat (1 - rowProj Z_t)
        _ = Z_nat.pinv * ((Z_nat - Z_t) * (1 - rowProj Z_t)) := by
            rw [Matrix.sub_mul, matrix_mul_one_sub_rowProj, sub_zero]
    rw [hfac]
    refine (IsPosCompactSVD.frobenius_norm_pinv_mul_le hSVD hσ_pos hσ_le _).trans ?_
    refine div_le_div_of_nonneg_right ?_ hσ_pos.le
    rw [norm_sub_rev Z_t Z_nat]
    exact frobenius_norm_mul_one_sub_proj_le (rowProj_mul_self Z_t) (rowProj_isHermitian Z_t) _
  have hterm1 : ‖((colProj Z_t - colProj Z_nat) * Y) * (1 - rowProj Z_nat)‖ ≤
      (‖Z_t - Z_nat‖ / σ_r) * ‖Y‖ := by
    refine (frobenius_norm_mul_one_sub_proj_le (rowProj_mul_self Z_nat)
      (rowProj_isHermitian Z_nat) _).trans ?_
    refine (frobenius_norm_sub_proj_mul_le (colProj_mul_self Z_nat) (colProj_isHermitian Z_nat)
      (colProj_mul_self Z_t) (colProj_isHermitian Z_t) htr_col Y).trans ?_
    exact mul_le_mul_of_nonneg_right hcol_gap (norm_nonneg _)
  have hterm2 : ‖(1 - colProj Z_t) * (Y * (rowProj Z_t - rowProj Z_nat))‖ ≤
      (‖Z_t - Z_nat‖ / σ_r) * ‖Y‖ := by
    refine (frobenius_norm_one_sub_proj_mul_le (colProj_mul_self Z_t)
      (colProj_isHermitian Z_t) _).trans ?_
    refine (frobenius_norm_mul_sub_proj_le (rowProj_mul_self Z_nat) (rowProj_isHermitian Z_nat)
      (rowProj_mul_self Z_t) (rowProj_isHermitian Z_t) htr_row Y).trans ?_
    exact mul_le_mul_of_nonneg_right hrow_gap (norm_nonneg _)
  rw [hsplit]
  calc ‖((colProj Z_t - colProj Z_nat) * Y) * (1 - rowProj Z_nat) +
          (1 - colProj Z_t) * (Y * (rowProj Z_t - rowProj Z_nat))‖
      ≤ ‖((colProj Z_t - colProj Z_nat) * Y) * (1 - rowProj Z_nat)‖ +
          ‖(1 - colProj Z_t) * (Y * (rowProj Z_t - rowProj Z_nat))‖ := norm_add_le _ _
    _ ≤ (‖Z_t - Z_nat‖ / σ_r) * ‖Y‖ + (‖Z_t - Z_nat‖ / σ_r) * ‖Y‖ := add_le_add hterm1 hterm2
    _ = (2 * ‖Z_t - Z_nat‖ / σ_r) * ‖Y‖ := by ring

/-- Product-manifold normal-space bound (`iccFIHT.tex`, lines 649–653):
if $\bm{Z}_{k,\natural}$ has minimum singular value $\sigma_{k,r} > 0$ and
$\|\bm{Z}_{k,t} - \bm{Z}_{k,\natural}\|_{\mathsf{F}} / \sigma_{k,r} \le \delta$ for all $k$, then
$$\|(\mathcal{I} - \mathcal{P}_{\mathcal{S}_t})(\bm{Z}_\natural)\|_{\mathsf{F}} \le
\delta \|\bm{Z}_t - \bm{Z}_\natural\|_{\mathsf{F}}.$$ -/
theorem prodFrobNorm_tangentComplProj_le {m n : Type*} [Fintype m] [Fintype n]
    {K r : ℕ}
    {U : Fin K → Matrix m (Fin r) ℂ} {σ : Fin K → Fin r → ℝ} {V : Fin K → Matrix n (Fin r) ℂ}
    {Z_nat : Fin K → Matrix m n ℂ}
    (hSVD : ∀ k : Fin K, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k))
    {σ_r : Fin K → ℝ} (hσ_pos : ∀ k : Fin K, 0 < σ_r k)
    (hσ_le : ∀ (k : Fin K) (i : Fin r), σ_r k ≤ σ k i)
    {Z_t : Fin K → Matrix m n ℂ} {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (hrel : ∀ k : Fin K, ‖Z_t k - Z_nat k‖ / σ_r k ≤ δ) :
    prodFrobNorm (fun k ↦ tangentComplProj (Z_t k) (Z_nat k)) ≤
      δ * prodFrobNorm (fun k ↦ Z_t k - Z_nat k) := by
  refine (sq_le_sq₀ (prodFrobNorm_nonneg _)
    (mul_nonneg hδ_nonneg (prodFrobNorm_nonneg _))).mp ?_
  rw [prodFrobNorm_sq, mul_pow, prodFrobNorm_sq, prodFrobNormSq_def, prodFrobNormSq_def,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk : ‖tangentComplProj (Z_t k) (Z_nat k)‖ ≤ δ * ‖Z_t k - Z_nat k‖ := by
    calc ‖tangentComplProj (Z_t k) (Z_nat k)‖
        ≤ ‖Z_t k - Z_nat k‖ ^ 2 / σ_r k :=
          IsPosCompactSVD.frobenius_norm_tangentComplProj_le (hSVD k) (hσ_pos k) (hσ_le k) (Z_t k)
      _ = (‖Z_t k - Z_nat k‖ / σ_r k) * ‖Z_t k - Z_nat k‖ := by ring
      _ ≤ δ * ‖Z_t k - Z_nat k‖ :=
          mul_le_mul_of_nonneg_right (hrel k) (norm_nonneg _)
  calc ‖tangentComplProj (Z_t k) (Z_nat k)‖ ^ 2
      ≤ (δ * ‖Z_t k - Z_nat k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
    _ = δ ^ 2 * ‖Z_t k - Z_nat k‖ ^ 2 := mul_pow _ _ 2

/-- Product-manifold tangent-space perturbation bound (`iccFIHT.tex`, lines 716–723):
if $\bm{Z}_{k,\natural}$ has minimum singular value $\sigma_{k,r} > 0$,
$\mathrm{rank}(\bm{Z}_{k,t}) \le r$, and
$\|\bm{Z}_{k,t} - \bm{Z}_{k,\natural}\|_{\mathsf{F}} / \sigma_{k,r} \le \delta$ for all $k$, then
$$\|(\mathcal{P}_{\mathcal{S}_t} - \mathcal{P}_{\mathcal{S}})(\bm{Y})\|_{\mathsf{F}} \le
2 \delta \|\bm{Y}\|_{\mathsf{F}}.$$ -/
theorem prodFrobNorm_tangentProj_sub_le {m n : Type*} [Fintype m] [Fintype n]
    {K r : ℕ}
    {U : Fin K → Matrix m (Fin r) ℂ} {σ : Fin K → Fin r → ℝ} {V : Fin K → Matrix n (Fin r) ℂ}
    {Z_nat : Fin K → Matrix m n ℂ}
    (hSVD : ∀ k : Fin K, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k))
    {σ_r : Fin K → ℝ} (hσ_pos : ∀ k : Fin K, 0 < σ_r k)
    (hσ_le : ∀ (k : Fin K) (i : Fin r), σ_r k ≤ σ k i)
    {Z_t : Fin K → Matrix m n ℂ} (hrank : ∀ k : Fin K, (Z_t k).rank ≤ r)
    {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (hrel : ∀ k : Fin K, ‖Z_t k - Z_nat k‖ / σ_r k ≤ δ)
    (Y : Fin K → Matrix m n ℂ) :
    prodFrobNorm (fun k ↦ tangentProj (Z_t k) (Y k) - tangentProj (Z_nat k) (Y k)) ≤
      2 * δ * prodFrobNorm Y := by
  refine (sq_le_sq₀ (prodFrobNorm_nonneg _)
    (mul_nonneg (mul_nonneg zero_le_two hδ_nonneg) (prodFrobNorm_nonneg _))).mp ?_
  rw [prodFrobNorm_sq, mul_pow, prodFrobNorm_sq, prodFrobNormSq_def, prodFrobNormSq_def,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk : ‖tangentProj (Z_t k) (Y k) - tangentProj (Z_nat k) (Y k)‖ ≤
      (2 * δ) * ‖Y k‖ := by
    calc ‖tangentProj (Z_t k) (Y k) - tangentProj (Z_nat k) (Y k)‖
        ≤ (2 * ‖Z_t k - Z_nat k‖ / σ_r k) * ‖Y k‖ :=
          IsPosCompactSVD.frobenius_norm_tangentProj_sub_le (hSVD k) (hσ_pos k) (hσ_le k)
            (hrank k) (Y k)
      _ = (2 * (‖Z_t k - Z_nat k‖ / σ_r k)) * ‖Y k‖ := by ring
      _ ≤ (2 * δ) * ‖Y k‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrel k) zero_le_two)
            (norm_nonneg _)
  calc ‖tangentProj (Z_t k) (Y k) - tangentProj (Z_nat k) (Y k)‖ ^ 2
      ≤ ((2 * δ) * ‖Y k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
    _ = (2 * δ) ^ 2 * ‖Y k‖ ^ 2 := mul_pow _ _ 2

end TangentPerturbation

/-! ### 2. Tangent-Space Restricted Isometry and Lemma VI.2 (`iccFIHT.tex`, lines 686–756) -/

section UsefulLemmas

open scoped Matrix.Norms.Frobenius in
theorem prodFrobNorm_le_of_component_le {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    {X Y : Fin K → Matrix m n ℂ} (h : ∀ k : Fin K, ‖X k‖ ≤ ‖Y k‖) :
    prodFrobNorm X ≤ prodFrobNorm Y := by
  refine (sq_le_sq₀ (prodFrobNorm_nonneg _) (prodFrobNorm_nonneg _)).mp ?_
  rw [prodFrobNorm_sq, prodFrobNorm_sq, prodFrobNormSq_def, prodFrobNormSq_def]
  refine Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h k) 2

theorem normHankelProj_add {s n n₁ n₂ : ℕ} (hn : n₁ + n₂ = n + 1)
    (Z W : Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    normHankelProj hn (Z + W) = normHankelProj hn Z + normHankelProj hn W := by
  rw [normHankelProj_def, normHankelAdjoint_add, normHankelLift_add, ← normHankelProj_def,
    ← normHankelProj_def]

theorem jointMeasAdjoint_add {K n s : ℕ} (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (y₁ y₂ : Fin n → ℂ) (k : Fin K) :
    jointMeasAdjoint B (fun j ↦ y₁ j + y₂ j) k =
      jointMeasAdjoint B y₁ k + jointMeasAdjoint B y₂ k := by
  ext p j
  simp only [jointMeasAdjoint_apply, Matrix.add_apply, measAdjoint_apply]
  ring

/-- The tangent-space measurement deviation operator (`iccFIHT.tex`, lines 626, 638, 690, 702, 734):
$$\mathcal{M}_{\bm{Z}}(\bm{Y}) =
\mathcal{P}_{\mathcal{S}_{\bm{Z}}}\widetilde{\mathcal{G}}(\mathcal{I} - \mathcal{A}^*\mathcal{A})
\widetilde{\mathcal{G}}^*\mathcal{P}_{\mathcal{S}_{\bm{Z}}}(\bm{Y}).$$ -/
noncomputable def riemannianMeasOp {K n s n₁ n₂ : ℕ}
    (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
  let X : Fin K → Matrix (Fin s) (Fin n) ℂ :=
    fun k ↦ normHankelAdjoint n (tangentProj (Z k) (Y k))
  fun k ↦ tangentProj (Z k)
    (normHankelLift hn (X k - jointMeasAdjoint B (jointMeasOp B X) k))

theorem riemannianMeasOp_def {K n s n₁ n₂ : ℕ}
    (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) (k : Fin K) :
    riemannianMeasOp hn B Z Y k =
      tangentProj (Z k) (normHankelLift hn
        (normHankelAdjoint n (tangentProj (Z k) (Y k)) -
          jointMeasAdjoint B
            (jointMeasOp B (fun l ↦ normHankelAdjoint n (tangentProj (Z l) (Y l)))) k)) :=
  rfl

/-- **Tangent-space Restricted Isometry Property (`\label{lemma: T-RIP}`, `iccFIHT.tex`,
lines 686–692):**
$$\left\|\mathcal{P}_{\mathcal{S}}\widetilde{\mathcal{G}}(\mathcal{A}^*\mathcal{A} - \mathcal{I})
\widetilde{\mathcal{G}}^*\mathcal{P}_{\mathcal{S}}(\bm{Y})\right\|_{\mathsf{F}} \le
\varepsilon \|\bm{Y}\|_{\mathsf{F}} \qquad \forall \bm{Y}.$$ -/
def HasTangentRIP {K n s n₁ n₂ : ℕ}
    (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ,
    prodFrobNorm (riemannianMeasOp hn B Z_nat Y) ≤ ε * prodFrobNorm Y

theorem hasTangentRIP_def {K n s n₁ n₂ : ℕ}
    (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (ε : ℝ) :
    HasTangentRIP hn B Z_nat ε ↔
      0 ≤ ε ∧ ∀ Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ,
        prodFrobNorm (riemannianMeasOp hn B Z_nat Y) ≤ ε * prodFrobNorm Y := Iff.rfl

@[simp, grind =]
theorem hasTangentRIP_iff {K n s n₁ n₂ : ℕ}
    {hn : n₁ + n₂ = n + 1}
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    {ε : ℝ} :
    HasTangentRIP hn B Z_nat ε ↔
      0 ≤ ε ∧ ∀ Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ,
        prodFrobNorm (riemannianMeasOp hn B Z_nat Y) ≤ ε * prodFrobNorm Y := Iff.rfl

/-- Cauchy–Schwarz inequality on the product matrix space $\prod_{k=1}^K \mathbb{C}^{m \times n}$:
$\left|\sum_{k=1}^K \mathrm{Re}\langle \bm{X}_k, \bm{Y}_k \rangle_{\mathsf{F}}\right| \le
\|\bm{X}\|_{\mathsf{F}} \|\bm{Y}\|_{\mathsf{F}}$. -/
theorem abs_sum_re_frobInner_le {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Fin K → Matrix m n ℂ) :
    |∑ k : Fin K, (frobInner (X k) (Y k)).re| ≤ prodFrobNorm X * prodFrobNorm Y := by
  open scoped Matrix.Norms.Frobenius in
  have h1 : |∑ k : Fin K, (frobInner (X k) (Y k)).re| ≤
      ∑ k : Fin K, ‖X k‖ * ‖Y k‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact (Complex.abs_re_le_norm _).trans (norm_frobInner_le (X k) (Y k))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖X k‖) (fun k ↦ ‖Y k‖)
  refine (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (prodFrobNorm_nonneg _) (prodFrobNorm_nonneg _))).mp ?_
  rw [mul_pow, prodFrobNorm_sq, prodFrobNorm_sq, prodFrobNormSq_def, prodFrobNormSq_def]
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans h2

/-- Cauchy–Schwarz inequality on $\mathbb{C}^n$:
$\left|\mathrm{Re}\sum_{j=1}^n \overline{x_j}\, y_j\right| \le
\|\bm{x}\|_2 \|\bm{y}\|_2$. -/
theorem abs_re_sum_star_mul_le {n : ℕ} (x y : Fin n → ℂ) :
    |(∑ j : Fin n, star (x j) * y j).re| ≤ vecL2Norm x * vecL2Norm y := by
  have h1 : |(∑ j : Fin n, star (x j) * y j).re| ≤ ∑ j : Fin n, ‖x j‖ * ‖y j‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun j _ ↦ by rw [norm_mul, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖x j‖) (fun j ↦ ‖y j‖)
  refine (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _))).mp ?_
  rw [mul_pow, vecL2Norm_sq, vecL2Norm_sq, vecL2NormSq_def, vecL2NormSq_def]
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans h2

/-- Adjoint duality between $\mathcal{A}\widetilde{\mathcal{G}}^*\mathcal{P}_{\mathcal{S}_{\bm{Z}}}$
and $\mathcal{P}_{\mathcal{S}_{\bm{Z}}}\widetilde{\mathcal{G}}\mathcal{A}^*$:
if $\|\mathcal{A}\widetilde{\mathcal{G}}^*\mathcal{P}_{\mathcal{S}_{\bm{Z}}}(\bm{Y})\|_2 \le
C \|\bm{Y}\|_{\mathsf{F}}$ for all $\bm{Y}$, then
$\|\mathcal{P}_{\mathcal{S}_{\bm{Z}}}\widetilde{\mathcal{G}}\mathcal{A}^*(\bm{y})\|_{\mathsf{F}} \le
C \|\bm{y}\|_2$ for all $\bm{y} \in \mathbb{C}^n$. -/
theorem prodFrobNorm_tangentProj_normHankelLift_jointMeasAdjoint_le_of_dual
    {K n s n₁ n₂ : ℕ}
    (hn : n₁ + n₂ = n + 1)
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ)
    (Z : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hdual : ∀ Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ,
      vecL2Norm (jointMeasOp B (fun k ↦ normHankelAdjoint n (tangentProj (Z k) (Y k)))) ≤
        C * prodFrobNorm Y)
    (y : Fin n → ℂ) :
    prodFrobNorm (fun k ↦ tangentProj (Z k) (normHankelLift hn (jointMeasAdjoint B y k))) ≤
      C * vecL2Norm y := by
  open scoped Matrix.Norms.Frobenius in
  let Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
    fun k ↦ tangentProj (Z k) (normHankelLift hn (jointMeasAdjoint B y k))
  by_cases hY : prodFrobNorm Y = 0
  · rw [hY]
    exact mul_nonneg hC (vecL2Norm_nonneg y)
  have hY_pos : 0 < prodFrobNorm Y := lt_of_le_of_ne (prodFrobNorm_nonneg Y) (Ne.symm hY)
  have hid : prodFrobNorm Y ^ 2 =
      (∑ j : Fin n, star (jointMeasOp B
        (fun k ↦ normHankelAdjoint n (tangentProj (Z k) (Y k))) j) * y j).re := by
    rw [prodFrobNorm_sq, prodFrobNormSq_def,
      ← sum_frobInner_jointMeasAdjoint_right B
        (fun k ↦ normHankelAdjoint n (tangentProj (Z k) (Y k))) y,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← frobInner_self_re (Y k)]
    congr 1
    rw [frobInner_normHankelAdjoint_left hn, ← frobInner_tangentProj_selfAdj]
  have hle : prodFrobNorm Y ^ 2 ≤ (C * prodFrobNorm Y) * vecL2Norm y := by
    calc prodFrobNorm Y ^ 2
        = (∑ j : Fin n, star (jointMeasOp B
            (fun k ↦ normHankelAdjoint n (tangentProj (Z k) (Y k))) j) * y j).re := hid
      _ ≤ |(∑ j : Fin n, star (jointMeasOp B
            (fun k ↦ normHankelAdjoint n (tangentProj (Z k) (Y k))) j) * y j).re| :=
          le_abs_self _
      _ ≤ vecL2Norm (jointMeasOp B
            (fun k ↦ normHankelAdjoint n (tangentProj (Z k) (Y k)))) * vecL2Norm y :=
          abs_re_sum_star_mul_le _ _
      _ ≤ (C * prodFrobNorm Y) * vecL2Norm y :=
          mul_le_mul_of_nonneg_right (hdual Y) (vecL2Norm_nonneg y)
  have hle' : prodFrobNorm Y * prodFrobNorm Y ≤ prodFrobNorm Y * (C * vecL2Norm y) := by
    linarith [sq (prodFrobNorm Y)]
  exact le_of_mul_le_mul_left hle' hY_pos

private lemma norm_sq_eq_star_mul_re (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
    sub_neg_eq_add]

/-- **First step of Lemma VI.2 (`iccFIHT.tex`, lines 706–713):**
conditioned on Lemma VI.1 (`HasTangentRIP`), for every $\bm{Y}$,
$$\|\mathcal{A}\widetilde{\mathcal{G}}^*\mathcal{P}_{\mathcal{S}}(\bm{Y})\|_2 \le
\sqrt{1 + \varepsilon}\,\|\bm{Y}\|_{\mathsf{F}}.$$ -/
theorem vecL2Norm_jointMeasOp_tangentProj_nat_le {K n s n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    {ε : ℝ} (hRIP : HasTangentRIP hn B Z_nat ε)
    (Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    vecL2Norm (jointMeasOp B (fun k ↦ normHankelAdjoint n (tangentProj (Z_nat k) (Y k)))) ≤
      Real.sqrt (1 + ε) * prodFrobNorm Y := by
  open scoped Matrix.Norms.Frobenius in
  let X : Fin K → Matrix (Fin s) (Fin n) ℂ :=
    fun k ↦ normHankelAdjoint n (tangentProj (Z_nat k) (Y k))
  have h1e : 0 ≤ 1 + ε := by linarith [hRIP.1]
  refine (sq_le_sq₀ (vecL2Norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (prodFrobNorm_nonneg _))).mp ?_
  rw [vecL2Norm_sq, mul_pow, Real.sq_sqrt h1e]
  have hid : vecL2NormSq (jointMeasOp B X) =
      (∑ k : Fin K, ‖X k‖ ^ 2) -
        ∑ k : Fin K, (frobInner (Y k) (riemannianMeasOp hn B Z_nat Y k)).re := by
    have hsum1 : vecL2NormSq (jointMeasOp B X) =
        ∑ k : Fin K, (frobInner (X k) (jointMeasAdjoint B (jointMeasOp B X) k)).re := by
      have h := congrArg Complex.re
        (sum_frobInner_jointMeasAdjoint_right B X (jointMeasOp B X))
      rw [Complex.re_sum, Complex.re_sum] at h
      rw [vecL2NormSq_def, h]
      refine Finset.sum_congr rfl fun j _ ↦ norm_sq_eq_star_mul_re (jointMeasOp B X j)
    rw [hsum1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [riemannianMeasOp_def, ← frobInner_tangentProj_selfAdj,
      ← frobInner_normHankelAdjoint_left hn, frobInner_sub_right, Complex.sub_re,
      ← frobInner_self_re]
    ring
  have hXle : ∑ k : Fin K, ‖X k‖ ^ 2 ≤ prodFrobNorm Y ^ 2 := by
    rw [prodFrobNorm_sq, prodFrobNormSq_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk : ‖X k‖ ≤ ‖Y k‖ :=
      (frobenius_norm_normHankelAdjoint_le hn₁ hn₂ hn _).trans
        (frobenius_norm_tangentProj_le (Z_nat k) (Y k))
    exact pow_le_pow_left₀ (norm_nonneg _) hk 2
  have hinner : -(∑ k : Fin K, (frobInner (Y k) (riemannianMeasOp hn B Z_nat Y k)).re) ≤
      ε * prodFrobNorm Y ^ 2 := by
    calc -(∑ k : Fin K, (frobInner (Y k) (riemannianMeasOp hn B Z_nat Y k)).re)
        ≤ |∑ k : Fin K, (frobInner (Y k) (riemannianMeasOp hn B Z_nat Y k)).re| :=
          neg_le_abs _
      _ ≤ prodFrobNorm Y * prodFrobNorm (riemannianMeasOp hn B Z_nat Y) :=
          abs_sum_re_frobInner_le Y _
      _ ≤ prodFrobNorm Y * (ε * prodFrobNorm Y) :=
          mul_le_mul_of_nonneg_left (hRIP.2 Y) (prodFrobNorm_nonneg Y)
      _ = ε * prodFrobNorm Y ^ 2 := by ring
  linarith

/-- Dual bound at the ground-truth tangent space $\mathcal{S}$:
under Lemma VI.1 (`HasTangentRIP`),
$$\|\mathcal{P}_{\mathcal{S}}\widetilde{\mathcal{G}}\mathcal{A}^*(\bm{y})\|_{\mathsf{F}} \le
\sqrt{1 + \varepsilon}\,\|\bm{y}\|_2.$$ -/
theorem prodFrobNorm_tangentProj_nat_jointMeasAdjoint_le {K n s n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    {ε : ℝ} (hRIP : HasTangentRIP hn B Z_nat ε) (y : Fin n → ℂ) :
    prodFrobNorm (fun k ↦ tangentProj (Z_nat k) (normHankelLift hn (jointMeasAdjoint B y k))) ≤
      Real.sqrt (1 + ε) * vecL2Norm y :=
  prodFrobNorm_tangentProj_normHankelLift_jointMeasAdjoint_le_of_dual hn B Z_nat
    (Real.sqrt_nonneg _) (vecL2Norm_jointMeasOp_tangentProj_nat_le hn₁ hn₂ hn hRIP) y

open scoped Matrix.Norms.Frobenius in
/-- **First conclusion of Lemma VI.2 (`iccFIHT.tex`, line 701, lines 725–731):**
if $\max_k \frac{\|\bm{Z}_{k,t} - \bm{Z}_{k,\natural}\|_{\mathsf{F}}}{\sigma_r(\bm{Z}_{k,\natural})}
\le \frac{\varepsilon}{\sqrt{K \mu_0 s (1 + \varepsilon)}}$, then conditioned on Lemma VI.1
(`HasTangentRIP`) and $\mu_0$-incoherence (`HasMu0IncoherentColumns`),
$$\|\mathcal{A}\widetilde{\mathcal{G}}^*\mathcal{P}_{\mathcal{S}_t}(\bm{Y})\|_2 \le
3 \sqrt{1 + \varepsilon}\,\|\bm{Y}\|_{\mathsf{F}}.$$ -/
theorem vecL2Norm_jointMeasOp_tangentProj_iter_le {K n s n₁ n₂ r : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ}
    {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hSVD : ∀ k : Fin K, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k))
    {σ_r : Fin K → ℝ} (hσ_pos : ∀ k : Fin K, 0 < σ_r k)
    (hσ_le : ∀ (k : Fin K) (i : Fin r), σ_r k ≤ σ k i)
    {Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hrank : ∀ k : Fin K, (Z_t k).rank ≤ r)
    {ε : ℝ} (hRIP : HasTangentRIP hn B Z_nat ε)
    (hrel : ∀ k : Fin K,
      ‖Z_t k - Z_nat k‖ / σ_r k ≤ ε / Real.sqrt (K * μ₀ * s * (1 + ε)))
    (Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    vecL2Norm (jointMeasOp B (fun k ↦ normHankelAdjoint n (tangentProj (Z_t k) (Y k)))) ≤
      3 * Real.sqrt (1 + ε) * prodFrobNorm Y := by
  have hε : 0 ≤ ε := hRIP.1
  have h1e : 0 < 1 + ε := by linarith
  have hKμs : 0 ≤ (K : ℝ) * μ₀ * s := by positivity [hB.mu0_nonneg]
  have hδ : 0 ≤ ε / Real.sqrt (K * μ₀ * s * (1 + ε)) :=
    div_nonneg hε (Real.sqrt_nonneg _)
  let diffY : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
    fun k ↦ tangentProj (Z_t k) (Y k) - tangentProj (Z_nat k) (Y k)
  let natY : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
    fun k ↦ tangentProj (Z_nat k) (Y k)
  have hsplit : jointMeasOp B (fun k ↦ normHankelAdjoint n (tangentProj (Z_t k) (Y k))) =
      jointMeasOp B (fun k ↦ normHankelAdjoint n (diffY k)) +
        jointMeasOp B (fun k ↦ normHankelAdjoint n (natY k)) := by
    ext j
    simp only [Pi.add_apply, jointMeasOp_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : tangentProj (Z_t k) (Y k) = diffY k + natY k :=
      (sub_add_cancel (tangentProj (Z_t k) (Y k)) (tangentProj (Z_nat k) (Y k))).symm
    rw [hk, normHankelAdjoint_add, measOp_add, Pi.add_apply]
  rw [hsplit]
  have htri := vecL2Norm_add_le
    (jointMeasOp B (fun k ↦ normHankelAdjoint n (diffY k)))
    (jointMeasOp B (fun k ↦ normHankelAdjoint n (natY k)))
  have hterm1 : vecL2Norm (jointMeasOp B (fun k ↦ normHankelAdjoint n (diffY k))) ≤
      2 * Real.sqrt (1 + ε) * prodFrobNorm Y := by
    have h1 := vecL2Norm_jointMeasOp_normHankelAdjoint_le hn₁ hn₂ hn hB diffY
    have h2 := prodFrobNorm_tangentProj_sub_le hSVD hσ_pos hσ_le hrank hδ hrel Y
    have hcoeff : Real.sqrt (K * μ₀ * s) *
        (2 * (ε / Real.sqrt (K * μ₀ * s * (1 + ε)))) ≤ 2 * Real.sqrt (1 + ε) := by
      rw [Real.sqrt_mul hKμs]
      by_cases h0 : Real.sqrt (K * μ₀ * s) = 0
      · rw [h0, zero_mul]
        positivity
      · have hcancel : Real.sqrt (K * μ₀ * s) *
            (2 * (ε / (Real.sqrt (K * μ₀ * s) * Real.sqrt (1 + ε)))) =
            2 * (ε / Real.sqrt (1 + ε)) := by
          field_simp [h0]
        rw [hcancel]
        have hle : ε / Real.sqrt (1 + ε) ≤ Real.sqrt (1 + ε) := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr h1e), Real.mul_self_sqrt h1e.le]
          linarith
        linarith
    calc vecL2Norm (jointMeasOp B (fun k ↦ normHankelAdjoint n (diffY k)))
        ≤ Real.sqrt (K * μ₀ * s) * prodFrobNorm diffY := h1
      _ ≤ Real.sqrt (K * μ₀ * s) *
            ((2 * (ε / Real.sqrt (K * μ₀ * s * (1 + ε)))) * prodFrobNorm Y) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = (Real.sqrt (K * μ₀ * s) *
            (2 * (ε / Real.sqrt (K * μ₀ * s * (1 + ε))))) * prodFrobNorm Y := by ring
      _ ≤ (2 * Real.sqrt (1 + ε)) * prodFrobNorm Y :=
          mul_le_mul_of_nonneg_right hcoeff (prodFrobNorm_nonneg Y)
  have hterm2 := vecL2Norm_jointMeasOp_tangentProj_nat_le hn₁ hn₂ hn hRIP Y
  linarith

open scoped Matrix.Norms.Frobenius in
/-- Dual operator norm bound at the iterate tangent space $\mathcal{S}_t$
(`iccFIHT.tex`, line 657):
under the hypotheses of Lemma VI.2,
$$\|\mathcal{P}_{\mathcal{S}_t}\widetilde{\mathcal{G}}\mathcal{A}^*(\bm{y})\|_{\mathsf{F}} \le
3 \sqrt{1 + \varepsilon}\,\|\bm{y}\|_2.$$ -/
theorem prodFrobNorm_tangentProj_iter_jointMeasAdjoint_le {K n s n₁ n₂ r : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ}
    {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hSVD : ∀ k : Fin K, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k))
    {σ_r : Fin K → ℝ} (hσ_pos : ∀ k : Fin K, 0 < σ_r k)
    (hσ_le : ∀ (k : Fin K) (i : Fin r), σ_r k ≤ σ k i)
    {Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hrank : ∀ k : Fin K, (Z_t k).rank ≤ r)
    {ε : ℝ} (hRIP : HasTangentRIP hn B Z_nat ε)
    (hrel : ∀ k : Fin K,
      ‖Z_t k - Z_nat k‖ / σ_r k ≤ ε / Real.sqrt (K * μ₀ * s * (1 + ε)))
    (y : Fin n → ℂ) :
    prodFrobNorm (fun k ↦ tangentProj (Z_t k) (normHankelLift hn (jointMeasAdjoint B y k))) ≤
      3 * Real.sqrt (1 + ε) * vecL2Norm y :=
  prodFrobNorm_tangentProj_normHankelLift_jointMeasAdjoint_le_of_dual hn B Z_t
    (by positivity)
    (vecL2Norm_jointMeasOp_tangentProj_iter_le hn₁ hn₂ hn hB hSVD hσ_pos hσ_le hrank hRIP hrel) y

open scoped Matrix.Norms.Frobenius in
/-- **Second conclusion of Lemma VI.2 (`iccFIHT.tex`, line 702, lines 734–755):**
if $1 \le K \mu_0 s$ and
$\max_k \frac{\|\bm{Z}_{k,t} - \bm{Z}_{k,\natural}\|_{\mathsf{F}}}{\sigma_r(\bm{Z}_{k,\natural})}
\le \frac{\varepsilon}{\sqrt{K \mu_0 s (1 + \varepsilon)}}$, then conditioned on Lemma VI.1
(`HasTangentRIP`) and $\mu_0$-incoherence (`HasMu0IncoherentColumns`),
$$\left\|\mathcal{P}_{\mathcal{S}_t}\widetilde{\mathcal{G}}(\mathcal{I} - \mathcal{A}^*\mathcal{A})
\widetilde{\mathcal{G}}^*\mathcal{P}_{\mathcal{S}_t}(\bm{Y})\right\|_{\mathsf{F}} \le
21 \varepsilon \|\bm{Y}\|_{\mathsf{F}}.$$ -/
theorem prodFrobNorm_riemannianMeasOp_iter_le {K n s n₁ n₂ r : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀)
    (hKμs_ge_one : 1 ≤ (K : ℝ) * μ₀ * s)
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ}
    {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hSVD : ∀ k : Fin K, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k))
    {σ_r : Fin K → ℝ} (hσ_pos : ∀ k : Fin K, 0 < σ_r k)
    (hσ_le : ∀ (k : Fin K) (i : Fin r), σ_r k ≤ σ k i)
    {Z_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    (hrank : ∀ k : Fin K, (Z_t k).rank ≤ r)
    {ε : ℝ} (hRIP : HasTangentRIP hn B Z_nat ε)
    (hrel : ∀ k : Fin K,
      ‖Z_t k - Z_nat k‖ / σ_r k ≤ ε / Real.sqrt (K * μ₀ * s * (1 + ε)))
    (Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    prodFrobNorm (riemannianMeasOp hn B Z_t Y) ≤ 21 * ε * prodFrobNorm Y := by
  have hε : 0 ≤ ε := hRIP.1
  have h1e : 1 ≤ 1 + ε := by linarith
  have h1e_pos : 0 < 1 + ε := by linarith
  have hKμs_nonneg : 0 ≤ (K : ℝ) * μ₀ * s := by linarith
  have hKμs_sqrt_ne : Real.sqrt (K * μ₀ * s) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have h1e_sqrt_ne : Real.sqrt (1 + ε) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr h1e_pos)
  let δ : ℝ := ε / Real.sqrt (K * μ₀ * s * (1 + ε))
  have hδ_nonneg : 0 ≤ δ := div_nonneg hε (Real.sqrt_nonneg _)
  have hδ_le_ε : δ ≤ ε := by
    have hprod : 1 ≤ (K : ℝ) * μ₀ * s * (1 + ε) :=
      one_le_mul_of_one_le_of_one_le hKμs_ge_one h1e
    have hden' : Real.sqrt 1 ≤ Real.sqrt (K * μ₀ * s * (1 + ε)) :=
      Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_one] at hden'
    exact div_le_self hε hden'
  have hδ_mul : Real.sqrt (K * μ₀ * s) * Real.sqrt (1 + ε) * (2 * δ) = 2 * ε := by
    dsimp [δ]
    rw [Real.sqrt_mul hKμs_nonneg]
    field_simp [hKμs_sqrt_ne, h1e_sqrt_ne]
  -- Define the 5 terms in the telescoping decomposition (iccFIHT.tex, lines 738–741)
  let P_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ := fun k ↦ tangentProj (Z_t k) (Y k)
  let P_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ := fun k ↦ tangentProj (Z_nat k) (Y k)
  let diffP : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ := fun k ↦ P_t k - P_nat k
  let GG_t : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
    fun k ↦ normHankelProj hn (P_t k)
  let GG_diff : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
    fun k ↦ normHankelProj hn (diffP k)
  let GAAG_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
    fun k ↦ normHankelLift hn
      (jointMeasAdjoint B (jointMeasOp B (fun l ↦ normHankelAdjoint n (P_nat l))) k)
  let GAAG_diff : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
    fun k ↦ normHankelLift hn
      (jointMeasAdjoint B (jointMeasOp B (fun l ↦ normHankelAdjoint n (diffP l))) k)
  let T1 : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
    fun k ↦ tangentProj (Z_t k) (GG_t k) - tangentProj (Z_nat k) (GG_t k)
  let T2 : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
    fun k ↦ tangentProj (Z_nat k) (GG_diff k)
  let T3 : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
    riemannianMeasOp hn B Z_nat Y
  let T4 : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
    fun k ↦ tangentProj (Z_nat k) (GAAG_nat k) - tangentProj (Z_t k) (GAAG_nat k)
  let T5 : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ :=
    fun k ↦ -(tangentProj (Z_t k) (GAAG_diff k))
  have hdecomp : riemannianMeasOp hn B Z_t Y =
      fun k ↦ T1 k + T2 k + T3 k + T4 k + T5 k := by
    ext k p q
    have hGG : GG_t k = GG_diff k + normHankelProj hn (P_nat k) := by
      dsimp [GG_t, GG_diff]
      rw [show P_t k = diffP k + P_nat k from (sub_add_cancel _ _).symm, normHankelProj_add]
    have hGAAG : normHankelLift hn
        (jointMeasAdjoint B (jointMeasOp B (fun l ↦ normHankelAdjoint n (P_t l))) k) =
        GAAG_diff k + GAAG_nat k := by
      have hop : jointMeasOp B (fun l ↦ normHankelAdjoint n (P_t l)) =
          fun j ↦ jointMeasOp B (fun l ↦ normHankelAdjoint n (diffP l)) j +
            jointMeasOp B (fun l ↦ normHankelAdjoint n (P_nat l)) j := by
        ext j
        simp only [jointMeasOp_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [show P_t l = diffP l + P_nat l from (sub_add_cancel _ _).symm,
          normHankelAdjoint_add, measOp_add, Pi.add_apply]
      rw [hop, jointMeasAdjoint_add, normHankelLift_add]
    have hM_t : riemannianMeasOp hn B Z_t Y k =
        tangentProj (Z_t k) (GG_t k) -
          tangentProj (Z_t k) (GAAG_diff k) - tangentProj (Z_t k) (GAAG_nat k) := by
      rw [riemannianMeasOp_def, normHankelLift_sub, ← normHankelProj_def, hGAAG,
        tangentProj_sub, tangentProj_add, sub_add_eq_sub_sub]
    have hM_nat : T3 k =
        tangentProj (Z_nat k) (normHankelProj hn (P_nat k)) -
          tangentProj (Z_nat k) (GAAG_nat k) := by
      dsimp only [T3]
      rw [riemannianMeasOp_def, normHankelLift_sub, ← normHankelProj_def, tangentProj_sub]
    dsimp [T1, T2, T4, T5]
    rw [hM_t, hM_nat, hGG, tangentProj_add (Z_nat k)]
    simp only [Matrix.add_apply, Matrix.sub_apply]
    ring
  -- Bound each of the 5 terms
  have hT1 : prodFrobNorm T1 ≤ 2 * ε * prodFrobNorm Y := by
    have h1 := prodFrobNorm_tangentProj_sub_le hSVD hσ_pos hσ_le hrank hδ_nonneg hrel GG_t
    have h2 : prodFrobNorm GG_t ≤ prodFrobNorm Y :=
      prodFrobNorm_le_of_component_le fun k ↦
        (frobenius_norm_normHankelProj_le hn₁ hn₂ hn _).trans
          (frobenius_norm_tangentProj_le (Z_t k) (Y k))
    calc prodFrobNorm T1 ≤ 2 * δ * prodFrobNorm GG_t := h1
      _ ≤ 2 * ε * prodFrobNorm Y :=
          mul_le_mul (mul_le_mul_of_nonneg_left hδ_le_ε zero_le_two) h2
            (prodFrobNorm_nonneg _) (by positivity)
  have hT2 : prodFrobNorm T2 ≤ 2 * ε * prodFrobNorm Y := by
    have h1 : prodFrobNorm T2 ≤ prodFrobNorm diffP :=
      prodFrobNorm_le_of_component_le fun k ↦
        (frobenius_norm_tangentProj_le (Z_nat k) _).trans
          (frobenius_norm_normHankelProj_le hn₁ hn₂ hn (diffP k))
    have h2 := prodFrobNorm_tangentProj_sub_le hSVD hσ_pos hσ_le hrank hδ_nonneg hrel Y
    calc prodFrobNorm T2 ≤ 2 * δ * prodFrobNorm Y := h1.trans h2
      _ ≤ 2 * ε * prodFrobNorm Y :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le_ε zero_le_two)
            (prodFrobNorm_nonneg Y)
  have hT3 : prodFrobNorm T3 ≤ ε * prodFrobNorm Y := hRIP.2 Y
  have hT4 : prodFrobNorm T4 ≤ 2 * ε * prodFrobNorm Y := by
    have hrev : prodFrobNorm T4 =
        prodFrobNorm (fun k ↦ tangentProj (Z_t k) (GAAG_nat k) -
          tangentProj (Z_nat k) (GAAG_nat k)) :=
      prodFrobNorm_sub_comm (fun k ↦ tangentProj (Z_nat k) (GAAG_nat k))
        (fun k ↦ tangentProj (Z_t k) (GAAG_nat k))
    rw [hrev]
    have h1 := prodFrobNorm_tangentProj_sub_le hSVD hσ_pos hσ_le hrank hδ_nonneg hrel GAAG_nat
    have h2 := prodFrobNorm_normHankelLift_jointMeasAdjoint_le hn₁ hn₂ hn hB
      (jointMeasOp B (fun l ↦ normHankelAdjoint n (P_nat l)))
    have h3 := vecL2Norm_jointMeasOp_tangentProj_nat_le hn₁ hn₂ hn hRIP Y
    calc prodFrobNorm (fun k ↦ tangentProj (Z_t k) (GAAG_nat k) -
            tangentProj (Z_nat k) (GAAG_nat k))
        ≤ 2 * δ * prodFrobNorm GAAG_nat := h1
      _ ≤ 2 * δ * (Real.sqrt (K * μ₀ * s) *
            vecL2Norm (jointMeasOp B (fun l ↦ normHankelAdjoint n (P_nat l)))) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two hδ_nonneg)
      _ ≤ 2 * δ * (Real.sqrt (K * μ₀ * s) * (Real.sqrt (1 + ε) * prodFrobNorm Y)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
            (mul_nonneg zero_le_two hδ_nonneg)
      _ = (Real.sqrt (K * μ₀ * s) * Real.sqrt (1 + ε) * (2 * δ)) * prodFrobNorm Y := by ring
      _ = 2 * ε * prodFrobNorm Y := by rw [hδ_mul]
  have hT5 : prodFrobNorm T5 ≤ 6 * ε * prodFrobNorm Y := by
    have hneg : prodFrobNorm T5 =
        prodFrobNorm (fun k ↦ tangentProj (Z_t k) (GAAG_diff k)) :=
      prodFrobNorm_neg (fun k ↦ tangentProj (Z_t k) (GAAG_diff k))
    rw [hneg]
    have h1 := prodFrobNorm_tangentProj_iter_jointMeasAdjoint_le hn₁ hn₂ hn hB hSVD hσ_pos hσ_le
      hrank hRIP hrel (jointMeasOp B (fun l ↦ normHankelAdjoint n (diffP l)))
    have h2 := vecL2Norm_jointMeasOp_normHankelAdjoint_le hn₁ hn₂ hn hB diffP
    have h3 := prodFrobNorm_tangentProj_sub_le hSVD hσ_pos hσ_le hrank hδ_nonneg hrel Y
    calc prodFrobNorm (fun k ↦ tangentProj (Z_t k) (GAAG_diff k))
        ≤ 3 * Real.sqrt (1 + ε) *
            vecL2Norm (jointMeasOp B (fun l ↦ normHankelAdjoint n (diffP l))) := h1
      _ ≤ 3 * Real.sqrt (1 + ε) * (Real.sqrt (K * μ₀ * s) * prodFrobNorm diffP) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 3 * Real.sqrt (1 + ε) * (Real.sqrt (K * μ₀ * s) * (2 * δ * prodFrobNorm Y)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
            (by positivity)
      _ = 3 * (Real.sqrt (K * μ₀ * s) * Real.sqrt (1 + ε) * (2 * δ)) * prodFrobNorm Y := by ring
      _ = 6 * ε * prodFrobNorm Y := by rw [hδ_mul]; ring
  rw [hdecomp]
  have htri1 := prodFrobNorm_add_le (fun k ↦ T1 k + T2 k + T3 k + T4 k) T5
  have htri2 := prodFrobNorm_add_le (fun k ↦ T1 k + T2 k + T3 k) T4
  have htri3 := prodFrobNorm_add_le (fun k ↦ T1 k + T2 k) T3
  have htri4 := prodFrobNorm_add_le T1 T2
  have hY_nonneg : 0 ≤ prodFrobNorm Y := prodFrobNorm_nonneg Y
  have h13_le_21 : 13 * ε * prodFrobNorm Y ≤ 21 * ε * prodFrobNorm Y := by
    nlinarith
  linarith

end UsefulLemmas

end Papers.arxiv_2410_08607
