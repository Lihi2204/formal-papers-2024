module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bucci, Behnam Hashemi, "A
   sequential multilinear Nystr\"om algorithm for streaming low-rank approximation of tensors in
   Tucker format", arXiv:2407.03849 (v2), https://arxiv.org/abs/2407.03849v2. Original paper
   copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03849.ErrorDecomp

/-!
# Deterministic Accuracy Analysis of Sequential Multilinear Nyström (Section 5, Theorem 1)

This module completes the formalization of Section 5 (`Analysis of SMLN`, Theorem 1
`\label{thm: deterministic_theorem}` and its proof, `accepted_paper.tex` lines 340–379) of
Bucci and Hashemi (`arXiv:2407.03849v2`) inside `namespace Papers.arxiv_2407_03849`:

1. **Orthogonal complement projection and Theorem 1 (`\label{thm: deterministic_theorem}`,
   `accepted_paper.tex` lines 344–373)**:
   - Proves `(1 - P_k) Q_k = 0`, `1 - P_k = (1 - P_k) (Q_k Q_kᵀ + Q_{k⊥} Q_{k⊥}ᵀ)`, and
     `1 - P_k = (1 - P_k) Q_{k⊥} Q_{k⊥}ᵀ` (`oblique_compl_proj_eq`, `accepted_paper.tex` line
     368), establishing
     `‖M - P_k M‖_F = ‖(1 - P_k) Q_{k⊥} (Q_{k⊥}ᵀ M)‖_F ≤ ‖Q_{k⊥}ᵀ M‖_F ‖1 - P_k‖_2`
     (`frobenius_norm_sub_obliqueProj_le`) for `P_k = Q_k (Y_kᵀ Q_k)⁺ Y_kᵀ`.
   - Proves **Theorem 1** (`thm_deterministic_error_bound`, `thm_deterministic_error_bound_alg1`,
     canonical `orth` forms `thm_deterministic_error_bound_canonical` and
     `thm_deterministic_error_bound_alg1_canonical`, permuted-mode forms
     `thm_deterministic_error_bound_permuted` and `thm_deterministic_error_bound_alg1_permuted`,
     and full-mode `j = d` partial-Tucker form `thm_deterministic_error_bound_alg1_partial`),
     plus a non-degenerate joint non-vacuity witness (`exists_joint_nonvacuous_smln_theorem1`).
-/

public section

namespace Papers.arxiv_2407_03849

open Matrix
open scoped BigOperators InnerProductSpace Kronecker Matrix

/-! ### Orthogonal Complement Projection and Theorem 1 -/

section Theorem1DeterministicBound

variable {d : ℕ} {n r s : Fin d → ℕ}

/-- **Orthogonal complement annihilation and projection identity** (`accepted_paper.tex` line 368):
if `Q_k : Matrix (Fin m) (Fin p) ℝ` and `Q_perp : Matrix (Fin m) (Fin q) ℝ` satisfy the
resolution of the identity `Q_k * Q_kᵀ + Q_perp * Q_perpᵀ = 1`, and `(Y_kᵀ * Q_k).mulVec`
is injective (which holds in particular when `Q_k` and `Q_perp` are orthonormal complements and
`Y_kᵀ * Q_k` has full column rank), then for `P_k := Q_k * (Y_kᵀ * Q_k).pinv * Y_kᵀ`:
1. `(1 - P_k) * Q_k = 0`,
2. `1 - P_k = (1 - P_k) * (Q_k * Q_kᵀ + Q_perp * Q_perpᵀ)`, and
3. `1 - P_k = (1 - P_k) * Q_perp * Q_perpᵀ`. -/
theorem oblique_compl_proj_eq {m p q l : ℕ}
    {Q_k : Matrix (Fin m) (Fin p) ℝ} {Q_perp : Matrix (Fin m) (Fin q) ℝ}
    {Y_k : Matrix (Fin m) (Fin l) ℝ}
    (hsum : Q_k * Q_kᵀ + Q_perp * Q_perpᵀ = 1)
    (hYQ : Function.Injective (Y_kᵀ * Q_k).mulVec) :
    let P_k := Q_k * (Y_kᵀ * Q_k).pinv * Y_kᵀ
    (1 - P_k) * Q_k = 0 ∧
      1 - P_k = (1 - P_k) * (Q_k * Q_kᵀ + Q_perp * Q_perpᵀ) ∧
      1 - P_k = (1 - P_k) * Q_perp * Q_perpᵀ := by
  intro P_k
  have hYQ_pinv : (Y_kᵀ * Q_k).pinv * (Y_kᵀ * Q_k) = 1 :=
    pinv_mul_self_of_mulVec_injective hYQ
  have hPQ : P_k * Q_k = Q_k := by
    dsimp only [P_k]
    calc (Q_k * (Y_kᵀ * Q_k).pinv * Y_kᵀ) * Q_k
        = Q_k * ((Y_kᵀ * Q_k).pinv * (Y_kᵀ * Q_k)) := by simp only [Matrix.mul_assoc]
      _ = Q_k := by rw [hYQ_pinv, Matrix.mul_one]
  have h1 : (1 - P_k) * Q_k = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPQ, sub_self]
  have h2 : 1 - P_k = (1 - P_k) * (Q_k * Q_kᵀ + Q_perp * Q_perpᵀ) := by
    rw [hsum, Matrix.mul_one]
  have h3 : 1 - P_k = (1 - P_k) * Q_perp * Q_perpᵀ := by
    calc 1 - P_k = (1 - P_k) * (Q_k * Q_kᵀ + Q_perp * Q_perpᵀ) := h2
      _ = ((1 - P_k) * Q_k) * Q_kᵀ + (1 - P_k) * Q_perp * Q_perpᵀ := by
          rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (1 - P_k) * Q_perp * Q_perpᵀ := by rw [h1, Matrix.zero_mul, zero_add]
  exact ⟨h1, h2, h3⟩

open scoped Matrix.Norms.Frobenius in
/-- **Single-mode oblique projection residual bound** (`accepted_paper.tex` lines 368–371):
under `hQp : Q_perp.IsOrthonormalCols`, `hsum : Q_k * Q_kᵀ + Q_perp * Q_perpᵀ = 1`, and
`hYQ : Function.Injective (Y_kᵀ * Q_k).mulVec`, for any matrix `M`,
`‖M - Q_k * (Y_kᵀ * Q_k)⁺ * Y_kᵀ * M‖_F =
‖(1 - Q_k * (Y_kᵀ * Q_k)⁺ * Y_kᵀ) * Q_perp * (Q_perpᵀ * M)‖_F ≤
‖Q_perpᵀ * M‖_F * spectralNorm (1 - Q_k * (Y_kᵀ * Q_k)⁺ * Y_kᵀ)`. -/
theorem frobenius_norm_sub_obliqueProj_le {m p q l : ℕ} {α : Type*} [Fintype α]
    {Q_k : Matrix (Fin m) (Fin p) ℝ} {Q_perp : Matrix (Fin m) (Fin q) ℝ}
    {Y_k : Matrix (Fin m) (Fin l) ℝ}
    (hQp : Q_perp.IsOrthonormalCols) (hsum : Q_k * Q_kᵀ + Q_perp * Q_perpᵀ = 1)
    (hYQ : Function.Injective (Y_kᵀ * Q_k).mulVec) (M : Matrix (Fin m) α ℝ) :
    let P_k := Q_k * (Y_kᵀ * Q_k).pinv * Y_kᵀ
    ‖M - P_k * M‖ = ‖(1 - P_k) * Q_perp * (Q_perpᵀ * M)‖ ∧
      ‖M - P_k * M‖ ≤ ‖Q_perpᵀ * M‖ * spectralNorm (1 - P_k) := by
  intro P_k
  obtain ⟨_, _, h3⟩ := oblique_compl_proj_eq hsum hYQ
  have hsub : M - P_k * M = (1 - P_k) * Q_perp * (Q_perpᵀ * M) := by
    calc M - P_k * M = (1 - P_k) * M := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = ((1 - P_k) * Q_perp * Q_perpᵀ) * M := by rw [← h3]
      _ = (1 - P_k) * Q_perp * (Q_perpᵀ * M) := Matrix.mul_assoc _ _ _
  have heq : ‖M - P_k * M‖ = ‖(1 - P_k) * Q_perp * (Q_perpᵀ * M)‖ := congrArg norm hsub
  refine ⟨heq, ?_⟩
  rw [heq, Matrix.mul_assoc (1 - P_k) Q_perp (Q_perpᵀ * M)]
  calc ‖(1 - P_k) * (Q_perp * (Q_perpᵀ * M))‖
      ≤ spectralNorm (1 - P_k) * ‖Q_perp * (Q_perpᵀ * M)‖ :=
        frobenius_norm_mul_le_spectralNorm_mul _ _
    _ = ‖Q_perpᵀ * M‖ * spectralNorm (1 - P_k) := by
        rw [hQp.frobenius_norm_mul_left_eq, mul_comm]

open scoped Matrix.Norms.Frobenius in
/-- **Theorem 1 (`\label{thm: deterministic_theorem}`, `accepted_paper.tex` lines 344–350)**:
Let `A ∈ ℝ^{n_1 × ⋯ × n_d}` be a tensor and let `Â = smlnApprox A X Y` be the SMLN approximant.
If for each mode `k : Fin d`, `Q k = orth(A_k (I ⊗ Y_{⊗_{< k}}) X_k)` is an economy-size QR
orthonormal factor (`smlnOmega A X Y k = Q k * R_mat k` with `(Q k).IsOrthonormalCols`),
`Q_perp k` is an orthonormal complement of `Q k` (`(Q_perp k).IsOrthonormalCols` and
`Q k * (Q k)ᵀ + Q_perp k * (Q_perp k)ᵀ = 1`, which automatically forces `(Q k)ᵀ * Q_perp k = 0`),
and `Y_kᵀ A_k (I ⊗ Y_{⊗_{< k}}) X_k` has full column rank
(`Function.Injective (smlnPsi A X Y k).mulVec`), then:
`‖A - Â‖_F ≤ ∑_{k=1}^d ‖Q_{k⊥}ᵀ A_k (I ⊗ Y_{⊗_{< k}})‖_F ‖I - Q_k (Y_kᵀ Q_k)⁺ Y_kᵀ‖_2`
`∏_{i < k} ‖(Y_iᵀ Q_i)⁺‖_2`. -/
theorem thm_deterministic_error_bound (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (Q : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ)
    {q : Fin d → ℕ} (Q_perp : (k : Fin d) → Matrix (Fin (n k)) (Fin (q k)) ℝ)
    (hQR : ∀ k : Fin d, smlnOmega A X Y k = Q k * R_mat k)
    (hQ : ∀ k : Fin d, (Q k).IsOrthonormalCols)
    (hQp : ∀ k : Fin d, (Q_perp k).IsOrthonormalCols)
    (hsum : ∀ k : Fin d, Q k * (Q k)ᵀ + Q_perp k * (Q_perp k)ᵀ = 1)
    (hfull : ∀ k : Fin d, Function.Injective (smlnPsi A X Y k).mulVec) :
    frobeniusNorm (A - smlnApprox A X Y) ≤
      ∑ k : Fin d,
        ‖(Q_perp k)ᵀ * (modeUnfold k A * prefixKronEmbed Y k)‖ *
          spectralNorm (1 - Q k * ((Y k)ᵀ * Q k).pinv * (Y k)ᵀ) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k.1),
            spectralNorm (((Y i)ᵀ * Q i).pinv) := by
  obtain ⟨htel, hmat⟩ := smln_error_le_sum_and_substract A X Y
  refine htel.trans (hmat.le.trans (Finset.sum_le_sum fun k _ ↦ ?_))
  refine (matricized_addend_bound A X Y k).trans ?_
  rw [matricized_addend_qr_eq A X Y Q R_mat hQR hQ hfull k]
  have hYQ_k : Function.Injective ((Y k)ᵀ * Q k).mulVec :=
    (isUnit_and_mulVec_injective_of_smlnOmega_qr A X Y k (hQR k) (hfull k)).2
  have hmode := (frobenius_norm_sub_obliqueProj_le (hQp k) (hsum k) hYQ_k
    (modeUnfold k A * prefixKronEmbed Y k)).2
  have hprod : (∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k.1),
        spectralNorm (Q i * ((Y i)ᵀ * Q i).pinv)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k.1),
        spectralNorm (((Y i)ᵀ * Q i).pinv) :=
    Finset.prod_congr rfl fun i _ ↦ (hQ i).spectralNorm_mul_left _
  rw [hprod]
  exact mul_le_mul_of_nonneg_right hmode
    (Finset.prod_nonneg fun i _ ↦ spectralNorm_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- **Theorem 1 applied directly to the Algorithm 1 Tucker output**
(`\label{thm: deterministic_theorem}`, `accepted_paper.tex` lines 344–350): for
`Â = (smlnAlg1Tucker A X Y Q_alg R_alg).eval` computed from economy QR factorizations
`Ψ_k = Q_alg k * R_alg k`, the deterministic Frobenius error bound holds with
`Q_k = orth(A_k (I ⊗ Y_{⊗_{< k}}) X_k)`. -/
theorem thm_deterministic_error_bound_alg1 (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (Q_alg : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) ℝ)
    (R_alg : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ)
    (Q : (k : Fin d) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (R_mat : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ)
    {q : Fin d → ℕ} (Q_perp : (k : Fin d) → Matrix (Fin (n k)) (Fin (q k)) ℝ)
    (hQR_alg : ∀ k : Fin d, smlnPsi A X Y k = Q_alg k * R_alg k)
    (hQ_alg : ∀ k : Fin d, (Q_alg k).IsOrthonormalCols)
    (hQR : ∀ k : Fin d, smlnOmega A X Y k = Q k * R_mat k)
    (hQ : ∀ k : Fin d, (Q k).IsOrthonormalCols)
    (hQp : ∀ k : Fin d, (Q_perp k).IsOrthonormalCols)
    (hsum : ∀ k : Fin d, Q k * (Q k)ᵀ + Q_perp k * (Q_perp k)ᵀ = 1)
    (hfull : ∀ k : Fin d, Function.Injective (smlnPsi A X Y k).mulVec) :
    frobeniusNorm (A - (smlnAlg1Tucker A X Y Q_alg R_alg).eval) ≤
      ∑ k : Fin d,
        ‖(Q_perp k)ᵀ * (modeUnfold k A * prefixKronEmbed Y k)‖ *
          spectralNorm (1 - Q k * ((Y k)ᵀ * Q k).pinv * (Y k)ᵀ) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k.1),
            spectralNorm (((Y i)ᵀ * Q i).pinv) := by
  have hrec := smlnRecovery_eval_eq_smlnApprox A X Y Q_alg R_alg hQR_alg hQ_alg hfull
  rw [← hrec.1, hrec.2]
  exact thm_deterministic_error_bound A X Y Q R_mat Q_perp hQR hQ hQp hsum hfull

/-- Canonical economy-size QR `Q`-factor `Q_k = orth(A_k (I ⊗ Y_{⊗_{< k}}) X_k)`
(`accepted_paper.tex` lines 244, 346) selected via `Matrix.exists_real_thin_qr` when `r k ≤ n k`. -/
noncomputable def smlnOrth (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (hrn : ∀ k : Fin d, r k ≤ n k) (k : Fin d) :
    Matrix (Fin (n k)) (Fin (r k)) ℝ :=
  (exists_real_thin_qr (hrn k) (smlnOmega A X Y k)).choose

/-- Canonical economy-size QR upper-triangular `R`-factor accompanying `smlnOrth`. -/
noncomputable def smlnOrthR (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (hrn : ∀ k : Fin d, r k ≤ n k) (k : Fin d) :
    Matrix (Fin (r k)) (Fin (r k)) ℝ :=
  (exists_real_thin_qr (hrn k) (smlnOmega A X Y k)).choose_spec.choose

/-- Specification of `smlnOrth` and `smlnOrthR`: orthonormal columns, upper-triangular `R`, and
exact factorization `smlnOmega A X Y k = smlnOrth A X Y hrn k * smlnOrthR A X Y hrn k`. -/
theorem smlnOrth_spec (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (hrn : ∀ k : Fin d, r k ≤ n k) (k : Fin d) :
    (smlnOrth A X Y hrn k).IsOrthonormalCols ∧
      (smlnOrthR A X Y hrn k).IsUpperTriangular ∧
      smlnOmega A X Y k = smlnOrth A X Y hrn k * smlnOrthR A X Y hrn k :=
  (exists_real_thin_qr (hrn k) (smlnOmega A X Y k)).choose_spec.choose_spec

/-- `smlnOrth A X Y hrn k` has orthonormal columns. -/
theorem isOrthonormalCols_smlnOrth (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (hrn : ∀ k : Fin d, r k ≤ n k) (k : Fin d) :
    (smlnOrth A X Y hrn k).IsOrthonormalCols :=
  (smlnOrth_spec A X Y hrn k).1

/-- Canonical orthogonal complement `Q_{k⊥}` of `smlnOrth A X Y hrn k` (`accepted_paper.tex`
lines 348, 368) selected via `Matrix.exists_isOrthonormalCols_compl`. -/
noncomputable def smlnOrthCompl (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (hrn : ∀ k : Fin d, r k ≤ n k) (k : Fin d) :
    Matrix (Fin (n k)) (Fin (n k - r k)) ℝ :=
  (exists_isOrthonormalCols_compl (isOrthonormalCols_smlnOrth A X Y hrn k)).choose

/-- Specification of `smlnOrthCompl`: orthonormal columns, mutual orthogonality with
`smlnOrth A X Y hrn k`, and resolution of the identity `Q Qᵀ + Q_⊥ Q_⊥ᵀ = 1`. -/
theorem smlnOrthCompl_spec (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (hrn : ∀ k : Fin d, r k ≤ n k) (k : Fin d) :
    (smlnOrthCompl A X Y hrn k).IsOrthonormalCols ∧
      (smlnOrth A X Y hrn k)ᵀ * smlnOrthCompl A X Y hrn k = 0 ∧
      smlnOrth A X Y hrn k * (smlnOrth A X Y hrn k)ᵀ +
        smlnOrthCompl A X Y hrn k * (smlnOrthCompl A X Y hrn k)ᵀ = 1 :=
  (exists_isOrthonormalCols_compl (isOrthonormalCols_smlnOrth A X Y hrn k)).choose_spec

open scoped Matrix.Norms.Frobenius in
/-- **Theorem 1 in canonical `orth` form (`\label{thm: deterministic_theorem}`,
`accepted_paper.tex` lines 344–350)**:
for any tensor `A`, rank profile `r ≤ n`, and sketching matrices `X, Y` such that
`Y_kᵀ A_k (I ⊗ Y_{⊗_{< k}}) X_k` has full column rank for each `k : Fin d`, the canonical economy
QR factors `Q_k = smlnOrth A X Y hrn k` and their orthogonal complements
`Q_{k⊥} = smlnOrthCompl A X Y hrn k` satisfy the deterministic error bound of Theorem 1. -/
theorem thm_deterministic_error_bound_canonical (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (hrn : ∀ k : Fin d, r k ≤ n k)
    (hfull : ∀ k : Fin d, Function.Injective (smlnPsi A X Y k).mulVec) :
    let Q := smlnOrth A X Y hrn
    let Q_perp := smlnOrthCompl A X Y hrn
    frobeniusNorm (A - smlnApprox A X Y) ≤
      ∑ k : Fin d,
        ‖(Q_perp k)ᵀ * (modeUnfold k A * prefixKronEmbed Y k)‖ *
          spectralNorm (1 - Q k * ((Y k)ᵀ * Q k).pinv * (Y k)ᵀ) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k.1),
            spectralNorm (((Y i)ᵀ * Q i).pinv) := by
  intro Q Q_perp
  exact thm_deterministic_error_bound A X Y Q (smlnOrthR A X Y hrn) Q_perp
    (fun k ↦ (smlnOrth_spec A X Y hrn k).2.2)
    (fun k ↦ (smlnOrth_spec A X Y hrn k).1)
    (fun k ↦ (smlnOrthCompl_spec A X Y hrn k).1)
    (fun k ↦ (smlnOrthCompl_spec A X Y hrn k).2.2) hfull

open scoped Matrix.Norms.Frobenius in
/-- **Theorem 1 for Algorithm 1 in canonical `orth` form (`\label{thm: deterministic_theorem}`,
`accepted_paper.tex` lines 344–350)**:
for `Â = (smlnAlg1Tucker A X Y Q_alg R_alg).eval` computed from economy QR factorizations
`Ψ_k = Q_alg k * R_alg k`, the deterministic error bound holds with canonical `smlnOrth` and
`smlnOrthCompl` assuming only `hrn`, `hQR_alg`, `hQ_alg`, and `hfull`. -/
theorem thm_deterministic_error_bound_alg1_canonical (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n k)) (Fin (s k)) ℝ)
    (Q_alg : (k : Fin d) → Matrix (Fin (s k)) (Fin (r k)) ℝ)
    (R_alg : (k : Fin d) → Matrix (Fin (r k)) (Fin (r k)) ℝ)
    (hrn : ∀ k : Fin d, r k ≤ n k)
    (hQR_alg : ∀ k : Fin d, smlnPsi A X Y k = Q_alg k * R_alg k)
    (hQ_alg : ∀ k : Fin d, (Q_alg k).IsOrthonormalCols)
    (hfull : ∀ k : Fin d, Function.Injective (smlnPsi A X Y k).mulVec) :
    let Q := smlnOrth A X Y hrn
    let Q_perp := smlnOrthCompl A X Y hrn
    frobeniusNorm (A - (smlnAlg1Tucker A X Y Q_alg R_alg).eval) ≤
      ∑ k : Fin d,
        ‖(Q_perp k)ᵀ * (modeUnfold k A * prefixKronEmbed Y k)‖ *
          spectralNorm (1 - Q k * ((Y k)ᵀ * Q k).pinv * (Y k)ᵀ) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k.1),
            spectralNorm (((Y i)ᵀ * Q i).pinv) := by
  have hrec := smlnRecovery_eval_eq_smlnApprox A X Y Q_alg R_alg hQR_alg hQ_alg hfull
  rw [← hrec.1, hrec.2]
  exact thm_deterministic_error_bound_canonical A X Y hrn hfull

open scoped Matrix.Norms.Frobenius in
/-- **Permuted-mode Theorem 1 (`\label{thm: deterministic_theorem}`, `accepted_paper.tex`
lines 277, 344–350)**:
for any mode permutation `p : Fin d ≃ Fin d`, `smlnApproxPermuted p A X Y` satisfies the Theorem 1
Frobenius error bound via `permuteModes ℝ p A` and isometric invariance of `frobeniusNorm`. -/
theorem thm_deterministic_error_bound_permuted (p : Fin d ≃ Fin d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx (n ∘ p) (s ∘ p) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (hrn : ∀ k : Fin d, r k ≤ n k)
    (hfull : ∀ k : Fin d, Function.Injective (smlnPsi (permuteModes ℝ p A) X Y k).mulVec) :
    let A_p := permuteModes ℝ p A
    let Q := smlnOrth A_p X Y (fun k ↦ hrn (p k))
    let Q_perp := smlnOrthCompl A_p X Y (fun k ↦ hrn (p k))
    frobeniusNorm (A - smlnApproxPermuted p A X Y) ≤
      ∑ k : Fin d,
        ‖(Q_perp k)ᵀ * (modeUnfold k A_p * prefixKronEmbed Y k)‖ *
          spectralNorm (1 - Q k * ((Y k)ᵀ * Q k).pinv * (Y k)ᵀ) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k.1),
            spectralNorm (((Y i)ᵀ * Q i).pinv) := by
  intro A_p Q Q_perp
  have hisom : frobeniusNorm (A - smlnApproxPermuted p A X Y) =
      frobeniusNorm (A_p - smlnApprox A_p X Y) := by
    rw [← frobeniusNorm_permuteModes p (A - smlnApproxPermuted p A X Y), map_sub,
      smlnApproxPermuted_def, LinearEquiv.apply_symm_apply]
  rw [hisom]
  exact thm_deterministic_error_bound_canonical A_p X Y (fun k ↦ hrn (p k)) hfull

open scoped Matrix.Norms.Frobenius in
/-- **Permuted-mode Theorem 1 for Algorithm 1 (`\label{thm: deterministic_theorem}`,
`accepted_paper.tex` lines 273–291, 344–350)**:
for any mode permutation `p : Fin d ≃ Fin d`, the Tucker output
`(smlnAlg1TuckerPermuted p A X Y Q_alg R_alg).eval` satisfies the Theorem 1 Frobenius error
bound under economy QR factorizations `Ψ_k = Q_alg k * R_alg k` and full column rank. -/
theorem thm_deterministic_error_bound_alg1_permuted (p : Fin d ≃ Fin d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → Matrix (SMLNSketchColIdx (n ∘ p) (s ∘ p) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q_alg : (k : Fin d) → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_alg : (k : Fin d) → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ)
    (hrn : ∀ k : Fin d, r k ≤ n k)
    (hQR_alg : ∀ k : Fin d, smlnPsi (permuteModes ℝ p A) X Y k = Q_alg k * R_alg k)
    (hQ_alg : ∀ k : Fin d, (Q_alg k).IsOrthonormalCols)
    (hfull : ∀ k : Fin d, Function.Injective (smlnPsi (permuteModes ℝ p A) X Y k).mulVec) :
    let A_p := permuteModes ℝ p A
    let Q := smlnOrth A_p X Y (fun k ↦ hrn (p k))
    let Q_perp := smlnOrthCompl A_p X Y (fun k ↦ hrn (p k))
    frobeniusNorm (A - (smlnAlg1TuckerPermuted p A X Y Q_alg R_alg).eval) ≤
      ∑ k : Fin d,
        ‖(Q_perp k)ᵀ * (modeUnfold k A_p * prefixKronEmbed Y k)‖ *
          spectralNorm (1 - Q k * ((Y k)ᵀ * Q k).pinv * (Y k)ᵀ) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k.1),
            spectralNorm (((Y i)ᵀ * Q i).pinv) := by
  rw [smlnAlg1TuckerPermuted_eval_eq p A X Y Q_alg R_alg hQR_alg hQ_alg hfull]
  exact thm_deterministic_error_bound_permuted p A X Y hrn hfull

private lemma smlnAlg1PartialOmega_d_eq_smlnOmega' (p : Fin d ≃ Fin d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < d →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p d) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < d → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (X' : (k : Fin d) → Matrix (SMLNSketchColIdx (n ∘ p) (s ∘ p) k) (Fin (r (p k))) ℝ)
    (Y' : (k : Fin d) → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (hX : ∀ k : Fin d,
      X k k.2 = (X' k).submatrix (fun c t ↦ Fin.cast
        (seqModeProdDim_partialSketchDim_self n s p k t.1) (c t)) id)
    (hY : ∀ k : Fin d, Y k k.2 = Y' k) (k : Fin d) :
    smlnAlg1PartialOmega p d A X Y k k.2 = smlnOmega (permuteModes ℝ p A) X' Y' k := by
  rw [smlnAlg1PartialOmega_eq_modeUnfold_mul, smlnOmega_def, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  ext r_idx a
  simp only [Matrix.mul_apply, hX k, submatrix_apply, id_eq]
  let e : SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p d) k ≃
      SMLNSketchColIdx (n ∘ p) (s ∘ p) k :=
    { toFun := fun c t ↦ Fin.cast (seqModeProdDim_partialSketchDim_self n s p k t.1) (c t)
      invFun := fun c' t ↦
        Fin.cast (seqModeProdDim_partialSketchDim_self n s p k t.1).symm (c' t)
      left_inv := fun c ↦ funext fun t ↦ Fin.ext rfl
      right_inv := fun c' ↦ funext fun t ↦ Fin.ext rfl }
  refine Fintype.sum_equiv e _ _ fun c ↦ ?_
  have hkron : prefixKronEmbed (n := n ∘ p) (partialYFamily Y) k r_idx c =
      prefixKronEmbed Y' k r_idx (e c) := by
    rw [prefixKronEmbed_apply, prefixKronEmbed_apply]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    by_cases ht : t.1.1 < k.1
    · simp only [prefixSketchMatrix_def, of_apply, ht, ↓reduceDIte, transpose_apply,
        partialYFamily_of_lt _ t.1.2, submatrix_apply, id_eq, hY t.1]
      congr 1
    · simp only [prefixSketchMatrix_def, of_apply, ht, ↓reduceDIte]
      simp [e]
  rw [hkron]
  rfl

open scoped Matrix.Norms.Frobenius in
/-- **Permuted-mode Theorem 1 for full-mode (`j = d`) partial-Tucker Algorithm 1**
(`\label{thm: deterministic_theorem}`, `accepted_paper.tex` lines 273–291, 344–350):
for any mode permutation `p : Fin d ≃ Fin d`, the `j = d` output
`(smlnAlg1PartialTuckerPermuted p d le_rfl A X Y Q_alg R_alg).eval` satisfies the Theorem 1
Frobenius error bound under economy QR factorizations `Ψ_k = Q_alg k hk * R_alg k hk` and full
column rank. -/
theorem thm_deterministic_error_bound_alg1_partial (p : Fin d ≃ Fin d)
    (A : ((k : Fin d) → Fin (n k)) → ℝ)
    (X : (k : Fin d) → k.1 < d →
      Matrix (SMLNSketchColIdx (n ∘ p) (partialSketchDim n s p d) k) (Fin (r (p k))) ℝ)
    (Y : (k : Fin d) → k.1 < d → Matrix (Fin (n (p k))) (Fin (s (p k))) ℝ)
    (Q_alg : (k : Fin d) → k.1 < d → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ)
    (R_alg : (k : Fin d) → k.1 < d → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ)
    (hrn : ∀ k : Fin d, r k ≤ n k)
    (hQR_alg : ∀ (k : Fin d) (hk : k.1 < d),
      smlnAlg1PartialPsi p d A X Y k hk = Q_alg k hk * R_alg k hk)
    (hQ_alg : ∀ (k : Fin d) (hk : k.1 < d), (Q_alg k hk).IsOrthonormalCols)
    (hfull : ∀ (k : Fin d) (hk : k.1 < d),
      Function.Injective (smlnAlg1PartialPsi p d A X Y k hk).mulVec) :
    let A_p := permuteModes ℝ p A
    let Y' := fun k ↦ Y k k.2
    let X' : (k : Fin d) → Matrix (SMLNSketchColIdx (n ∘ p) (s ∘ p) k) (Fin (r (p k))) ℝ :=
      fun k ↦ (X k k.2).submatrix
        (fun c' t ↦ Fin.cast (seqModeProdDim_partialSketchDim_self n s p k t.1).symm (c' t)) id
    let Q := smlnOrth A_p X' Y' (fun k ↦ hrn (p k))
    let Q_perp := smlnOrthCompl A_p X' Y' (fun k ↦ hrn (p k))
    frobeniusNorm (A - (smlnAlg1PartialTuckerPermuted p d le_rfl A X Y Q_alg R_alg).eval) ≤
      ∑ k : Fin d,
        ‖(Q_perp k)ᵀ * (modeUnfold k A_p * prefixKronEmbed Y' k)‖ *
          spectralNorm (1 - Q k * ((Y' k)ᵀ * Q k).pinv * (Y' k)ᵀ) *
          ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < k.1),
            spectralNorm (((Y' i)ᵀ * Q i).pinv) := by
  intro A_p Y' X' Q Q_perp
  let Q' : (k : Fin d) → Matrix (Fin (s (p k))) (Fin (r (p k))) ℝ := fun k ↦ Q_alg k k.2
  let R' : (k : Fin d) → Matrix (Fin (r (p k))) (Fin (r (p k))) ℝ := fun k ↦ R_alg k k.2
  have hX : ∀ k : Fin d,
      X k k.2 = (X' k).submatrix (fun c t ↦ Fin.cast
        (seqModeProdDim_partialSketchDim_self n s p k t.1) (c t)) id := by
    intro k
    ext c j
    dsimp only [X']
    simp only [submatrix_apply, id_eq]
    exact congrArg (fun c₀ ↦ X k k.2 c₀ j) (funext fun t ↦ Fin.ext rfl)
  have hY : ∀ k : Fin d, Y k k.2 = Y' k := fun _ ↦ rfl
  have hQ_eq : ∀ k : Fin d, Q_alg k k.2 = Q' k := fun _ ↦ rfl
  have hR_eq : ∀ k : Fin d, R_alg k k.2 = R' k := fun _ ↦ rfl
  have hPsi_eq : ∀ k : Fin d,
      smlnPsi (permuteModes ℝ p A) X' Y' k = smlnAlg1PartialPsi p d A X Y k k.2 := by
    intro k
    rw [smlnPsi_def, smlnAlg1PartialPsi_def,
      smlnAlg1PartialOmega_d_eq_smlnOmega' p A X Y X' Y' hX hY k]
  rw [smlnAlg1PartialTuckerPermuted_d_eval_eq p A X Y Q_alg R_alg X' Y' Q' R'
    hX hY hQ_eq hR_eq]
  exact thm_deterministic_error_bound_alg1_permuted p A X' Y' Q' R' hrn
    (fun k ↦ (hPsi_eq k).trans (hQR_alg k k.2))
    (fun k ↦ hQ_alg k k.2)
    (fun k ↦ by rw [hPsi_eq k]; exact hfull k k.2)

private def witnessN : Fin 2 → ℕ := ![3, 3]
private def witnessR : Fin 2 → ℕ := ![1, 1]
private def witnessS : Fin 2 → ℕ := ![2, 2]

private lemma witnessN_pos (k : Fin 2) : 0 < witnessN k := by fin_cases k <;> decide
private lemma witnessR_pos (k : Fin 2) : 0 < witnessR k := by fin_cases k <;> decide
private lemma witnessS_pos (k : Fin 2) : 0 < witnessS k := by fin_cases k <;> decide
private lemma one_lt_witnessN (k : Fin 2) : 1 < witnessN k := by fin_cases k <;> decide

private lemma witnessR_fin_eq_zero {k : Fin 2} (j : Fin (witnessR k)) :
    j = ⟨0, witnessR_pos k⟩ := by
  fin_cases k <;> exact Fin.ext (Nat.lt_one_iff.mp j.2)

private def witnessA : ((k : Fin 2) → Fin (witnessN k)) → ℝ :=
  fun i ↦ if (i 0).1 = (i 1).1 ∧ (i 0).1 < 2 then 1 else 0

private def witnessY (k : Fin 2) : Matrix (Fin (witnessN k)) (Fin (witnessS k)) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

private def witnessX (k : Fin 2) :
    Matrix (SMLNSketchColIdx witnessN witnessS k) (Fin (witnessR k)) ℝ :=
  Matrix.of fun c _ ↦ if ∀ j : {j : Fin 2 // j ≠ k}, (c j).1 = 0 then 1 else 0

private lemma witnessA_ne_zero : witnessA ≠ 0 := by
  intro h0
  have h00 : witnessA (fun k ↦ ⟨0, witnessN_pos k⟩) = 0 := by rw [h0]; rfl
  have h11 : witnessA (fun k ↦ ⟨0, witnessN_pos k⟩) = 1 := by simp [witnessA]
  exact one_ne_zero (h11.symm.trans h00)

private lemma witness_modeUnfold_r0 (k : Fin 2) (i : Fin (witnessN k)) :
    modeUnfold k witnessA i (fun t ↦ ⟨0, witnessN_pos t.1⟩) = if i.1 = 0 then 1 else 0 := by
  rw [modeUnfold_apply]
  dsimp only [witnessA]
  fin_cases k
  · by_cases hi : i.1 = 0 <;> simp [hi]
  · by_cases hi : i.1 = 0 <;> simp [hi, eq_comm]

private lemma witness_omega_eq (k : Fin 2) (i : Fin (witnessN k)) (j : Fin (witnessR k)) :
    smlnOmega witnessA witnessX witnessY k i j = if i.1 = 0 then 1 else 0 := by
  let c₀ : SMLNSketchColIdx witnessN witnessS k := fun t ↦
    ⟨0, by
      by_cases ht : t.1.1 < k.1
      · rw [seqModeProdDim_apply_lt witnessN witnessS ht]; exact witnessS_pos t.1
      · rw [seqModeProdDim_apply_ge witnessN witnessS ht]; exact witnessN_pos t.1⟩
  have hc₀ : ∀ c : SMLNSketchColIdx witnessN witnessS k, c ≠ c₀ → witnessX k c j = 0 := by
    intro c hne
    have hex : ¬ ∀ t : {t : Fin 2 // t ≠ k}, (c t).1 = 0 := fun hall ↦
      hne (funext fun t ↦ Fin.ext (hall t))
    change (if ∀ t : {t : Fin 2 // t ≠ k}, (c t).1 = 0 then (1 : ℝ) else 0) = 0
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hex h)
  rw [smlnOmega_def, Matrix.mul_apply, Finset.sum_eq_single c₀
    (fun c _ hne ↦ by rw [hc₀ c hne, mul_zero])
    (fun h ↦ False.elim (h (Finset.mem_univ c₀)))]
  have hXc₀ : witnessX k c₀ j = 1 := by simp [witnessX, c₀]
  rw [hXc₀, mul_one, Matrix.mul_apply]
  let r₀ : ModeComplIdx witnessN k := fun t ↦ ⟨0, witnessN_pos t.1⟩
  rw [Finset.sum_eq_single r₀]
  · have hpref : prefixKronEmbed witnessY k r₀ c₀ = 1 := by
      rw [prefixKronEmbed_apply]
      refine Finset.prod_eq_one fun t _ ↦ ?_
      rw [prefixSketchMatrix_def, of_apply]
      by_cases ht : t.1.1 < k.1
      · simp [ht, witnessY, c₀, r₀]
      · simp [ht, c₀, r₀]
    rw [hpref, mul_one, witness_modeUnfold_r0]
  · intro r_idx _ hne
    have hpref0 : prefixKronEmbed witnessY k r_idx c₀ = 0 := by
      have hex : ∃ t : {t : Fin 2 // t ≠ k}, (r_idx t).1 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (funext fun t ↦ Fin.ext (hall t))
      obtain ⟨t, ht0⟩ := hex
      rw [prefixKronEmbed_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      rw [prefixSketchMatrix_def, of_apply]
      by_cases ht : t.1.1 < k.1
      · simp [ht, witnessY, c₀, ht0]
      · simp [ht, c₀, Ne.symm ht0]
    rw [hpref0, mul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ r₀))

private lemma witness_psi_eq (k : Fin 2) (i : Fin (witnessS k)) (j : Fin (witnessR k)) :
    smlnPsi witnessA witnessX witnessY k i j = if i.1 = 0 then 1 else 0 := by
  rw [smlnPsi_def, Matrix.mul_apply]
  let m₀ : Fin (witnessN k) := ⟨0, witnessN_pos k⟩
  rw [Finset.sum_eq_single m₀]
  · rw [witness_omega_eq k m₀ j, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), mul_one,
      transpose_apply]
    simp [witnessY, m₀, eq_comm]
  · intro m _ hm
    have hm0 : m.1 ≠ 0 := fun hval ↦ hm (Fin.ext hval)
    rw [witness_omega_eq k m j, ite_eq_right_iff.mpr (fun h ↦ False.elim (hm0 h)), mul_zero]
  · intro h
    exact False.elim (h (Finset.mem_univ m₀))

private lemma witness_psi_inj (k : Fin 2) :
    Function.Injective (smlnPsi witnessA witnessX witnessY k).mulVec := by
  intro u v huv
  ext j
  have hj : j = ⟨0, witnessR_pos k⟩ := witnessR_fin_eq_zero j
  subst hj
  have h0 := congr_fun huv ⟨0, witnessS_pos k⟩
  simp only [mulVec, dotProduct] at h0
  rw [Finset.sum_eq_single ⟨0, witnessR_pos k⟩, Finset.sum_eq_single ⟨0, witnessR_pos k⟩] at h0
  · simpa [witness_psi_eq] using h0
  · intro b _ hb
    exact False.elim (hb (witnessR_fin_eq_zero b))
  · intro h
    exact False.elim (h (Finset.mem_univ _))
  · intro b _ hb
    exact False.elim (hb (witnessR_fin_eq_zero b))
  · intro h
    exact False.elim (h (Finset.mem_univ _))

private lemma witness_psi_pinv (k : Fin 2) :
    (smlnPsi witnessA witnessX witnessY k).pinv = (smlnPsi witnessA witnessX witnessY k)ᵀ := by
  let M := smlnPsi witnessA witnessX witnessY k
  have hM : M.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]
    ext a b
    have ha : a = ⟨0, witnessR_pos k⟩ := witnessR_fin_eq_zero a
    have hb : b = ⟨0, witnessR_pos k⟩ := witnessR_fin_eq_zero b
    subst ha hb
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, witnessS_pos k⟩]
    · simp [M, witness_psi_eq]
    · intro i _ hi
      have hi0 : i.1 ≠ 0 := fun hval ↦ hi (Fin.ext hval)
      simp [M, witness_psi_eq, hi0]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  simpa [M] using pinv_mul_of_isOrthonormalCols_of_isUnit hM (isUnit_one (M := Matrix _ _ ℝ))

private lemma witness_modeProj_eq (k : Fin 2) (a b : Fin (witnessN k)) :
    smlnModeProj witnessA witnessX witnessY k a b =
      if a.1 = 0 ∧ b.1 = 0 then 1 else 0 := by
  rw [smlnModeProj_eq_mul_transpose, smlnFactor_def, witness_psi_pinv, Matrix.mul_apply]
  let i₀ : Fin (witnessS k) := ⟨0, witnessS_pos k⟩
  rw [Finset.sum_eq_single i₀]
  · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, witnessR_pos k⟩]
    · rw [witness_omega_eq, transpose_apply, witness_psi_eq, transpose_apply]
      simp only [i₀, witnessY, of_apply]
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;> simp [ha, hb]
    · intro j _ hj
      exact False.elim (hj (witnessR_fin_eq_zero j))
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · intro i _ hi
    have hi0 : i.1 ≠ 0 := fun hval ↦ hi (Fin.ext hval)
    have hmul0 : (smlnOmega witnessA witnessX witnessY k *
        (smlnPsi witnessA witnessX witnessY k)ᵀ) a i = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [transpose_apply, witness_psi_eq,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hi0 h)), mul_zero]
    rw [hmul0, zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ i₀))

private lemma witness_approx_ne_zero :
    smlnApprox witnessA witnessX witnessY ≠ 0 := by
  intro h0
  let p₀ : (k : Fin 2) → Fin (witnessN k) := fun k ↦ ⟨0, witnessN_pos k⟩
  have hval : smlnApprox witnessA witnessX witnessY p₀ = 0 := by rw [h0]; rfl
  rw [smlnApprox_def, multilinearContract_apply, Finset.sum_eq_single p₀] at hval
  · have hA0 : witnessA p₀ = 1 := by simp [witnessA, p₀]
    rw [hA0, mul_one, Fin.prod_univ_two, witness_modeProj_eq, witness_modeProj_eq] at hval
    simp [p₀] at hval
  · intro θ _ hne
    have hprod0 : (∏ k : Fin 2, smlnModeProj witnessA witnessX witnessY k (p₀ k) (θ k)) = 0 := by
      have hex : ∃ k : Fin 2, θ k ≠ p₀ k := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨k, hk⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      have hk0 : (θ k).1 ≠ 0 := fun hval ↦ hk (Fin.ext hval)
      rw [witness_modeProj_eq]
      simp [hk0]
    rw [hprod0, zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ p₀))

open scoped Matrix.Norms.Frobenius in
private lemma witness_res_pos :
    0 < frobeniusNorm (witnessA - smlnApprox witnessA witnessX witnessY) := by
  let p₁ : (k : Fin 2) → Fin (witnessN k) := fun k ↦ ⟨1, one_lt_witnessN k⟩
  have hA1 : witnessA p₁ = 1 := by simp [witnessA, p₁]
  have hApprox1 : smlnApprox witnessA witnessX witnessY p₁ = 0 := by
    rw [smlnApprox_def, multilinearContract_apply]
    refine Finset.sum_eq_zero fun θ _ ↦ ?_
    have hprod0 : (∏ k : Fin 2, smlnModeProj witnessA witnessX witnessY k (p₁ k) (θ k)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) ?_
      rw [witness_modeProj_eq]
      simp [p₁]
    rw [hprod0, zero_mul]
  have hentry : (witnessA - smlnApprox witnessA witnessX witnessY) p₁ = 1 := by
    rw [Pi.sub_apply, hA1, hApprox1, sub_zero]
  have hsq_ge : ((witnessA - smlnApprox witnessA witnessX witnessY) p₁) ^ 2 ≤
      frobeniusNorm (witnessA - smlnApprox witnessA witnessX witnessY) ^ 2 := by
    rw [sq_frobeniusNorm, frobeniusInner_def]
    simpa only [sq] using Finset.single_le_sum
      (f := fun θ ↦ (witnessA - smlnApprox witnessA witnessX witnessY) θ *
        (witnessA - smlnApprox witnessA witnessX witnessY) θ)
      (fun θ _ ↦ mul_self_nonneg _) (Finset.mem_univ p₁)
  have hsq_pos :
      0 < frobeniusNorm (witnessA - smlnApprox witnessA witnessX witnessY) ^ 2 :=
    lt_of_lt_of_le (by rw [hentry]; norm_num) hsq_ge
  exact lt_of_pow_lt_pow_left₀ 2 (frobeniusNorm_nonneg _) (by simpa using hsq_pos)

open scoped Matrix.Norms.Frobenius in
/-- **Joint non-vacuity of Theorem 1**:
there exist a non-zero rank-2 order-2 tensor `A : ((k : Fin 2) → Fin 3) → ℝ`, strictly low-rank
target profile `r = ![1, 1] < s = ![2, 2] < n = ![3, 3]` with positive oversampling `ℓ = ![1, 1]`,
and sketching matrices `X, Y` jointly satisfying all hypotheses of Theorem 1, with non-zero
approximant `smlnApprox A X Y ≠ 0` and strictly positive approximation residual
`0 < frobeniusNorm (A - smlnApprox A X Y)`. -/
theorem exists_joint_nonvacuous_smln_theorem1 :
    let n : Fin 2 → ℕ := ![3, 3]
    let r : Fin 2 → ℕ := ![1, 1]
    let s : Fin 2 → ℕ := ![2, 2]
    ∃ (A : ((k : Fin 2) → Fin (n k)) → ℝ)
      (X : (k : Fin 2) → Matrix (SMLNSketchColIdx n s k) (Fin (r k)) ℝ)
      (Y : (k : Fin 2) → Matrix (Fin (n k)) (Fin (s k)) ℝ),
      A ≠ 0 ∧
      smlnApprox A X Y ≠ 0 ∧
      0 < frobeniusNorm (A - smlnApprox A X Y) ∧
      (∀ k : Fin 2, r k < n k) ∧
      (∀ k : Fin 2, r k < s k) ∧
      (∀ k : Fin 2, s k < n k) ∧
      (∀ k : Fin 2, r k ≤ s k) ∧
      (∀ k : Fin 2, Function.Injective (smlnPsi A X Y k).mulVec) := by
  refine ⟨witnessA, witnessX, witnessY, witnessA_ne_zero, witness_approx_ne_zero,
    witness_res_pos, ?_, ?_, ?_, ?_, witness_psi_inj⟩
  · intro k; fin_cases k <;> decide
  · intro k; fin_cases k <;> decide
  · intro k; fin_cases k <;> decide
  · intro k; fin_cases k <;> decide

end Theorem1DeterministicBound

end Papers.arxiv_2407_03849
