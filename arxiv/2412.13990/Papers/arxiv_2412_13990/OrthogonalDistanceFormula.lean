module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Alimisis, Bart Vandereycken, "A
   geodesic convexity-like structure for the polar decomposition of a square matrix",
   arXiv:2412.13990, https://arxiv.org/abs/2412.13990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13990.CanonicalForm
public import Papers.arxiv_2412_13990.OrthogonalDecomposition
public import Papers.arxiv_2412_13990.OrthogonalGeometry
public import Papers.arxiv_2412_13990.OrthogonalLogarithm

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Geodesic Distance Formula on $\mathbb{O}(n)$

This module formalizes the exact Riemannian distance formula
$\mathrm{dist}(X, Y) = \|\phi\|_2 = \left(\sum_{i=1}^n r_i^2\right)^{1/2}$ on $\mathbb{O}(n)$,
its identification with $\|\log_X(Y)\|_F$ inside the injectivity
domain, and the principal angle bound $|r|_{\max} \le \mathrm{dist}(X, Y)$ from Section 3 of
Alimisis and Vandereycken (`arXiv:2412.13990`).

## Main declarations

* `Papers.arxiv_2412_13990.exists_geodesic_generator_of_even`: skew-symmetric geodesic generator
  connecting `X` to `Y` whenever `Even D.n_pi`.
* `Papers.arxiv_2412_13990.orthDist_eq_norm_signedAngles`: exact geodesic distance formula in
  terms of the canonical block angles $\phi = (r_1, \dots, r_n)$.
* `Papers.arxiv_2412_13990.orthDist_eq_norm_orthLog`: equality $\mathrm{dist}(X, Y) =
  \|\log_X(Y)\|_F$ when $X^T Y$ has no $-1$ eigenvalues.
* `Papers.arxiv_2412_13990.maxAngle_le_orthDist`: bound $|r|_{\max} \le \mathrm{dist}(X, Y)$.

## Source correspondence

* `main.tex` Section 3: Equation (`\label{eq:Riem_distance}`,
  lines 235–243).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_13990

/-! ### Exact Geodesic Distance Formula on $\mathbb{O}(n)$ -/

section DistanceFormula

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- When `Even D.n_pi`, there exists a skew-symmetric tangent generator `Ω_X` at `X` whose
exponential reaches `Y` and whose Frobenius norm equals `√(∑ i, (D.signedAngles i) ^ 2)`. -/
theorem exists_geodesic_generator_of_even (X Y : Matrix.orthogonalGroup n ℝ)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ)
    (heven : Even D.n_pi) :
    ∃ Ω_X : Matrix n n ℝ,
      Ω_Xᵀ = -Ω_X ∧
      orthExp X ((X : Matrix n n ℝ) * Ω_X) = Y ∧
      ‖Ω_X‖ = Real.sqrt (∑ i, (D.signedAngles i) ^ 2) := by
  obtain ⟨p, hp⟩ := heven
  let ePi : (_ : Fin p) × Fin 2 ≃ Fin D.n_pi :=
    { toFun := fun q ↦ ⟨2 * q.1.1 + q.2.1, by omega⟩
      invFun := fun i ↦ ⟨⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩⟩
      left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
        ext <;> simp <;> omega
      right_inv := fun ⟨i, hi⟩ ↦ by
        ext; simp; omega }
  let Ω_pi : Matrix (Fin D.n_pi) (Fin D.n_pi) ℝ :=
    Matrix.reindex ePi ePi (Matrix.blockDiagonal' fun _ : Fin p ↦ skew2Block Real.pi)
  let Ω_raw : Matrix (BlockIdx D.n₀ D.n_pi D.m) (BlockIdx D.n₀ D.n_pi D.m) ℝ :=
    Matrix.fromBlocks
      (Matrix.fromBlocks (0 : Matrix (Fin D.n₀) (Fin D.n₀) ℝ) 0 0 Ω_pi)
      0 0
      (Matrix.blockDiagonal' fun k : Fin D.m ↦ skew2Block (D.angles k))
  let Ω : Matrix n n ℝ := Matrix.reindex D.equiv D.equiv Ω_raw
  have hΩ_pi_skew : Ω_piᵀ = -Ω_pi := by
    ext i j
    simp only [Ω_pi, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.blockDiagonal'_apply, Matrix.neg_apply]
    by_cases h : (ePi.symm j).1 = (ePi.symm i).1
    · simp only [h, ↓reduceDIte]
      have hsk := congrFun (congrFun (transpose_skew2Block Real.pi) (ePi.symm i).2)
        (ePi.symm j).2
      simpa using hsk
    · simp [h, Ne.symm h]
  have hΩ_raw_skew : Ω_rawᵀ = -Ω_raw := by
    ext a b
    rcases a with (i₀ | ipi) | ⟨k₁, j₁⟩ <;> rcases b with (j₀ | jpi) | ⟨k₂, j₂⟩ <;>
      simp only [Ω_raw, Matrix.transpose_apply, Matrix.neg_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, neg_zero]
    · have h1 := congrFun (congrFun hΩ_pi_skew ipi) jpi
      simpa using h1
    · simp only [Matrix.blockDiagonal'_apply]
      by_cases h : k₂ = k₁
      · simp only [h, ↓reduceDIte]
        have hsk := congrFun (congrFun (transpose_skew2Block (D.angles k₂)) j₁) j₂
        simpa [h] using hsk
      · simp [h, Ne.symm h]
  have hΩ_skew : Ωᵀ = -Ω := by
    ext i j
    have h1 := congrFun (congrFun hΩ_raw_skew (D.equiv.symm i)) (D.equiv.symm j)
    simpa [Ω, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using h1
  have hexp_Ω : NormedSpace.exp Ω = D.blockDiag := by
    rw [D.blockDiag_def]
    dsimp only [Ω]
    rw [exp_reindex_self]
    congr 1
    dsimp only [Ω_raw]
    rw [exp_fromBlocks_diag, exp_fromBlocks_diag, NormedSpace.exp_zero,
      exp_blockDiagonal'_two]
    congr 1
    · congr 1
      dsimp only [Ω_pi]
      rw [exp_reindex_self, exp_blockDiagonal'_two]
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply,
        exp_skew2Block, rot2Block_pi, Matrix.neg_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : ePi.symm i ≠ ePi.symm j := fun h ↦ hij (ePi.symm.injective h)
        by_cases h1 : (ePi.symm i).1 = (ePi.symm j).1
        · have h2 : (ePi.symm i).2 ≠ (ePi.symm j).2 := fun h2 ↦
            hne (Sigma.ext h1 (heq_of_eq h2))
          simp [h1, hij, h2]
        · simp [h1, hij]
    · congr 1
      funext k
      exact exp_skew2Block (D.angles k)
  have hnorm_Ω_sq : ‖Ω‖ ^ 2 = ∑ i, (D.signedAngles i) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    have h1 : (∑ i : n, ∑ j : n, Ω i j ^ 2) =
        ∑ a : BlockIdx D.n₀ D.n_pi D.m, ∑ b : BlockIdx D.n₀ D.n_pi D.m, Ω_raw a b ^ 2 := by
      rw [← D.equiv.sum_comp]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← D.equiv.sum_comp]
      simp [Ω, Matrix.reindex_apply, Matrix.submatrix_apply]
    have h0_part : (∑ i₀ : Fin D.n₀,
        (((∑ j₀ : Fin D.n₀, Ω_raw (Sum.inl (Sum.inl i₀)) (Sum.inl (Sum.inl j₀)) ^ 2) +
          ∑ jpi : Fin D.n_pi, Ω_raw (Sum.inl (Sum.inl i₀)) (Sum.inl (Sum.inr jpi)) ^ 2) +
        ∑ k : Fin D.m, ∑ j2 : Fin 2, Ω_raw (Sum.inl (Sum.inl i₀)) (Sum.inr ⟨k, j2⟩) ^ 2)) =
        ∑ i₀ : Fin D.n₀, D.signedAngles (Sum.inl (Sum.inl i₀)) ^ 2 := by
      refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
      have hs0 : D.signedAngles (Sum.inl (Sum.inl i₀)) = 0 := rfl
      simp [Ω_raw, hs0]
    have hpi_part : (∑ ipi : Fin D.n_pi,
        (((∑ j₀ : Fin D.n₀, Ω_raw (Sum.inl (Sum.inr ipi)) (Sum.inl (Sum.inl j₀)) ^ 2) +
          ∑ jpi : Fin D.n_pi, Ω_raw (Sum.inl (Sum.inr ipi)) (Sum.inl (Sum.inr jpi)) ^ 2) +
        ∑ k : Fin D.m, ∑ j2 : Fin 2, Ω_raw (Sum.inl (Sum.inr ipi)) (Sum.inr ⟨k, j2⟩) ^ 2)) =
        ∑ ipi : Fin D.n_pi, D.signedAngles (Sum.inl (Sum.inr ipi)) ^ 2 := by
      have hsub : (∑ ipi : Fin D.n_pi, ∑ jpi : Fin D.n_pi, Ω_pi ipi jpi ^ 2) =
          ∑ ipi : Fin D.n_pi, Real.pi ^ 2 := by
        rw [← ePi.sum_comp]
        have hL : (∑ q : (_ : Fin p) × Fin 2, ∑ jpi : Fin D.n_pi, Ω_pi (ePi q) jpi ^ 2) =
            ∑ _q : (_ : Fin p) × Fin 2, Real.pi ^ 2 := by
          refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
          rw [← ePi.sum_comp]
          simp_rw [Fintype.sum_sigma]
          rw [Finset.sum_eq_single a]
          · rw [Fin.sum_univ_two]
            fin_cases b <;> simp [Ω_pi, Matrix.reindex_apply, Matrix.blockDiagonal'_apply]
          · intro a' _ ha'
            simp [Ω_pi, Matrix.reindex_apply, Matrix.blockDiagonal'_apply, Ne.symm ha']
          · intro hmem; exact absurd (Finset.mem_univ a) hmem
        have hR : (∑ ipi : Fin D.n_pi, Real.pi ^ 2) =
            ∑ _q : (_ : Fin p) × Fin 2, Real.pi ^ 2 := by
          rw [← ePi.sum_comp]
        exact hL.trans hR.symm
      calc
        _ = ∑ ipi : Fin D.n_pi, ∑ jpi : Fin D.n_pi, Ω_pi ipi jpi ^ 2 := by
          simp [Ω_raw]
        _ = ∑ ipi : Fin D.n_pi, Real.pi ^ 2 := hsub
        _ = ∑ ipi : Fin D.n_pi, D.signedAngles (Sum.inl (Sum.inr ipi)) ^ 2 := rfl
    have hm_part : (∑ k : Fin D.m, ∑ j2 : Fin 2,
        (((∑ j₀ : Fin D.n₀, Ω_raw (Sum.inr ⟨k, j2⟩) (Sum.inl (Sum.inl j₀)) ^ 2) +
          ∑ jpi : Fin D.n_pi, Ω_raw (Sum.inr ⟨k, j2⟩) (Sum.inl (Sum.inr jpi)) ^ 2) +
        ∑ k' : Fin D.m, ∑ j2' : Fin 2, Ω_raw (Sum.inr ⟨k, j2⟩) (Sum.inr ⟨k', j2'⟩) ^ 2)) =
        ∑ k : Fin D.m, ∑ j2 : Fin 2, D.signedAngles (Sum.inr ⟨k, j2⟩) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Ω_raw, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero,
        zero_add]
      rw [Finset.sum_eq_single k, Finset.sum_eq_single k, Fin.sum_univ_two, Fin.sum_univ_two]
      · have hs_ang0 : D.signedAngles (Sum.inr ⟨k, 0⟩) = D.angles k := rfl
        have hs_ang1 : D.signedAngles (Sum.inr ⟨k, 1⟩) = -D.angles k := rfl
        simp [Matrix.blockDiagonal'_apply, skew2Block_apply, hs_ang0, hs_ang1]
      · intro k' _ hk'; simp [Matrix.blockDiagonal'_apply, Ne.symm hk']
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
      · intro k' _ hk'; simp [Matrix.blockDiagonal'_apply, Ne.symm hk']
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    rw [h1, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    rw [h0_part, hpi_part, hm_part]
  let Ω_X : Matrix n n ℝ := (P : Matrix n n ℝ) * Ω * (P : Matrix n n ℝ)ᵀ
  have hΩ_X_skew : Ω_Xᵀ = -Ω_X := by
    simp only [Ω_X, Matrix.transpose_mul, Matrix.transpose_transpose, hΩ_skew,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hexp_Y : orthExp X ((X : Matrix n n ℝ) * Ω_X) = Y := by
    ext1
    rw [coe_orthExp_mul_of_transpose_eq_neg X hΩ_X_skew]
    dsimp only [Ω_X]
    rw [← orth_inv_eq_transpose P, Matrix.exp_conj _ _ (orth_isUnit P), hexp_Ω,
      orth_inv_eq_transpose P, ← hdecomp]
    have hmul_val : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
        (X : Matrix n n ℝ)ᵀ * (Y : Matrix n n ℝ) := rfl
    rw [hmul_val, ← Matrix.mul_assoc, orth_mul_transpose_self X, Matrix.one_mul]
  have hnorm_eq : ‖Ω_X‖ = Real.sqrt (∑ i, (D.signedAngles i) ^ 2) := by
    have h1 : ‖Ω_X‖ = ‖Ω‖ := by
      dsimp only [Ω_X]
      rw [show (P : Matrix n n ℝ)ᵀ = ((P⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) from rfl,
        frobenius_norm_mul_right_orth P⁻¹, frobenius_norm_mul_left_orth P]
    rw [h1, eq_comm,
      Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (norm_nonneg Ω),
      hnorm_Ω_sq]
  exact ⟨Ω_X, hΩ_X_skew, hexp_Y, hnorm_eq⟩

private lemma orthDist_le_norm_signedAngles_of_even (X Y : Matrix.orthogonalGroup n ℝ)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ)
    (heven : Even D.n_pi) :
    orthDist X Y ≤ Real.sqrt (∑ i, (D.signedAngles i) ^ 2) := by
  obtain ⟨Ω_X, hΩ_X, hexp_Y, hnorm_eq⟩ :=
    exists_geodesic_generator_of_even X Y D P hdecomp heven
  calc
    orthDist X Y = orthDist X (orthExp X ((X : Matrix n n ℝ) * Ω_X)) := by rw [hexp_Y]
    _ ≤ ‖Ω_X‖ := orthDist_orthExp_le X hΩ_X
    _ = Real.sqrt (∑ i, (D.signedAngles i) ^ 2) := hnorm_eq

omit [DecidableEq n] in
private lemma arccos_inner_le_integral_norm_deriv {u : ℝ → EuclideanSpace ℝ n}
    (hu_diff : ContDiff ℝ 1 u) (hu_norm : ∀ t, ‖u t‖ = 1) :
    Real.arccos (Inner.inner ℝ (u 0) (u 1)) ≤ ∫ t in (0 : ℝ)..1, ‖deriv u t‖ := by
  have hu_c1 : ∀ t, HasDerivAt u (deriv u t) t := fun t ↦
    ((hu_diff.differentiable one_ne_zero).differentiableAt).hasDerivAt
  let coordCLM : n → (EuclideanSpace ℝ n →L[ℝ] ℝ) := fun i ↦
    ((LinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap).toContinuousLinearMap
  have hcoord : ∀ (i : n) (x : EuclideanSpace ℝ n), coordCLM i x = x.ofLp i := fun _ _ ↦ rfl
  have hu_coord : ∀ (i : n) (t : ℝ), HasDerivAt (fun s ↦ (u s).ofLp i) ((deriv u t).ofLp i) t :=
    fun i t ↦ ((coordCLM i).hasFDerivAt.comp_hasDerivAt t (hu_c1 t))
  have hu_orth : ∀ t, Inner.inner ℝ (u t) (deriv u t) = 0 := by
    intro t
    have hconst : (fun s ↦ Inner.inner ℝ (u s) (u s)) = fun _ ↦ (1 : ℝ) := by
      ext s
      rw [real_inner_self_eq_norm_sq, hu_norm s, one_pow]
    have hd_sum : HasDerivAt (fun s ↦ ∑ i : n, (u s).ofLp i * (u s).ofLp i)
        (∑ i : n, ((deriv u t).ofLp i * (u t).ofLp i + (u t).ofLp i * (deriv u t).ofLp i)) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hu_coord i t).mul (hu_coord i t)
    have heq_fn : (fun s ↦ Inner.inner ℝ (u s) (u s)) =
        fun s ↦ ∑ i : n, (u s).ofLp i * (u s).ofLp i := by
      ext s
      rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq]
    rw [heq_fn] at hconst
    rw [hconst] at hd_sum
    have h0 := hd_sum.unique (hasDerivAt_const t (1 : ℝ))
    have hsum_eq :
        (∑ i : n, ((deriv u t).ofLp i * (u t).ofLp i + (u t).ofLp i * (deriv u t).ofLp i)) =
          2 * Inner.inner ℝ (u t) (deriv u t) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith
  have hcauchy_perp : ∀ t,
      |Inner.inner ℝ (u 0) (deriv u t)| ≤
        Real.sqrt (max 0 (1 - Inner.inner ℝ (u 0) (u t) ^ 2)) * ‖deriv u t‖ := by
    intro t
    set c := Inner.inner ℝ (u 0) (u t)
    let w : EuclideanSpace ℝ n := u 0 - c • u t
    have hw_inner : Inner.inner ℝ (u 0) (deriv u t) = Inner.inner ℝ w (deriv u t) := by
      simp [w, inner_sub_left, inner_smul_left, hu_orth t]
    have hw_norm_sq : ‖w‖ ^ 2 = 1 - c ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hu_norm 0, hu_norm t, one_pow, mul_one, RCLike.conj_to_real]
      have hcomm : Inner.inner ℝ (u t) (u 0) = c := (real_inner_comm (u t) (u 0)).symm
      rw [hcomm]
      ring
    have hw_nonneg : 0 ≤ 1 - c ^ 2 := hw_norm_sq ▸ sq_nonneg ‖w‖
    have hw_norm : ‖w‖ = Real.sqrt (max 0 (1 - c ^ 2)) := by
      rw [max_eq_right hw_nonneg, ← hw_norm_sq, Real.sqrt_sq (norm_nonneg w)]
    rw [hw_inner, ← hw_norm]
    exact abs_real_inner_le_norm w (deriv u t)
  have heps : ∀ ε : ℝ, 0 < ε → ε < 1 →
      Real.arccos ((1 - ε) * Inner.inner ℝ (u 0) (u 1)) -
        Real.arccos ((1 - ε) * Inner.inner ℝ (u 0) (u 0)) ≤
        ∫ t in (0 : ℝ)..1, ‖deriv u t‖ := by
    intro ε hε0 hε1
    let g : ℝ → ℝ := fun t ↦ Real.arccos ((1 - ε) * Inner.inner ℝ (u 0) (u t))
    let g' : ℝ → ℝ := fun t ↦
      -(1 / Real.sqrt (1 - ((1 - ε) * Inner.inner ℝ (u 0) (u t)) ^ 2)) *
        ((1 - ε) * Inner.inner ℝ (u 0) (deriv u t))
    have hbnd : ∀ t, |(1 - ε) * Inner.inner ℝ (u 0) (u t)| < 1 := by
      intro t
      rw [abs_mul, abs_of_pos (sub_pos.mpr hε1)]
      have hcs : |Inner.inner ℝ (u 0) (u t)| ≤ 1 := by
        calc
          |Inner.inner ℝ (u 0) (u t)| ≤ ‖u 0‖ * ‖u t‖ := abs_real_inner_le_norm (u 0) (u t)
          _ = 1 := by rw [hu_norm 0, hu_norm t, mul_one]
      nlinarith
    have hg_deriv : ∀ t, HasDerivAt g (g' t) t := by
      intro t
      have hinner_d : HasDerivAt (fun s ↦ Inner.inner ℝ (u 0) (u s))
          (Inner.inner ℝ (u 0) (deriv u t)) t := by
        have heq1 : (fun s ↦ Inner.inner ℝ (u 0) (u s)) =
            fun s ↦ ∑ i : n, (u 0).ofLp i * (u s).ofLp i := by
          ext s
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        have heq2 : Inner.inner ℝ (u 0) (deriv u t) =
            ∑ i : n, (u 0).ofLp i * (deriv u t).ofLp i := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [heq1, heq2]
        exact HasDerivAt.fun_sum fun i _ ↦ (hu_coord i t).const_mul ((u 0).ofLp i)
      have h1 : HasDerivAt (fun s ↦ (1 - ε) * Inner.inner ℝ (u 0) (u s))
          ((1 - ε) * Inner.inner ℝ (u 0) (deriv u t)) t :=
        hinner_d.const_mul (1 - ε)
      have hlt1 : (1 - ε) * Inner.inner ℝ (u 0) (u t) < 1 := (abs_lt.mp (hbnd t)).2
      have hgt1 : -1 < (1 - ε) * Inner.inner ℝ (u 0) (u t) := (abs_lt.mp (hbnd t)).1
      change HasDerivAt (Real.arccos ∘ fun s ↦ (1 - ε) * Inner.inner ℝ (u 0) (u s)) (g' t) t
      exact (Real.hasDerivAt_arccos hgt1.ne' hlt1.ne).comp t h1
    have hg'_le : ∀ t, |g' t| ≤ ‖deriv u t‖ := by
      intro t
      set c := Inner.inner ℝ (u 0) (u t)
      have h1_eps : 0 < 1 - ε := sub_pos.mpr hε1
      have hdenom_pos : 0 < 1 - ((1 - ε) * c) ^ 2 := by
        have hsq1 : ((1 - ε) * c) ^ 2 < 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg ((1 - ε) * c), hbnd t]
        linarith
      have hnum_le : (1 - ε) * Real.sqrt (max 0 (1 - c ^ 2)) ≤
          Real.sqrt (1 - ((1 - ε) * c) ^ 2) := by
        have hsq : ((1 - ε) * Real.sqrt (max 0 (1 - c ^ 2))) ^ 2 ≤
            (Real.sqrt (1 - ((1 - ε) * c) ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (le_max_left _ _), Real.sq_sqrt hdenom_pos.le]
          have h1c : 0 ≤ 1 - c ^ 2 := by
            have hcs : |c| ≤ 1 := by
              calc
                |c| ≤ ‖u 0‖ * ‖u t‖ := abs_real_inner_le_norm (u 0) (u t)
                _ = 1 := by rw [hu_norm 0, hu_norm t, mul_one]
            have hcsq : c ^ 2 ≤ 1 := by
              rw [← sq_abs]
              nlinarith [abs_nonneg c]
            linarith
          rw [max_eq_right h1c]
          nlinarith [sq_nonneg c]
        exact (sq_le_sq₀ (mul_nonneg h1_eps.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp hsq
      dsimp only [g']
      rw [abs_mul, abs_neg, one_div, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hdenom_pos), abs_mul,
        abs_of_pos h1_eps]
      calc
        (Real.sqrt (1 - ((1 - ε) * c) ^ 2))⁻¹ * ((1 - ε) * |Inner.inner ℝ (u 0) (deriv u t)|)
          ≤ (Real.sqrt (1 - ((1 - ε) * c) ^ 2))⁻¹ *
              ((1 - ε) * (Real.sqrt (max 0 (1 - c ^ 2)) * ‖deriv u t‖)) := by
            gcongr
            exact hcauchy_perp t
        _ = ((1 - ε) * Real.sqrt (max 0 (1 - c ^ 2)) / Real.sqrt (1 - ((1 - ε) * c) ^ 2)) *
              ‖deriv u t‖ := by ring
        _ ≤ 1 * ‖deriv u t‖ := by
            gcongr
            exact (div_le_one (Real.sqrt_pos.mpr hdenom_pos)).mpr hnum_le
        _ = ‖deriv u t‖ := one_mul _
    have hg'_int : IntervalIntegrable g' MeasureTheory.volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      have hd_cont : Continuous (deriv u) := (contDiff_one_iff_deriv.mp hu_diff).2
      have hinner_cont : Continuous fun t ↦ Inner.inner ℝ (u 0) (u t) :=
        continuous_const.inner (hu_diff.continuous)
      have hinner_d_cont : Continuous fun t ↦ Inner.inner ℝ (u 0) (deriv u t) :=
        continuous_const.inner hd_cont
      refine (continuous_const.div ?_ fun t ↦ ?_).neg.mul (continuous_const.mul hinner_d_cont)
      · exact (continuous_const.sub ((continuous_const.mul hinner_cont).pow 2)).sqrt
      · refine ne_of_gt (Real.sqrt_pos.mpr ?_)
        have hsq1 : ((1 - ε) * Inner.inner ℝ (u 0) (u t)) ^ 2 < 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg ((1 - ε) * Inner.inner ℝ (u 0) (u t)), hbnd t]
        linarith
    have hu'_int : IntervalIntegrable (fun t ↦ ‖deriv u t‖) MeasureTheory.volume 0 1 :=
      ((contDiff_one_iff_deriv.mp hu_diff).2.norm).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t) hg'_int
    calc
      g 1 - g 0 = ∫ t in (0 : ℝ)..1, g' t := hftc.symm
      _ ≤ |∫ t in (0 : ℝ)..1, g' t| := le_abs_self _
      _ ≤ ∫ t in (0 : ℝ)..1, |g' t| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, ‖deriv u t‖ :=
        intervalIntegral.integral_mono_on zero_le_one hg'_int.abs hu'_int fun t _ ↦ hg'_le t
  have hlim_rhs : Filter.Tendsto
      (fun ε : ℝ ↦ Real.arccos ((1 - ε) * Inner.inner ℝ (u 0) (u 1)) -
        Real.arccos ((1 - ε) * Inner.inner ℝ (u 0) (u 0)))
      (nhdsWithin 0 (Set.Ioo 0 1))
      (nhds (Real.arccos ((1 - 0) * Inner.inner ℝ (u 0) (u 1)) -
        Real.arccos ((1 - 0) * Inner.inner ℝ (u 0) (u 0)))) := by
    have h1 : Filter.Tendsto (fun ε : ℝ ↦ (1 - ε) * Inner.inner ℝ (u 0) (u 1))
        (nhds 0) (nhds ((1 - 0) * Inner.inner ℝ (u 0) (u 1))) :=
      ((continuous_const.sub continuous_id).mul continuous_const).tendsto 0
    have h2 : Filter.Tendsto (fun ε : ℝ ↦ (1 - ε) * Inner.inner ℝ (u 0) (u 0))
        (nhds 0) (nhds ((1 - 0) * Inner.inner ℝ (u 0) (u 0))) :=
      ((continuous_const.sub continuous_id).mul continuous_const).tendsto 0
    refine Filter.Tendsto.sub ?_ ?_
    · exact (Real.continuous_arccos.continuousAt.tendsto.comp h1).mono_left nhdsWithin_le_nhds
    · exact (Real.continuous_arccos.continuousAt.tendsto.comp h2).mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioo 0 1),
      Real.arccos ((1 - ε) * Inner.inner ℝ (u 0) (u 1)) -
        Real.arccos ((1 - ε) * Inner.inner ℝ (u 0) (u 0)) ≤
        ∫ t in (0 : ℝ)..1, ‖deriv u t‖ :=
    eventually_nhdsWithin_of_forall fun ε hε ↦ heps ε hε.1 hε.2
  have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp)
  have hle := le_of_tendsto hlim_rhs hmem
  simp only [sub_zero, one_mul, real_inner_self_eq_norm_sq, hu_norm 0, one_pow,
    Real.arccos_one] at hle
  exact hle

private lemma hasDerivAt_mul_const_mat {α : Type*} [Fintype α] (B : Matrix α α ℝ)
    {γ : ℝ → Matrix α α ℝ} {γ' : Matrix α α ℝ} {t : ℝ} (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ γ s * B) (γ' * B) t := by
  change HasDerivAt ((LinearMap.mulRight ℝ B).toContinuousLinearMap ∘ γ)
    ((LinearMap.mulRight ℝ B).toContinuousLinearMap γ') t
  exact ((LinearMap.mulRight ℝ B).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hγ

private lemma norm_signedAngles_le_orthDist (X Y : Matrix.orthogonalGroup n ℝ)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ)
    (heven : Even D.n_pi) :
    Real.sqrt (∑ i, (D.signedAngles i) ^ 2) ≤ orthDist X Y := by
  let S := Real.sqrt (∑ i, (D.signedAngles i) ^ 2)
  have hS_def : S = Real.sqrt (∑ i, (D.signedAngles i) ^ 2) := rfl
  by_cases hS0 : S = 0
  · rw [← hS_def, hS0]
    exact orthDist_nonneg X Y
  have hS_pos : 0 < S := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hS0)
  have hS_sq : S ^ 2 = ∑ i, (D.signedAngles i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine le_csInf ?_ ?_
  · obtain ⟨Ω_X, hΩ_X, hexp_Y, _⟩ := exists_geodesic_generator_of_even X Y D P hdecomp heven
    let γ₀ : ℝ → Matrix n n ℝ := fun t ↦ (X : Matrix n n ℝ) * NormedSpace.exp (t • Ω_X)
    have hγ₀_smooth : IsOrthSmoothCurve γ₀ := isOrthSmoothCurve_mul_exp_smul X hΩ_X
    refine ⟨orthCurveLength γ₀, γ₀, hγ₀_smooth, by simp [γ₀], ?_, rfl⟩
    have h1 : γ₀ 1 = (orthExp X ((X : Matrix n n ℝ) * Ω_X) : Matrix n n ℝ) := by
      simp [γ₀, coe_orthExp_mul_of_transpose_eq_neg X hΩ_X]
    rw [h1, hexp_Y]
  · rintro L ⟨γ, hγ, h0, h1, rfl⟩
    let η : ℝ → Matrix n n ℝ := fun t ↦
      (P : Matrix n n ℝ)ᵀ * ((X : Matrix n n ℝ)ᵀ * γ t) * (P : Matrix n n ℝ)
    have hη_orth : ∀ t, η t ∈ Matrix.orthogonalGroup n ℝ := fun t ↦
      Submonoid.mul_mem _
        (Submonoid.mul_mem _ (P⁻¹).2 (Submonoid.mul_mem _ (X⁻¹).2 (hγ.mem_orth t))) P.2
    have hη_diff : ContDiff ℝ 1 η :=
      (contDiff_const.mul (contDiff_const.mul hγ.contDiff)).mul contDiff_const
    have hη_deriv : ∀ t,
        deriv η t =
          (P : Matrix n n ℝ)ᵀ * ((X : Matrix n n ℝ)ᵀ * deriv γ t) * (P : Matrix n n ℝ) := by
      intro t
      have hd0 : HasDerivAt γ (deriv γ t) t :=
        ((hγ.contDiff.differentiable one_ne_zero).differentiableAt).hasDerivAt
      have hd1 : HasDerivAt (fun s ↦ (X : Matrix n n ℝ)ᵀ * γ s)
          ((X : Matrix n n ℝ)ᵀ * deriv γ t) t :=
        ((LinearMap.mulLeft ℝ
          (X : Matrix n n ℝ)ᵀ).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hd0
      have hd2 : HasDerivAt (fun s ↦ (P : Matrix n n ℝ)ᵀ * ((X : Matrix n n ℝ)ᵀ * γ s))
          ((P : Matrix n n ℝ)ᵀ * ((X : Matrix n n ℝ)ᵀ * deriv γ t)) t :=
        ((LinearMap.mulLeft ℝ
          (P : Matrix n n ℝ)ᵀ).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hd1
      exact (hasDerivAt_mul_const_mat (P : Matrix n n ℝ) hd2).deriv
    have hη_norm_deriv : ∀ t, ‖deriv η t‖ = ‖deriv γ t‖ := fun t ↦ by
      rw [hη_deriv t, frobenius_norm_mul_right_orth P,
        show (P : Matrix n n ℝ)ᵀ = ((P⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) from rfl,
        frobenius_norm_mul_left_orth P⁻¹,
        show (X : Matrix n n ℝ)ᵀ = ((X⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) from rfl,
        frobenius_norm_mul_left_orth X⁻¹]
    have hη0 : η 0 = 1 := by
      simp [η, h0, orth_transpose_mul_self X, orth_transpose_mul_self P]
    have hη1 : η 1 = D.blockDiag := by
      have hmul : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
          (X : Matrix n n ℝ)ᵀ * (Y : Matrix n n ℝ) := rfl
      dsimp only [η]
      rw [h1, Matrix.mul_assoc (P : Matrix n n ℝ)ᵀ, ← hmul, hdecomp]
      simp only [← Matrix.mul_assoc, orth_transpose_mul_self P, Matrix.one_mul]
      rw [Matrix.mul_assoc, orth_transpose_mul_self P, Matrix.mul_one]
    let colLM : n → (Matrix n n ℝ →ₗ[ℝ] EuclideanSpace ℝ n) := fun j ↦
      { toFun := fun M ↦ WithLp.toLp 2 (fun i ↦ M i j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let colCLM : n → (Matrix n n ℝ →L[ℝ] EuclideanSpace ℝ n) := fun j ↦
      (colLM j).toContinuousLinearMap
    have hcol : ∀ (j : n) (M : Matrix n n ℝ) (i : n), (colCLM j M).ofLp i = M i j :=
      fun _ _ _ ↦ rfl
    let u : BlockIdx D.n₀ D.n_pi D.m → ℝ → EuclideanSpace ℝ n :=
      fun b t ↦ colCLM (D.equiv b) (η t)
    have hu_norm : ∀ b t, ‖u b t‖ = 1 := by
      intro b t
      have hsq : ‖u b t‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hm := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (A := η t)).mp (hη_orth t))
          (D.equiv b)) (D.equiv b)
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hm
        calc
          ∑ i : n, ‖(u b t).ofLp i‖ ^ 2 = ∑ i : n, η t i (D.equiv b) * η t i (D.equiv b) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [u, hcol, Real.norm_eq_abs, sq]
          _ = 1 := hm
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsq.trans (one_pow 2).symm)
    have hu_diff : ∀ b, ContDiff ℝ 1 (u b) := fun b ↦
      (colCLM (D.equiv b)).contDiff.comp hη_diff
    have hu_deriv : ∀ b t, deriv (u b) t = colCLM (D.equiv b) (deriv η t) := fun b t ↦
      ((colCLM (D.equiv b)).hasFDerivAt.comp_hasDerivAt t
        ((hη_diff.differentiable one_ne_zero).differentiableAt.hasDerivAt)).deriv
    have hsum_deriv_sq : ∀ t,
        (∑ b : BlockIdx D.n₀ D.n_pi D.m, ‖deriv (u b) t‖ ^ 2) = ‖deriv γ t‖ ^ 2 := by
      intro t
      rw [← hη_norm_deriv t, frobenius_norm_sq_eq_sum_sq, Finset.sum_comm, ← D.equiv.sum_comp]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hu_deriv b t, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hcol, Real.norm_eq_abs, sq]
    have harccos_eq : ∀ b : BlockIdx D.n₀ D.n_pi D.m,
        Real.arccos (Inner.inner ℝ (u b 0) (u b 1)) = |D.signedAngles b| := by
      intro b
      have hinner : Inner.inner ℝ (u b 0) (u b 1) = D.blockDiag (D.equiv b) (D.equiv b) := by
        simp only [u, hcol, hη0, hη1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [Finset.sum_eq_single (D.equiv b)]
        · simp
        · intro i _ hi
          simp [hi]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hinner, D.blockDiag_def]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      rcases b with (i₀ | ipi) | ⟨k, j2⟩
      · have hs0 : D.signedAngles (Sum.inl (Sum.inl i₀)) = 0 := rfl
        simp [hs0]
      · have hspi : D.signedAngles (Sum.inl (Sum.inr ipi)) = Real.pi := rfl
        simp [hspi, abs_of_pos Real.pi_pos]
      · have hpos := (D.angles_pos k).le
        have hlt := (D.angles_lt_pi k).le
        fin_cases j2
        · have hs_ang0 : D.signedAngles (Sum.inr ⟨k, 0⟩) = D.angles k := rfl
          simp [hs_ang0, rot2Block_apply, Real.arccos_cos hpos hlt, abs_of_nonneg hpos]
        · have hs_ang1 : D.signedAngles (Sum.inr ⟨k, 1⟩) = -D.angles k := rfl
          simp [hs_ang1, rot2Block_apply, Real.arccos_cos hpos hlt, abs_of_nonneg hpos]
    have hsum_int : ∀ s : Finset (BlockIdx D.n₀ D.n_pi D.m),
        IntervalIntegrable
          (fun t ↦ ∑ b ∈ s, |D.signedAngles b| * ‖deriv (u b) t‖)
          MeasureTheory.volume 0 1 ∧
        (∑ b ∈ s, ∫ t in (0 : ℝ)..1, |D.signedAngles b| * ‖deriv (u b) t‖) =
          ∫ t in (0 : ℝ)..1, ∑ b ∈ s, |D.signedAngles b| * ‖deriv (u b) t‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp
      | @insert a s ha ih =>
        have ha_int : IntervalIntegrable (fun t ↦ |D.signedAngles a| * ‖deriv (u a) t‖)
            MeasureTheory.volume 0 1 :=
          (continuous_const.mul
            ((contDiff_one_iff_deriv.mp (hu_diff a)).2.norm)).intervalIntegrable 0 1
        refine ⟨?_, ?_⟩
        · simpa [Finset.sum_insert ha] using ha_int.add ih.1
        · simp only [Finset.sum_insert ha]
          rw [ih.2, intervalIntegral.integral_add ha_int ih.1]
    have hstep1 : S ^ 2 ≤ ∫ t in (0 : ℝ)..1, (∑ b : BlockIdx D.n₀ D.n_pi D.m,
        |D.signedAngles b| * ‖deriv (u b) t‖) := by
      calc
        S ^ 2 = ∑ b : BlockIdx D.n₀ D.n_pi D.m, |D.signedAngles b| * |D.signedAngles b| := by
          rw [hS_sq]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← sq, sq_abs]
        _ ≤ ∑ b : BlockIdx D.n₀ D.n_pi D.m,
              |D.signedAngles b| * (∫ t in (0 : ℝ)..1, ‖deriv (u b) t‖) := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          gcongr
          rw [← harccos_eq b]
          exact arccos_inner_le_integral_norm_deriv (hu_diff b) (hu_norm b)
        _ = ∑ b : BlockIdx D.n₀ D.n_pi D.m,
              (∫ t in (0 : ℝ)..1, |D.signedAngles b| * ‖deriv (u b) t‖) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [intervalIntegral.integral_const_mul]
        _ = ∫ t in (0 : ℝ)..1, (∑ b : BlockIdx D.n₀ D.n_pi D.m,
              |D.signedAngles b| * ‖deriv (u b) t‖) :=
          (hsum_int Finset.univ).2
    have hstep2 : (∫ t in (0 : ℝ)..1, (∑ b : BlockIdx D.n₀ D.n_pi D.m,
        |D.signedAngles b| * ‖deriv (u b) t‖)) ≤ S * orthCurveLength γ := by
      have hintL : IntervalIntegrable
          (fun t ↦ ∑ b : BlockIdx D.n₀ D.n_pi D.m, |D.signedAngles b| * ‖deriv (u b) t‖)
          MeasureTheory.volume 0 1 := (hsum_int Finset.univ).1
      have hintR : IntervalIntegrable (fun t ↦ S * ‖deriv γ t‖) MeasureTheory.volume 0 1 :=
        (continuous_const.mul ((contDiff_one_iff_deriv.mp hγ.contDiff).2.norm)).intervalIntegrable
          0 1
      calc
        _ ≤ ∫ t in (0 : ℝ)..1, S * ‖deriv γ t‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one hintL hintR fun t _ ↦ ?_
          have hcs := Real.sum_mul_le_sqrt_mul_sqrt
            (Finset.univ : Finset (BlockIdx D.n₀ D.n_pi D.m))
            (fun b ↦ |D.signedAngles b|) (fun b ↦ ‖deriv (u b) t‖)
          have h1 : Real.sqrt (∑ b : BlockIdx D.n₀ D.n_pi D.m, |D.signedAngles b| ^ 2) = S := by
            simp only [sq_abs, S]
          have h2 : Real.sqrt (∑ b : BlockIdx D.n₀ D.n_pi D.m, ‖deriv (u b) t‖ ^ 2) =
              ‖deriv γ t‖ := by
            rw [hsum_deriv_sq t, Real.sqrt_sq (norm_nonneg _)]
          rwa [h1, h2] at hcs
        _ = S * orthCurveLength γ := intervalIntegral.integral_const_mul S _
    have hmul_le : S * S ≤ S * orthCurveLength γ := by
      rw [← sq]
      exact hstep1.trans hstep2
    exact le_of_mul_le_mul_left hmul_le hS_pos

/-- Exact Riemannian distance formula: when `Xᵀ * Y` has canonical
block form `P * D.blockDiag * Pᵀ` with `Even D.n_pi`, `orthDist X Y` equals the Euclidean
norm `√(∑ i, (D.signedAngles i) ^ 2)` of the rotation angle vector $\phi = (r_1, \dots, r_n)$. -/
theorem orthDist_eq_norm_signedAngles (X Y : Matrix.orthogonalGroup n ℝ)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ)
    (heven : Even D.n_pi) :
    orthDist X Y = Real.sqrt (∑ i, (D.signedAngles i) ^ 2) :=
  le_antisymm (orthDist_le_norm_signedAngles_of_even X Y D P hdecomp heven)
    (norm_signedAngles_le_orthDist X Y D P hdecomp heven)

/-- Inside the injectivity domain (`D.n_pi = 0`), `orthDist X Y = ‖orthLog X Y‖_F`. -/
theorem orthDist_eq_norm_orthLog (X Y : Matrix.orthogonalGroup n ℝ)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ)
    (hpi : D.n_pi = 0) :
    orthDist X Y = ‖orthLog X Y‖ := by
  have heven : Even D.n_pi := by simp [hpi]
  rw [orthDist_eq_norm_signedAngles X Y D P hdecomp heven,
    orthLog_eq_of_decomp X Y D P hdecomp hpi, frobenius_norm_mul_left_orth X,
    show (P : Matrix n n ℝ)ᵀ = ((P⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) from rfl,
    frobenius_norm_mul_right_orth P⁻¹, frobenius_norm_mul_left_orth P,
    Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (norm_nonneg _),
    D.frobenius_norm_sq_logBlockDiag hpi]

/-- The maximum rotation angle $|r|_{\max}$ is bounded above by `orthDist X Y`. -/
theorem maxAngle_le_orthDist (X Y : Matrix.orthogonalGroup n ℝ)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ)
    (heven : Even D.n_pi) :
    D.maxAngle ≤ orthDist X Y := by
  rw [orthDist_eq_norm_signedAngles X Y D P hdecomp heven]
  have hle_nn :
      (Finset.univ.sup fun i ↦ Real.toNNReal |D.signedAngles i|) ≤
        Real.toNNReal (Real.sqrt (∑ i, (D.signedAngles i) ^ 2)) := by
    rw [Finset.sup_le_iff]
    intro i _
    rw [Real.toNNReal_le_toNNReal_iff (Real.sqrt_nonneg _)]
    have hsq : |D.signedAngles i| ^ 2 ≤ Real.sqrt (∑ j, (D.signedAngles j) ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), sq_abs]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (D.signedAngles j)) (Finset.mem_univ i)
    exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  have hcoe : ((Finset.univ.sup fun i ↦ Real.toNNReal |D.signedAngles i| : NNReal) : ℝ) ≤
      (Real.toNNReal (Real.sqrt (∑ i, (D.signedAngles i) ^ 2)) : ℝ) := hle_nn
  rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hcoe

end DistanceFormula

end Papers.arxiv_2412_13990
