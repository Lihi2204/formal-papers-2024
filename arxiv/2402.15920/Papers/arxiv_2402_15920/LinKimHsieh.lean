module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric A. Carlen, Michael P. Loss, "On an
   inequality of Lin, Kim and Hsieh and Strong Subadditivity", arXiv:2402.15920 (v1),
   https://arxiv.org/abs/2402.15920. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15920.SchmidtPurification

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# Lemma 2.1 of Carlen–Loss (Regularized Pure-State Lin–Kim–Hsieh Inequality)

This module formalizes Lemma 2.1 (`\label{key}`, `\eqref{LKH5}`) and the quadratic-form contraction
estimate (`\eqref{LKH61}`) of Eric A. Carlen and Michael P. Loss, *"On an inequality of Lin, Kim
and Hsieh and Strong Subadditivity"* (`arXiv:2402.15920v1`), showing that for any vector
$\Psi : d_1 \times d_2 \to \mathbb{k}$ and any unit vector $\Phi : d_2 \times d_3 \to \mathbb{k}$
with $\sigma_3 = \mathrm{tr}_2[|\Phi\rangle\langle\Phi|]$ invertible, for all sufficiently small
$\epsilon > 0$ (explicitly $\epsilon \le (\lambda_{\min}(\sigma_3) / |d_2|)^2$),
$$|\Psi\rangle\langle\Psi| \otimes \sigma_3^{-1} \le
  (1 + \sqrt{\epsilon})\,\rho_1 \otimes X_{23}(\epsilon)^{-1}.$$

The proof uses the basis-free operator-projection formulation of the Cauchy–Schwarz splitting
`\eqref{LKH62}`–`\eqref{LKH63}` and the projection sandwich estimate strengthening `\eqref{LKH61}`.

## Main declarations

- `Papers.«arxiv-2402.15920».linKimHsieh_quadForm_le`: quadratic-form contraction estimate
  `\eqref{LKH61}`: $\langle w_1 \otimes \Phi, (|\Psi\rangle\langle\Psi| \otimes \sigma_3^{-1})
  (w_1 \otimes \Phi)\rangle \le \langle w_1, \rho_1 w_1\rangle$.
- `Papers.«arxiv-2402.15920».linKimHsieh_pureState_reg_of_le`: explicit quantitative bound
  `\eqref{LKH5}` for $0 < \epsilon \le (\lambda_{\min}(\sigma_3) / |d_2|)^2$.
- `Papers.«arxiv-2402.15920».linKimHsieh_pureState_reg`: Lemma 2.1 (`\label{key}`, `\eqref{LKH5}`).

## Source correspondence

- `\eqref{LKH61}` (`main.tex` lines 683–686, 697–722): `linKimHsieh_quadForm_le`.
- `\label{key}` (`main.tex` lines 623–633) & `\eqref{LKH4}`, `\eqref{LKH5}`, `\eqref{LKH8}`,
  `\eqref{LKH62}`, `\eqref{LKH63}`, `\eqref{LKH67}` (`main.tex` lines 648–695):
  `linKimHsieh_pureState_reg_of_le`, `linKimHsieh_pureState_reg`.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2402_15920

section Helpers

variable {𝕜 n : Type*} [RCLike 𝕜]

private lemma le_submatrix_equiv_iff {m : Type*} (e : m ≃ n) {A B : Matrix n n 𝕜} :
    A.submatrix e e ≤ B.submatrix e e ↔ A ≤ B := by
  rw [Matrix.le_iff, Matrix.le_iff]
  have hsub : B.submatrix e e - A.submatrix e e = (B - A).submatrix e e := by
    ext i j; simp
  rw [hsub, posSemidef_submatrix_equiv]

private lemma inv_real_smul [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0)
    {A : Matrix n n 𝕜} (hA : IsUnit A) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  let _ : Invertible A := hA.invertible
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_inv_of_invertible]

private lemma kronecker_real_smul {m : Type*} (A : Matrix m m 𝕜) (c : ℝ) (B : Matrix n n 𝕜) :
    A ⊗ₖ (c • B) = c • (A ⊗ₖ B) := by
  ext i j
  simp [RCLike.real_smul_eq_coe_mul, mul_left_comm]

private lemma real_smul_kronecker {m : Type*} (c : ℝ) (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    (c • A) ⊗ₖ B = c • (A ⊗ₖ B) := by
  ext i j
  simp [RCLike.real_smul_eq_coe_mul, mul_assoc]

private lemma sub_kronecker_left {m : Type*} (A₁ A₂ : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext i j
  simp [sub_mul]

private lemma minEigenvalue_smul_one_le [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    hA.minEigenvalue • (1 : Matrix n n 𝕜) ≤ A := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.sub (isHermitian_one.smul (IsSelfAdjoint.all hA.minEigenvalue)), fun x ↦ ?_⟩
  have hre_inner :
      RCLike.re (inner 𝕜 (WithLp.toLp 2 x) (A.toEuclideanLin (WithLp.toLp 2 x))) =
        RCLike.re (star x ⬝ᵥ A *ᵥ x) := by
    congr 1
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
      dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace 𝕜 n)‖ ^ 2 = RCLike.re (star x ⬝ᵥ x) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, map_sum, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hle :
      hA.minEigenvalue * RCLike.re (star x ⬝ᵥ x) ≤ RCLike.re (star x ⬝ᵥ A *ᵥ x) := by
    simpa only [hre_inner, hnorm_sq] using
      hA.minEigenvalue_mul_norm_sq_le_re_inner (WithLp.toLp 2 x)
  have him : RCLike.im (star x ⬝ᵥ (A - hA.minEigenvalue • 1) *ᵥ x) = 0 :=
    (hA.sub (isHermitian_one.smul (IsSelfAdjoint.all hA.minEigenvalue)))
      |>.im_star_dotProduct_mulVec_self x
  refine RCLike.nonneg_iff.mpr ⟨?_, him⟩
  simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, map_sub,
    RCLike.smul_re, sub_nonneg]
  exact hle

private lemma posSemidef_cauchy_schwarz_proj_split [Fintype n] [DecidableEq n]
    {A P Q : Matrix n n 𝕜} (hA : A.PosSemidef) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hPQ : P + Q = 1) {δ : ℝ} (hδ : 0 < δ) :
    A ≤ (1 + δ) • (Q * A * Q) + (1 + δ⁻¹) • (P * A * P) := by
  have hinv_pos : 0 < δ⁻¹ := inv_pos.mpr hδ
  let M : Matrix n n 𝕜 := (Real.sqrt δ : ℝ) • Q - (Real.sqrt δ⁻¹ : ℝ) • P
  have hM : Mᴴ = M := by
    dsimp only [M]
    rw [conjTranspose_sub, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      RCLike.real_smul_eq_coe_smul (K := 𝕜), conjTranspose_smul, conjTranspose_smul,
      RCLike.star_def, RCLike.conj_ofReal, RCLike.conj_ofReal, hQ.eq, hP.eq,
      ← RCLike.real_smul_eq_coe_smul (K := 𝕜), ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  have hpsd : (Mᴴ * A * M).PosSemidef := hA.conjTranspose_mul_mul_same M
  rw [hM] at hpsd
  have hPQ1 : Q + P = 1 := by rw [add_comm, hPQ]
  have hQ_mul_A_P : (Real.sqrt δ * Real.sqrt δ⁻¹ : ℝ) = 1 := by
    rw [← Real.sqrt_mul hδ.le, mul_inv_cancel₀ hδ.ne', Real.sqrt_one]
  have hexp :
      M * A * M = δ • (Q * A * Q) + δ⁻¹ • (P * A * P) - (Q * A * P + P * A * Q) := by
    have hs1 : (Real.sqrt δ : ℝ) • ((Real.sqrt δ : ℝ) • (Q * A * Q)) = δ • (Q * A * Q) := by
      rw [smul_smul, Real.mul_self_sqrt hδ.le]
    have hs2 : (Real.sqrt δ⁻¹ : ℝ) • ((Real.sqrt δ⁻¹ : ℝ) • (P * A * P)) = δ⁻¹ • (P * A * P) := by
      rw [smul_smul, Real.mul_self_sqrt hinv_pos.le]
    have hs12 : (Real.sqrt δ : ℝ) • ((Real.sqrt δ⁻¹ : ℝ) • (Q * A * P)) = Q * A * P := by
      rw [smul_smul, hQ_mul_A_P, one_smul]
    have hs21 : (Real.sqrt δ⁻¹ : ℝ) • ((Real.sqrt δ : ℝ) • (P * A * Q)) = P * A * Q := by
      rw [smul_smul, mul_comm (Real.sqrt δ⁻¹), hQ_mul_A_P, one_smul]
    calc
      M * A * M
          = ((Real.sqrt δ : ℝ) • Q - (Real.sqrt δ⁻¹ : ℝ) • P) * A *
              ((Real.sqrt δ : ℝ) • Q - (Real.sqrt δ⁻¹ : ℝ) • P) := rfl
      _ = ((Real.sqrt δ : ℝ) • (Real.sqrt δ : ℝ) • (Q * A * Q) -
            (Real.sqrt δ : ℝ) • (Real.sqrt δ⁻¹ : ℝ) • (Q * A * P)) -
          ((Real.sqrt δ⁻¹ : ℝ) • (Real.sqrt δ : ℝ) • (P * A * Q) -
            (Real.sqrt δ⁻¹ : ℝ) • (Real.sqrt δ⁻¹ : ℝ) • (P * A * P)) := by
            simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm]
            have hsw :
                (Real.sqrt δ : ℝ) • (Real.sqrt δ⁻¹ : ℝ) • (P * A * Q) =
                  (Real.sqrt δ⁻¹ : ℝ) • (Real.sqrt δ : ℝ) • (P * A * Q) := by
              rw [smul_comm]
            have hsw2 :
                (Real.sqrt δ⁻¹ : ℝ) • (Real.sqrt δ : ℝ) • (Q * A * P) =
                  (Real.sqrt δ : ℝ) • (Real.sqrt δ⁻¹ : ℝ) • (Q * A * P) := by
              rw [smul_comm]
            rw [hsw, hsw2]
            abel_nf
      _ = δ • (Q * A * Q) + δ⁻¹ • (P * A * P) - (Q * A * P + P * A * Q) := by
            rw [hs1, hs2, hs12, hs21]
            abel_nf
  have h1A1 : A = (Q + P) * A * (Q + P) := by rw [hPQ1, Matrix.one_mul, Matrix.mul_one]
  have hsplit : (1 + δ) • (Q * A * Q) + (1 + δ⁻¹) • (P * A * P) - A = M * A * M := by
    have hA_exp : A = Q * A * Q + (Q * A * P + P * A * Q) + P * A * P := by
      conv_lhs => rw [h1A1]
      simp only [add_mul, mul_add, Matrix.mul_assoc]
      abel_nf
    rw [hexp]
    nth_rw 3 [hA_exp]
    simp only [add_smul, one_smul]
    abel_nf
  exact Matrix.le_iff.mpr (hsplit ▸ hpsd)

private lemma posSemidef_le_card_smul_partialTraceRight_kronecker_one
    {d₁ d₂ : Type*} [Finite d₁] [Fintype d₂] [DecidableEq d₂]
    {M : Matrix (d₁ × d₂) (d₁ × d₂) 𝕜} (hM : M.PosSemidef) :
    M ≤ (Fintype.card d₂ : ℝ) • (M.partialTraceRight ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) := by
  have := Fintype.ofFinite d₁
  rw [Matrix.le_iff]
  have hH :
      ((Fintype.card d₂ : ℝ) • (M.partialTraceRight ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) - M).IsHermitian :=
    ((hM.partialTraceRight.kronecker PosDef.one.posSemidef).smul
      (Nat.cast_nonneg _)).isHermitian.sub hM.isHermitian
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦
    RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self z⟩
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, map_sub,
    RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, sub_nonneg]
  let Z : d₂ → d₁ × d₂ → 𝕜 := fun k p ↦ if p.2 = k then z p else 0
  have hz_eq : z = ∑ k : d₂, Z k := by
    ext ⟨i₁, i₂⟩
    simp [Z]
  have hcs : RCLike.re (star z ⬝ᵥ M *ᵥ z) ≤
      (Fintype.card d₂ : ℝ) * ∑ k : d₂, RCLike.re (star (Z k) ⬝ᵥ M *ᵥ (Z k)) := by
    have hnn (j k : d₂) : 0 ≤ RCLike.re (star (Z j - Z k) ⬝ᵥ M *ᵥ (Z j - Z k)) :=
      hM.re_dotProduct_nonneg (Z j - Z k)
    have hsum_nn : 0 ≤ ∑ j : d₂, ∑ k : d₂, RCLike.re (star (Z j - Z k) ⬝ᵥ M *ᵥ (Z j - Z k)) :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hnn j k
    have hsym (u v : d₁ × d₂ → 𝕜) :
        RCLike.re (star u ⬝ᵥ M *ᵥ v) = RCLike.re (star v ⬝ᵥ M *ᵥ u) := by
      have hstar : star (star u ⬝ᵥ M *ᵥ v) = star v ⬝ᵥ M *ᵥ u := by
        simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        have hMij : star (M i j) = M j i := hM.isHermitian.apply j i
        rw [hMij]
        ring
      calc
        RCLike.re (star u ⬝ᵥ M *ᵥ v) = RCLike.re (star (star u ⬝ᵥ M *ᵥ v)) :=
          (RCLike.conj_re (star u ⬝ᵥ M *ᵥ v)).symm
        _ = RCLike.re (star v ⬝ᵥ M *ᵥ u) := by rw [hstar]
    have hterm (j k : d₂) :
        RCLike.re (star (Z j - Z k) ⬝ᵥ M *ᵥ (Z j - Z k)) =
          RCLike.re (star (Z j) ⬝ᵥ M *ᵥ (Z j)) + RCLike.re (star (Z k) ⬝ᵥ M *ᵥ (Z k)) -
            2 * RCLike.re (star (Z j) ⬝ᵥ M *ᵥ (Z k)) := by
      simp only [star_sub, mulVec_sub, sub_dotProduct, dotProduct_sub, map_sub, hsym (Z k) (Z j)]
      ring
    have hexp :
        (∑ j : d₂, ∑ k : d₂, RCLike.re (star (Z j - Z k) ⬝ᵥ M *ᵥ (Z j - Z k))) =
          2 * (Fintype.card d₂ : ℝ) * ∑ k : d₂, RCLike.re (star (Z k) ⬝ᵥ M *ᵥ (Z k)) -
            2 * RCLike.re (star z ⬝ᵥ M *ᵥ z) := by
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hz_form :
          RCLike.re (star z ⬝ᵥ M *ᵥ z) =
            ∑ j : d₂, ∑ k : d₂, RCLike.re (star (Z j) ⬝ᵥ M *ᵥ (Z k)) := by
        rw [hz_eq]
        simp only [star_sum, mulVec_sum, sum_dotProduct, dotProduct_sum, map_sum]
        exact Finset.sum_comm
      have h1 :
          (∑ j : d₂, ∑ _k : d₂, RCLike.re (star (Z j) ⬝ᵥ M *ᵥ (Z j))) =
            (Fintype.card d₂ : ℝ) * ∑ k : d₂, RCLike.re (star (Z k) ⬝ᵥ M *ᵥ (Z k)) := by
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      have h2 :
          (∑ _j : d₂, ∑ k : d₂, RCLike.re (star (Z k) ⬝ᵥ M *ᵥ (Z k))) =
            (Fintype.card d₂ : ℝ) * ∑ k : d₂, RCLike.re (star (Z k) ⬝ᵥ M *ᵥ (Z k)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcross :
          (∑ j : d₂, ∑ k : d₂, 2 * RCLike.re (star (Z j) ⬝ᵥ M *ᵥ (Z k))) =
            2 * RCLike.re (star z ⬝ᵥ M *ᵥ z) := by
        simp_rw [← Finset.mul_sum, hz_form]
      rw [h1, h2, hcross]
      ring
    linarith
  have hdiag (k : d₂) :
      RCLike.re (star (Z k) ⬝ᵥ M *ᵥ (Z k)) ≤
        RCLike.re (star (fun i₁ ↦ z (i₁, k)) ⬝ᵥ M.partialTraceRight *ᵥ (fun i₁ ↦ z (i₁, k))) := by
    have hZk :
        star (Z k) ⬝ᵥ M *ᵥ (Z k) =
          star (fun i₁ ↦ z (i₁, k)) ⬝ᵥ (M.submatrix (·, k) (·, k)) *ᵥ (fun i₁ ↦ z (i₁, k)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, Z, submatrix_apply]
      have hinner (i₁ : d₁) (i₂ : d₂) :
          (∑ j₁ : d₁, ∑ j₂ : d₂, M (i₁, i₂) (j₁, j₂) * (if j₂ = k then z (j₁, j₂) else 0)) =
            ∑ j₁ : d₁, M (i₁, i₂) (j₁, k) * z (j₁, k) := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        simp
      simp_rw [hinner]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single k (fun i₂ _ hi₂ ↦ by simp [hi₂])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp
    have hle_pt : M.submatrix (·, k) (·, k) ≤ M.partialTraceRight := by
      rw [Matrix.le_iff]
      have hdiff :
          M.partialTraceRight - M.submatrix (·, k) (·, k) =
            ∑ l ∈ Finset.univ.erase k, M.submatrix (·, l) (·, l) := by
        ext i₁ j₁
        simp only [Matrix.sub_apply, Matrix.partialTraceRight_apply, submatrix_apply,
          Matrix.sum_apply]
        rw [← Finset.add_sum_erase Finset.univ (fun l ↦ M (i₁, l) (j₁, l)) (Finset.mem_univ k),
          add_sub_cancel_left]
      rw [hdiff]
      exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
        fun l _ ↦ hM.submatrix (·, l)
    have hq := (Matrix.le_iff.mp hle_pt).re_dotProduct_nonneg (fun i₁ ↦ z (i₁, k))
    simp only [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hq
    rwa [hZk]
  have hsum_diag :
      (∑ k : d₂, RCLike.re (star (fun i₁ ↦ z (i₁, k)) ⬝ᵥ M.partialTraceRight *ᵥ
          (fun i₁ ↦ z (i₁, k)))) =
        RCLike.re (star z ⬝ᵥ (M.partialTraceRight ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) *ᵥ z) := by
    rw [← map_sum]
    congr 1
    symm
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
      Pi.star_apply]
    have hinner (i₁ : d₁) (i₂ : d₂) :
        (∑ j₁ : d₁, ∑ j₂ : d₂,
            (M.partialTraceRight i₁ j₁ * (if i₂ = j₂ then (1 : 𝕜) else 0)) * z (j₁, j₂)) =
          ∑ j₁ : d₁, M.partialTraceRight i₁ j₁ * z (j₁, i₂) := by
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.sum_eq_single i₂]
      · simp
      · intro j₂ _ hj₂; simp [hj₂.symm]
      · intro hmem; exact absurd (Finset.mem_univ i₂) hmem
    simp_rw [hinner]
    exact Finset.sum_comm
  calc
    RCLike.re (star z ⬝ᵥ M *ᵥ z)
        ≤ (Fintype.card d₂ : ℝ) * ∑ k : d₂, RCLike.re (star (Z k) ⬝ᵥ M *ᵥ (Z k)) := hcs
    _ ≤ (Fintype.card d₂ : ℝ) *
          ∑ k : d₂, RCLike.re (star (fun i₁ ↦ z (i₁, k)) ⬝ᵥ M.partialTraceRight *ᵥ
            (fun i₁ ↦ z (i₁, k))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hdiag k) (Nat.cast_nonneg _)
    _ = (Fintype.card d₂ : ℝ) *
          RCLike.re (star z ⬝ᵥ (M.partialTraceRight ⊗ₖ (1 : Matrix d₂ d₂ 𝕜)) *ᵥ z) := by
        rw [hsum_diag]

end Helpers

/-! ### 1. Lemma 2.1 (`\label{key}`, `\eqref{LKH5}`) -/

section LemmaKey

variable {𝕜 d₁ d₂ d₃ : Type*} [RCLike 𝕜] [Fintype d₂] [Fintype d₃]

/-- Contraction sandwich estimate for pure states: if $\Psi : d_1 \times d_2 \to \mathbb{k}$ and
$\Phi : d_2 \times d_3 \to \mathbb{k}$ with $\sigma_3 = \mathrm{tr}_2[|\Phi\rangle\langle\Phi|]$
positive definite, and $\tilde{Q} = 1_{d_1} \otimes |\Phi\rangle\langle\Phi|$, then
$$\tilde{Q} \bigl((|\Psi\rangle\langle\Psi| \otimes \sigma_3^{-1})|_{d_1 \times (d_2 \times d_3)}
\bigr) \tilde{Q} \le \rho_1 \otimes |\Phi\rangle\langle\Phi|.$$ -/
private lemma pureState_proj_sandwiched_le [Fintype d₁] [DecidableEq d₁] [DecidableEq d₃]
    (Ψ : d₁ × d₂ → 𝕜) {Φ : d₂ × d₃ → 𝕜} (hσ3 : (pureState Φ).partialTraceLeft.PosDef) :
    let e := (triAssoc d₁ d₂ d₃).symm
    let Qtilde : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 := 1 ⊗ₖ pureState Φ
    let A : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 :=
      (pureState Ψ ⊗ₖ ((pureState Φ).partialTraceLeft)⁻¹).submatrix e e
    Qtilde * A * Qtilde ≤ (pureState Ψ).partialTraceRight ⊗ₖ pureState Φ := by
  classical
  intro e Qtilde A
  set F : Matrix d₁ d₂ 𝕜 := bipartiteMatrix Ψ
  set G : Matrix d₂ d₃ 𝕜 := bipartiteMatrix Φ
  set σ₃ : Matrix d₃ d₃ 𝕜 := (pureState Φ).partialTraceLeft
  have hσ3_eq : σ₃ = (Gᴴ * G)ᵀ := partialTraceLeft_pureState Φ
  set H : Matrix d₃ d₂ 𝕜 := Gᵀ
  have hσ3_H : σ₃ = H * Hᴴ := by
    rw [hσ3_eq]
    ext k l
    simp only [H, transpose_apply, Matrix.mul_apply, conjTranspose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  let P : Matrix d₂ d₂ 𝕜 := Hᴴ * σ₃⁻¹ * H
  have hPH : P.IsHermitian := by
    dsimp only [P]
    exact isHermitian_conjTranspose_mul_mul H hσ3.inv.isHermitian
  have hPP : P * P = P := by
    let _ : Invertible σ₃ := hσ3.isUnit.invertible
    calc
      (Hᴴ * σ₃⁻¹ * H) * (Hᴴ * σ₃⁻¹ * H)
          = Hᴴ * σ₃⁻¹ * ((H * Hᴴ) * σ₃⁻¹) * H := by simp only [Matrix.mul_assoc]
      _ = Hᴴ * σ₃⁻¹ * (1 : Matrix d₃ d₃ 𝕜) * H := by
          rw [← hσ3_H, Matrix.mul_inv_of_invertible]
      _ = P := by simp only [P, Matrix.mul_one]
  have hP_le : P ≤ 1 := by
    rw [Matrix.le_iff]
    have hid : 1 - P = (1 - P)ᴴ * (1 - P) := by
      simp only [conjTranspose_sub, conjTranspose_one, hPH.eq, sub_mul, mul_sub, Matrix.one_mul,
        Matrix.mul_one, hPP]
      abel_nf
    rw [hid]
    exact posSemidef_conjTranspose_mul_self (1 - P)
  have hFPF : F * P * Fᴴ ≤ (pureState Ψ).partialTraceRight := by
    rw [partialTraceRight_pureState, Matrix.le_iff]
    rw [Matrix.le_iff] at hP_le
    have hdiff : F * Fᴴ - F * P * Fᴴ = F * (1 - P) * Fᴴ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [hdiff]
    exact hP_le.mul_mul_conjTranspose_same F
  have hsand_eq : Qtilde * A * Qtilde = (F * P * Fᴴ) ⊗ₖ pureState Φ := by
    ext ⟨i₁, ⟨i₂, i₃⟩⟩ ⟨j₁, ⟨j₂, j₃⟩⟩
    have hQA :
        (Qtilde * A) (i₁, (i₂, i₃)) =
          fun k : d₁ × d₂ × d₃ ↦
            Φ (i₂, i₃) *
              (∑ l₂ : d₂, ∑ l₃ : d₃,
                star (Φ (l₂, l₃)) * Ψ (i₁, l₂) * star (Ψ (k.1, k.2.1)) * σ₃⁻¹ l₃ k.2.2) := by
      ext ⟨k₁, ⟨k₂, k₃⟩⟩
      simp only [Qtilde, A, e, Matrix.mul_apply, kronecker_apply, Matrix.one_apply, pureState_apply,
        submatrix_apply, triAssoc_symm_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i₁]
      · simp only [↓reduceIte, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l₂ _ ↦ Finset.sum_congr rfl fun l₃ _ ↦ by ring
      · intro l₁ _ hl₁
        have h0 : i₁ ≠ l₁ := hl₁.symm
        simp only [h0, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      · intro hmem
        exact absurd (Finset.mem_univ i₁) hmem
    rw [Matrix.mul_apply, hQA]
    simp only [Qtilde, kronecker_apply, Matrix.one_apply, pureState_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j₁]
    · simp only [↓reduceIte, one_mul]
      have hFPF_entry :
          (F * P * Fᴴ) i₁ j₁ =
            ∑ k₂ : d₂, ∑ l₂ : d₂, ∑ k₃ : d₃, ∑ l₃ : d₃,
              star (Φ (l₂, l₃)) * Ψ (i₁, l₂) * star (Ψ (j₁, k₂)) * σ₃⁻¹ l₃ k₃ * Φ (k₂, k₃) := by
        simp only [Matrix.mul_apply, P, H, F, G, conjTranspose_apply, transpose_apply,
          bipartiteMatrix_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦
          Finset.sum_congr rfl fun k₃ _ ↦ Finset.sum_congr rfl fun l₃ _ ↦ by ring
      rw [hFPF_entry]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₂ _ ↦ Finset.sum_congr rfl fun k₃ _ ↦
        Finset.sum_congr rfl fun l₃ _ ↦ by ring
    · intro k₁ _ hk₁
      have h0 : k₁ ≠ j₁ := hk₁
      simp only [h0, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
    · intro hmem
      exact absurd (Finset.mem_univ j₁) hmem
  rw [hsand_eq, Matrix.le_iff, ← sub_kronecker_left]
  exact (Matrix.le_iff.mp hFPF).kronecker (posSemidef_pureState Φ)

/-- Quadratic-form contraction estimate: for any vector `Ψ : d₁ × d₂ → 𝕜` (with
$\rho_1 = \mathrm{tr}_2[|\Psi\rangle\langle\Psi|]$), any unit vector `Φ : d₂ × d₃ → 𝕜` with
$\sigma_3 = \mathrm{tr}_2[|\Phi\rangle\langle\Phi|]$ invertible, and any vector `w₁ : d₁ → 𝕜`,
$$\langle w_1 \otimes \Phi,
  \bigl(|\Psi\rangle\langle\Psi| \otimes \sigma_3^{-1}\bigr)|_{d_1 \times (d_2 \times d_3)}
  (w_1 \otimes \Phi)\rangle \le \langle w_1, \rho_1 w_1\rangle.$$ -/
theorem linKimHsieh_quadForm_le [Fintype d₁] [DecidableEq d₃]
    (Ψ : d₁ × d₂ → 𝕜) {Φ : d₂ × d₃ → 𝕜} (hΦ : IsUnitVec Φ)
    (hσ3 : IsUnit (pureState Φ).partialTraceLeft) (w₁ : d₁ → 𝕜) :
    let e := (triAssoc d₁ d₂ d₃).symm
    let A : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 :=
      (pureState Ψ ⊗ₖ ((pureState Φ).partialTraceLeft)⁻¹).submatrix e e
    RCLike.re (star (vecTensor w₁ Φ) ⬝ᵥ A *ᵥ vecTensor w₁ Φ) ≤
      RCLike.re (star w₁ ⬝ᵥ (pureState Ψ).partialTraceRight *ᵥ w₁) := by
  classical
  intro e A
  have hσ3_pd : (pureState Φ).partialTraceLeft.PosDef :=
    ((posSemidef_pureState Φ).partialTraceLeft).posDef_iff_isUnit.mpr hσ3
  have hsand := pureState_proj_sandwiched_le Ψ hσ3_pd
  have hnn := (Matrix.le_iff.mp hsand).re_dotProduct_nonneg (vecTensor w₁ Φ)
  simp only [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hnn
  have hQ_fix : ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ pureState Φ) *ᵥ vecTensor w₁ Φ = vecTensor w₁ Φ := by
    ext ⟨i₁, i₂₃⟩
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    simp only [kronecker_apply, Matrix.one_apply, vecTensor_apply]
    rw [Finset.sum_eq_single i₁]
    · simp only [↓reduceIte, one_mul]
      calc
        ∑ j₂₃ : d₂ × d₃, pureState Φ i₂₃ j₂₃ * (w₁ i₁ * Φ j₂₃)
            = w₁ i₁ * ((pureState Φ *ᵥ Φ) i₂₃) := by
              simp only [mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j₂₃ _ ↦ by ring
        _ = w₁ i₁ * Φ i₂₃ := by rw [pureState_mulVec, hΦ.star_dotProduct_self, one_smul]
    · intro j₁ _ hj₁
      have h0 : i₁ ≠ j₁ := hj₁.symm
      simp [h0]
    · intro hm; exact absurd (Finset.mem_univ i₁) hm
  have hQ_herm : ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ pureState Φ)ᴴ = (1 : Matrix d₁ d₁ 𝕜) ⊗ₖ pureState Φ := by
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_pureState]
  have hlhs :
      star (vecTensor w₁ Φ) ⬝ᵥ
          (((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ pureState Φ) * A * ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ pureState Φ)) *ᵥ
            vecTensor w₁ Φ =
        star (vecTensor w₁ Φ) ⬝ᵥ A *ᵥ vecTensor w₁ Φ := by
    rw [← mulVec_mulVec, hQ_fix, ← mulVec_mulVec, dotProduct_mulVec,
      show star (vecTensor w₁ Φ) ᵥ* ((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ pureState Φ) =
          star (((1 : Matrix d₁ d₁ 𝕜) ⊗ₖ pureState Φ) *ᵥ vecTensor w₁ Φ) by
        rw [star_mulVec, hQ_herm], hQ_fix]
  have hrhs :
      star (vecTensor w₁ Φ) ⬝ᵥ
          ((pureState Ψ).partialTraceRight ⊗ₖ pureState Φ) *ᵥ vecTensor w₁ Φ =
        star w₁ ⬝ᵥ (pureState Ψ).partialTraceRight *ᵥ w₁ := by
    have hmul :
        ((pureState Ψ).partialTraceRight ⊗ₖ pureState Φ) *ᵥ vecTensor w₁ Φ =
          vecTensor ((pureState Ψ).partialTraceRight *ᵥ w₁) Φ := by
      ext ⟨i₁, i₂₃⟩
      simp only [mulVec, dotProduct]
      rw [Fintype.sum_prod_type]
      simp only [kronecker_apply, vecTensor_apply]
      calc
        ∑ j₁ : d₁, ∑ j₂₃ : d₂ × d₃,
            ((pureState Ψ).partialTraceRight i₁ j₁ * pureState Φ i₂₃ j₂₃) * (w₁ j₁ * Φ j₂₃)
            = (∑ j₁ : d₁, (pureState Ψ).partialTraceRight i₁ j₁ * w₁ j₁) *
                ((pureState Φ *ᵥ Φ) i₂₃) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
              simp only [mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j₂₃ _ ↦ by ring
        _ = (∑ j₁ : d₁, (pureState Ψ).partialTraceRight i₁ j₁ * w₁ j₁) * Φ i₂₃ := by
              rw [pureState_mulVec, hΦ.star_dotProduct_self, one_smul]
    rw [hmul, star_vecTensor_dotProduct_vecTensor, hΦ.star_dotProduct_self, mul_one]
  rwa [hlhs, hrhs] at hnn

/-- Explicit quantitative regularized pure-state inequality: for any unit vector
`Φ : d₂ × d₃ → 𝕜` with $\sigma_3 = \mathrm{tr}_2[|\Phi\rangle\langle\Phi|]$ positive definite,
$\mu = \lambda_{\min}(\sigma_3) > 0$, and
$X_{23}(\epsilon) = |\Phi\rangle\langle\Phi| + \epsilon(1 - |\Phi\rangle\langle\Phi|)$, for every
$\epsilon > 0$ with $\epsilon \le (\mu / |d_2|)^2$ and every vector `Ψ : d₁ × d₂ → 𝕜` (with
$\rho_1 = \mathrm{tr}_2[|\Psi\rangle\langle\Psi|]$),
$$\bigl(|\Psi\rangle\langle\Psi| \otimes \sigma_3^{-1}\bigr)|_{d_1 \times (d_2 \times d_3)}
\le (1 + \sqrt{\epsilon})\bigl(\rho_1 \otimes X_{23}(\epsilon)^{-1}\bigr).$$ -/
theorem linKimHsieh_pureState_reg_of_le [Finite d₁] [DecidableEq d₂] [DecidableEq d₃]
    [Nonempty d₃] (Ψ : d₁ × d₂ → 𝕜) {Φ : d₂ × d₃ → 𝕜} (hΦ : IsUnitVec Φ)
    (hσ3_pd : (pureState Φ).partialTraceLeft.PosDef) {ε : ℝ} (hε : 0 < ε)
    (hε_le : ε ≤ (hσ3_pd.isHermitian.minEigenvalue / (Fintype.card d₂ : ℝ)) ^ 2) :
    let e := (triAssoc d₁ d₂ d₃).symm
    (pureState Ψ ⊗ₖ ((pureState Φ).partialTraceLeft)⁻¹).submatrix e e ≤
      (1 + Real.sqrt ε) • ((pureState Ψ).partialTraceRight ⊗ₖ (regPureState Φ ε)⁻¹) := by
  classical
  have := Fintype.ofFinite d₁
  intro e
  let _ : Nonempty d₂ := ⟨hΦ.nonempty.some.1⟩
  set μ : ℝ := hσ3_pd.isHermitian.minEigenvalue
  have hμ_pos : 0 < μ := hσ3_pd.minEigenvalue_pos
  have hd2_pos : (0 : ℝ) < (Fintype.card d₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_le : Real.sqrt ε ≤ μ / (Fintype.card d₂ : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨div_nonneg hμ_pos.le hd2_pos.le, hε_le⟩
  have hsqrt_mul : Real.sqrt ε * (Fintype.card d₂ : ℝ) ≤ μ :=
    (le_div_iff₀ hd2_pos).mp hsqrt_le
  set σ₃ : Matrix d₃ d₃ 𝕜 := (pureState Φ).partialTraceLeft
  set A : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 := (pureState Ψ ⊗ₖ σ₃⁻¹).submatrix e e
  set Qtilde : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 := 1 ⊗ₖ pureState Φ
  set Ptilde : Matrix (d₁ × d₂ × d₃) (d₁ × d₂ × d₃) 𝕜 := 1 ⊗ₖ orthComplProj Φ
  have hA_psd : A.PosSemidef :=
    ((posSemidef_pureState Ψ).kronecker hσ3_pd.inv.posSemidef).submatrix e
  have hP_herm : Ptilde.IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, conjTranspose_orthComplProj]
  have hQ_herm : Qtilde.IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, conjTranspose_pureState]
  have hPQ : Ptilde + Qtilde = 1 := by
    ext ⟨i₁, i₂₃⟩ ⟨j₁, j₂₃⟩
    simp only [Ptilde, Qtilde, Matrix.add_apply, kronecker_apply, Matrix.one_apply,
      orthComplProj_def, pureState_apply, Matrix.sub_apply, Prod.mk.injEq]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂₃ = j₂₃ <;> simp [h1, h2]
  have hcs := posSemidef_cauchy_schwarz_proj_split hA_psd hP_herm hQ_herm hPQ (Real.sqrt_pos.mpr hε)
  have hterm1 : Qtilde * A * Qtilde ≤ (pureState Ψ).partialTraceRight ⊗ₖ pureState Φ :=
    pureState_proj_sandwiched_le Ψ hσ3_pd
  have hσ3_inv_le : σ₃⁻¹ ≤ μ⁻¹ • (1 : Matrix d₃ d₃ 𝕜) := by
    have hμ_le : μ • (1 : Matrix d₃ d₃ 𝕜) ≤ σ₃ := minEigenvalue_smul_one_le hσ3_pd.isHermitian
    have hinv := (Matrix.PosDef.one.smul hμ_pos).inv_le_inv hμ_le
    rwa [inv_real_smul hμ_pos.ne' isUnit_one, inv_one] at hinv
  have hA_le_one :
      A ≤ μ⁻¹ • ((pureState Ψ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜)).submatrix e e) := by
    have hkr_sub :
        pureState Ψ ⊗ₖ (μ⁻¹ • (1 : Matrix d₃ d₃ 𝕜)) - pureState Ψ ⊗ₖ σ₃⁻¹ =
          pureState Ψ ⊗ₖ (μ⁻¹ • (1 : Matrix d₃ d₃ 𝕜) - σ₃⁻¹) := by
      ext ⟨i₁, i₃⟩ ⟨j₁, j₃⟩
      simp [mul_sub]
    have h1 : pureState Ψ ⊗ₖ σ₃⁻¹ ≤ pureState Ψ ⊗ₖ (μ⁻¹ • (1 : Matrix d₃ d₃ 𝕜)) := by
      rw [Matrix.le_iff, hkr_sub]
      exact (posSemidef_pureState Ψ).kronecker (Matrix.le_iff.mp hσ3_inv_le)
    rw [kronecker_real_smul] at h1
    have h2 : A ≤ (μ⁻¹ • (pureState Ψ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜))).submatrix e e :=
      (le_submatrix_equiv_iff e).mpr h1
    rw [submatrix_smul] at h2
    exact h2
  have hΨ_le :
      (pureState Ψ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜)).submatrix e e ≤
        (Fintype.card d₂ : ℝ) •
          ((pureState Ψ).partialTraceRight ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜)) := by
    have hpt :=
      posSemidef_le_card_smul_partialTraceRight_kronecker_one (𝕜 := 𝕜) (posSemidef_pureState Ψ)
    have hptk :
        pureState Ψ ⊗ₖ (1 : Matrix d₃ d₃ 𝕜) ≤
          ((Fintype.card d₂ : ℝ) • ((pureState Ψ).partialTraceRight ⊗ₖ (1 : Matrix d₂ d₂ 𝕜))) ⊗ₖ
            (1 : Matrix d₃ d₃ 𝕜) := by
      rw [Matrix.le_iff, ← sub_kronecker_left]
      exact (Matrix.le_iff.mp hpt).kronecker PosDef.one.posSemidef
    have hsub := (le_submatrix_equiv_iff e).mpr hptk
    have hrhs :
        (((Fintype.card d₂ : ℝ) • ((pureState Ψ).partialTraceRight ⊗ₖ (1 : Matrix d₂ d₂ 𝕜))) ⊗ₖ
            (1 : Matrix d₃ d₃ 𝕜)).submatrix e e =
          (Fintype.card d₂ : ℝ) •
            ((pureState Ψ).partialTraceRight ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜)) := by
      rw [real_smul_kronecker]
      ext ⟨i₁, ⟨i₂, i₃⟩⟩ ⟨j₁, ⟨j₂, j₃⟩⟩
      by_cases h₂ : i₂ = j₂ <;> by_cases h₃ : i₃ = j₃ <;> simp [e, h₂, h₃]
    rwa [hrhs] at hsub
  have hA_le_pt :
      A ≤ (μ⁻¹ * (Fintype.card d₂ : ℝ)) •
        ((pureState Ψ).partialTraceRight ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜)) := by
    refine hA_le_one.trans ?_
    rw [← smul_smul]
    exact smul_le_smul_of_nonneg_left hΨ_le (inv_nonneg.mpr hμ_pos.le)
  have hsand_P :
      Ptilde * ((pureState Ψ).partialTraceRight ⊗ₖ (1 : Matrix (d₂ × d₃) (d₂ × d₃) 𝕜)) * Ptilde =
        (pureState Ψ).partialTraceRight ⊗ₖ orthComplProj Φ := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, hΦ.orthComplProj_mul_self]
  have hterm2_le :
      Ptilde * A * Ptilde ≤
        (μ⁻¹ * (Fintype.card d₂ : ℝ)) • ((pureState Ψ).partialTraceRight ⊗ₖ orthComplProj Φ) := by
    have hdiff := (Matrix.le_iff.mp hA_le_pt).mul_mul_conjTranspose_same Ptilde
    rw [hP_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hsand_P,
      ← Matrix.le_iff] at hdiff
    exact hdiff
  have hcoef_le :
      (1 + (Real.sqrt ε)⁻¹) * (μ⁻¹ * (Fintype.card d₂ : ℝ)) ≤ (1 + Real.sqrt ε) * ε⁻¹ := by
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have h1 : (Real.sqrt ε)⁻¹ * (μ⁻¹ * (Fintype.card d₂ : ℝ)) ≤ ε⁻¹ := by
      have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
      have hstep : Real.sqrt ε * (μ⁻¹ * (Fintype.card d₂ : ℝ)) ≤ 1 := by
        calc
          Real.sqrt ε * (μ⁻¹ * (Fintype.card d₂ : ℝ))
              = (Real.sqrt ε * (Fintype.card d₂ : ℝ)) / μ := by ring
          _ ≤ μ / μ := div_le_div_of_nonneg_right hsqrt_mul hμ_pos.le
          _ = 1 := div_self hμ_pos.ne'
      calc
        (Real.sqrt ε)⁻¹ * (μ⁻¹ * (Fintype.card d₂ : ℝ))
            = (Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹ *
                (Real.sqrt ε * (μ⁻¹ * (Fintype.card d₂ : ℝ))) := by
                field_simp [hsqrt_pos.ne']
        _ ≤ (Real.sqrt ε)⁻¹ * (Real.sqrt ε)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = ε⁻¹ := by
            rw [mul_one, ← mul_inv, hsq]
    have hadd_pos : 0 ≤ 1 + Real.sqrt ε := by positivity
    calc
      (1 + (Real.sqrt ε)⁻¹) * (μ⁻¹ * (Fintype.card d₂ : ℝ))
          = (1 + Real.sqrt ε) * ((Real.sqrt ε)⁻¹ * (μ⁻¹ * (Fintype.card d₂ : ℝ))) := by
              field_simp [hsqrt_pos.ne']
              ring
      _ ≤ (1 + Real.sqrt ε) * ε⁻¹ := mul_le_mul_of_nonneg_left h1 hadd_pos
  have hP_pos : ((pureState Ψ).partialTraceRight ⊗ₖ orthComplProj Φ).PosSemidef :=
    (posSemidef_pureState Ψ).partialTraceRight.kronecker hΦ.posSemidef_orthComplProj
  have hterm1_smul :
      (1 + Real.sqrt ε) • (Qtilde * A * Qtilde) ≤
        (1 + Real.sqrt ε) • ((pureState Ψ).partialTraceRight ⊗ₖ pureState Φ) :=
    smul_le_smul_of_nonneg_left hterm1 (by positivity)
  have hterm2_smul :
      (1 + (Real.sqrt ε)⁻¹) • (Ptilde * A * Ptilde) ≤
        ((1 + Real.sqrt ε) * ε⁻¹) • ((pureState Ψ).partialTraceRight ⊗ₖ orthComplProj Φ) := by
    calc
      (1 + (Real.sqrt ε)⁻¹) • (Ptilde * A * Ptilde)
          ≤ (1 + (Real.sqrt ε)⁻¹) • ((μ⁻¹ * (Fintype.card d₂ : ℝ)) •
              ((pureState Ψ).partialTraceRight ⊗ₖ orthComplProj Φ)) :=
            smul_le_smul_of_nonneg_left hterm2_le (by positivity)
      _ = ((1 + (Real.sqrt ε)⁻¹) * (μ⁻¹ * (Fintype.card d₂ : ℝ))) •
            ((pureState Ψ).partialTraceRight ⊗ₖ orthComplProj Φ) := by rw [smul_smul]
      _ ≤ ((1 + Real.sqrt ε) * ε⁻¹) •
            ((pureState Ψ).partialTraceRight ⊗ₖ orthComplProj Φ) := by
          rw [Matrix.le_iff, ← sub_smul]
          exact hP_pos.smul (sub_nonneg.mpr hcoef_le)
  refine hcs.trans ((add_le_add hterm1_smul hterm2_smul).trans_eq ?_)
  rw [hΦ.inv_regPureState hε.ne', regPureState_def, kronecker_add, kronecker_real_smul,
    smul_add, smul_smul]

/-- Regularized pure-state Lin–Kim–Hsieh inequality: for any vector `Ψ : d₁ × d₂ → 𝕜` (with
$\rho_1 = \mathrm{tr}_2[|\Psi\rangle\langle\Psi|]$) and any unit vector `Φ : d₂ × d₃ → 𝕜` with
$\sigma_3 = \mathrm{tr}_2[|\Phi\rangle\langle\Phi|]$ invertible, letting
$X_{23}(\epsilon) = |\Phi\rangle\langle\Phi| + \epsilon(1 - |\Phi\rangle\langle\Phi|)$, there exists
$\epsilon_0 > 0$ such that for all $0 < \epsilon \le \epsilon_0$,
$$\bigl(|\Psi\rangle\langle\Psi| \otimes \sigma_3^{-1}\bigr)|_{d_1 \times (d_2 \times d_3)} \le
  (1 + \sqrt{\epsilon})\bigl(\rho_1 \otimes X_{23}(\epsilon)^{-1}\bigr).$$ -/
theorem linKimHsieh_pureState_reg [Finite d₁] [DecidableEq d₂] [DecidableEq d₃]
    (Ψ : d₁ × d₂ → 𝕜) {Φ : d₂ × d₃ → 𝕜} (hΦ : IsUnitVec Φ)
    (hσ3 : IsUnit (pureState Φ).partialTraceLeft) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      let e := (triAssoc d₁ d₂ d₃).symm
      (pureState Ψ ⊗ₖ ((pureState Φ).partialTraceLeft)⁻¹).submatrix e e ≤
        (1 + Real.sqrt ε) • ((pureState Ψ).partialTraceRight ⊗ₖ (regPureState Φ ε)⁻¹) := by
  have hσ3_pd : (pureState Φ).partialTraceLeft.PosDef :=
    ((posSemidef_pureState Φ).partialTraceLeft).posDef_iff_isUnit.mpr hσ3
  let _ : Nonempty d₂ := ⟨hΦ.nonempty.some.1⟩
  let _ : Nonempty d₃ := ⟨hΦ.nonempty.some.2⟩
  have hμ_pos : 0 < hσ3_pd.isHermitian.minEigenvalue := hσ3_pd.minEigenvalue_pos
  have hd2_pos : (0 : ℝ) < (Fintype.card d₂ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨(hσ3_pd.isHermitian.minEigenvalue / (Fintype.card d₂ : ℝ)) ^ 2,
    sq_pos_of_pos (div_pos hμ_pos hd2_pos), fun hε hε_le ↦
      linKimHsieh_pureState_reg_of_le Ψ hΦ hσ3_pd hε hε_le⟩

end LemmaKey

end Papers.arxiv_2402_15920
