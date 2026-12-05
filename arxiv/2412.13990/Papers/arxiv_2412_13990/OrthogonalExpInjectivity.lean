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
public import Papers.arxiv_2412_13990.OrthogonalGeometry

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Injectivity of the Matrix and Riemannian Exponentials on $\mathbb{O}(n)$

This module proves injectivity of the matrix exponential on real skew-symmetric matrices with
spectral norm $\|\Omega\|_2 < \pi$, together with the complex spectral diagonalization of real
skew-symmetric matrices and the injectivity domain statement of Lemma 1 in
Section 3 of Alimisis and Vandereycken (`arXiv:2412.13990`).

## Main declarations

* `Papers.arxiv_2412_13990.realToComplexMat`,
  `Papers.arxiv_2412_13990.realToComplexMat_exp`,
  `Papers.arxiv_2412_13990.realToComplexMat_skew_spectral`: complexification and unitary
  spectral diagonalization of real skew-symmetric matrices with eigenvalue bounds
  $|\lambda_i| \leq \|\Omega\|_2$ and $\sum_i \lambda_i^2 = \|\Omega\|_F^2$.
* `Papers.arxiv_2412_13990.exp_inj_on_skew_l2_opNorm_lt_pi`: injectivity of `NormedSpace.exp`
  on skew-symmetric matrices with spectral norm strictly less than $\pi$.
* `Papers.arxiv_2412_13990.orthExp_inj_on_ball`: injectivity of `orthExp X` on tangent vectors
  $X \Omega$ with $\Omega^T = -\Omega$ and $\|\Omega\|_2 < \pi$.

## Source correspondence

* `main.tex` Section 3: Lemma 1 (`\label{inj_domain}`,
  lines 159–170).

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_13990

section ExponentialInjectivity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Entrywise embedding of a real matrix into `Matrix n n ℂ`. -/
@[expose] noncomputable def realToComplexMat (A : Matrix n n ℝ) : Matrix n n ℂ :=
  A.map Complex.ofReal

omit [Fintype n] [DecidableEq n] in
/-- Entrywise evaluation of `realToComplexMat`. -/
@[simp]
theorem realToComplexMat_apply (A : Matrix n n ℝ) (i j : n) :
    realToComplexMat A i j = Complex.ofReal (A i j) :=
  rfl

omit [Fintype n] [DecidableEq n] in
/-- Injectivity of `realToComplexMat`. -/
theorem realToComplexMat_injective : Function.Injective (realToComplexMat (n := n)) := by
  intro A B h
  ext i j
  exact Complex.ofReal_injective (congrFun (congrFun h i) j)

omit [DecidableEq n] in
/-- `realToComplexMat` preserves matrix multiplication. -/
theorem realToComplexMat_mul (A B : Matrix n n ℝ) :
    realToComplexMat (A * B) = realToComplexMat A * realToComplexMat B := by
  ext i j
  simp [realToComplexMat, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

/-- `realToComplexMat` preserves matrix powers. -/
theorem realToComplexMat_pow (A : Matrix n n ℝ) (k : ℕ) :
    realToComplexMat (A ^ k) = (realToComplexMat A) ^ k := by
  induction k with
  | zero =>
    ext i j
    simp [realToComplexMat, Matrix.one_apply, apply_ite Complex.ofReal]
  | succ k ih =>
    rw [pow_succ, pow_succ, realToComplexMat_mul, ih]

/-- `realToComplexMat` commutes with `NormedSpace.exp`. -/
theorem realToComplexMat_exp (A : Matrix n n ℝ) :
    realToComplexMat (NormedSpace.exp A) = NormedSpace.exp (realToComplexMat A) := by
  have hsum : Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • A ^ k) :=
    summable_expSeries_real A
  have hsumC : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • (realToComplexMat A) ^ k) := by
    open scoped Matrix.Norms.Operator in
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial ‖realToComplexMat A‖).comp_injective
        (add_left_injective 1)) fun k ↦ ?_
    rw [Function.comp_apply, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_pow_le' _ (Nat.succ_pos k)) (Nat.cast_nonneg _)
  ext i j
  change Complex.ofReal ((NormedSpace.exp A) i j) = (NormedSpace.exp (realToComplexMat A)) i j
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  dsimp only
  let evR : Matrix n n ℝ →L[ℝ] ℝ :=
    ((LinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : n ↦ n → ℝ) i)).toContinuousLinearMap
  let evC : Matrix n n ℂ →L[ℂ] ℂ :=
    ((LinearMap.proj (R := ℂ) (φ := fun _ : n ↦ ℂ) j).comp
      (LinearMap.proj (R := ℂ) (φ := fun _ : n ↦ n → ℂ) i)).toContinuousLinearMap
  change Complex.ofReal (evR (∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • A ^ k))) =
    evC (∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • (realToComplexMat A) ^ k))
  rw [evR.map_tsum hsum, evC.map_tsum hsumC, Complex.ofReal_tsum]
  congr 1
  funext k
  have hk : ((realToComplexMat A) ^ k) i j = Complex.ofReal ((A ^ k) i j) := by
    rw [← realToComplexMat_pow]
    rfl
  change Complex.ofReal (((k.factorial : ℝ)⁻¹ • A ^ k) i j) =
    (((k.factorial : ℂ)⁻¹ • (realToComplexMat A) ^ k) i j)
  simp [hk]

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_I_smul_realToComplexMat {Ω : Matrix n n ℝ} (hΩ : Ωᵀ = -Ω) :
    (Complex.I • realToComplexMat Ω).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  have htr : Ω j i = -Ω i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hΩ i) j
  simp [realToComplexMat, Matrix.conjTranspose_apply, htr]

private lemma abs_eigenvalue_I_smul_le_l2_opNorm {Ω : Matrix n n ℝ} (hΩ : Ωᵀ = -Ω) (i : n) :
    |(isHermitian_I_smul_realToComplexMat hΩ).eigenvalues i| ≤
      (open scoped Matrix.Norms.L2Operator in ‖Ω‖) := by
  let hH := isHermitian_I_smul_realToComplexMat hΩ
  let v := hH.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hmul : (Complex.I • realToComplexMat Ω) *ᵥ v.ofLp =
      (hH.eigenvalues i : ℂ) • v.ofLp :=
    hH.mulVec_eigenvectorBasis i
  let vre : EuclideanSpace ℝ n := WithLp.toLp 2 (fun k ↦ (v.ofLp k).re)
  let vim : EuclideanSpace ℝ n := WithLp.toLp 2 (fun k ↦ (v.ofLp k).im)
  have hvre : Ω *ᵥ vre.ofLp = fun k ↦ ((realToComplexMat Ω *ᵥ v.ofLp) k).re := by
    ext k
    simp [vre, realToComplexMat, Matrix.mulVec, dotProduct, Complex.re_sum]
  have hvim : Ω *ᵥ vim.ofLp = fun k ↦ ((realToComplexMat Ω *ᵥ v.ofLp) k).im := by
    ext k
    simp [vim, realToComplexMat, Matrix.mulVec, dotProduct, Complex.im_sum]
  have hnorm_v : ‖vre‖ ^ 2 + ‖vim‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq]
    simp only [vre, vim, Real.norm_eq_abs, sq_abs, Complex.normSq_apply]
    ring
  have hnorm_Mv : ‖(WithLp.toLp 2 (realToComplexMat Ω *ᵥ v.ofLp) : EuclideanSpace ℂ n)‖ ^ 2 =
      ‖(WithLp.toLp 2 (Ω *ᵥ vre.ofLp) : EuclideanSpace ℝ n)‖ ^ 2 +
        ‖(WithLp.toLp 2 (Ω *ᵥ vim.ofLp) : EuclideanSpace ℝ n)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq]
    simp only [hvre, hvim, Real.norm_eq_abs, sq_abs, Complex.normSq_apply]
    ring
  have hLHS : ‖(WithLp.toLp 2 (realToComplexMat Ω *ᵥ v.ofLp) : EuclideanSpace ℂ n)‖ ^ 2 =
      |hH.eigenvalues i| ^ 2 := by
    have h1 : realToComplexMat Ω *ᵥ v.ofLp =
        (-Complex.I * (hH.eigenvalues i : ℂ)) • v.ofLp := by
      calc
        realToComplexMat Ω *ᵥ v.ofLp
          = (-Complex.I) • ((Complex.I • realToComplexMat Ω) *ᵥ v.ofLp) := by
            ext k
            simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, neg_mul, ← mul_assoc,
              Complex.I_mul_I, neg_neg, one_mul]
        _ = (-Complex.I * (hH.eigenvalues i : ℂ)) • v.ofLp := by
            rw [hmul, smul_smul]
    have hvec : (WithLp.toLp 2 (realToComplexMat Ω *ᵥ v.ofLp) : EuclideanSpace ℂ n) =
        (-Complex.I * (hH.eigenvalues i : ℂ)) • v := by
      ext k
      exact congrFun h1 k
    rw [hvec, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, hv_norm, mul_one]
  let nOp := open scoped Matrix.Norms.L2Operator in ‖Ω‖
  have hnOp : 0 ≤ nOp := by
    dsimp only [nOp]
    rw [Matrix.l2_opNorm_def]
    exact norm_nonneg _
  have hop_re : ‖(WithLp.toLp 2 (Ω *ᵥ vre.ofLp) : EuclideanSpace ℝ n)‖ ≤ nOp * ‖vre‖ := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec Ω vre
  have hop_im : ‖(WithLp.toLp 2 (Ω *ᵥ vim.ofLp) : EuclideanSpace ℝ n)‖ ≤ nOp * ‖vim‖ := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec Ω vim
  have hsq : |hH.eigenvalues i| ^ 2 ≤ nOp ^ 2 := by
    calc
      |hH.eigenvalues i| ^ 2
        = ‖(WithLp.toLp 2 (Ω *ᵥ vre.ofLp) : EuclideanSpace ℝ n)‖ ^ 2 +
            ‖(WithLp.toLp 2 (Ω *ᵥ vim.ofLp) : EuclideanSpace ℝ n)‖ ^ 2 := hLHS.symm.trans hnorm_Mv
      _ ≤ (nOp * ‖vre‖) ^ 2 + (nOp * ‖vim‖) ^ 2 := by gcongr
      _ = nOp ^ 2 * (‖vre‖ ^ 2 + ‖vim‖ ^ 2) := by ring
      _ = nOp ^ 2 := by rw [hnorm_v, hv_norm, one_pow, mul_one]
  exact (sq_le_sq₀ (abs_nonneg _) hnOp).mp hsq

/-- Complex unitary spectral diagonalization of a real skew-symmetric matrix `Ω` (`Ωᵀ = -Ω`),
giving `‖lam‖_∞ ≤ ‖Ω‖₂`, `∑ i, lam i ^ 2 = ‖Ω‖_F^2`, and unitary diagonal forms for `Ω` and
`exp Ω`. -/
theorem realToComplexMat_skew_spectral {Ω : Matrix n n ℝ} (hΩ : Ωᵀ = -Ω) :
    ∃ (U : Matrix.unitaryGroup n ℂ) (lam : n → ℝ),
      (∀ i, |lam i| ≤ (open scoped Matrix.Norms.L2Operator in ‖Ω‖)) ∧
      ∑ i : n, lam i ^ 2 = ‖Ω‖ ^ 2 ∧
      realToComplexMat Ω =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ -Complex.I * (lam i : ℂ)) *
          star (U : Matrix n n ℂ) ∧
      NormedSpace.exp (realToComplexMat Ω) =
        (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ Complex.exp (-Complex.I * (lam i : ℂ))) *
          star (U : Matrix n n ℂ) := by
  let hH := isHermitian_I_smul_realToComplexMat hΩ
  let U := hH.eigenvectorUnitary
  let lam := hH.eigenvalues
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hU_sm : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
    congrArg Subtype.val (Unitary.star_mul_self U)
  have hU_ms : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 :=
    congrArg Subtype.val (Unitary.mul_star_self U)
  have hOm : realToComplexMat Ω =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ -Complex.I * (lam i : ℂ)) *
        star (U : Matrix n n ℂ) := by
    have h1 : realToComplexMat Ω = -Complex.I • (Complex.I • realToComplexMat Ω) := by
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul]
      calc
        realToComplexMat Ω i j = 1 * realToComplexMat Ω i j := (one_mul _).symm
        _ = -(Complex.I * Complex.I) * realToComplexMat Ω i j := by rw [Complex.I_mul_I, neg_neg]
        _ = -Complex.I * (Complex.I * realToComplexMat Ω i j) := by ring
    have hdiag : Matrix.diagonal (fun i ↦ -Complex.I * (lam i : ℂ)) =
        (-Complex.I) • Matrix.diagonal (RCLike.ofReal ∘ lam) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    conv_lhs => rw [h1, hspec]
    dsimp only [U, lam]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
  have hU_unit : IsUnit (U : Matrix n n ℂ) :=
    ⟨⟨(U : Matrix n n ℂ), star (U : Matrix n n ℂ), hU_ms, hU_sm⟩, rfl⟩
  have hU_inv : (U : Matrix n n ℂ)⁻¹ = star (U : Matrix n n ℂ) :=
    Matrix.inv_eq_right_inv hU_ms
  have hexp : NormedSpace.exp (realToComplexMat Ω) =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ Complex.exp (-Complex.I * (lam i : ℂ))) *
        star (U : Matrix n n ℂ) := by
    rw [hOm, ← hU_inv, Matrix.exp_conj _ _ hU_unit, Matrix.exp_diagonal, hU_inv]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Complex.exp_eq_exp_ℂ]
      let ev : (n → ℂ) →L[ℂ] ℂ :=
        (LinearMap.proj (R := ℂ) (φ := fun _ : n ↦ ℂ) i).toContinuousLinearMap
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      change ev (∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • (fun idx : n ↦ -Complex.I * (lam idx : ℂ)) ^ k)) =
        ∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • (-Complex.I * (lam i : ℂ)) ^ k)
      have hsum_pi : Summable fun k : ℕ ↦
          ((k.factorial : ℂ)⁻¹ • (fun idx : n ↦ -Complex.I * (lam idx : ℂ)) ^ k) := by
        refine Pi.summable.mpr fun idx ↦ ?_
        rw [← summable_nat_add_iff 1]
        refine Summable.of_norm_bounded
          ((Real.summable_pow_div_factorial ‖-Complex.I * (lam idx : ℂ)‖).comp_injective
            (add_left_injective 1)) fun k ↦ ?_
        simp only [Function.comp_apply, Pi.smul_apply, Pi.pow_apply, norm_smul, norm_inv,
          Complex.norm_natCast, norm_pow, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (le_refl _) (Nat.cast_nonneg _)
      rw [ev.map_tsum hsum_pi]
      rfl
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hsum_sq : ∑ i : n, lam i ^ 2 = ‖Ω‖ ^ 2 := by
    have htr1 : ∑ i : n, (realToComplexMat Ω * star (realToComplexMat Ω)) i i =
        ((‖Ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [frobenius_norm_sq_eq_sum_sq]
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        realToComplexMat, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_sum]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have htr2 : ∑ i : n, (realToComplexMat Ω * star (realToComplexMat Ω)) i i =
        ((∑ i : n, lam i ^ 2 : ℝ) : ℂ) := by
      let Dd := Matrix.diagonal (fun i : n ↦ -Complex.I * (lam i : ℂ))
      have hstar : star (realToComplexMat Ω) =
          (U : Matrix n n ℂ) * star Dd * star (U : Matrix n n ℂ) := by
        rw [hOm, star_mul, star_mul, star_star, mul_assoc]
      have hmul : realToComplexMat Ω * star (realToComplexMat Ω) =
          (U : Matrix n n ℂ) * (Dd * star Dd) * star (U : Matrix n n ℂ) := by
        rw [hstar, hOm]
        calc
          (U : Matrix n n ℂ) * Dd * star (U : Matrix n n ℂ) *
              ((U : Matrix n n ℂ) * star Dd * star (U : Matrix n n ℂ))
            = (U : Matrix n n ℂ) * Dd * (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
                star Dd * star (U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
          _ = (U : Matrix n n ℂ) * (Dd * star Dd) * star (U : Matrix n n ℂ) := by
                rw [hU_sm, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have hDD : Dd * star Dd = Matrix.diagonal (fun i : n ↦ ((lam i ^ 2 : ℝ) : ℂ)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Dd, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
            Matrix.diagonal_apply]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, Complex.star_def, map_mul, map_neg, Complex.conj_I,
              Complex.conj_ofReal, Complex.ofReal_pow]
            calc
              (-Complex.I * ↑(lam i)) * (-(-Complex.I) * ↑(lam i))
                = (-(Complex.I * Complex.I)) * (↑(lam i) * ↑(lam i)) := by ring
              _ = ↑(lam i) ^ 2 := by rw [Complex.I_mul_I]; ring
          · intro k _ hk; simp [Ne.symm hk]
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
        · simp only [Dd, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
            Matrix.diagonal_apply, hij, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hik : i = k
          · subst hik; simp [Ne.symm hij]
          · simp [hik]
      rw [hmul, hDD]
      change Matrix.trace ((U : Matrix n n ℂ) *
          Matrix.diagonal (fun i : n ↦ ((lam i ^ 2 : ℝ) : ℂ)) * star (U : Matrix n n ℂ)) = _
      rw [Matrix.trace_mul_comm ((U : Matrix n n ℂ) * _) (star (U : Matrix n n ℂ)),
        ← Matrix.mul_assoc, hU_sm, Matrix.one_mul]
      simp [Matrix.trace]
    exact Complex.ofReal_injective (htr2.symm.trans htr1)
  exact ⟨U, lam, abs_eigenvalue_I_smul_le_l2_opNorm hΩ, hsum_sq, hOm, hexp⟩

/-- Injectivity of the matrix exponential on skew-symmetric matrices with spectral norm strictly
less than `π`. -/
theorem exp_inj_on_skew_l2_opNorm_lt_pi {Ω₁ Ω₂ : Matrix n n ℝ}
    (hΩ₁ : Ω₁ᵀ = -Ω₁) (hΩ₂ : Ω₂ᵀ = -Ω₂)
    (hnorm₁ : (open scoped Matrix.Norms.L2Operator in ‖Ω₁‖) < Real.pi)
    (hnorm₂ : (open scoped Matrix.Norms.L2Operator in ‖Ω₂‖) < Real.pi)
    (hexp : NormedSpace.exp Ω₁ = NormedSpace.exp Ω₂) :
    Ω₁ = Ω₂ := by
  obtain ⟨U₁, lam₁, hlam₁, _, hOm₁, hexp₁⟩ := realToComplexMat_skew_spectral hΩ₁
  obtain ⟨U₂, lam₂, hlam₂, _, hOm₂, hexp₂⟩ := realToComplexMat_skew_spectral hΩ₂
  have hexpC : NormedSpace.exp (realToComplexMat Ω₁) = NormedSpace.exp (realToComplexMat Ω₂) := by
    rw [← realToComplexMat_exp, ← realToComplexMat_exp, hexp]
  rw [hexp₁, hexp₂] at hexpC
  let W : Matrix n n ℂ := star (U₁ : Matrix n n ℂ) * (U₂ : Matrix n n ℂ)
  have hU₁_sm : star (U₁ : Matrix n n ℂ) * (U₁ : Matrix n n ℂ) = 1 :=
    congrArg Subtype.val (Unitary.star_mul_self U₁)
  have hU₁_ms : (U₁ : Matrix n n ℂ) * star (U₁ : Matrix n n ℂ) = 1 :=
    congrArg Subtype.val (Unitary.mul_star_self U₁)
  have hU₂_sm : star (U₂ : Matrix n n ℂ) * (U₂ : Matrix n n ℂ) = 1 :=
    congrArg Subtype.val (Unitary.star_mul_self U₂)
  have hU₂_ms : (U₂ : Matrix n n ℂ) * star (U₂ : Matrix n n ℂ) = 1 :=
    congrArg Subtype.val (Unitary.mul_star_self U₂)
  let E₁ := Matrix.diagonal (fun i : n ↦ Complex.exp (-Complex.I * (lam₁ i : ℂ)))
  let E₂ := Matrix.diagonal (fun j : n ↦ Complex.exp (-Complex.I * (lam₂ j : ℂ)))
  have hexpC' : (U₁ : Matrix n n ℂ) * E₁ * star (U₁ : Matrix n n ℂ) =
      (U₂ : Matrix n n ℂ) * E₂ * star (U₂ : Matrix n n ℂ) := hexpC
  have hcomm_exp : E₁ * W = W * E₂ := by
    calc
      E₁ * W
        = (star (U₁ : Matrix n n ℂ) * (U₁ : Matrix n n ℂ)) * E₁ *
            (star (U₁ : Matrix n n ℂ) * (U₂ : Matrix n n ℂ)) := by
          rw [hU₁_sm, Matrix.one_mul]
      _ = star (U₁ : Matrix n n ℂ) * ((U₁ : Matrix n n ℂ) * E₁ * star (U₁ : Matrix n n ℂ)) *
            (U₂ : Matrix n n ℂ) := by
          simp only [Matrix.mul_assoc]
      _ = star (U₁ : Matrix n n ℂ) * ((U₂ : Matrix n n ℂ) * E₂ * star (U₂ : Matrix n n ℂ)) *
            (U₂ : Matrix n n ℂ) := by
          rw [hexpC']
      _ = W * E₂ * (star (U₂ : Matrix n n ℂ) * (U₂ : Matrix n n ℂ)) := by
          simp only [W, Matrix.mul_assoc]
      _ = W * E₂ := by
          rw [hU₂_sm, Matrix.mul_one]
  have hcomm_log :
      Matrix.diagonal (fun i ↦ -Complex.I * (lam₁ i : ℂ)) * W =
        W * Matrix.diagonal (fun j ↦ -Complex.I * (lam₂ j : ℂ)) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hWij : W i j = 0
    · simp [hWij]
    · have hij_exp :
          Complex.exp (-Complex.I * (lam₁ i : ℂ)) = Complex.exp (-Complex.I * (lam₂ j : ℂ)) := by
        have h2 := congrFun (congrFun hcomm_exp i) j
        dsimp only [E₁, E₂] at h2
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h2
        rw [mul_comm (W i j)] at h2
        exact mul_right_cancel₀ hWij h2
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hij_exp
      have him : -lam₁ i = -lam₂ j + (m : ℝ) * (2 * Real.pi) := by
        simpa using congrArg Complex.im hm
      have hb₁ : |lam₁ i| < Real.pi := lt_of_le_of_lt (hlam₁ i) hnorm₁
      have hb₂ : |lam₂ j| < Real.pi := lt_of_le_of_lt (hlam₂ j) hnorm₂
      have hm_zero : m = 0 := by
        by_contra hm_ne
        have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
        have hpi := Real.pi_pos
        have hdiff : |(m : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
          have heq : (m : ℝ) * (2 * Real.pi) = lam₂ j - lam₁ i := by linarith
          rw [heq]
          exact lt_of_le_of_lt (abs_sub _ _) (by linarith [abs_lt.mp hb₁, abs_lt.mp hb₂])
        rw [abs_mul, abs_of_pos (show 0 < 2 * Real.pi by linarith)] at hdiff
        nlinarith
      subst hm_zero
      simp at him
      have hlam_eq : lam₁ i = lam₂ j := by linarith
      rw [hlam_eq]
      ring
  apply realToComplexMat_injective
  rw [hOm₁, hOm₂]
  let D₁ := Matrix.diagonal (fun i : n ↦ -Complex.I * (lam₁ i : ℂ))
  let D₂ := Matrix.diagonal (fun j : n ↦ -Complex.I * (lam₂ j : ℂ))
  calc
    (U₁ : Matrix n n ℂ) * D₁ * star (U₁ : Matrix n n ℂ)
      = ((U₁ : Matrix n n ℂ) * D₁ * star (U₁ : Matrix n n ℂ)) *
          ((U₂ : Matrix n n ℂ) * star (U₂ : Matrix n n ℂ)) := by
        rw [hU₂_ms, Matrix.mul_one]
    _ = (U₁ : Matrix n n ℂ) * (D₁ * W) * star (U₂ : Matrix n n ℂ) := by
        simp only [W, Matrix.mul_assoc]
    _ = (U₁ : Matrix n n ℂ) * (W * D₂) * star (U₂ : Matrix n n ℂ) := by
        rw [hcomm_log]
    _ = ((U₁ : Matrix n n ℂ) * star (U₁ : Matrix n n ℂ)) *
          ((U₂ : Matrix n n ℂ) * D₂ * star (U₂ : Matrix n n ℂ)) := by
        simp only [W, Matrix.mul_assoc]
    _ = (U₂ : Matrix n n ℂ) * D₂ * star (U₂ : Matrix n n ℂ) := by
        rw [hU₁_ms, Matrix.one_mul]

/-- Injectivity of the Riemannian exponential map `orthExp X` on `{ X * Ω | Ωᵀ = -Ω, ‖Ω‖₂ < π }`. -/
theorem orthExp_inj_on_ball (X : Matrix.orthogonalGroup n ℝ) {Ω₁ Ω₂ : Matrix n n ℝ}
    (hΩ₁ : Ω₁ᵀ = -Ω₁) (hΩ₂ : Ω₂ᵀ = -Ω₂)
    (hnorm₁ : (open scoped Matrix.Norms.L2Operator in ‖Ω₁‖) < Real.pi)
    (hnorm₂ : (open scoped Matrix.Norms.L2Operator in ‖Ω₂‖) < Real.pi)
    (heq : orthExp X ((X : Matrix n n ℝ) * Ω₁) = orthExp X ((X : Matrix n n ℝ) * Ω₂)) :
    Ω₁ = Ω₂ := by
  have hmat := congrArg Subtype.val heq
  rw [coe_orthExp_mul_of_transpose_eq_neg X hΩ₁,
    coe_orthExp_mul_of_transpose_eq_neg X hΩ₂] at hmat
  have hexp : NormedSpace.exp Ω₁ = NormedSpace.exp Ω₂ := by
    calc
      NormedSpace.exp Ω₁
        = (X : Matrix n n ℝ)ᵀ * ((X : Matrix n n ℝ) * NormedSpace.exp Ω₁) := by
          rw [← Matrix.mul_assoc, orth_transpose_mul_self X, Matrix.one_mul]
      _ = (X : Matrix n n ℝ)ᵀ * ((X : Matrix n n ℝ) * NormedSpace.exp Ω₂) := by rw [hmat]
      _ = NormedSpace.exp Ω₂ := by
          rw [← Matrix.mul_assoc, orth_transpose_mul_self X, Matrix.one_mul]
  exact exp_inj_on_skew_l2_opNorm_lt_pi hΩ₁ hΩ₂ hnorm₁ hnorm₂ hexp

end ExponentialInjectivity

end Papers.arxiv_2412_13990
