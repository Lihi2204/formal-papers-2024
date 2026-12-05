module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Simple Quantum Gradient
   Descent Without Coherent Oracle Access", arXiv:2412.18309, https://arxiv.org/abs/2412.18309.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2412_18309.BlockEncoding

/-!
# Matrix Square Root, Powers–Størmer Inequality, and Halmos Unitary Dilation

Spectral functional calculus helpers used to establish the robustness of Quantum Singular Value
Transformation (Gilyén et al. 2019, Lemma 22 and Theorem 56) in
`Papers.arxiv_2412_18309.QSVT`:

- `cfc_mulVec_eigenvectorBasis`, `mulVec_eq_of_eigenvectorBasis`, `cfc_mulVec_of_eigenvector`:
  action of Mathlib's `Matrix.IsHermitian.cfc` on eigenvectors.
- `matSqrt`, `matSqrt_isHermitian`, `matSqrt_posSemidef`, `matSqrt_mul_self`: positive
  semidefinite matrix square root.
- `l2_opNorm_le_of_isHermitian`, `l2_opNorm_matSqrt_sub_le`: operator-norm Powers–Størmer
  inequality `‖√X - √Y‖ ≤ √‖X - Y‖`.
- `halmosDilation`, `topLeftBlock_halmosDilation`, `halmosDilation_mem_unitaryGroup`,
  `l2_opNorm_halmosDilation_sub_le`: Halmos unitary dilation `W(B)` of any contraction `B`
  (`‖B‖ ≤ 1`) and its continuity `‖W(B₁) - W(B₂)‖ ≤ 2 √2 √‖B₁ - B₂‖`.
-/

public section

namespace Papers.arxiv_2412_18309

open Matrix Cslib.Quantum
open scoped Matrix.Norms.L2Operator ComplexOrder

section MatrixSqrtAndHalmos

variable {ι : Type*}

/-- Positive semidefinite matrix square root via Mathlib's continuous functional calculus
`Matrix.IsHermitian.cfc Real.sqrt`. -/
noncomputable def matSqrt [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    Matrix ι ι ℂ :=
  hX.1.cfc Real.sqrt

theorem cfc_mulVec_eigenvectorBasis [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) (j : ι) :
    hA.cfc f *ᵥ (hA.eigenvectorBasis j).ofLp = ((f (hA.eigenvalues j) : ℝ) : ℂ) •
      (hA.eigenvectorBasis j).ofLp := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hstar : (star (hA.eigenvectorUnitary : Matrix ι ι ℂ)) *ᵥ (hA.eigenvectorBasis j).ofLp =
      Pi.single j (1 : ℂ) := by
    simpa using hA.star_eigenvectorUnitary_mulVec j
  rw [hstar]
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *ᵥ Pi.single j (1 : ℂ) =
      ((f (hA.eigenvalues j) : ℝ) : ℂ) • Pi.single j (1 : ℂ) := by
    ext i
    rw [Matrix.mulVec_diagonal]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hdiag, Matrix.mulVec_smul]
  congr 1
  simp

theorem mulVec_eq_of_eigenvectorBasis [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) {M₁ M₂ : Matrix ι ι ℂ}
    (h : ∀ j : ι, M₁ *ᵥ (hA.eigenvectorBasis j).ofLp = M₂ *ᵥ (hA.eigenvectorBasis j).ofLp) :
    M₁ = M₂ := by
  have hvec : ∀ v : EuclideanSpace ℂ ι, M₁ *ᵥ v.ofLp = M₂ *ᵥ v.ofLp := by
    intro v
    have hv := (hA.eigenvectorBasis.sum_repr' v).symm
    have hv' : v.ofLp = ∑ j : ι,
        (inner ℂ (hA.eigenvectorBasis j) v) • (hA.eigenvectorBasis j).ofLp := by
      have := congrArg WithLp.ofLp hv
      simpa using this
    rw [hv', Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h j]
  ext r c
  have hc := congr_fun (hvec (ket c)) r
  simpa [ket_apply, Matrix.mulVec, dotProduct] using hc

theorem cfc_mulVec_of_eigenvector [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) {t : ℝ} {u : ι → ℂ} (hu : A *ᵥ u = (t : ℂ) • u) :
    hA.cfc f *ᵥ u = (f t : ℂ) • u := by
  let ue : EuclideanSpace ℂ ι := WithLp.toLp 2 u
  have hue : u = ∑ j : ι, (inner ℂ (hA.eigenvectorBasis j) ue) •
      (hA.eigenvectorBasis j).ofLp := by
    have := congrArg WithLp.ofLp (hA.eigenvectorBasis.sum_repr' ue).symm
    simpa [ue] using this
  have hcoeff : ∀ j : ι,
      inner ℂ (hA.eigenvectorBasis j) ue ≠ 0 → hA.eigenvalues j = t := by
    intro j hj
    have hAu : A *ᵥ u = ∑ i : ι,
        (inner ℂ (hA.eigenvectorBasis i) ue * (hA.eigenvalues i : ℂ)) •
          (hA.eigenvectorBasis i).ofLp := by
      conv_lhs => rw [hue]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul]
      have heig : A *ᵥ (hA.eigenvectorBasis i).ofLp =
          ((hA.eigenvalues i : ℝ) : ℂ) • (hA.eigenvectorBasis i).ofLp := by
        have h := hA.mulVec_eigenvectorBasis i
        ext r
        have hr := congr_fun h r
        simpa [Complex.real_smul] using hr
      rw [heig, smul_smul]
    have htu : (t : ℂ) • u = ∑ i : ι,
        (inner ℂ (hA.eigenvectorBasis i) ue * (t : ℂ)) • (hA.eigenvectorBasis i).ofLp := by
      conv_lhs => rw [hue]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_comm]
    have heq : (∑ i : ι,
        (inner ℂ (hA.eigenvectorBasis i) ue * (hA.eigenvalues i : ℂ)) •
          hA.eigenvectorBasis i) =
        ∑ i : ι, (inner ℂ (hA.eigenvectorBasis i) ue * (t : ℂ)) • hA.eigenvectorBasis i := by
      apply WithLp.ofLp_injective 2
      simpa using (hAu.symm.trans (hu.trans htu))
    have hdot := congrArg (fun w ↦ inner ℂ (hA.eigenvectorBasis j) w) heq
    simp only [inner_sum, inner_smul_right] at hdot
    have hself : inner ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.orthonormal.1 j]
      simp
    have hsum_eq : ∀ g : ι → ℂ,
        ∑ i : ι, g i * inner ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis i) = g j := by
      intro g
      rw [Finset.sum_eq_single j]
      · rw [hself, mul_one]
      · intro i _ hij
        rw [hA.eigenvectorBasis.orthonormal.2 (Ne.symm hij), mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    rw [hsum_eq, hsum_eq] at hdot
    have hmul := mul_left_cancel₀ hj hdot
    exact_mod_cast hmul
  conv_lhs => rw [hue]
  rw [Matrix.mulVec_sum]
  conv_rhs => rw [hue]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_smul, cfc_mulVec_eigenvectorBasis hA f j, smul_smul, smul_smul]
  by_cases hj : inner ℂ (hA.eigenvectorBasis j) ue = 0
  · simp [hj]
  · rw [hcoeff j hj, mul_comm]

theorem matSqrt_isHermitian [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (matSqrt hX).IsHermitian := by
  rw [matSqrt, Matrix.IsHermitian.cfc, Matrix.IsHermitian, Unitary.conjStarAlgAut_apply,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2
  congr 1
  ext i
  simp

private theorem re_star_dotProduct_self [Fintype ι] (x : ι → ℂ) :
    (star x ⬝ᵥ x).re = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem star_dotProduct_self_eq [Fintype ι] (x : ι → ℂ) :
    star x ⬝ᵥ x = ((‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact re_star_dotProduct_self x
  · rw [Complex.ofReal_im]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.im_sum, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    exact Finset.sum_eq_zero fun i _ ↦ by ring

theorem matSqrt_posSemidef [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    (matSqrt hX).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨matSqrt_isHermitian hX, fun x ↦ ?_⟩
  let xe : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have hxe : x = ∑ j : ι, (inner ℂ (hX.1.eigenvectorBasis j) xe) •
      (hX.1.eigenvectorBasis j).ofLp := by
    have := congrArg WithLp.ofLp (hX.1.eigenvectorBasis.sum_repr' xe).symm
    simpa [xe] using this
  have hMx : matSqrt hX *ᵥ x = ∑ j : ι,
      (inner ℂ (hX.1.eigenvectorBasis j) xe * (Real.sqrt (hX.1.eigenvalues j) : ℂ)) •
        (hX.1.eigenvectorBasis j).ofLp := by
    conv_lhs => rw [hxe]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, matSqrt, cfc_mulVec_eigenvectorBasis hX.1 Real.sqrt j, smul_smul,
      mul_comm]
  have hinner : star x ⬝ᵥ (matSqrt hX *ᵥ x) =
      inner ℂ xe (WithLp.toLp 2 (matSqrt hX *ᵥ x)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [xe, dotProduct, Pi.star_apply, mul_comm]
  rw [hinner]
  have hsum : WithLp.toLp 2 (matSqrt hX *ᵥ x) = ∑ j : ι,
      (inner ℂ (hX.1.eigenvectorBasis j) xe * (Real.sqrt (hX.1.eigenvalues j) : ℂ)) •
        hX.1.eigenvectorBasis j := by
    apply WithLp.ofLp_injective 2
    simpa using hMx
  rw [hsum, inner_sum]
  have hterm : ∀ j : ι,
      inner ℂ xe ((inner ℂ (hX.1.eigenvectorBasis j) xe *
        (Real.sqrt (hX.1.eigenvalues j) : ℂ)) • hX.1.eigenvectorBasis j) =
      ((‖inner ℂ (hX.1.eigenvectorBasis j) xe‖ ^ 2 * Real.sqrt (hX.1.eigenvalues j) : ℝ) : ℂ) := by
    intro j
    have hsym : inner ℂ xe (hX.1.eigenvectorBasis j) =
        (starRingEnd ℂ) (inner ℂ (hX.1.eigenvectorBasis j) xe) := (inner_conj_symm _ _).symm
    rw [inner_smul_right, hsym]
    have hnorm : (starRingEnd ℂ) (inner ℂ (hX.1.eigenvectorBasis j) xe) *
        inner ℂ (hX.1.eigenvectorBasis j) xe =
        ((‖inner ℂ (hX.1.eigenvectorBasis j) xe‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; rfl
    calc
      inner ℂ (hX.1.eigenvectorBasis j) xe * (Real.sqrt (hX.1.eigenvalues j) : ℂ) *
          (starRingEnd ℂ) (inner ℂ (hX.1.eigenvectorBasis j) xe)
        = ((starRingEnd ℂ) (inner ℂ (hX.1.eigenvectorBasis j) xe) *
            inner ℂ (hX.1.eigenvectorBasis j) xe) * (Real.sqrt (hX.1.eigenvalues j) : ℂ) := by ring
      _ = ((‖inner ℂ (hX.1.eigenvectorBasis j) xe‖ ^ 2 *
            Real.sqrt (hX.1.eigenvalues j) : ℝ) : ℂ) := by
          rw [hnorm]; push_cast; rfl
  simp_rw [hterm, ← Complex.ofReal_sum]
  rw [Complex.le_def]
  refine ⟨?_, by simp only [Complex.zero_im, Complex.ofReal_im]⟩
  simp only [Complex.zero_re, Complex.ofReal_re]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

theorem matSqrt_mul_self [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    matSqrt hX * matSqrt hX = X := by
  apply mulVec_eq_of_eigenvectorBasis hX.1
  intro j
  rw [← Matrix.mulVec_mulVec, matSqrt, cfc_mulVec_eigenvectorBasis, Matrix.mulVec_smul,
    cfc_mulVec_eigenvectorBasis, smul_smul]
  have hsq : ((Real.sqrt (hX.1.eigenvalues j) : ℝ) : ℂ) *
      ((Real.sqrt (hX.1.eigenvalues j) : ℝ) : ℂ) = (hX.1.eigenvalues j : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (hX.eigenvalues_nonneg j)
  rw [hsq]
  have heig := hX.1.mulVec_eigenvectorBasis j
  ext r
  have hr := congr_fun heig r
  simpa [Complex.real_smul] using hr.symm

/-- Operator norm of a Hermitian matrix is bounded by any nonnegative upper bound on its
absolute eigenvalues. -/
theorem l2_opNorm_le_of_isHermitian [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (h : ∀ j : ι, |hA.eigenvalues j| ≤ c) :
    ‖A‖ ≤ c := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  have hU : (hA.eigenvectorUnitary : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ := hA.eigenvectorUnitary.2
  have hUs : (star hA.eigenvectorUnitary : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ :=
    Unitary.star_mem hU
  rw [l2_opNorm_mul_unitary _ hUs, l2_opNorm_unitary_mul hU, Matrix.l2_opNorm_diagonal]
  rw [pi_norm_le_iff_of_nonneg hc]
  intro j
  simpa using h j

/-- Operator-norm Powers–Størmer inequality: `‖√X - √Y‖ ≤ √‖X - Y‖` for positive semidefinite
`X, Y : Matrix ι ι ℂ`. -/
theorem l2_opNorm_matSqrt_sub_le [Fintype ι] [DecidableEq ι] {X Y : Matrix ι ι ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    ‖matSqrt hX - matSqrt hY‖ ≤ Real.sqrt ‖X - Y‖ := by
  set S := matSqrt hX
  set T := matSqrt hY
  have hD : (S - T).IsHermitian := (matSqrt_isHermitian hX).sub (matSqrt_isHermitian hY)
  have hstep : ∀ {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
      {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) {ev : ℝ} (hev : 0 ≤ ev)
      (heig : (matSqrt hP - matSqrt hQ) *ᵥ v.ofLp = (ev : ℂ) • v.ofLp),
      ev ^ 2 ≤ ‖P - Q‖ := by
    intro P Q hP hQ v hv ev hev heig
    set SP := matSqrt hP
    set SQ := matSqrt hQ
    have hSPv : SP *ᵥ v.ofLp = SQ *ᵥ v.ofLp + (ev : ℂ) • v.ofLp := by
      have : SP *ᵥ v.ofLp - SQ *ᵥ v.ofLp = (ev : ℂ) • v.ofLp := by
        rwa [← Matrix.sub_mulVec]
      rw [add_comm]
      exact eq_add_of_sub_eq this
    have hdotP : (star v.ofLp ⬝ᵥ (P *ᵥ v.ofLp)).re =
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) SP v‖ ^ 2 := by
      rw [← matSqrt_mul_self hP, ← Matrix.mulVec_mulVec]
      have h1 : star v.ofLp ⬝ᵥ (SP *ᵥ (SP *ᵥ v.ofLp)) =
          star (SP *ᵥ v.ofLp) ⬝ᵥ (SP *ᵥ v.ofLp) := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, (matSqrt_isHermitian hP).eq]
      rw [h1, re_star_dotProduct_self]
      congr 2
    have hdotQ : (star v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)).re =
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) SQ v‖ ^ 2 := by
      rw [← matSqrt_mul_self hQ, ← Matrix.mulVec_mulVec]
      have h1 : star v.ofLp ⬝ᵥ (SQ *ᵥ (SQ *ᵥ v.ofLp)) =
          star (SQ *ᵥ v.ofLp) ⬝ᵥ (SQ *ᵥ v.ofLp) := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, (matSqrt_isHermitian hQ).eq]
      rw [h1, re_star_dotProduct_self]
      congr 2
    have hvecSP : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) SP v =
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) SQ v + (ev : ℂ) • v := by
      apply WithLp.ofLp_injective 2
      simpa [Matrix.ofLp_toEuclideanCLM] using hSPv
    have hsq_exp : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) SP v‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) SQ v‖ ^ 2 +
          2 * ev * (inner ℂ v (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) SQ v)).re + ev ^ 2 := by
      rw [hvecSP, norm_add_sq (𝕜 := ℂ)]
      have hsm : ‖(ev : ℂ) • v‖ ^ 2 = ev ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hev, hv, mul_one]
      have hin : RCLike.re (inner ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) SQ v) ((ev : ℂ) • v)) =
          ev * (inner ℂ v (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) SQ v)).re := by
        rw [inner_smul_right, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have hsym := inner_conj_symm (𝕜 := ℂ) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) SQ v) v
        rw [← hsym, Complex.conj_re]
      rw [hsm, hin]; ring
    have hnonneg_Q : 0 ≤ (inner ℂ v (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) SQ v)).re := by
      have hpos := (matSqrt_posSemidef hQ).re_dotProduct_nonneg v.ofLp
      have heq : (inner ℂ v (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) SQ v)).re =
          RCLike.re (star v.ofLp ⬝ᵥ (SQ *ᵥ v.ofLp)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [Matrix.ofLp_toEuclideanCLM, dotProduct, Pi.star_apply,
          RCLike.re_to_complex, mul_comm]
      rw [heq]; exact hpos
    have hdiff_re : (star v.ofLp ⬝ᵥ ((P - Q) *ᵥ v.ofLp)).re =
        2 * ev * (inner ℂ v (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) SQ v)).re + ev ^ 2 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hdotP, hdotQ, hsq_exp]
      ring
    have hcs : (star v.ofLp ⬝ᵥ ((P - Q) *ᵥ v.ofLp)).re ≤ ‖P - Q‖ := by
      have hin : star v.ofLp ⬝ᵥ ((P - Q) *ᵥ v.ofLp) =
          inner ℂ v (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P - Q) v) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [Matrix.ofLp_toEuclideanCLM, dotProduct, Pi.star_apply, mul_comm]
      have hop : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P - Q) v‖ ≤ ‖P - Q‖ * ‖v‖ := by
        rw [Matrix.l2_opNorm_def]
        exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P - Q)).le_opNorm v
      calc
        (star v.ofLp ⬝ᵥ ((P - Q) *ᵥ v.ofLp)).re
          ≤ ‖star v.ofLp ⬝ᵥ ((P - Q) *ᵥ v.ofLp)‖ := Complex.re_le_norm _
        _ = ‖inner ℂ v (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P - Q) v)‖ := by rw [hin]
        _ ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P - Q) v‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖P - Q‖ * ‖v‖) := by
            rw [hv] at hop ⊢
            exact mul_le_mul_of_nonneg_left hop zero_le_one
        _ = ‖P - Q‖ := by rw [hv, mul_one, one_mul]
    nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2) hev) hnonneg_Q]
  refine l2_opNorm_le_of_isHermitian hD (Real.sqrt_nonneg _) fun j ↦ ?_
  set ev := hD.eigenvalues j
  set v := hD.eigenvectorBasis j
  have hv : ‖v‖ = 1 := hD.eigenvectorBasis.orthonormal.1 j
  have heig : (S - T) *ᵥ v.ofLp = (ev : ℂ) • v.ofLp := by
    have h := hD.mulVec_eigenvectorBasis j
    ext r
    have hr := congr_fun h r
    simpa [v, ev, Complex.real_smul] using hr
  have hsq : ev ^ 2 ≤ ‖X - Y‖ := by
    by_cases hev : 0 ≤ ev
    · exact hstep hX hY hv hev heig
    · have hneg : (T - S) *ᵥ v.ofLp = ((-ev : ℝ) : ℂ) • v.ofLp := by
        rw [show T - S = -(S - T) by abel, Matrix.neg_mulVec, heig]
        ext i; simp
      have hle := hstep hY hX hv (by linarith) hneg
      rw [norm_sub_rev] at hle
      nlinarith
  calc
    |ev| = Real.sqrt (ev ^ 2) := (Real.sqrt_sq_eq_abs ev).symm
    _ ≤ Real.sqrt ‖X - Y‖ := Real.sqrt_le_sqrt hsq

theorem posSemidef_one_sub_conjTranspose_mul_self [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : ‖B‖ ≤ 1) :
    (1 - Bᴴ * B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_one).sub (Matrix.isHermitian_conjTranspose_mul_self B), fun x ↦ ?_⟩
  let xe : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ x = ((‖xe‖ ^ 2 : ℝ) : ℂ) := star_dotProduct_self_eq x
  have h2 : star x ⬝ᵥ ((Bᴴ * B) *ᵥ x) =
      ((‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B xe‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
      star_dotProduct_self_eq]
    congr 3
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, h1, h2, ← Complex.ofReal_sub,
    Complex.le_def]
  refine ⟨?_, by simp only [Complex.zero_im, Complex.ofReal_im]⟩
  simp only [Complex.zero_re, Complex.ofReal_re]
  have hop : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B xe‖ ≤ ‖B‖ * ‖xe‖ := by
    rw [Matrix.l2_opNorm_def]
    exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B).le_opNorm xe
  have hle : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B xe‖ ≤ ‖xe‖ :=
    hop.trans (by nlinarith [norm_nonneg xe])
  nlinarith [norm_nonneg xe, norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B xe)]

theorem posSemidef_one_sub_mul_conjTranspose_self [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : ‖B‖ ≤ 1) :
    (1 - B * Bᴴ).PosSemidef := by
  have hBh : ‖Bᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  simpa [Matrix.conjTranspose_conjTranspose] using
    posSemidef_one_sub_conjTranspose_mul_self hBh

theorem mul_matSqrt_one_sub_eq [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ} (hB : ‖B‖ ≤ 1) :
    B * matSqrt (posSemidef_one_sub_conjTranspose_mul_self hB) =
      matSqrt (posSemidef_one_sub_mul_conjTranspose_self hB) * B := by
  set hR := posSemidef_one_sub_conjTranspose_mul_self hB
  set hL := posSemidef_one_sub_mul_conjTranspose_self hB
  apply mulVec_eq_of_eigenvectorBasis hR.1
  intro j
  set v := (hR.1.eigenvectorBasis j).ofLp
  set t := hR.1.eigenvalues j
  have hvR : (1 - Bᴴ * B) *ᵥ v = (t : ℂ) • v := by
    have h := hR.1.mulVec_eigenvectorBasis j
    ext r
    have hr := congr_fun h r
    simpa [v, t, Complex.real_smul] using hr
  have hvL : (1 - B * Bᴴ) *ᵥ (B *ᵥ v) = (t : ℂ) • (B *ᵥ v) := by
    calc
      (1 - B * Bᴴ) *ᵥ (B *ᵥ v)
        = (B - B * (Bᴴ * B)) *ᵥ v := by
            rw [Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = (B * (1 - Bᴴ * B)) *ᵥ v := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = B *ᵥ ((1 - Bᴴ * B) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (t : ℂ) • (B *ᵥ v) := by rw [hvR, Matrix.mulVec_smul]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matSqrt, matSqrt,
    cfc_mulVec_eigenvectorBasis hR.1 Real.sqrt j, Matrix.mulVec_smul,
    cfc_mulVec_of_eigenvector hL.1 Real.sqrt hvL]

/-- Canonical Halmos unitary dilation of any contraction `B` (`‖B‖ ≤ 1`) on `Bool × ι`:
`W(B) = [[B, √(I - B Bᴴ)], [√(I - Bᴴ B), -Bᴴ]]`. -/
noncomputable def halmosDilation [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ} (hB : ‖B‖ ≤ 1) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.of fun (a, i) (b, j) ↦
    match a, b with
    | false, false => B i j
    | false, true  => matSqrt (posSemidef_one_sub_mul_conjTranspose_self hB) i j
    | true,  false => matSqrt (posSemidef_one_sub_conjTranspose_mul_self hB) i j
    | true,  true  => -(Bᴴ i j)

@[simp]
theorem topLeftBlock_halmosDilation [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ} (hB : ‖B‖ ≤ 1) :
    topLeftBlock false (halmosDilation hB) = B := by
  ext i j; simp [topLeftBlock_apply, halmosDilation]

theorem halmosDilation_mem_unitaryGroup [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ}
    (hB : ‖B‖ ≤ 1) :
    halmosDilation hB ∈ unitaryGroup (Bool × ι) ℂ := by
  set S_L := matSqrt (posSemidef_one_sub_mul_conjTranspose_self hB)
  set S_R := matSqrt (posSemidef_one_sub_conjTranspose_mul_self hB)
  have hSL_h : S_Lᴴ = S_L := (matSqrt_isHermitian _).eq
  have hSR_h : S_Rᴴ = S_R := (matSqrt_isHermitian _).eq
  have hSL2 : S_L * S_L = 1 - B * Bᴴ := matSqrt_mul_self _
  have hSR2 : S_R * S_R = 1 - Bᴴ * B := matSqrt_mul_self _
  have hcomm : B * S_R = S_L * B := mul_matSqrt_one_sub_eq hB
  have hcomm' : S_R * Bᴴ = Bᴴ * S_L := by
    have := congrArg Matrix.conjTranspose hcomm
    simpa [Matrix.conjTranspose_mul, hSL_h, hSR_h] using this
  have hSL_entry : ∀ r c,
      (starRingEnd ℂ) (matSqrt (posSemidef_one_sub_mul_conjTranspose_self hB) c r) =
        matSqrt (posSemidef_one_sub_mul_conjTranspose_self hB) r c := fun r c ↦ by
    simpa [Matrix.conjTranspose_apply, S_L] using congr_fun (congr_fun hSL_h r) c
  have hSR_entry : ∀ r c,
      (starRingEnd ℂ) (matSqrt (posSemidef_one_sub_conjTranspose_mul_self hB) c r) =
        matSqrt (posSemidef_one_sub_conjTranspose_mul_self hB) r c := fun r c ↦ by
    simpa [Matrix.conjTranspose_apply, S_R] using congr_fun (congr_fun hSR_h r) c
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply,
    Prod.mk.injEq]
  cases a <;> cases b <;>
    simp only [Fintype.sum_bool, halmosDilation, Matrix.of_apply, Bool.false_eq_true,
      Bool.true_eq_false, true_and, false_and, ite_false]
  · have h := congr_fun (congr_fun (show B * Bᴴ + S_L * S_L = 1 by rw [hSL2]; abel) i) j
    rw [add_comm]
    simp only [Complex.star_def, hSL_entry]
    simpa only [S_L, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Complex.star_def] using h
  · have h := congr_fun (congr_fun (show B * S_R - S_L * B = 0 by rw [hcomm, sub_self]) i) j
    rw [add_comm]
    simp only [Complex.star_def, map_neg, hSR_entry, Matrix.conjTranspose_apply,
      Complex.conj_conj, mul_neg, Finset.sum_neg_distrib]
    simpa only [S_L, S_R, Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply,
      sub_eq_add_neg] using h
  · have h := congr_fun (congr_fun (show S_R * Bᴴ - Bᴴ * S_L = 0 by rw [hcomm', sub_self]) i) j
    rw [add_comm]
    simp only [Complex.star_def, hSL_entry, Matrix.conjTranspose_apply,
      neg_mul, Finset.sum_neg_distrib]
    simpa only [S_L, S_R, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.zero_apply, sub_eq_add_neg, Complex.star_def] using h
  · have h := congr_fun (congr_fun (show S_R * S_R + Bᴴ * B = 1 by rw [hSR2]; abel) i) j
    rw [add_comm]
    simp only [Complex.star_def, map_neg, hSR_entry, Matrix.conjTranspose_apply,
      Complex.conj_conj, mul_neg, neg_mul, neg_neg]
    simpa only [S_R, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Complex.star_def] using h

/-- Operator-norm bound on `2 × 2` block matrices split into diagonal and off-diagonal blocks. -/
private theorem l2_opNorm_block2_le [Fintype ι] [DecidableEq ι]
    (A₀₀ A₀₁ A₁₀ A₁₁ : Matrix ι ι ℂ) :
    ‖Matrix.of (fun (a, i) (b, j) ↦
        match a, b with
        | false, false => A₀₀ i j
        | false, true  => A₀₁ i j
        | true,  false => A₁₀ i j
        | true,  true  => A₁₁ i j)‖ ≤
      max ‖A₀₀‖ ‖A₁₁‖ + max ‖A₀₁‖ ‖A₁₀‖ := by
  let M : Matrix (Bool × ι) (Bool × ι) ℂ := Matrix.of fun (a, i) (b, j) ↦
    match a, b with
    | false, false => A₀₀ i j
    | false, true  => A₀₁ i j
    | true,  false => A₁₀ i j
    | true,  true  => A₁₁ i j
  let D : Matrix (Bool × ι) (Bool × ι) ℂ := Matrix.of fun (a, i) (b, j) ↦
    match a, b with
    | false, false => A₀₀ i j
    | true,  true  => A₁₁ i j
    | _,     _     => 0
  let O : Matrix (Bool × ι) (Bool × ι) ℂ := Matrix.of fun (a, i) (b, j) ↦
    match a, b with
    | false, true  => A₀₁ i j
    | true,  false => A₁₀ i j
    | _,     _     => 0
  have hsplit : M = D + O := by
    ext ⟨a, i⟩ ⟨b, j⟩; cases a <;> cases b <;> simp [M, D, O]
  have hnorm_of_blocks : ∀ (X₀ X₁ : Matrix ι ι ℂ) (flip : Bool),
      ‖Matrix.of (fun (a, i) (b, j) ↦
          if a = xor b flip then (if a = false then X₀ i j else X₁ i j) else 0)‖ ≤
        max ‖X₀‖ ‖X₁‖ := by
    intro X₀ X₁ flip
    let N : Matrix (Bool × ι) (Bool × ι) ℂ := Matrix.of fun (a, i) (b, j) ↦
      if a = xor b flip then (if a = false then X₀ i j else X₁ i j) else 0
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _)) fun v ↦ ?_
    let v0 : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ v.ofLp (xor false flip, i))
    let v1 : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ v.ofLp (xor true flip, i))
    have hv_sq : ‖v‖ ^ 2 = ‖v0‖ ^ 2 + ‖v1‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool, v0, v1]
      cases flip <;> simp [add_comm]
    have hNv_sq : ‖Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) N v‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X₀ v0‖ ^ 2 +
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X₁ v1‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM,
        Fintype.sum_prod_type, Fintype.sum_bool, Matrix.mulVec, dotProduct]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2
        simp only [N, Matrix.of_apply, v0]
        cases flip <;> simp
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 2
        simp only [N, Matrix.of_apply, v1]
        cases flip <;> simp
    have hmax0 : 0 ≤ max ‖X₀‖ ‖X₁‖ := le_max_of_le_left (norm_nonneg X₀)
    have h0 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X₀ v0‖ ≤ max ‖X₀‖ ‖X₁‖ * ‖v0‖ := by
      have hop : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X₀ v0‖ ≤ ‖X₀‖ * ‖v0‖ := by
        rw [Matrix.l2_opNorm_def]; exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X₀).le_opNorm v0
      exact hop.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have h1 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X₁ v1‖ ≤ max ‖X₀‖ ‖X₁‖ * ‖v1‖ := by
      have hop : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X₁ v1‖ ≤ ‖X₁‖ * ‖v1‖ := by
        rw [Matrix.l2_opNorm_def]; exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X₁).le_opNorm v1
      exact hop.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hsq : ‖Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) N v‖ ^ 2 ≤
        (max ‖X₀‖ ‖X₁‖ * ‖v‖) ^ 2 := by
      rw [hNv_sq, mul_pow, hv_sq, mul_add]
      have h0sq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X₀ v0‖ ^ 2 ≤
          max ‖X₀‖ ‖X₁‖ ^ 2 * ‖v0‖ ^ 2 := by
        nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X₀ v0), hmax0,
          norm_nonneg v0]
      have h1sq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X₁ v1‖ ^ 2 ≤
          max ‖X₀‖ ‖X₁‖ ^ 2 * ‖v1‖ ^ 2 := by
        nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X₁ v1), hmax0,
          norm_nonneg v1]
      linarith
    change ‖Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) N v‖ ≤ max ‖X₀‖ ‖X₁‖ * ‖v‖
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Bool × ι) (𝕜 := ℂ) N v),
      mul_nonneg hmax0 (norm_nonneg v)]
  have hD : ‖D‖ ≤ max ‖A₀₀‖ ‖A₁₁‖ := by
    have hEq : D = Matrix.of (fun (a, i) (b, j) ↦
        if a = xor b false then (if a = false then A₀₀ i j else A₁₁ i j) else 0) := by
      ext ⟨a, i⟩ ⟨b, j⟩; cases a <;> cases b <;> simp [D]
    rw [hEq]; exact hnorm_of_blocks A₀₀ A₁₁ false
  have hO : ‖O‖ ≤ max ‖A₀₁‖ ‖A₁₀‖ := by
    have hEq : O = Matrix.of (fun (a, i) (b, j) ↦
        if a = xor b true then (if a = false then A₀₁ i j else A₁₀ i j) else 0) := by
      ext ⟨a, i⟩ ⟨b, j⟩; cases a <;> cases b <;> simp [O]
    rw [hEq]; exact hnorm_of_blocks A₀₁ A₁₀ true
  calc
    ‖M‖ = ‖D + O‖ := by rw [hsplit]
    _ ≤ ‖D‖ + ‖O‖ := norm_add_le D O
    _ ≤ max ‖A₀₀‖ ‖A₁₁‖ + max ‖A₀₁‖ ‖A₁₀‖ := add_le_add hD hO

/-- Continuity of the Halmos unitary dilation:
`‖W(B₁) - W(B₂)‖ ≤ 2 √2 √‖B₁ - B₂‖` for any two contractions `B₁, B₂` (`‖B₁‖, ‖B₂‖ ≤ 1`). -/
theorem l2_opNorm_halmosDilation_sub_le [Fintype ι] [DecidableEq ι]
    {B₁ B₂ : Matrix ι ι ℂ} (hB₁ : ‖B₁‖ ≤ 1) (hB₂ : ‖B₂‖ ≤ 1) :
    ‖halmosDilation hB₁ - halmosDilation hB₂‖ ≤ 2 * Real.sqrt 2 * Real.sqrt ‖B₁ - B₂‖ := by
  set δ := ‖B₁ - B₂‖
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hδ2 : δ ≤ 2 := by
    calc
      ‖B₁ - B₂‖ ≤ ‖B₁‖ + ‖B₂‖ := norm_sub_le B₁ B₂
      _ ≤ 1 + 1 := add_le_add hB₁ hB₂
      _ = 2 := by norm_num
  have hL_diff : ‖(1 - B₁ * B₁ᴴ) - (1 - B₂ * B₂ᴴ)‖ ≤ 2 * δ := by
    have hEq : (1 - B₁ * B₁ᴴ) - (1 - B₂ * B₂ᴴ) =
        (B₂ - B₁) * B₂ᴴ + B₁ * (B₂ᴴ - B₁ᴴ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hEq]
    calc
      ‖(B₂ - B₁) * B₂ᴴ + B₁ * (B₂ᴴ - B₁ᴴ)‖
        ≤ ‖(B₂ - B₁) * B₂ᴴ‖ + ‖B₁ * (B₂ᴴ - B₁ᴴ)‖ := norm_add_le _ _
      _ ≤ ‖B₂ - B₁‖ * ‖B₂ᴴ‖ + ‖B₁‖ * ‖B₂ᴴ - B₁ᴴ‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ = δ * ‖B₂‖ + ‖B₁‖ * δ := by
          rw [norm_sub_rev B₂ B₁, Matrix.l2_opNorm_conjTranspose, ← Matrix.conjTranspose_sub,
            Matrix.l2_opNorm_conjTranspose, norm_sub_rev B₂ B₁]
      _ ≤ δ * 1 + 1 * δ := add_le_add (mul_le_mul_of_nonneg_left hB₂ hδ0)
          (mul_le_mul_of_nonneg_right hB₁ hδ0)
      _ = 2 * δ := by ring
  have hR_diff : ‖(1 - B₁ᴴ * B₁) - (1 - B₂ᴴ * B₂)‖ ≤ 2 * δ := by
    have hEq : (1 - B₁ᴴ * B₁) - (1 - B₂ᴴ * B₂) =
        (B₂ᴴ - B₁ᴴ) * B₂ + B₁ᴴ * (B₂ - B₁) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hEq]
    calc
      ‖(B₂ᴴ - B₁ᴴ) * B₂ + B₁ᴴ * (B₂ - B₁)‖
        ≤ ‖(B₂ᴴ - B₁ᴴ) * B₂‖ + ‖B₁ᴴ * (B₂ - B₁)‖ := norm_add_le _ _
      _ ≤ ‖B₂ᴴ - B₁ᴴ‖ * ‖B₂‖ + ‖B₁ᴴ‖ * ‖B₂ - B₁‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ = δ * ‖B₂‖ + ‖B₁‖ * δ := by
          rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose,
            Matrix.l2_opNorm_conjTranspose, norm_sub_rev B₂ B₁]
      _ ≤ δ * 1 + 1 * δ := add_le_add (mul_le_mul_of_nonneg_left hB₂ hδ0)
          (mul_le_mul_of_nonneg_right hB₁ hδ0)
      _ = 2 * δ := by ring
  have hS_L : ‖matSqrt (posSemidef_one_sub_mul_conjTranspose_self hB₁) -
      matSqrt (posSemidef_one_sub_mul_conjTranspose_self hB₂)‖ ≤ Real.sqrt (2 * δ) :=
    (l2_opNorm_matSqrt_sub_le _ _).trans (Real.sqrt_le_sqrt hL_diff)
  have hS_R : ‖matSqrt (posSemidef_one_sub_conjTranspose_mul_self hB₁) -
      matSqrt (posSemidef_one_sub_conjTranspose_mul_self hB₂)‖ ≤ Real.sqrt (2 * δ) :=
    (l2_opNorm_matSqrt_sub_le _ _).trans (Real.sqrt_le_sqrt hR_diff)
  have hdiff_eq : halmosDilation hB₁ - halmosDilation hB₂ =
      Matrix.of (fun (a, i) (b, j) ↦
        match a, b with
        | false, false => (B₁ - B₂) i j
        | false, true  => (matSqrt (posSemidef_one_sub_mul_conjTranspose_self hB₁) -
            matSqrt (posSemidef_one_sub_mul_conjTranspose_self hB₂)) i j
        | true,  false => (matSqrt (posSemidef_one_sub_conjTranspose_mul_self hB₁) -
            matSqrt (posSemidef_one_sub_conjTranspose_mul_self hB₂)) i j
        | true,  true  => (-(B₁ᴴ - B₂ᴴ)) i j) := by
    ext ⟨a, i⟩ ⟨b, j⟩; cases a <;> cases b <;> simp [halmosDilation, sub_eq_add_neg, add_comm]
  have hblock := l2_opNorm_block2_le (B₁ - B₂)
    (matSqrt (posSemidef_one_sub_mul_conjTranspose_self hB₁) -
      matSqrt (posSemidef_one_sub_mul_conjTranspose_self hB₂))
    (matSqrt (posSemidef_one_sub_conjTranspose_mul_self hB₁) -
      matSqrt (posSemidef_one_sub_conjTranspose_mul_self hB₂))
    (-(B₁ᴴ - B₂ᴴ))
  rw [← hdiff_eq] at hblock
  have hdiag_norm : ‖-(B₁ᴴ - B₂ᴴ)‖ = δ := by
    rw [norm_neg, ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
  have hδ_le : δ ≤ Real.sqrt 2 * Real.sqrt δ := by
    calc
      δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt hδ0).symm
      _ ≤ Real.sqrt 2 * Real.sqrt δ :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hδ2) (Real.sqrt_nonneg _)
  have h2δ : Real.sqrt (2 * δ) = Real.sqrt 2 * Real.sqrt δ := Real.sqrt_mul (by positivity) δ
  calc
    ‖halmosDilation hB₁ - halmosDilation hB₂‖
      ≤ max δ δ + max (Real.sqrt (2 * δ)) (Real.sqrt (2 * δ)) := by
          refine hblock.trans (add_le_add ?_ (max_le (le_max_of_le_left hS_L)
            (le_max_of_le_right hS_R)))
          rw [hdiag_norm]
    _ = δ + Real.sqrt (2 * δ) := by simp
    _ ≤ Real.sqrt 2 * Real.sqrt δ + Real.sqrt 2 * Real.sqrt δ := by rw [h2δ]; linarith
    _ = 2 * Real.sqrt 2 * Real.sqrt δ := by ring

end MatrixSqrtAndHalmos

end Papers.arxiv_2412_18309
