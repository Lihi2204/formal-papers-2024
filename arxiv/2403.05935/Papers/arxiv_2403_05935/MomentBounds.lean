module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruhui Jin, Qin Li, Anjali Nair, Samuel
   Stechmann, "Unique reconstruction for discretized inverse problems: a random sketching
   approach via subsampling", arXiv:2403.05935 (v1), https://arxiv.org/abs/2403.05935, DOI:
   https://doi.org/10.1088/1361-6420/adc14e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.SubsamplingWithoutReplacement
public import Papers.arxiv_2403_05935.Conditioning

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Polynomial Moment Bounds for the Subsampled Off-Diagonal Gram Matrix

Formalizes Lemma 5 (`\label{moment bound}`, Equation `(21)`, Section 3.2
`\label{proof: moment bound}`) of Jin, Li, Nair, and Stechmann (`arXiv:2403.05935v1`):
- `subsampledOffDiagGram_opNorm_moment_le_inj_sharp`: sharp polynomial spectral moment bound
  with constant `6 \sqrt{2} \sqrt{\max(2 \log m, p/2)}`.
- `subsampledOffDiagGram_opNorm_moment_le_inj`: Lemma 5 (`\label{moment bound}`, Equation `(21)`)
  with constant `12 \sqrt{\max(\log m, p/2)}`.
-/

public section

open scoped InnerProductSpace Matrix ComplexOrder Matrix.Norms.L2Operator ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2403_05935

section MomentBounds

private lemma l2_opNorm_eq_toEuclideanCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  rfl

/-- Minkowski `L^p` triangle inequality for two nonnegative functions under
`uniformInjSampleMeasure m k`. -/
private lemma rpow_integral_add_le_inj {m k : ℕ} (hmk : m ≤ k)
    (f g : {ω : Fin m → Fin k // Function.Injective ω} → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, (f ω + g ω) ^ p ∂uniformInjSampleMeasure m k) ^ (1 / p) ≤
      (∫ ω, f ω ^ p ∂uniformInjSampleMeasure m k) ^ (1 / p) +
        (∫ ω, g ω ^ p ∂uniformInjSampleMeasure m k) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hdesc_pos : 0 < Nat.descFactorial k m := Nat.descFactorial_pos.mpr hmk
  let w : ℝ := ((Nat.descFactorial k m : ℝ))⁻¹
  have hw_nn : 0 ≤ w := by positivity
  have hconv : ∀ h : {ω : Fin m → Fin k // Function.Injective ω} → ℝ, (∀ ω, 0 ≤ h ω) →
      (∫ ω, h ω ^ p ∂uniformInjSampleMeasure m k) ^ (1 / p) =
        (∑ ω : {ω : Fin m → Fin k // Function.Injective ω}, |w ^ (1 / p) * h ω| ^ p) ^ (1 / p) := by
    intro h hh
    rw [integral_uniformInjSampleMeasure]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hw_nn _) (hh ω)),
      Real.mul_rpow (Real.rpow_nonneg hw_nn _) (hh ω),
      ← Real.rpow_mul hw_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hlp := Real.Lp_add_le
    (s := (Finset.univ : Finset {ω : Fin m → Fin k // Function.Injective ω}))
    (f := fun ω ↦ w ^ (1 / p) * f ω) (g := fun ω ↦ w ^ (1 / p) * g ω) hp
  simp_rw [← mul_add] at hlp
  rw [hconv (fun ω ↦ f ω + g ω) (fun ω ↦ add_nonneg (hf ω) (hg ω)), hconv f hf, hconv g hg]
  exact hlp

private lemma opNorm_submatrix_le_of_injective {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₂) (Fin n₂) ℝ) {f : Fin m₁ → Fin m₂} (hf : Function.Injective f)
    {g : Fin n₁ → Fin n₂} (hg : Function.Injective g) :
    ‖(A.submatrix f g).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let y : EuclideanSpace ℝ (Fin n₂) :=
    WithLp.toLp 2 (fun j : Fin n₂ ↦ if hj : ∃ k : Fin n₁, g k = j then x.ofLp hj.choose else 0)
  have hy_norm : ‖y‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, y]
    have hsum_img : (∑ j : Fin n₂,
        (if hj : ∃ k : Fin n₁, g k = j then x.ofLp hj.choose else 0) ^ 2) =
        ∑ j ∈ Finset.univ.image g,
          (if hj : ∃ k : Fin n₁, g k = j then x.ofLp hj.choose else 0) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      have hno : ¬ ∃ k : Fin n₁, g k = j := by
        rintro ⟨k, rfl⟩
        exact hj_not (Finset.mem_image_of_mem g (Finset.mem_univ k))
      simp [hno]
    rw [hsum_img, Finset.sum_image (fun a _ b _ hab ↦ hg hab)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h_ex
    · exact congrArg (fun idx ↦ x.ofLp idx ^ 2) (hg h_ex.choose_spec)
    · exact absurd ⟨k, rfl⟩ h_ex
  have hsub_le : ‖(A.submatrix f g).toEuclideanLin x‖ ≤ ‖A.toEuclideanLin y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply]
    have hrow : ∀ i : Fin m₁,
        (∑ k : Fin n₁, A (f i) (g k) * x.ofLp k) = ∑ j : Fin n₂, A (f i) j * y.ofLp j := by
      intro i
      have himg : (∑ j : Fin n₂, A (f i) j * y.ofLp j) =
          ∑ j ∈ Finset.univ.image g, A (f i) j * y.ofLp j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
        have hno : ¬ ∃ k : Fin n₁, g k = j := by
          rintro ⟨k, rfl⟩
          exact hj_not (Finset.mem_image_of_mem g (Finset.mem_univ k))
        simp [y, hno]
      rw [himg, Finset.sum_image (fun a _ b _ hab ↦ hg hab)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [y]
      split_ifs with h_ex
      · exact congrArg (fun idx ↦ A (f i) (g k) * x.ofLp idx) (hg h_ex.choose_spec.symm)
      · exact absurd ⟨k, rfl⟩ h_ex
    simp_rw [hrow]
    calc ∑ i : Fin m₁, (∑ j : Fin n₂, A (f i) j * y.ofLp j) ^ 2
        = ∑ i ∈ Finset.univ.image f, (∑ j : Fin n₂, A i j * y.ofLp j) ^ 2 := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
      _ ≤ ∑ i : Fin m₂, (∑ j : Fin n₂, A i j * y.ofLp j) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  calc ‖(A.submatrix f g).toEuclideanLin x‖
      ≤ ‖A.toEuclideanLin y‖ := hsub_le
    _ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖ :=
        ContinuousLinearMap.le_opNorm A.toEuclideanLin.toContinuousLinearMap y
    _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ := by rw [hy_norm]

private lemma exists_diag_eq_eigenvalue_diag {n : ℕ} (d : Fin n → ℝ)
    (i : Fin n) :
    ∃ k : Fin n, (Matrix.isHermitian_diagonal d).eigenvalues i = d k := by
  let hD := Matrix.isHermitian_diagonal d
  have hv := hD.mulVec_eigenvectorBasis i
  have hne : (hD.eigenvectorBasis i).ofLp ≠ 0 := by
    intro h0
    have hn := hD.eigenvectorBasis.norm_eq_one i
    rw [show hD.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  refine ⟨k, ?_⟩
  have hrow := congrFun hv k
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hrow
  exact mul_right_cancel₀ hk hrow.symm

private lemma offDiagGramMatrix_opNorm_le {N : ℕ} [NeZero N]
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef)
    (hdiag : ∀ i : Fin N, 0 < H i i) :
    ‖(offDiagGramMatrix H).toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖H.toEuclideanLin.toContinuousLinearMap‖ := by
  let M : Matrix (Fin N) (Fin N) ℝ := offDiagGramMatrix H
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (Matrix.diag H)
  have hM_herm : M.IsHermitian := offDiagGramMatrix_isHermitian hH.1
  have hD_herm : D.IsHermitian := Matrix.isHermitian_diagonal (Matrix.diag H)
  have hD_psd : D.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ (hdiag i).le
  have hH_norm_eq : ‖H.toEuclideanLin.toContinuousLinearMap‖ = hH.1.maxEigenvalue := by
    rw [← l2_opNorm_eq_toEuclideanCLM, hH.l2_opNorm_eq_maxEigenvalue]
  have hD_max_le : hD_herm.maxEigenvalue ≤ ‖H.toEuclideanLin.toContinuousLinearMap‖ := by
    rw [hD_herm.maxEigenvalue_eq_sSup_range]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := exists_diag_eq_eigenvalue_diag (Matrix.diag H) i
    rw [hk, Matrix.diag_apply]
    let ek : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single k (1 : ℝ))
    have hek : ‖ek‖ = 1 := by simp [ek, PiLp.norm_single]
    have h1 := PiLp.norm_apply_le (H.toEuclideanLin ek) k
    have h2 : (H.toEuclideanLin ek) k = H k k := by simp [ek, Matrix.toLpLin_apply]
    rw [h2, Real.norm_of_nonneg (hdiag k).le] at h1
    calc H k k ≤ ‖H.toEuclideanLin ek‖ := h1
      _ ≤ ‖H.toEuclideanLin.toContinuousLinearMap‖ * ‖ek‖ :=
          ContinuousLinearMap.le_opNorm H.toEuclideanLin.toContinuousLinearMap ek
      _ = ‖H.toEuclideanLin.toContinuousLinearMap‖ := by rw [hek, mul_one]
  have hM_max_le : hM_herm.maxEigenvalue ≤ hH.1.maxEigenvalue := by
    have hadd := hH.1.neg.le_minEigenvalue_add hD_herm
    have heq : (hH.1.neg.add hD_herm).minEigenvalue = hM_herm.neg.minEigenvalue := by
      congr 1
      dsimp [M, D]
      rw [offDiagGramMatrix_def]
      abel
    rw [heq, hH.1.minEigenvalue_neg, hM_herm.minEigenvalue_neg] at hadd
    have hD_min_nn : 0 ≤ hD_herm.minEigenvalue :=
      hD_herm.posSemidef_iff_minEigenvalue_nonneg.mp hD_psd
    linarith
  have hM_min_ge : -hH.1.maxEigenvalue ≤ hM_herm.minEigenvalue := by
    have hadd := hH.1.le_minEigenvalue_add hD_herm.neg
    have heq : (hH.1.add hD_herm.neg).minEigenvalue = hM_herm.minEigenvalue := by
      congr 1
      dsimp [M, D]
      rw [offDiagGramMatrix_def]
      abel
    rw [heq, hD_herm.minEigenvalue_neg] at hadd
    have hH_min_nn : 0 ≤ hH.1.minEigenvalue :=
      hH.1.posSemidef_iff_minEigenvalue_nonneg.mp hH
    linarith
  change ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖H.toEuclideanLin.toContinuousLinearMap‖
  rw [← l2_opNorm_eq_toEuclideanCLM, hM_herm.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue,
    hH_norm_eq, max_le_iff, abs_le, abs_le]
  have hmin_le_max : hM_herm.minEigenvalue ≤ hM_herm.maxEigenvalue :=
    hM_herm.minEigenvalue_le_maxEigenvalue
  exact ⟨⟨hM_min_ge, hmin_le_max.trans hM_max_le⟩,
    ⟨hM_min_ge.trans hmin_le_max, hM_max_le⟩⟩

private lemma sqrt_two_mul_sqrt_max_le {m : ℕ} (hm1 : 1 ≤ m) {p : ℝ} (hp : 1 ≤ p) :
    Real.sqrt 2 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) ≤
      2 * Real.sqrt (max (Real.log (m : ℝ)) (p / 2)) := by
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
  have hmax_le : 2 * max (2 * Real.log (m : ℝ)) (p / 2) ≤
      4 * max (Real.log (m : ℝ)) (p / 2) := by
    have h1 : max (2 * Real.log (m : ℝ)) (p / 2) ≤ 2 * max (Real.log (m : ℝ)) (p / 2) := by
      refine max_le ?_ ?_
      · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
      · have hp2 : p / 2 ≤ max (Real.log (m : ℝ)) (p / 2) := le_max_right _ _
        linarith
    linarith
  calc Real.sqrt 2 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2))
      = Real.sqrt (2 * max (2 * Real.log (m : ℝ)) (p / 2)) :=
        (Real.sqrt_mul (by norm_num) _).symm
    _ ≤ Real.sqrt (4 * max (Real.log (m : ℝ)) (p / 2)) := Real.sqrt_le_sqrt hmax_le
    _ = 2 * Real.sqrt (max (Real.log (m : ℝ)) (p / 2)) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2),
          Real.sqrt_sq (by norm_num)]

/-- Sharp polynomial spectral moment bound for the subsampled off-diagonal Gram matrix
`\mathbf{M}^N_s(\omega)` under uniform sampling without replacement (`uniformInjSampleMeasure`):
`\left(\mathbb{E}_{\mathrm{inj}} \|\mathbf{M}^N_s\|_2^p\right)^{1/p} \le \frac{2m}{N}
\|\mathbf{H}^N\|_2 + 6\sqrt{2}\sqrt{\max(2\log m, p/2)} \, \mu \frac{\sqrt{m}}{N}
\|\mathbf{H}^N\|_F`. -/
theorem subsampledOffDiagGram_opNorm_moment_le_inj_sharp {N m : ℕ} [NeZero N] [NeZero m]
    (hmN : m ≤ N) {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef) (hEven : Even N)
    (hdiag : ∀ i : Fin N, 0 < H i i) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ∂uniformInjSampleMeasure m N) ^ (1 / p) ≤
      2 * (m : ℝ) / (N : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖ +
        6 * Real.sqrt 2 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) *
          coherenceParam H * (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1p_nn : 0 ≤ 1 / p := one_div_nonneg.mpr hp_pos.le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hN_ge2 : 2 ≤ N := by
    obtain ⟨k, rfl⟩ := hEven
    have : k ≠ 0 := by intro hk; subst hk; exact NeZero.ne 0 rfl
    omega
  have hF : 0 < frobeniusNorm H := frobeniusNorm_pos_of_diag_pos hdiag
  have hmu_nn : 0 ≤ coherenceParam H := coherenceParam_nonneg hN_ge2 H
  have hrew_all :
      (∫ ω, ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂uniformInjSampleMeasure m N) =
      ∫ ω, ‖(Matrix.coordSelector ω.1 * offDiagGramMatrix H *
        (Matrix.coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂uniformInjSampleMeasure m N := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [subsampledOffDiagGram_eq_subsampled_of_injective H ω.2]
  rw [hrew_all]
  by_cases hm1 : m = 1
  · subst hm1
    have hzero : ∀ ω : {ω : Fin 1 → Fin N // Function.Injective ω},
        ‖(Matrix.coordSelector ω.1 * offDiagGramMatrix H *
          (Matrix.coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p = 0 := by
      intro ω
      have hmat0 : Matrix.coordSelector ω.1 * offDiagGramMatrix H *
          (Matrix.coordSelector ω.1)ᵀ = 0 := by
        ext i j
        fin_cases i
        fin_cases j
        rw [Matrix.coordSelector_mul_mul_transpose_apply, offDiagGramMatrix_diag,
          Matrix.zero_apply]
      rw [hmat0]
      simp [Real.zero_rpow hp_pos.ne']
    simp_rw [hzero]
    rw [integral_zero, Real.zero_rpow (one_div_ne_zero hp_pos.ne')]
    positivity
  have hm_ge2 : 2 ≤ m := by omega
  have hM_herm : (offDiagGramMatrix H).IsHermitian := offDiagGramMatrix_isHermitian hH.1
  obtain ⟨f, g, hdec_sup⟩ :=
    Matrix.exists_submatrix_hollow_subsampling_moment_le_inj
      hN_ge2 hEven hm_ge2 hmN hM_herm (offDiagGramMatrix_diag H) hp
  have hf : Function.Injective f := f.injective
  have hg : Function.Injective g := g.injective
  let filtIdx : Finset (Fin (m - 1)) := (Finset.univ : Finset (Fin (m - 1))).filter
    fun idx ↦ idx.1 + 1 ≤ N / 2 ∧ m - (idx.1 + 1) ≤ N / 2
  have hfilt_ne : filtIdx.Nonempty := ⟨⟨m / 2 - 1, by omega⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simp only; obtain ⟨k, rfl⟩ := hEven; omega⟩⟩
  obtain ⟨idx, hidx_mem, hidx_eq⟩ := Finset.exists_mem_eq_sup' hfilt_ne fun idx : Fin (m - 1) ↦
    let m₁ := idx.1 + 1
    let m₂ := m - m₁
    (∫ pω : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁} ×
        {ω₂ : Fin m₂ → Fin (N / 2) // Function.Injective ω₂},
      ‖(Matrix.coordSelector pω.1.1 * ((offDiagGramMatrix H).submatrix f g) *
        (Matrix.coordSelector pω.2.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ∂((uniformInjSampleMeasure m₁ (N / 2)).prod
        (uniformInjSampleMeasure m₂ (N / 2)))) ^ (1 / p)
  have hidx_bounds := (Finset.mem_filter.mp hidx_mem).2
  let m₁ : ℕ := idx.1 + 1
  let m₂ : ℕ := m - m₁
  have hm₁ : 1 ≤ m₁ := by dsimp [m₁]; omega
  have hm₂ : 1 ≤ m₂ := by have := idx.2; dsimp [m₂, m₁]; omega
  have hm_sum : m₁ + m₂ = m := by have := idx.2; dsimp [m₂, m₁]; omega
  have hm₁_half : m₁ ≤ N / 2 := hidx_bounds.1
  have hm₂_half : m₂ ≤ N / 2 := hidx_bounds.2
  have hhalf_ne : NeZero (N / 2) := ⟨by omega⟩
  have hm₁_ne : NeZero m₁ := ⟨by omega⟩
  have hm₂_ne : NeZero m₂ := ⟨by omega⟩
  have hhalf_pos : (0 : ℝ) < (N / 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have h2half : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
    obtain ⟨k, rfl⟩ := hEven
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv]; push_cast; ring
  have hm₁_prob := isProbabilityMeasure_uniformInjSampleMeasure hm₁_half
  have hm₂_prob := isProbabilityMeasure_uniformInjSampleMeasure hm₂_half
  let Mhat : Matrix (Fin (N / 2)) (Fin (N / 2)) ℝ := (offDiagGramMatrix H).submatrix f g
  have hdec_root :
      (∫ ω, ‖(Matrix.coordSelector ω.1 * offDiagGramMatrix H *
          (Matrix.coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂uniformInjSampleMeasure m N) ^ (1 / p) ≤
        2 * (∫ ω₁, ∫ ω₂, ‖(Matrix.coordSelector ω₁.1 * Mhat *
            (Matrix.coordSelector ω₂.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂uniformInjSampleMeasure m₂ (N / 2)
          ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) := by
    rw [hidx_eq] at hdec_sup
    have hprod_eq :
        (∫ pω : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁} ×
            {ω₂ : Fin m₂ → Fin (N / 2) // Function.Injective ω₂},
          ‖(Matrix.coordSelector pω.1.1 * Mhat *
            (Matrix.coordSelector pω.2.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂((uniformInjSampleMeasure m₁ (N / 2)).prod
            (uniformInjSampleMeasure m₂ (N / 2)))) =
        ∫ ω₁, ∫ ω₂, ‖(Matrix.coordSelector ω₁.1 * Mhat *
            (Matrix.coordSelector ω₂.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂uniformInjSampleMeasure m₂ (N / 2)
          ∂uniformInjSampleMeasure m₁ (N / 2) :=
      MeasureTheory.integral_prod _ (Integrable.of_finite)
    simpa only [Mhat, m₁, m₂, hprod_eq] using hdec_sup
  have hMhat_entry : ∀ a b : Fin (N / 2),
      |Mhat a b| ≤ coherenceParam H * (frobeniusNorm H / (N : ℝ)) := by
    intro a b
    dsimp [Mhat]
    by_cases hfab : f a = g b
    · rw [hfab, offDiagGramMatrix_diag, abs_zero]
      positivity
    · rw [offDiagGramMatrix_of_ne H hfab]
      exact abs_offDiag_le_coherenceParam hF hfab
  have hinner_col : ∀ ω₁ : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁},
      (∫ ω₂, ‖(Matrix.coordSelector ω₁.1 * Mhat *
          (Matrix.coordSelector ω₂.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂uniformInjSampleMeasure m₂ (N / 2)) ^ (1 / p) ≤
        Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
          ‖(Matrix.coordSelector ω₁.1 * Mhat).toEuclideanLin.toContinuousLinearMap‖ +
        3 * Real.sqrt (max (2 * Real.log (m₂ : ℝ)) (p / 2)) *
          (Matrix.coordSelector ω₁.1 * Mhat).inducedOneTwoNorm := fun ω₁ ↦
    Matrix.column_subsampling_opNorm_moment_le_inj hm₂_half (Matrix.coordSelector ω₁.1 * Mhat) hp
  let T₁ : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁} → ℝ := fun ω₁ ↦
    Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
      ‖(Matrix.coordSelector ω₁.1 * Mhat).toEuclideanLin.toContinuousLinearMap‖
  let T₂ : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁} → ℝ := fun ω₁ ↦
    3 * Real.sqrt (max (2 * Real.log (m₂ : ℝ)) (p / 2)) *
      (Matrix.coordSelector ω₁.1 * Mhat).inducedOneTwoNorm
  have hT₁_nn : ∀ ω₁, 0 ≤ T₁ ω₁ := fun _ ↦ by positivity
  have hT₂_nn : ∀ ω₁, 0 ≤ T₂ ω₁ := fun _ ↦
    mul_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (Matrix.inducedOneTwoNorm_nonneg _)
  have hcond_split :
      (∫ ω₁, ∫ ω₂, ‖(Matrix.coordSelector ω₁.1 * Mhat *
          (Matrix.coordSelector ω₂.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂uniformInjSampleMeasure m₂ (N / 2)
        ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) ≤
        (∫ ω₁, T₁ ω₁ ^ p ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) +
          (∫ ω₁, T₂ ω₁ ^ p ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) := by
    have hpt : ∀ ω₁ : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁},
        (∫ ω₂, ‖(Matrix.coordSelector ω₁.1 * Mhat *
            (Matrix.coordSelector ω₂.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂uniformInjSampleMeasure m₂ (N / 2)) ≤ (T₁ ω₁ + T₂ ω₁) ^ p := fun ω₁ ↦ by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
        (hinner_col ω₁) hp_pos.le
      rw [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
      exact hpow
    have hint_le : (∫ ω₁, ∫ ω₂, ‖(Matrix.coordSelector ω₁.1 * Mhat *
          (Matrix.coordSelector ω₂.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂uniformInjSampleMeasure m₂ (N / 2)
        ∂uniformInjSampleMeasure m₁ (N / 2)) ≤
        ∫ ω₁, (T₁ ω₁ + T₂ ω₁) ^ p ∂uniformInjSampleMeasure m₁ (N / 2) := by
      rw [integral_uniformInjSampleMeasure, integral_uniformInjSampleMeasure]
      gcongr with ω₁ _
      exact hpt ω₁
    calc (∫ ω₁, ∫ ω₂, ‖(Matrix.coordSelector ω₁.1 * Mhat *
            (Matrix.coordSelector ω₂.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂uniformInjSampleMeasure m₂ (N / 2)
          ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p)
        ≤ (∫ ω₁, (T₁ ω₁ + T₂ ω₁) ^ p ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity)
            hint_le h1p_nn
      _ ≤ (∫ ω₁, T₁ ω₁ ^ p ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) +
            (∫ ω₁, T₂ ω₁ ^ p ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) :=
          rpow_integral_add_le_inj hm₁_half T₁ T₂ hT₁_nn hT₂_nn hp
  have hMhatT_12 : Mhatᵀ.inducedOneTwoNorm ≤
      Real.sqrt ((N / 2 : ℕ) : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ))) := by
    simpa [Fintype.card_fin] using
      Matrix.inducedOneTwoNorm_le_of_entry_le Mhatᵀ
        (by positivity : 0 ≤ coherenceParam H * (frobeniusNorm H / (N : ℝ)))
        (fun i j ↦ by simpa [Real.norm_eq_abs] using hMhat_entry j i)
  have htermI :
      (∫ ω₁, T₁ ω₁ ^ p ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) ≤
        Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
          (Real.sqrt (((m₁ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
            ‖Mhat.toEuclideanLin.toContinuousLinearMap‖ +
          3 * Real.sqrt (max (2 * Real.log (m₁ : ℝ)) (p / 2)) *
            (Real.sqrt ((N / 2 : ℕ) : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ))))) := by
    let c₁ : ℝ := Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ))
    have hc₁_nn : 0 ≤ c₁ := Real.sqrt_nonneg _
    have hpull :
        (∫ ω₁, T₁ ω₁ ^ p ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) =
          c₁ * (∫ ω₁, ‖(Matrix.coordSelector ω₁.1 * Mhat).toEuclideanLin.toContinuousLinearMap‖ ^ p
            ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) := by
      have hfn : (fun ω₁ ↦ T₁ ω₁ ^ p) = fun ω₁ ↦
          c₁ ^ p *
            ‖(Matrix.coordSelector ω₁.1 * Mhat).toEuclideanLin.toContinuousLinearMap‖ ^ p := by
        ext ω₁
        exact Real.mul_rpow hc₁_nn (norm_nonneg _)
      rw [hfn, integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hc₁_nn p)
        (integral_nonneg fun _ ↦ by positivity), ← Real.rpow_mul hc₁_nn,
        mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    rw [hpull]
    refine mul_le_mul_of_nonneg_left ?_ hc₁_nn
    exact (Matrix.row_subsampling_opNorm_moment_le_inj hm₁_half Mhat hp).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hMhatT_12 (by positivity)) _)
  have htermII :
      (∫ ω₁, T₂ ω₁ ^ p ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) ≤
        3 * Real.sqrt (max (2 * Real.log (m₂ : ℝ)) (p / 2)) *
          (Real.sqrt (m₁ : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ)))) := by
    let C₂ : ℝ := 3 * Real.sqrt (max (2 * Real.log (m₂ : ℝ)) (p / 2)) *
      (Real.sqrt (m₁ : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ))))
    have hC₂_nn : 0 ≤ C₂ := by positivity
    have hpt2 : ∀ ω₁ : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁}, T₂ ω₁ ≤ C₂ :=
      fun ω₁ ↦ by
        dsimp [T₂, C₂]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h12 := Matrix.inducedOneTwoNorm_le_of_entry_le (Matrix.coordSelector ω₁.1 * Mhat)
          (by positivity : 0 ≤ coherenceParam H * (frobeniusNorm H / (N : ℝ)))
          (fun i j ↦ by
            rw [Matrix.coordSelector_mul_apply, Real.norm_eq_abs]
            exact hMhat_entry (ω₁.1 i) j)
        simpa [Fintype.card_fin] using h12
    have hhint : (∫ ω₁, T₂ ω₁ ^ p ∂uniformInjSampleMeasure m₁ (N / 2)) ≤
        ∫ _ω₁ : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁}, C₂ ^ p
          ∂uniformInjSampleMeasure m₁ (N / 2) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun ω₁ ↦ Real.rpow_nonneg (hT₂_nn ω₁) p)
        (.of_finite) (ae_of_all _ fun ω₁ ↦ Real.rpow_le_rpow (hT₂_nn ω₁) (hpt2 ω₁) hp_pos.le)
    calc (∫ ω₁, T₂ ω₁ ^ p ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p)
        ≤ (∫ _ω₁ : {ω₁ : Fin m₁ → Fin (N / 2) // Function.Injective ω₁}, C₂ ^ p
            ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (hT₂_nn _) p) hhint h1p_nn
      _ = (C₂ ^ p) ^ (1 / p) := by simp
      _ = C₂ := by rw [← Real.rpow_mul hC₂_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hMhat_le_H :
      ‖Mhat.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖H.toEuclideanLin.toContinuousLinearMap‖ :=
    (opNorm_submatrix_le_of_injective (offDiagGramMatrix H) hf hg).trans
      (offDiagGramMatrix_opNorm_le hH hdiag)
  have hpart1 :
      Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
        (Real.sqrt (((m₁ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
          ‖Mhat.toEuclideanLin.toContinuousLinearMap‖) ≤
        ((m : ℝ) / (N : ℝ)) * ‖H.toEuclideanLin.toContinuousLinearMap‖ := by
    have hm12_sq : 4 * (m₁ : ℝ) * (m₂ : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hm_cast : (m₁ : ℝ) + (m₂ : ℝ) = (m : ℝ) := by exact_mod_cast hm_sum
      calc 4 * (m₁ : ℝ) * (m₂ : ℝ)
          ≤ 4 * (m₁ : ℝ) * (m₂ : ℝ) + ((m₁ : ℝ) - (m₂ : ℝ)) ^ 2 :=
            le_add_of_nonneg_right (sq_nonneg _)
        _ = ((m₁ : ℝ) + (m₂ : ℝ)) ^ 2 := by ring
        _ = (m : ℝ) ^ 2 := by rw [hm_cast]
    have hprod_le : (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
        (((m₁ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) ≤ ((m : ℝ) / (N : ℝ)) ^ 2 := by
      rw [h2half]
      calc ((m₂ : ℝ) / ((N : ℝ) / 2)) * ((m₁ : ℝ) / ((N : ℝ) / 2))
          = (4 * (m₁ : ℝ) * (m₂ : ℝ)) / (N : ℝ) ^ 2 := by field_simp [hN_pos.ne']; ring
        _ ≤ (m : ℝ) ^ 2 / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right hm12_sq (sq_nonneg _)
        _ = ((m : ℝ) / (N : ℝ)) ^ 2 := by ring
    have hsqrt_prod :
        Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
          Real.sqrt (((m₁ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) ≤ (m : ℝ) / (N : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      calc Real.sqrt ((((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
              (((m₁ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)))
          ≤ Real.sqrt (((m : ℝ) / (N : ℝ)) ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = (m : ℝ) / (N : ℝ) := Real.sqrt_sq (by positivity)
    calc Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
          (Real.sqrt (((m₁ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
            ‖Mhat.toEuclideanLin.toContinuousLinearMap‖)
        = (Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
            Real.sqrt (((m₁ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ))) *
            ‖Mhat.toEuclideanLin.toContinuousLinearMap‖ := by ring
      _ ≤ ((m : ℝ) / (N : ℝ)) * ‖H.toEuclideanLin.toContinuousLinearMap‖ :=
          mul_le_mul hsqrt_prod hMhat_le_H (norm_nonneg _) (by positivity)
  have hlog_mono : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      Real.sqrt (max (2 * Real.log (k : ℝ)) (p / 2)) ≤
        Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) := by
    intro k hk1 hkm
    have hk_log : Real.log (k : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hkm)
    exact Real.sqrt_le_sqrt (max_le_max_right _ (by linarith))
  have hsqrt_sum : Real.sqrt (m₁ : ℝ) + Real.sqrt (m₂ : ℝ) ≤ Real.sqrt 2 * Real.sqrt (m : ℝ) := by
    have hm_cast : (m₁ : ℝ) + (m₂ : ℝ) = (m : ℝ) := by exact_mod_cast hm_sum
    have hsq : (Real.sqrt (m₁ : ℝ) + Real.sqrt (m₂ : ℝ)) ^ 2 ≤
        (Real.sqrt 2 * Real.sqrt (m : ℝ)) ^ 2 := by
      have h1 : Real.sqrt (m₁ : ℝ) ^ 2 = (m₁ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m₁)
      have h2 : Real.sqrt (m₂ : ℝ) ^ 2 = (m₂ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m₂)
      have h3 : (Real.sqrt 2 * Real.sqrt (m : ℝ)) ^ 2 = 2 * (m : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg m)]
      calc (Real.sqrt (m₁ : ℝ) + Real.sqrt (m₂ : ℝ)) ^ 2
          ≤ (Real.sqrt (m₁ : ℝ) + Real.sqrt (m₂ : ℝ)) ^ 2 +
              (Real.sqrt (m₁ : ℝ) - Real.sqrt (m₂ : ℝ)) ^ 2 :=
            le_add_of_nonneg_right (sq_nonneg _)
        _ = 2 * (Real.sqrt (m₁ : ℝ) ^ 2 + Real.sqrt (m₂ : ℝ) ^ 2) := by ring
        _ = 2 * ((m₁ : ℝ) + (m₂ : ℝ)) := by rw [h1, h2]
        _ = (Real.sqrt 2 * Real.sqrt (m : ℝ)) ^ 2 := by rw [hm_cast, h3]
    exact le_of_sq_le_sq hsq (by positivity)
  have hcancel_half :
      Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) * Real.sqrt ((N / 2 : ℕ) : ℝ) =
        Real.sqrt (m₂ : ℝ) := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hhalf_pos.ne']
  have hpart2 :
      Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
        (3 * Real.sqrt (max (2 * Real.log (m₁ : ℝ)) (p / 2)) *
          (Real.sqrt ((N / 2 : ℕ) : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ))))) +
      3 * Real.sqrt (max (2 * Real.log (m₂ : ℝ)) (p / 2)) *
        (Real.sqrt (m₁ : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ)))) ≤
      3 * Real.sqrt 2 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) * coherenceParam H *
        (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H := by
    have hlog1 := hlog_mono m₁ hm₁ (by omega)
    have hlog2 := hlog_mono m₂ hm₂ (by omega)
    have hcommon_nn : 0 ≤ coherenceParam H * (frobeniusNorm H / (N : ℝ)) := by positivity
    have h1_le :
        Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
          (3 * Real.sqrt (max (2 * Real.log (m₁ : ℝ)) (p / 2)) *
            (Real.sqrt ((N / 2 : ℕ) : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ))))) ≤
        3 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) *
          (coherenceParam H * (frobeniusNorm H / (N : ℝ))) * Real.sqrt (m₂ : ℝ) := by
      calc Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
            (3 * Real.sqrt (max (2 * Real.log (m₁ : ℝ)) (p / 2)) *
              (Real.sqrt ((N / 2 : ℕ) : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ)))))
          = (3 * Real.sqrt (max (2 * Real.log (m₁ : ℝ)) (p / 2)) *
              (coherenceParam H * (frobeniusNorm H / (N : ℝ)))) *
              (Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
                Real.sqrt ((N / 2 : ℕ) : ℝ)) := by ring
        _ = (3 * Real.sqrt (max (2 * Real.log (m₁ : ℝ)) (p / 2)) *
              (coherenceParam H * (frobeniusNorm H / (N : ℝ)))) * Real.sqrt (m₂ : ℝ) := by
              rw [hcancel_half]
        _ ≤ (3 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) *
              (coherenceParam H * (frobeniusNorm H / (N : ℝ)))) * Real.sqrt (m₂ : ℝ) := by
              gcongr
    have h2_le :
        3 * Real.sqrt (max (2 * Real.log (m₂ : ℝ)) (p / 2)) *
          (Real.sqrt (m₁ : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ)))) ≤
        3 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) *
          (coherenceParam H * (frobeniusNorm H / (N : ℝ))) * Real.sqrt (m₁ : ℝ) := by
      calc 3 * Real.sqrt (max (2 * Real.log (m₂ : ℝ)) (p / 2)) *
            (Real.sqrt (m₁ : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ))))
          = (3 * Real.sqrt (max (2 * Real.log (m₂ : ℝ)) (p / 2)) *
              (coherenceParam H * (frobeniusNorm H / (N : ℝ)))) * Real.sqrt (m₁ : ℝ) := by ring
        _ ≤ (3 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) *
              (coherenceParam H * (frobeniusNorm H / (N : ℝ)))) * Real.sqrt (m₁ : ℝ) := by
              gcongr
    calc Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
          (3 * Real.sqrt (max (2 * Real.log (m₁ : ℝ)) (p / 2)) *
            (Real.sqrt ((N / 2 : ℕ) : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ))))) +
        3 * Real.sqrt (max (2 * Real.log (m₂ : ℝ)) (p / 2)) *
          (Real.sqrt (m₁ : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ))))
        ≤ 3 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) *
            (coherenceParam H * (frobeniusNorm H / (N : ℝ))) *
            (Real.sqrt (m₁ : ℝ) + Real.sqrt (m₂ : ℝ)) := by linarith
      _ ≤ 3 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) *
            (coherenceParam H * (frobeniusNorm H / (N : ℝ))) *
            (Real.sqrt 2 * Real.sqrt (m : ℝ)) := by gcongr
      _ = 3 * Real.sqrt 2 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) *
            coherenceParam H * (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H := by ring
  have hinner_tot :
      (∫ ω₁, ∫ ω₂, ‖(Matrix.coordSelector ω₁.1 * Mhat *
          (Matrix.coordSelector ω₂.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂uniformInjSampleMeasure m₂ (N / 2)
        ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) ≤
      ((m : ℝ) / (N : ℝ)) * ‖H.toEuclideanLin.toContinuousLinearMap‖ +
        3 * Real.sqrt 2 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) * coherenceParam H *
          (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H := by
    calc (∫ ω₁, ∫ ω₂, ‖(Matrix.coordSelector ω₁.1 * Mhat *
            (Matrix.coordSelector ω₂.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂uniformInjSampleMeasure m₂ (N / 2)
          ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p)
        ≤ (∫ ω₁, T₁ ω₁ ^ p ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) +
            (∫ ω₁, T₂ ω₁ ^ p ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) := hcond_split
      _ ≤ Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
            (Real.sqrt (((m₁ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
              ‖Mhat.toEuclideanLin.toContinuousLinearMap‖ +
            3 * Real.sqrt (max (2 * Real.log (m₁ : ℝ)) (p / 2)) *
              (Real.sqrt ((N / 2 : ℕ) : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ))))) +
          3 * Real.sqrt (max (2 * Real.log (m₂ : ℝ)) (p / 2)) *
            (Real.sqrt (m₁ : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ)))) :=
          add_le_add htermI htermII
      _ = Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
            (Real.sqrt (((m₁ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
              ‖Mhat.toEuclideanLin.toContinuousLinearMap‖) +
          (Real.sqrt (((m₂ : ℕ) : ℝ) / ((N / 2 : ℕ) : ℝ)) *
            (3 * Real.sqrt (max (2 * Real.log (m₁ : ℝ)) (p / 2)) *
              (Real.sqrt ((N / 2 : ℕ) : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ))))) +
          3 * Real.sqrt (max (2 * Real.log (m₂ : ℝ)) (p / 2)) *
            (Real.sqrt (m₁ : ℝ) * (coherenceParam H * (frobeniusNorm H / (N : ℝ))))) := by ring
      _ ≤ ((m : ℝ) / (N : ℝ)) * ‖H.toEuclideanLin.toContinuousLinearMap‖ +
            3 * Real.sqrt 2 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) * coherenceParam H *
              (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H :=
          add_le_add hpart1 hpart2
  calc (∫ ω, ‖(Matrix.coordSelector ω.1 * offDiagGramMatrix H *
          (Matrix.coordSelector ω.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
        ∂uniformInjSampleMeasure m N) ^ (1 / p)
      ≤ 2 * (∫ ω₁, ∫ ω₂, ‖(Matrix.coordSelector ω₁.1 * Mhat *
            (Matrix.coordSelector ω₂.1)ᵀ).toEuclideanLin.toContinuousLinearMap‖ ^ p
          ∂uniformInjSampleMeasure m₂ (N / 2)
          ∂uniformInjSampleMeasure m₁ (N / 2)) ^ (1 / p) := hdec_root
    _ ≤ 2 * (((m : ℝ) / (N : ℝ)) * ‖H.toEuclideanLin.toContinuousLinearMap‖ +
          3 * Real.sqrt 2 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) * coherenceParam H *
            (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H) :=
        mul_le_mul_of_nonneg_left hinner_tot (by norm_num)
    _ = 2 * (m : ℝ) / (N : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖ +
          6 * Real.sqrt 2 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) *
            coherenceParam H * (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H := by ring

/-- **Lemma 5 (`\label{moment bound}`, Equation `(21)`, Section 3.2
`\label{proof: moment bound}`)**: under uniform sampling without replacement
(`uniformInjSampleMeasure`), for `p \ge 1`,
`\left(\mathbb{E}_{\mathrm{inj}} \|\mathbf{M}^N_s\|_2^p\right)^{1/p} \le \frac{2m}{N}
\|\mathbf{H}^N\|_2 + 12\sqrt{\max(\log m, p/2)} \, \mu \frac{\sqrt{m}}{N} \|\mathbf{H}^N\|_F`. -/
theorem subsampledOffDiagGram_opNorm_moment_le_inj {N m : ℕ} [NeZero N] [NeZero m]
    (hmN : m ≤ N) {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.PosSemidef) (hEven : Even N)
    (hdiag : ∀ i : Fin N, 0 < H i i) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, ‖(subsampledOffDiagGram H ω.1).toEuclideanLin.toContinuousLinearMap‖ ^ p
      ∂uniformInjSampleMeasure m N) ^ (1 / p) ≤
      2 * (m : ℝ) / (N : ℝ) * ‖H.toEuclideanLin.toContinuousLinearMap‖ +
        12 * Real.sqrt (max (Real.log (m : ℝ)) (p / 2)) *
          coherenceParam H * (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hN2 : 2 ≤ N := by
    obtain ⟨k, rfl⟩ := hEven
    have : k ≠ 0 := by intro hk; subst hk; exact NeZero.ne 0 rfl
    omega
  have hmu_nn : 0 ≤ coherenceParam H := coherenceParam_nonneg hN2 H
  have hF_nn : 0 ≤ frobeniusNorm H := frobeniusNorm_nonneg H
  have hsharp := subsampledOffDiagGram_opNorm_moment_le_inj_sharp hmN hH hEven hdiag hp
  have hconst := sqrt_two_mul_sqrt_max_le hm1 hp
  have hterm :
      6 * Real.sqrt 2 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) *
        coherenceParam H * (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H ≤
      12 * Real.sqrt (max (Real.log (m : ℝ)) (p / 2)) *
        coherenceParam H * (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H := by
    calc 6 * Real.sqrt 2 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2)) *
          coherenceParam H * (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H
        = 6 * (Real.sqrt 2 * Real.sqrt (max (2 * Real.log (m : ℝ)) (p / 2))) *
            (coherenceParam H * (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H) := by ring
      _ ≤ 6 * (2 * Real.sqrt (max (Real.log (m : ℝ)) (p / 2))) *
            (coherenceParam H * (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H) := by
          gcongr
      _ = 12 * Real.sqrt (max (Real.log (m : ℝ)) (p / 2)) *
            coherenceParam H * (Real.sqrt (m : ℝ) / (N : ℝ)) * frobeniusNorm H := by ring
  linarith

end MomentBounds

end Papers.arxiv_2403_05935
