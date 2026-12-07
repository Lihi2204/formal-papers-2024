module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v2,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2408_15015.SpectralRateBase
public import Papers.arxiv_2408_15015.SpectralRateLocal

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# OAM Jacobian Spectral Bounds and Asymptotic Exponential Convergence Rate

Completes Section V-C for OAM (`main.tex` lines 591–625, 1228–1275):
1. `spectrum_namMMatrix_hamming_mem_Ioc`: Hamming specialization of $0 < \lambda_i \le 1$
   (`main.tex` line 598).
2. `one_sub_similarity_namMMatrix_symm_posSemidef` and `oamImplicitJacobian_symm_spectrum`:
   symmetric congruence factorization $Q^{-1/2} J^* Q^{1/2} = R (I + R \Gamma^* R)^{-1} R$
   showing $0 \le \theta_i \le \theta_{\max} < 1$ (and $0 < \theta_{\max}$ when $|X| \ge 2$).
3. `th_EXPConvergenceBase_c2` and `th_EXPConvergenceBase` (`\label{th: EXPConvergenceBase}`,
   `main.tex` lines 609–619) for $\gamma \in (\theta_{\max}, 1)$ under $C^2$ and sharp endpoint
   $\gamma \in [\theta_{\max}, 1)$ under $C^3$.
4. `not_qsqrt_mul_namMMatrix_symm`: similarity-order counterexample for `main.tex` line 1236
   (`\label{proof: loweboundEigM}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ContDiff ENNReal Matrix MatrixOrder NNReal Topology

section DotProductNonneg
variable {X : Type*} [Fintype X]
private lemma dotProduct_self_nonneg (v : X → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
end DotProductNonneg

section OAMConvergenceRate
variable {X : Type*} [Fintype X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- For Hamming distortion and $s_D > 0$, every complex eigenvalue of $M^*$ is real and lies in
$(0, 1]$ (`main.tex` lines 591–603). -/
theorem spectrum_namMMatrix_hamming_mem_Ioc
    {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) {s_D s_P : ℝ} (hsD : 0 < s_D) (hsP : 0 ≤ s_P)
    {p_X hstar : PMF X} (hp : ∀ x, p_X x ≠ 0) (hhstar : ∀ y, hstar y ≠ 0)
    (hfp : hstar = oamNextMarginal (fun x y : X ↦ if x = y then 0 else 1) f p_X s_D s_P hstar) :
    let hr : X → ℝ := fun y ↦ (hstar y).toReal
    let M := namMMatrix (fun x y : X ↦ if x = y then 0 else 1) f p_X s_D s_P hr hr
    ∀ μ ∈ spectrum ℂ (M.map Complex.ofReal), μ.im = 0 ∧ 0 < μ.re ∧ μ.re ≤ 1 :=
  (spectrum_namMMatrix_mem_Icc_and_Ioc hf_cvx hf1 hdiff _ s_D hsP hp hhstar hfp).2
    (isUnit_namDistortionTiltMatrix_hamming hsD)

/-- Spectral symmetry, positive semidefiniteness, and `[0, 1)` maximum eigenvalue bound for
$A_{\mathrm{sym}} = I - Q^{-1/2} M^* Q^{1/2}$ when $D$ is invertible. -/
theorem one_sub_similarity_namMMatrix_symm_posSemidef
    {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X hstar : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hhstar : ∀ y, hstar y ≠ 0) (hfp : hstar = oamNextMarginal d f p_X s_D s_P hstar)
    (hD : IsUnit (namDistortionTiltMatrix d s_D)) :
    let hr : X → ℝ := fun y ↦ (hstar y).toReal
    let Qsqrt := Matrix.diagonal fun i ↦ Real.sqrt (hr i)
    let M_sym := Qsqrt⁻¹ * namMMatrix d f p_X s_D s_P hr hr * Qsqrt
    let A_sym := 1 - M_sym
    ∃ hAsym : A_sym.IsSymm,
      A_sym.PosSemidef ∧ hAsym.maxEigenvalue ∈ Set.Ico (0 : ℝ) 1 ∧
        (∀ v : X → ℝ, v ≠ 0 → v ⬝ᵥ (A_sym *ᵥ v) < v ⬝ᵥ v) := by
  intro hr Qsqrt M_sym A_sym
  obtain ⟨i₀⟩ := p_X.support_nonempty; have : Nonempty X := ⟨i₀⟩
  have hdiff : DifferentiableOn ℝ f (Set.Ioi 0) := hf_c2.differentiableOn (by norm_num)
  have hr_pos : ∀ i, 0 < hr i := fun i ↦ ENNReal.toReal_pos (hhstar i) (hstar.apply_ne_top i)
  have hQ_u := isUnit_diagonal_sqrt hr_pos
  have hMsym_pd := posDef_similarity_namMMatrix_of_isUnit d f hp s_D s_P hr_pos hr hD
  have hMsym_sym := hMsym_pd.isHermitian.isSymm
  have hAsym_sym : A_sym.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    dsimp only [A_sym, M_sym, Qsqrt]; simp only [Matrix.sub_apply, Matrix.one_apply, eq_comm]
    rw [hMsym_sym.apply j i]
  have hMsym_eig :=
    (spectrum_namMMatrix_mem_Icc_and_Ioc hf_cvx hf1 hdiff d s_D hsP hp hhstar hfp).2 hD
  have hMsym_max_le : hMsym_sym.maxEigenvalue ≤ 1 := by
    obtain ⟨v, hv1, heig⟩ := hMsym_sym.exists_unit_eigenvector_maxEigenvalue
    have hv : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    let w := Qsqrt *ᵥ v
    have hw : w ≠ 0 := fun h0 ↦ hv <| by
      have hqv := congrArg (Qsqrt⁻¹ *ᵥ ·) h0
      rwa [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hqv
    have hMeig : namMMatrix d f p_X s_D s_P hr hr *ᵥ w = hMsym_sym.maxEigenvalue • w := by
      dsimp only [w]
      have hm1 : M_sym *ᵥ v =
          Qsqrt⁻¹ *ᵥ (namMMatrix d f p_X s_D s_P hr hr *ᵥ (Qsqrt *ᵥ v)) := by
        simp [M_sym, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hm2 := congrArg (Qsqrt *ᵥ ·) (hm1.symm.trans heig)
      rwa [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u),
        Matrix.one_mulVec, Matrix.mulVec_smul] at hm2
    let wc : X → ℂ := Complex.ofReal ∘ w
    have hwc : wc ≠ 0 :=
      fun h0 ↦ hw (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h0 i))
    have hMeig_c : ((namMMatrix d f p_X s_D s_P hr hr).map Complex.ofReal) *ᵥ wc =
        (hMsym_sym.maxEigenvalue : ℂ) • wc := by
      ext i
      rw [show (((namMMatrix d f p_X s_D s_P hr hr).map Complex.ofReal) *ᵥ wc) i =
        ((namMMatrix d f p_X s_D s_P hr hr *ᵥ w) i : ℂ) from
        (Complex.ofRealHom.map_mulVec _ w i).symm, congrFun hMeig i]
      simp [wc]
    exact (hMsym_eig _ (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr
      ⟨wc, hwc, hMeig_c⟩)).2.2
  have hAsym_psd : A_sym.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hAsym_sym)
      fun v ↦ by
        rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
        have h1 := hMsym_sym.dotProduct_mulVec_le_maxEigenvalue_mul v
        have h2 := mul_le_of_le_one_left (dotProduct_self_nonneg v) hMsym_max_le
        linarith
  have hAsym_lt (v : X → ℝ) (hv : v ≠ 0) : v ⬝ᵥ (A_sym *ᵥ v) < v ⬝ᵥ v := by
    have hpos : 0 < v ⬝ᵥ (M_sym *ᵥ v) := by simpa using hMsym_pd.dotProduct_mulVec_pos hv
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]; linarith
  have hmax_nn : 0 ≤ hAsym_sym.maxEigenvalue := by
    let e : X → ℝ := Pi.single i₀ 1
    have h1 : 0 ≤ e ⬝ᵥ (A_sym *ᵥ e) := by simpa using hAsym_psd.dotProduct_mulVec_nonneg e
    have h2 := hAsym_sym.dotProduct_mulVec_le_maxEigenvalue_mul e
    rw [show e ⬝ᵥ e = 1 by simp [e, dotProduct, Pi.single_apply], mul_one] at h2
    exact h1.trans h2
  have hmax_lt : hAsym_sym.maxEigenvalue < 1 := by
    obtain ⟨v, hv1, heig⟩ := hAsym_sym.exists_unit_eigenvector_maxEigenvalue
    have hv : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hquad : v ⬝ᵥ (A_sym *ᵥ v) = hAsym_sym.maxEigenvalue := by
      rw [heig, dotProduct_smul, hv1, smul_eq_mul, mul_one]
    linarith [hAsym_lt v hv]
  exact ⟨hAsym_sym, hAsym_psd, ⟨hmax_nn, hmax_lt⟩, hAsym_lt⟩

/-- Symmetric similarity, spectral enclosure `[0, 1)`, and $\ell^2$ contraction of the OAM
implicit Jacobian $J^*$ (`main.tex` lines 608–619, 1261–1274). -/
theorem oamImplicitJacobian_symm_spectrum {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X hstar : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hhstar : ∀ y, hstar y ≠ 0) (hfp : hstar = oamNextMarginal d f p_X s_D s_P hstar)
    (hD : IsUnit (namDistortionTiltMatrix d s_D)) :
    let hr : X → ℝ := fun y ↦ (hstar y).toReal
    let Qsqrt := Matrix.diagonal fun i ↦ Real.sqrt (hr i)
    let J := oamImplicitJacobian d f p_X s_D s_P hr
    let J_sym := Qsqrt⁻¹ * J * Qsqrt
    J_sym.IsSymm ∧ J_sym.PosSemidef ∧
      ∃ θ_max ∈ Set.Ico (0 : ℝ) 1,
        IsGreatest {r : ℝ | (r : ℂ) ∈ spectrum ℂ (J.map Complex.ofReal)} θ_max ∧
        (2 ≤ Fintype.card X → 0 < θ_max) ∧
        (∀ μ ∈ spectrum ℂ (J.map Complex.ofReal), μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re < 1) ∧
        (∀ w : X → ℝ, (J_sym *ᵥ w) ⬝ᵥ (J_sym *ᵥ w) ≤ θ_max ^ 2 * (w ⬝ᵥ w)) := by
  intro hr Qsqrt J J_sym
  obtain ⟨i₀⟩ := p_X.support_nonempty
  have : Nonempty X := ⟨i₀⟩
  have hdiff : DifferentiableOn ℝ f (Set.Ioi 0) := hf_c2.differentiableOn (by norm_num)
  have hr_pos : ∀ i, 0 < hr i := fun i ↦ ENNReal.toReal_pos (hhstar i) (hstar.apply_ne_top i)
  have hQ_u := isUnit_diagonal_sqrt hr_pos
  have hQ_inv := inv_diagonal_sqrt hr_pos
  let M := namMMatrix d f p_X s_D s_P hr hr
  let G := namGammaMatrix f p_X s_P hr hr
  let M_sym := Qsqrt⁻¹ * M * Qsqrt
  let A_sym := 1 - M_sym
  obtain ⟨hAsym_sym, hAsym_psd, _, hAsym_lt⟩ :=
    one_sub_similarity_namMMatrix_symm_posSemidef hf_cvx hf1 hf_c2 d s_D hsP hp hhstar hfp hD
  let R : Matrix X X ℝ := CFC.sqrt A_sym
  have hR_nn : 0 ≤ R := CFC.sqrt_nonneg A_sym
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hR_nn
  have hR_sym : R.IsSymm := hR_psd.isHermitian.isSymm
  have hR_conj : Rᴴ = R := by ext i j; simp [Matrix.conjTranspose_apply, hR_sym.apply i j]
  have hR_sq : R * R = A_sym :=
    CFC.sqrt_mul_sqrt_self A_sym (Matrix.nonneg_iff_posSemidef.mpr hAsym_psd)
  have hG_sym : G.IsSymm := by
    dsimp only [G]; rw [namGammaMatrix_def]; exact Matrix.isSymm_diagonal _
  have hG_psd : G.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hG_sym) fun v ↦ by
      rw [star_trivial, dotProduct]; simp_rw [G, namGammaMatrix_def, Matrix.mulVec_diagonal]
      exact Finset.sum_nonneg fun i _ ↦ by
        have hgi := namGammaMatrix_diag_nonneg hf_cvx hf_c2 hp hsP
          (fun m ↦ (hr_pos m).le) hr_pos i
        simp only [namGammaMatrix_apply, ↓reduceIte] at hgi
        have hmul : v i * (s_P * hr i * ((p_X i).toReal ^ 2 / hr i ^ 3) *
            deriv (deriv f) ((p_X i).toReal / hr i) * v i) =
            (v i * v i) * (s_P * hr i * ((p_X i).toReal ^ 2 / hr i ^ 3) *
              deriv (deriv f) ((p_X i).toReal / hr i)) := by ring
        rw [hmul]; exact mul_nonneg (mul_self_nonneg (v i)) hgi
  let B : Matrix X X ℝ := 1 + R * G * R
  have hRGR_psd : (R * G * R).PosSemidef := by
    simpa [hR_sym.eq] using hG_psd.mul_mul_conjTranspose_same R
  have hB_pd : B.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.PosSemidef.one.add hRGR_psd).isHermitian fun v hv ↦ by
      rw [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
      have hvv : 0 < v ⬝ᵥ v := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i)) <| by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hv; exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
      have hnonneg : 0 ≤ v ⬝ᵥ ((R * G * R) *ᵥ v) := by
        simpa using hRGR_psd.dotProduct_mulVec_nonneg v
      linarith
  have hB_inv_pd : B⁻¹.PosDef := hB_pd.inv
  have hG_conj : Qsqrt⁻¹ * G * Qsqrt = G := by
    dsimp only [G]
    rw [hQ_inv, namGammaMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; field_simp [(Real.sqrt_pos.mpr (hr_pos i)).ne']
  have hu_left :=
    isUnit_one_add_one_sub_namMMatrix_mul_gamma hf_cvx hf1 hf_c2 d s_D hsP hp hhstar hfp
  let H : Matrix X X ℝ := 1 + A_sym * G
  have hH_eq : H = Qsqrt⁻¹ * (1 + (1 - M) * G) * Qsqrt := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u)]
    have hAM : A_sym = Qsqrt⁻¹ * (1 - M) * Qsqrt := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u)]
    calc 1 + A_sym * G
        = 1 + (Qsqrt⁻¹ * (1 - M) * Qsqrt) * (Qsqrt⁻¹ * G * Qsqrt) := by rw [hAM, hG_conj]
      _ = 1 + Qsqrt⁻¹ * ((1 - M) * (Qsqrt * Qsqrt⁻¹) * G) * Qsqrt := by
          simp only [Matrix.mul_assoc]
      _ = 1 + Qsqrt⁻¹ * ((1 - M) * G) * Qsqrt := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u), Matrix.mul_one]
  have hH_mul : H * (Qsqrt⁻¹ * (1 + (1 - M) * G)⁻¹ * Qsqrt) = 1 := by
    rw [hH_eq]
    calc Qsqrt⁻¹ * (1 + (1 - M) * G) * Qsqrt * (Qsqrt⁻¹ * (1 + (1 - M) * G)⁻¹ * Qsqrt)
        = Qsqrt⁻¹ * (1 + (1 - M) * G) * (Qsqrt * Qsqrt⁻¹) * (1 + (1 - M) * G)⁻¹ * Qsqrt := by
          simp only [Matrix.mul_assoc]
      _ = Qsqrt⁻¹ * ((1 + (1 - M) * G) * (1 + (1 - M) * G)⁻¹) * Qsqrt := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u), Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Qsqrt⁻¹ * Qsqrt := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu_left),
            Matrix.mul_one]
      _ = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u)
  have hH_u : IsUnit H := Matrix.isUnit_iff_isUnit_det _ |>.mpr
    (isUnit_iff_exists_inv.mpr ⟨_, by rw [← Matrix.det_mul, hH_mul, Matrix.det_one]⟩)
  have hH_inv : H⁻¹ = Qsqrt⁻¹ * (1 + (1 - M) * G)⁻¹ * Qsqrt := Matrix.inv_eq_right_inv hH_mul
  have hJsym_eq : J_sym = R * B⁻¹ * R := by
    have hJ1 : J_sym = H⁻¹ * A_sym := by
      have hAM : A_sym = Qsqrt⁻¹ * (1 - M) * Qsqrt := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _
          ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u)]
      dsimp only [J_sym, J]; rw [oamImplicitJacobian_def, hH_inv, hAM]
      calc Qsqrt⁻¹ * ((1 + (1 - M) * G)⁻¹ * (1 - M)) * Qsqrt
          = Qsqrt⁻¹ * (1 + (1 - M) * G)⁻¹ * (Qsqrt * Qsqrt⁻¹) * (1 - M) * Qsqrt := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u), Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = Qsqrt⁻¹ * (1 + (1 - M) * G)⁻¹ * Qsqrt * (Qsqrt⁻¹ * (1 - M) * Qsqrt) := by
            simp only [Matrix.mul_assoc]
    have hHR : H * (R * B⁻¹ * R) = A_sym := by
      calc H * (R * B⁻¹ * R)
          = (1 + R * R * G) * (R * B⁻¹ * R) := by dsimp only [H]; rw [← hR_sq]
        _ = (R + R * R * G * R) * B⁻¹ * R := by noncomm_ring
        _ = R * (1 + R * G * R) * B⁻¹ * R := by noncomm_ring
        _ = R * (B * B⁻¹) * R := by simp only [B, Matrix.mul_assoc]
        _ = R * R := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB_pd.isUnit),
              Matrix.mul_one]
        _ = A_sym := hR_sq
    calc J_sym = H⁻¹ * A_sym := hJ1
      _ = H⁻¹ * (H * (R * B⁻¹ * R)) := by rw [hHR]
      _ = R * B⁻¹ * R := by
          rw [← Matrix.mul_assoc,
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH_u), Matrix.one_mul]
  have hJsym_psd : J_sym.PosSemidef := by
    rw [hJsym_eq]; simpa [hR_sym.eq] using hB_inv_pd.posSemidef.mul_mul_conjTranspose_same R
  have hJsym_sym : J_sym.IsSymm := hJsym_psd.isHermitian.isSymm
  have hJ_quad_le (v : X → ℝ) : v ⬝ᵥ (J_sym *ᵥ v) ≤ v ⬝ᵥ (A_sym *ᵥ v) := by
    let w := R *ᵥ v
    let z := B⁻¹ *ᵥ w
    have hvR : v ᵥ* R = w := (congrArg (v ᵥ* ·) hR_sym.eq).symm.trans (Matrix.vecMul_transpose R v)
    have hBz : B *ᵥ z = w := by
      dsimp only [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hB_pd.isUnit), Matrix.one_mulVec]
    have hzw_eq : v ⬝ᵥ (J_sym *ᵥ v) = z ⬝ᵥ w := by
      rw [hJsym_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        hvR, dotProduct_comm]
    have hww_eq : v ⬝ᵥ (A_sym *ᵥ v) = w ⬝ᵥ w := by
      rw [← hR_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvR]
    have hzz_le : z ⬝ᵥ z ≤ z ⬝ᵥ w := by
      conv_rhs => rw [← hBz]
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
      have hnn : 0 ≤ z ⬝ᵥ ((R * G * R) *ᵥ z) := by
        simpa using hRGR_psd.dotProduct_mulVec_nonneg z
      linarith
    have hcs : (z ⬝ᵥ w) ^ 2 ≤ (z ⬝ᵥ z) * (w ⬝ᵥ w) := by
      simp only [dotProduct]; simp_rw [← sq]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z w
    rw [hzw_eq, hww_eq]
    have hzw_nn : 0 ≤ z ⬝ᵥ w := (dotProduct_self_nonneg z).trans hzz_le
    rcases hzw_nn.eq_or_lt with h0 | hpos
    · rw [← h0]; exact dotProduct_self_nonneg w
    · exact le_of_mul_le_mul_left
        (by rw [← sq]; exact hcs.trans (mul_le_mul_of_nonneg_right hzz_le
          (dotProduct_self_nonneg w))) hpos
  have hJ_quad_lt (v : X → ℝ) (hv : v ≠ 0) : v ⬝ᵥ (J_sym *ᵥ v) < v ⬝ᵥ v :=
    (hJ_quad_le v).trans_lt (hAsym_lt v hv)
  let θ_max := hJsym_sym.maxEigenvalue
  have hθ_nn : 0 ≤ θ_max := by
    let e : X → ℝ := Pi.single i₀ 1
    have he1 : e ⬝ᵥ e = 1 := by simp [e, dotProduct, Pi.single_apply]
    have h1 : 0 ≤ e ⬝ᵥ (J_sym *ᵥ e) := by simpa using hJsym_psd.dotProduct_mulVec_nonneg e
    have h2 := hJsym_sym.dotProduct_mulVec_le_maxEigenvalue_mul e
    rw [he1, mul_one] at h2; exact h1.trans h2
  have hθ_lt : θ_max < 1 := by
    obtain ⟨v, hv1, heig⟩ := hJsym_sym.exists_unit_eigenvector_maxEigenvalue
    have hv : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hquad : v ⬝ᵥ (J_sym *ᵥ v) = θ_max := by
      rw [heig, dotProduct_smul, hv1, smul_eq_mul, mul_one]
    linarith [hJ_quad_lt v hv]
  have hθ_pos_card (hcard : 2 ≤ Fintype.card X) : 0 < θ_max := by
    have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j₀, hj₀⟩ := exists_ne i₀
    have hM_pos : 0 < M j₀ i₀ := by
      dsimp only [M]; rw [namMMatrix_apply]
      refine mul_pos (hr_pos j₀) (Finset.sum_pos (fun x _ ↦ div_pos (mul_pos
        (ENNReal.toReal_pos (hp x) (p_X.apply_ne_top x))
        (mul_pos (rdpfTiltA_pos d f p_X s_D s_P hr x j₀) (rdpfTiltA_pos d f p_X s_D s_P hr x i₀)))
        (sq_pos_of_pos (sum_mul_rdpfTiltA_pos_local (fun m ↦ (hr_pos m).le) ⟨i₀, hr_pos i₀⟩
          d f p_X s_D s_P hr x))) Finset.univ_nonempty)
    have hsum_col : ∑ k : X, M k i₀ = 1 := by
      dsimp only [M]
      rw [sum_namMMatrix_col d f p_X s_D s_P (fun m ↦ (hr_pos m).le) ⟨i₀, hr_pos i₀⟩]
      exact rdpfCoeffC_fixedPoint_eq_one hf_cvx hf1 hdiff d s_D hsP hp hhstar hfp i₀
    have hMii_lt : M i₀ i₀ < 1 := by
      have h2 : M i₀ i₀ + M j₀ i₀ ≤ ∑ k : X, M k i₀ := by
        rw [← Finset.sum_add_sum_compl {i₀, j₀}]
        refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun k _ ↦
          namMMatrix_nonneg d f p_X s_D s_P (fun m ↦ (hr_pos m).le) hr k i₀)
        rw [Finset.sum_pair hj₀.symm]
      linarith
    have hAsym_diag : 0 < A_sym i₀ i₀ := by
      have hMd : M_sym i₀ i₀ = M i₀ i₀ := by
        dsimp only [M_sym]; rw [hQ_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]
        field_simp [(Real.sqrt_pos.mpr (hr_pos i₀)).ne']
      simp [A_sym, hMd]; linarith
    let e : X → ℝ := Pi.single i₀ 1
    have heR : e ᵥ* R = R *ᵥ e :=
      (congrArg (e ᵥ* ·) hR_sym.eq).symm.trans (Matrix.vecMul_transpose R e)
    have hReR : (R *ᵥ e) ᵥ* R = R *ᵥ (R *ᵥ e) :=
      (congrArg ((R *ᵥ e) ᵥ* ·) hR_sym.eq).symm.trans (Matrix.vecMul_transpose R (R *ᵥ e))
    have hRe_dot : (R *ᵥ e) ⬝ᵥ (R *ᵥ e) = A_sym i₀ i₀ := by
      calc (R *ᵥ e) ⬝ᵥ (R *ᵥ e)
          = e ⬝ᵥ (R *ᵥ (R *ᵥ e)) := by
            rw [Matrix.dotProduct_mulVec, hReR, dotProduct_comm]
        _ = e ⬝ᵥ (A_sym *ᵥ e) := by rw [Matrix.mulVec_mulVec, hR_sq]
        _ = A_sym i₀ i₀ := by simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
    have hRe_ne : R *ᵥ e ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hRe_dot; linarith
    have hJe_pos : 0 < e ⬝ᵥ (J_sym *ᵥ e) := by
      have heq : e ⬝ᵥ (J_sym *ᵥ e) = (R *ᵥ e) ⬝ᵥ (B⁻¹ *ᵥ (R *ᵥ e)) := by
        rw [hJsym_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          heR]
      rw [heq]; simpa using hB_inv_pd.dotProduct_mulVec_pos hRe_ne
    have he1 : e ⬝ᵥ e = 1 := by simp [e, dotProduct, Pi.single_apply]
    have h2 := hJsym_sym.dotProduct_mulVec_le_maxEigenvalue_mul e
    rw [he1, mul_one] at h2; exact hJe_pos.trans_le h2
  have hspec_all : ∀ μ ∈ spectrum ℂ (J.map Complex.ofReal),
      μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re ≤ θ_max := fun μ hμ ↦ by
    obtain ⟨w, hw, him, hquad⟩ := spectrum_similarity_symm_quad hQ_u rfl hJsym_sym hμ
    have hnorm_pos := Matrix.complexNormSq_pos_iff.mpr hw
    have hre_nn : 0 ≤ μ.re :=
      nonneg_of_mul_nonneg_left (hquad ▸ hJsym_psd.complexQuadForm_nonneg w) hnorm_pos
    have hre_le : μ.re ≤ θ_max := by
      have hmax := hJsym_sym.complexQuadForm_le_maxEigenvalue_mul_complexNormSq w
      rw [hquad] at hmax
      exact le_of_mul_le_mul_right hmax hnorm_pos
    exact ⟨him, hre_nn, hre_le⟩
  have hθ_mem : (θ_max : ℂ) ∈ spectrum ℂ (J.map Complex.ofReal) := by
    obtain ⟨v, hv1, heig⟩ := hJsym_sym.exists_unit_eigenvector_maxEigenvalue
    have hv : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    let w := Qsqrt *ᵥ v
    have hw : w ≠ 0 := fun h0 ↦ hv <| by
      have hqv := congrArg (Qsqrt⁻¹ *ᵥ ·) h0
      rwa [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hqv
    have hJeig : J *ᵥ w = θ_max • w := by
      dsimp only [w]
      have hj1 : J_sym *ᵥ v = Qsqrt⁻¹ *ᵥ (J *ᵥ (Qsqrt *ᵥ v)) := by
        simp [J_sym, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hj2 := congrArg (Qsqrt *ᵥ ·) (hj1.symm.trans heig)
      rwa [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u),
        Matrix.one_mulVec, Matrix.mulVec_smul] at hj2
    let wc : X → ℂ := Complex.ofReal ∘ w
    have hwc : wc ≠ 0 :=
      fun h0 ↦ hw (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h0 i))
    have hJeig_c : (J.map Complex.ofReal) *ᵥ wc = (θ_max : ℂ) • wc := by
      ext i; rw [show ((J.map Complex.ofReal) *ᵥ wc) i = ((J *ᵥ w) i : ℂ) from
        (Complex.ofRealHom.map_mulVec _ w i).symm, congrFun hJeig i]; simp [wc]
    exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨wc, hwc, hJeig_c⟩
  have hJsym_norm (w : X → ℝ) : (J_sym *ᵥ w) ⬝ᵥ (J_sym *ᵥ w) ≤ θ_max ^ 2 * (w ⬝ᵥ w) := by
    refine isSymm_dotProduct_mulVec_norm_sq_le hJsym_sym (fun j ↦ ?_) w
    have hj_nn : 0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hJsym_sym).eigenvalues j :=
      hJsym_psd.eigenvalues_nonneg j
    have hj_le : (Matrix.isHermitian_iff_isSymm.mpr hJsym_sym).eigenvalues j ≤ θ_max := by
      dsimp only [θ_max]; rw [hJsym_sym.maxEigenvalue_def]
      exact le_ciSup (Finite.bddAbove_range _) j
    rw [abs_of_nonneg hj_nn]; exact hj_le
  refine ⟨hJsym_sym, hJsym_psd, θ_max, ⟨hθ_nn, hθ_lt⟩,
    ⟨hθ_mem, fun r hr_mem ↦ (hspec_all _ hr_mem).2.2⟩, hθ_pos_card,
    fun μ hμ ↦ ⟨(hspec_all μ hμ).1, (hspec_all μ hμ).2.1, (hspec_all μ hμ).2.2.trans_lt hθ_lt⟩,
    hJsym_norm⟩

/-- **$C^2$ OAM asymptotic exponential convergence rate** (`\label{th: EXPConvergenceBase}`,
`main.tex` lines 609–619) for $\gamma \in (\theta_{\max}, 1)$. -/
theorem th_EXPConvergenceBase_c2 {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X hstar : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hhstar : ∀ y, hstar y ≠ 0) (hfp : hstar = oamNextMarginal d f p_X s_D s_P hstar)
    (hD : IsUnit (namDistortionTiltMatrix d s_D)) :
    let hr : X → ℝ := fun y ↦ (hstar y).toReal
    let J := oamImplicitJacobian d f p_X s_D s_P hr
    (∀ μ ∈ spectrum ℂ (J.map Complex.ofReal), μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re < 1) ∧
      ∃ θ_max ∈ Set.Ico (0 : ℝ) 1,
        IsGreatest {r : ℝ | (r : ℂ) ∈ spectrum ℂ (J.map Complex.ofReal)} θ_max ∧
        (2 ≤ Fintype.card X → 0 < θ_max) ∧
        ∀ γ ∈ Set.Ioo θ_max 1, ∃ δ > 0, ∃ K > 0, ∀ h₀ : PMF X,
          ‖(fun i ↦ (h₀ i).toReal) - hr‖ ≤ δ → ∀ n : ℕ,
            ‖(fun i ↦ (oamMarginalSeq d f p_X s_D s_P h₀ n i).toReal) - hr‖ ≤
              K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n ∧
            ((fun i ↦ (h₀ i).toReal) ≠ hr →
              ‖(fun i ↦ (oamMarginalSeq d f p_X s_D s_P h₀ n i).toReal) - hr‖ <
                K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n) := by
  intro hr J
  obtain ⟨i₀⟩ := p_X.support_nonempty; have : Nonempty X := ⟨i₀⟩
  obtain ⟨_, _, θ_max, hθ_mem, hθ_max, hθ_pos, hspec, hJ_norm⟩ :=
    oamImplicitJacobian_symm_spectrum hf_cvx hf1 hf_c2 d s_D hsP hp hhstar hfp hD
  obtain ⟨S, hS_fd, hS_fp, δ₀, hδ₀, hagree⟩ :=
    exists_oamImplicitFun_near_fixedPoint hf_cvx hf1 hf_c2 d s_D hsP hp hhstar hfp
  refine ⟨hspec, θ_max, hθ_mem, hθ_max, hθ_pos, fun γ hγ ↦ ?_⟩
  obtain ⟨δ, hδ, K, hK, hrate⟩ :=
    local_exp_rate_of_strictFDerivAt hhstar hθ_mem.1 hJ_norm hS_fd hS_fp hδ₀
      (fun h hh ↦ (hagree h hh).2) hγ.1 hγ.2
  refine ⟨δ, hδ, K, hK, fun h₀ hh₀ n ↦ ?_⟩
  have hseq : oamMarginalSeq d f p_X s_D s_P h₀ n = (oamNextMarginal d f p_X s_D s_P)^[n] h₀ := by
    induction n with
    | zero => rw [oamMarginalSeq_zero, Function.iterate_zero_apply]
    | succ k ih => rw [oamMarginalSeq_succ, Function.iterate_succ_apply', ih]
  rw [hseq]; exact hrate h₀ hh₀ n

/-- **Theorem `\ref{th: EXPConvergenceBase}` (`main.tex` lines 609–619, OAM convergence rate)**:
When $f \in C^3(0, \infty)$ and $D$ is invertible, all eigenvalues of $J[q^*]$ lie in $[0, 1)$,
the largest eigenvalue $\theta_{\max} \in [0, 1)$ satisfies $\theta_{\max} > 0$ for $|X| \ge 2$,
and for every $\gamma \in [\theta_{\max}, 1)$ the OAM iterates converge exponentially at rate
$\gamma$. -/
theorem th_EXPConvergenceBase {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hf_c3 : ContDiffOn ℝ 3 f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X hstar : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hhstar : ∀ y, hstar y ≠ 0) (hfp : hstar = oamNextMarginal d f p_X s_D s_P hstar)
    (hD : IsUnit (namDistortionTiltMatrix d s_D)) :
    let hr : X → ℝ := fun y ↦ (hstar y).toReal
    let J := oamImplicitJacobian d f p_X s_D s_P hr
    (∀ μ ∈ spectrum ℂ (J.map Complex.ofReal), μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re < 1) ∧
      ∃ θ_max ∈ Set.Ico (0 : ℝ) 1,
        IsGreatest {r : ℝ | (r : ℂ) ∈ spectrum ℂ (J.map Complex.ofReal)} θ_max ∧
        (2 ≤ Fintype.card X → 0 < θ_max) ∧
        ∀ γ ∈ Set.Ico θ_max 1, ∃ δ > 0, ∃ K > 0, ∀ h₀ : PMF X,
          ‖(fun i ↦ (h₀ i).toReal) - hr‖ ≤ δ → ∀ n : ℕ,
            ‖(fun i ↦ (oamMarginalSeq d f p_X s_D s_P h₀ n i).toReal) - hr‖ ≤
              K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n ∧
            ((fun i ↦ (h₀ i).toReal) ≠ hr →
              ‖(fun i ↦ (oamMarginalSeq d f p_X s_D s_P h₀ n i).toReal) - hr‖ <
                K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n) := by
  intro hr J
  obtain ⟨i₀⟩ := p_X.support_nonempty; have : Nonempty X := ⟨i₀⟩
  have hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0) := hf_c3.of_le (by norm_num)
  obtain ⟨_, _, θ_max, hθ_mem, hθ_max, hθ_pos, hspec, hJ_norm⟩ :=
    oamImplicitJacobian_symm_spectrum hf_cvx hf1 hf_c2 d s_D hsP hp hhstar hfp hD
  obtain ⟨S, hS_c2, hS_fd, hS_fp, δ₀, hδ₀, hagree⟩ :=
    exists_oamImplicitFun_contDiff_near_fixedPoint (k := 2) (by norm_num) hf_cvx hf1
      (by simpa using hf_c3) d s_D hsP hp hhstar hfp
  refine ⟨hspec, θ_max, hθ_mem, hθ_max, hθ_pos, fun γ hγ ↦ ?_⟩
  by_cases hcard : 2 ≤ Fintype.card X
  · obtain ⟨δ, hδ, K, hK, hrate⟩ :=
      local_exp_rate_of_contDiff hhstar (hθ_pos hcard) hθ_mem.2 hJ_norm
        (hS_c2.contDiffAt Filter.univ_mem) hS_fd hS_fp hδ₀
        (fun h hh ↦ (hagree h hh).2) hγ.1 hγ.2
    refine ⟨δ, hδ, K, hK, fun h₀ hh₀ n ↦ ?_⟩
    have hseq : oamMarginalSeq d f p_X s_D s_P h₀ n = (oamNextMarginal d f p_X s_D s_P)^[n] h₀ := by
      induction n with
      | zero => rw [oamMarginalSeq_zero, Function.iterate_zero_apply]
      | succ k ih => rw [oamMarginalSeq_succ, Function.iterate_succ_apply', ih]
    rw [hseq]; exact hrate h₀ hh₀ n
  · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨1, one_pos, 1, one_pos, fun h₀ _ n ↦ ?_⟩
    have hsub : ∀ p q : PMF X, p = q := fun p q ↦ by
      ext y; have hp1 := p.tsum_coe; have hq1 := q.tsum_coe
      rw [tsum_fintype, Fintype.sum_subsingleton _ y] at hp1 hq1
      exact hp1.trans hq1.symm
    have h0_eq : h₀ = hstar := hsub h₀ hstar
    have hn_eq : oamMarginalSeq d f p_X s_D s_P h₀ n = hstar := hsub _ hstar
    rw [hn_eq, h0_eq]; simp [hr]

/-- **Counterexample (`main.tex` line 1236)**: the similarity written as $Q^{1/2} M^* Q^{-1/2}$ in
`\label{proof: loweboundEigM}` is not symmetric in general (its symmetric similarity is
$Q^{-1/2} M^* Q^{1/2}$, `similarity_namMMatrix_eq_mul_transpose`).
Witnessed explicitly on `Bool` with $p_X = (5/9, 4/9)$, $h^* = (2/3, 1/3)$, Hamming distortion,
$s_D = \log 2$, $s_P = 0$, and $f(t) = (t-1)^2$. -/
theorem not_qsqrt_mul_namMMatrix_symm :
    ∃ (f : ℝ → ℝ) (d : Bool → Bool → ℝ) (p_X hstar : PMF Bool) (s_D s_P : ℝ),
      ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧ ContDiff ℝ 2 f ∧ (∀ x y, 0 ≤ d x y) ∧
      (∀ x, p_X x ≠ 0) ∧ (∀ y, hstar y ≠ 0) ∧ 0 < s_D ∧ 0 ≤ s_P ∧
      hstar = oamNextMarginal d f p_X s_D s_P hstar ∧
      let hr : Bool → ℝ := fun y ↦ (hstar y).toReal
      let Qsqrt := Matrix.diagonal fun i ↦ Real.sqrt (hr i)
      let M := namMMatrix d f p_X s_D s_P hr hr
      ¬ (Qsqrt * M * Qsqrt⁻¹).IsSymm := by
  let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  obtain ⟨hf_cvx, hf1, hf_c2, _, _⟩ := quad_gen_props
  let d : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
  have hd_nn : ∀ x y : Bool, 0 ≤ d x y := fun x y ↦ by dsimp [d]; split_ifs <;> norm_num
  let p_X : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal (4 / 9) else ENNReal.ofReal (5 / 9))
    (bool_pmf_sum_local (by norm_num) (by norm_num) (by norm_num))
  let hstar : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal (1 / 3) else ENNReal.ofReal (2 / 3))
    (bool_pmf_sum_local (by norm_num) (by norm_num) (by norm_num))
  let s_D : ℝ := Real.log 2
  have hp_ne : ∀ x, p_X x ≠ 0 := by rintro (_ | _) <;> simp [p_X]
  have hh_ne : ∀ y, hstar y ≠ 0 := by rintro (_ | _) <;> simp [hstar]
  have hpT : (p_X true).toReal = 4 / 9 := by simp [p_X]; norm_num
  have hpF : (p_X false).toReal = 5 / 9 := by simp [p_X]; norm_num
  have hhT : (hstar true).toReal = 1 / 3 := by simp [hstar]
  have hhF : (hstar false).toReal = 2 / 3 := by simp [hstar]; norm_num
  have hexp : Real.exp (-s_D) = 1 / 2 := by
    dsimp [s_D]; rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hA (x y : Bool) : rdpfTiltA d f p_X s_D 0 (fun b ↦ (hstar b).toReal) x y =
      if x = y then 1 else 1 / 2 := by
    rw [rdpfTiltA_def, zero_mul, sub_zero]; by_cases hxy : x = y
    · simp [d, hxy]
    · simp [d, hxy, hexp]
  have hZT : ∑ k : Bool, (hstar k).toReal * rdpfTiltA d f p_X s_D 0
      (fun b ↦ (hstar b).toReal) true k = 2 / 3 := by
    rw [Fintype.sum_bool, hhT, hhF, hA, hA]; norm_num
  have hZF : ∑ k : Bool, (hstar k).toReal * rdpfTiltA d f p_X s_D 0
      (fun b ↦ (hstar b).toReal) false k = 5 / 6 := by
    rw [Fintype.sum_bool, hhT, hhF, hA, hA]; norm_num
  have hc (y : Bool) : rdpfCoeffC d f p_X s_D 0 (fun b ↦ (hstar b).toReal)
      (fun b ↦ (hstar b).toReal) y = 1 := by
    rw [rdpfCoeffC_def, Fintype.sum_bool, hpT, hpF, hZT, hZF, hA, hA]
    cases y <;> norm_num
  have hfp : hstar = oamNextMarginal d f p_X s_D 0 hstar := by
    refine (namRootMap_oamNextMarginal (f := f) hf_cvx hf1
      (hf_c2.differentiable (by norm_num)).differentiableOn d (s_D := s_D) le_rfl hp_ne hh_ne).2
      hstar ?_
    ext y; simp only [namRootMap_def, hc y, Pi.zero_apply]; ring
  let hr : Bool → ℝ := fun y ↦ (hstar y).toReal
  let Qsqrt := Matrix.diagonal fun i ↦ Real.sqrt (hr i)
  let M := namMMatrix d f p_X s_D 0 hr hr
  have hM_FT : M false true = 3 / 5 := by
    dsimp [M]; rw [namMMatrix_apply, Fintype.sum_bool, hpT, hpF, hZT, hZF, hA, hA, hA, hA]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false]
    change (hstar false).toReal * _ = _; rw [hhF]; norm_num
  have hM_TF : M true false = 3 / 10 := by
    dsimp [M]; rw [namMMatrix_apply, Fintype.sum_bool, hpT, hpF, hZT, hZF, hA, hA, hA, hA]
    simp only [Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true]
    change (hstar true).toReal * _ = _; rw [hhT]; norm_num
  have hnot : ¬ (Qsqrt * M * Qsqrt⁻¹).IsSymm := fun hsym ↦ by
    have h1 := hsym.apply false true
    have hQinv : Qsqrt⁻¹ = Matrix.diagonal fun i ↦ (Real.sqrt (hr i))⁻¹ :=
      inv_diagonal_sqrt fun y ↦ ENNReal.toReal_pos (hh_ne y) (hstar.apply_ne_top y)
    rw [hQinv, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_mul,
      hM_FT, hM_TF] at h1
    change Real.sqrt (hr true) * (3 / 10) * (Real.sqrt (hr false))⁻¹ =
      Real.sqrt (hr false) * (3 / 5) * (Real.sqrt (hr true))⁻¹ at h1
    dsimp only [hr] at h1; rw [hhF, hhT] at h1
    have hmul := congrArg (· * (Real.sqrt (2 / 3) * Real.sqrt (1 / 3))) h1
    have hsq1 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
    have hsq2 : Real.sqrt (1 / 3) * Real.sqrt (1 / 3) = 1 / 3 := Real.mul_self_sqrt (by norm_num)
    have hne1 : Real.sqrt (2 / 3) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hne2 : Real.sqrt (1 / 3) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne1, hne2] at hmul
    nlinarith [hsq1, hsq2]
  exact ⟨f, d, p_X, hstar, s_D, 0, hf_cvx, hf1, hf_c2, hd_nn, hp_ne, hh_ne,
    Real.log_pos (by norm_num), le_rfl, hfp, hnot⟩

end OAMConvergenceRate

end Papers.arxiv_2408_15015
end
