module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v1,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15015.SpectralRateOAM

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# RAM Jacobian Spectral Bounds, Local Exponential Convergence, and Interval Note

Completes Section V-C for RAM (`main.tex` lines 630–642 and Appendix K, lines 1276–1295):
1. `ramJacobianMatrix`, `ramJacobianMatrix_def`, `ramJacobianMatrix_apply`:
   $\hat{J}[h, u] = (I - M[h, u]) (I - \Gamma[h, u])$ (`main.tex` line 632).
2. `spectrum_ramJacobianMatrix_mem_Ico`: spectral enclosure $[0, 1)$ when $0 \le \Gamma^* \le I$
   and $D$ is invertible.
3. `ram_marginal_exp_convergence_of_gamma_le_two` and
   `ram_local_exp_convergence_of_gamma_le_two`: local exponential and full RDPF convergence when
   $0 \le \Gamma^* \le 2I$.
4. `exists_interval_ram_exp_convergence_of_continuous_branch`: interval
   $s_P \in [0, s_{P,\max} - \varepsilon']$ along any continuous full-support fixed-point branch
   (`\label{th: approximation_exponential_interval}`, `main.tex` lines 635–637).
5. `not_approx_exp_interval_of_formula`: Appendix K formula counterexample (`main.tex` lines
   1285–1294).
-/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ContDiff ENNReal Matrix NNReal Topology

section RAMConvergenceRate
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- RAM Jacobian matrix $\hat{J}[h, u] = (I - M[h, u])(I - \Gamma[h, u])$ from Section V-C
(`main.tex` line 632). -/
def ramJacobianMatrix (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) : Matrix X X ℝ :=
  (1 - namMMatrix d f p_X s_D s_P h u) * (1 - namGammaMatrix f p_X s_P h u)

/-- Definitional unfolding of `ramJacobianMatrix`. -/
theorem ramJacobianMatrix_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) : ramJacobianMatrix d f p_X s_D s_P h u =
      (1 - namMMatrix d f p_X s_D s_P h u) * (1 - namGammaMatrix f p_X s_P h u) := by rfl

/-- Entrywise evaluation of `ramJacobianMatrix`. -/
@[simp, grind =]
theorem ramJacobianMatrix_apply (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (h u : X → ℝ) (i j : X) : ramJacobianMatrix d f p_X s_D s_P h u i j =
      ((1 - namMMatrix d f p_X s_D s_P h u) * (1 - namGammaMatrix f p_X s_P h u)) i j := by rfl

private lemma lt_of_mul_lt_of_pos_right {a b : ℝ} (hb : 0 < b) (h : a * b < b) : a < 1 := by
  nlinarith

omit [DecidableEq X] in
private lemma matrix_map_ofReal_mul (P Q : Matrix X X ℝ) :
    (P * Q).map Complex.ofReal = P.map Complex.ofReal * Q.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

/-- **RAM Jacobian eigenvalue enclosure (`0 ≤ θ_{a,i} < 1`)**: whenever `0 ≤ Γ* ≤ I`
entrywise and $D$ is invertible, every complex eigenvalue of $\hat{J}[h^*]$ is real and lies
in $[0, 1)$. -/
theorem spectrum_ramJacobianMatrix_mem_Ico [MeasurableSpace X] [MeasurableSingletonClass X]
    {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ)
    {s_P : ℝ} (hsP : 0 ≤ s_P) {p_X hstar : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hhstar : ∀ y, hstar y ≠ 0) (hfp : hstar = oamNextMarginal d f p_X s_D s_P hstar)
    (hD : IsUnit (namDistortionTiltMatrix d s_D))
    (hG : ∀ i : X,
      namGammaMatrix f p_X s_P (fun y ↦ (hstar y).toReal) (fun y ↦ (hstar y).toReal) i i ≤ 1) :
    let hr : X → ℝ := fun y ↦ (hstar y).toReal
    ∀ μ ∈ spectrum ℂ ((ramJacobianMatrix d f p_X s_D s_P hr hr).map Complex.ofReal),
      μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re < 1 := by
  intro hr μ hμ
  have hr_pos : ∀ i, 0 < hr i := fun i ↦ ENNReal.toReal_pos (hhstar i) (hstar.apply_ne_top i)
  have hQ_u := isUnit_diagonal_sqrt hr_pos
  have hQ_inv := inv_diagonal_sqrt hr_pos
  let Qsqrt := Matrix.diagonal fun i ↦ Real.sqrt (hr i)
  let G := namGammaMatrix f p_X s_P hr hr
  let A_sym := 1 - Qsqrt⁻¹ * namMMatrix d f p_X s_D s_P hr hr * Qsqrt
  obtain ⟨hAsym_sym, hAsym_psd, _, hAsym_lt⟩ :=
    one_sub_similarity_namMMatrix_symm_posSemidef hf_cvx hf1 hf_c2 d s_D hsP hp hhstar hfp hD
  have hG_nn (i : X) : 0 ≤ G i i :=
    namGammaMatrix_diag_nonneg hf_cvx hf_c2 hp hsP (fun _ ↦ (hr_pos _).le) hr_pos i
  let D_G := Matrix.diagonal fun i ↦ Real.sqrt (1 - G i i)
  have hDG_sq : D_G * D_G = 1 - G := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; exact Real.mul_self_sqrt (sub_nonneg.mpr (hG i))
    · simp [G, namGammaMatrix_apply, hij]
  have hG_conj : Qsqrt⁻¹ * G * Qsqrt = G := by
    dsimp only [G]
    rw [hQ_inv, namGammaMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; field_simp [(Real.sqrt_pos.mpr (hr_pos i)).ne']
  have hJ_sim :
      Qsqrt⁻¹ * ramJacobianMatrix d f p_X s_D s_P hr hr * Qsqrt = A_sym * (D_G * D_G) := by
    rw [hDG_sq, ramJacobianMatrix_def]
    have hAM : A_sym = Qsqrt⁻¹ * (1 - namMMatrix d f p_X s_D s_P hr hr) * Qsqrt := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u)]
    have h1G : 1 - G = Qsqrt⁻¹ * (1 - G) * Qsqrt := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u), hG_conj]
    calc Qsqrt⁻¹ * ((1 - namMMatrix d f p_X s_D s_P hr hr) * (1 - G)) * Qsqrt
        = Qsqrt⁻¹ * (1 - namMMatrix d f p_X s_D s_P hr hr) * (Qsqrt * Qsqrt⁻¹) *
            (1 - G) * Qsqrt := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u), Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (Qsqrt⁻¹ * (1 - namMMatrix d f p_X s_D s_P hr hr) * Qsqrt) *
            (Qsqrt⁻¹ * (1 - G) * Qsqrt) := by simp only [Matrix.mul_assoc]
      _ = A_sym * (1 - G) := by rw [← hAM, ← h1G]
  obtain ⟨w, hw, heig⟩ := mulVec_similarity_of_mem_spectrum hQ_u hJ_sim.symm hμ
  let D_Gc := D_G.map Complex.ofReal
  let Ac := A_sym.map Complex.ofReal
  let u := D_Gc *ᵥ w
  by_cases hu : u = 0
  · have heig' : (Ac *ᵥ (D_Gc *ᵥ u)) = μ • w := by
      rw [matrix_map_ofReal_mul, matrix_map_ofReal_mul] at heig
      change (Ac * (D_Gc * D_Gc)) *ᵥ w = μ • w at heig
      simpa only [u, ← Matrix.mulVec_mulVec] using heig
    rw [hu, Matrix.mulVec_zero, Matrix.mulVec_zero] at heig'
    have hμ0 : μ = 0 := by
      by_contra hne
      have hweq : w = μ⁻¹ • (μ • w) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [← heig', smul_zero] at hweq; exact hw hweq
    simp [hμ0]
  · let K := D_G * A_sym * D_G
    have hK_sym : K.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
      dsimp only [K]; simp only [D_G, Matrix.mul_diagonal, Matrix.diagonal_mul]
      rw [show A_sym j i = A_sym i j from hAsym_sym.apply i j]; ring
    have hDG_t : D_Gᵀ = D_G := by
      ext i j; simp only [Matrix.transpose_apply, D_G, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hK_psd : K.PosSemidef := by
      simpa [K, hDG_t] using hAsym_psd.mul_mul_conjTranspose_same D_G
    have hKeig : (K.map Complex.ofReal) *ᵥ u = μ • u := by
      dsimp only [K, u]
      rw [matrix_map_ofReal_mul, matrix_map_ofReal_mul, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      change D_Gc *ᵥ (Ac *ᵥ (D_Gc *ᵥ (D_Gc *ᵥ w))) = _
      have heig' : Ac *ᵥ (D_Gc *ᵥ (D_Gc *ᵥ w)) = μ • w := by
        have hmap : (A_sym * (D_G * D_G)).map Complex.ofReal = Ac * (D_Gc * D_Gc) := by
          rw [matrix_map_ofReal_mul, matrix_map_ofReal_mul]
        rw [hmap, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at heig
        exact heig
      rw [heig', Matrix.mulVec_smul]
    have hdot := congrArg (fun z ↦ star u ⬝ᵥ z) hKeig
    rw [hK_sym.star_dotProduct_map_ofReal_mulVec_eq_ofReal u, dotProduct_smul,
      Matrix.star_dotProduct_self_eq_ofReal_complexNormSq u, smul_eq_mul] at hdot
    have hnorm_pos := Matrix.complexNormSq_pos_iff.mpr hu
    have him : μ.im = 0 := by
      have hi := congrArg Complex.im hdot
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at hi
      exact (mul_eq_zero.mp hi.symm).resolve_right hnorm_pos.ne'
    have hre_nn : 0 ≤ μ.re := by
      have hr_eq := congrArg Complex.re hdot
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hr_eq
      exact nonneg_of_mul_nonneg_left (hr_eq ▸ hK_psd.complexQuadForm_nonneg u) hnorm_pos
    have hre_lt : μ.re < 1 := by
      have hr_eq : K.complexQuadForm u = μ.re * Matrix.complexNormSq u := by
        have hr' := congrArg Complex.re hdot
        simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hr'
        exact hr'
      have hKA : K.complexQuadForm u = A_sym.complexQuadForm (D_Gc *ᵥ u) := by
        rw [Matrix.complexQuadForm_def, Matrix.complexQuadForm_def]; dsimp only [K]
        rw [matrix_map_ofReal_mul, matrix_map_ofReal_mul, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        congr 1; congr 1
        rw [show star u ᵥ* D_Gc = star (D_Gc *ᵥ u) by
          ext i; simp only [Matrix.vecMul, dotProduct, Matrix.mulVec, Pi.star_apply,
            D_Gc, D_G, Matrix.map_apply]
          rw [star_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hix : i = x
          · subst hix; simp [mul_comm]
          · simp [hix, Ne.symm hix]]
      have hAc_lt (z : X → ℂ) (hz : z ≠ 0) : A_sym.complexQuadForm z < Matrix.complexNormSq z := by
        have hquad := hAsym_sym.complexQuadForm_eq_re_im_sum z
        have hnsq := Matrix.complexNormSq_eq_re_im_sum z
        have hnz : (fun i ↦ (z i).re) ≠ 0 ∨ (fun i ↦ (z i).im) ≠ 0 := by
          by_contra h0; push Not at h0
          exact hz (funext fun i ↦ Complex.ext (congrFun h0.1 i) (congrFun h0.2 i))
        rw [hquad, hnsq]
        rcases hnz with hre_nz | him_nz
        · have h1 := hAsym_lt _ hre_nz
          have h2 : (fun i ↦ (z i).im) ⬝ᵥ (A_sym *ᵥ fun i ↦ (z i).im) ≤
              (fun i ↦ (z i).im) ⬝ᵥ (fun i ↦ (z i).im) := by
            by_cases hi0 : (fun i ↦ (z i).im) = 0; · simp [hi0]
            · exact (hAsym_lt _ hi0).le
          linarith
        · have h1 := hAsym_lt _ him_nz
          have h2 : (fun i ↦ (z i).re) ⬝ᵥ (A_sym *ᵥ fun i ↦ (z i).re) ≤
              (fun i ↦ (z i).re) ⬝ᵥ (fun i ↦ (z i).re) := by
            by_cases hr0 : (fun i ↦ (z i).re) = 0; · simp [hr0]
            · exact (hAsym_lt _ hr0).le
          linarith
      have hDu_le : Matrix.complexNormSq (D_Gc *ᵥ u) ≤ Matrix.complexNormSq u := by
        simp only [Matrix.complexNormSq_def, D_Gc, D_G]; refine Finset.sum_le_sum fun i _ ↦ ?_
        have heq : (D_G.map Complex.ofReal *ᵥ u) i = (Real.sqrt (1 - G i i) : ℂ) * u i := by
          dsimp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single i]
          · simp [D_G, Matrix.map_apply]
          · intro j _ hj; simp [D_G, Matrix.map_apply, hj.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [heq, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
          Real.sq_sqrt (sub_nonneg.mpr (hG i))]
        exact mul_le_of_le_one_left (Complex.normSq_nonneg _) (by linarith [hG_nn i])
      have hK_lt : K.complexQuadForm u < Matrix.complexNormSq u := by
        rw [hKA]
        by_cases hDu0 : D_Gc *ᵥ u = 0
        · rw [hDu0, Matrix.complexQuadForm_zero_vec]; exact hnorm_pos
        · exact (hAc_lt _ hDu0).trans_le hDu_le
      rw [hr_eq] at hK_lt
      exact lt_of_mul_lt_of_pos_right hnorm_pos hK_lt
    exact ⟨him, hre_nn, hre_lt⟩

/-- Local exponential convergence of the lagged RAM marginal sequence when `0 ≤ Γ* ≤ 2 I`
and `D` is invertible. -/
theorem ram_marginal_exp_convergence_of_gamma_le_two [MeasurableSpace X]
    [MeasurableSingletonClass X] {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {s_P : ℝ}
    (hsP : 0 ≤ s_P) {p_X hstar : PMF X} (hp : ∀ x, p_X x ≠ 0) (hhstar : ∀ y, hstar y ≠ 0)
    (hfp : hstar = oamNextMarginal d f p_X s_D s_P hstar)
    (hD : IsUnit (namDistortionTiltMatrix d s_D))
    (hG : ∀ i : X,
      namGammaMatrix f p_X s_P (fun y ↦ (hstar y).toReal) (fun y ↦ (hstar y).toReal) i i ≤ 2) :
    let hr : X → ℝ := fun y ↦ (hstar y).toReal
    let v : PMF X → X → ℝ := fun u y ↦ (u y).toReal
    ∃ α_max ∈ Set.Ico (0 : ℝ) 1,
      ∀ γ ∈ Set.Ioo α_max 1, ∃ δ > 0, ∃ K > 0, ∀ h₀ : PMF X,
        ‖(fun i ↦ (h₀ i).toReal) - hr‖ ≤ δ →
          (∀ y, h₀ y ≠ 0) ∧
          (∀ n y, (Finset.univ.inf'
              (Finset.univ_nonempty_iff.mpr ⟨p_X.support_nonempty.some⟩) hr) / 2 ≤
            (ramMarginalSeq d f p_X s_D s_P v h₀ n y).toReal) ∧
          ∀ n : ℕ,
            ‖(fun i ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ n i).toReal) - hr‖ ≤
              K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n ∧
            ((fun i ↦ (h₀ i).toReal) ≠ hr →
              ‖(fun i ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ n i).toReal) - hr‖ <
                K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n) := by
  intro hr v
  obtain ⟨i₀⟩ := p_X.support_nonempty; have : Nonempty X := ⟨i₀⟩
  have hdiff : DifferentiableOn ℝ f (Set.Ioi 0) := hf_c2.differentiableOn (by norm_num)
  have hr_pos : ∀ i, 0 < hr i := fun i ↦ ENNReal.toReal_pos (hhstar i) (hstar.apply_ne_top i)
  have hQ_u := isUnit_diagonal_sqrt hr_pos
  have hQ_inv := inv_diagonal_sqrt hr_pos
  let Qsqrt := Matrix.diagonal fun i ↦ Real.sqrt (hr i)
  let G := namGammaMatrix f p_X s_P hr hr
  let A_sym := 1 - Qsqrt⁻¹ * namMMatrix d f p_X s_D s_P hr hr * Qsqrt
  obtain ⟨hAsym_sym, hAsym_psd, hα_mem, _⟩ :=
    one_sub_similarity_namMMatrix_symm_posSemidef hf_cvx hf1 hf_c2 d s_D hsP hp hhstar hfp hD
  let α_max := hAsym_sym.maxEigenvalue
  have hG_nn (i : X) : 0 ≤ G i i :=
    namGammaMatrix_diag_nonneg hf_cvx hf_c2 hp hsP (fun _ ↦ (hr_pos _).le) hr_pos i
  have hG_conj : Qsqrt⁻¹ * G * Qsqrt = G := by
    dsimp only [G]
    rw [hQ_inv, namGammaMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; field_simp [(Real.sqrt_pos.mpr (hr_pos i)).ne']
  have hJhat_sim : ∀ w : X → ℝ,
      ((Qsqrt⁻¹ * ramJacobianMatrix d f p_X s_D s_P hr hr * Qsqrt) *ᵥ w) ⬝ᵥ
        ((Qsqrt⁻¹ * ramJacobianMatrix d f p_X s_D s_P hr hr * Qsqrt) *ᵥ w) ≤
      α_max ^ 2 * (w ⬝ᵥ w) := fun w ↦ by
    have hsim_eq : Qsqrt⁻¹ * ramJacobianMatrix d f p_X s_D s_P hr hr * Qsqrt = A_sym * (1 - G) := by
      rw [ramJacobianMatrix_def]
      have hAM : A_sym = Qsqrt⁻¹ * (1 - namMMatrix d f p_X s_D s_P hr hr) * Qsqrt := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u)]
      have h1G : 1 - G = Qsqrt⁻¹ * (1 - G) * Qsqrt := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u), hG_conj]
      calc Qsqrt⁻¹ * ((1 - namMMatrix d f p_X s_D s_P hr hr) * (1 - G)) * Qsqrt
          = Qsqrt⁻¹ * (1 - namMMatrix d f p_X s_D s_P hr hr) * (Qsqrt * Qsqrt⁻¹) *
              (1 - G) * Qsqrt := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u), Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = (Qsqrt⁻¹ * (1 - namMMatrix d f p_X s_D s_P hr hr) * Qsqrt) *
              (Qsqrt⁻¹ * (1 - G) * Qsqrt) := by simp only [Matrix.mul_assoc]
        _ = A_sym * (1 - G) := by rw [← hAM, ← h1G]
    rw [hsim_eq, ← Matrix.mulVec_mulVec]
    have hA_bd := isSymm_dotProduct_mulVec_norm_sq_le hAsym_sym (fun j ↦ by
      have hj_nn : 0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hAsym_sym).eigenvalues j :=
        hAsym_psd.eigenvalues_nonneg j
      have hj_le : (Matrix.isHermitian_iff_isSymm.mpr hAsym_sym).eigenvalues j ≤ α_max := by
        dsimp only [α_max]; rw [hAsym_sym.maxEigenvalue_def]
        exact le_ciSup (Finite.bddAbove_range _) j
      rw [abs_of_nonneg hj_nn]; exact hj_le) ((1 - G) *ᵥ w)
    have hG_bd : ((1 - G) *ᵥ w) ⬝ᵥ ((1 - G) *ᵥ w) ≤ w ⬝ᵥ w := by
      rw [dotProduct, dotProduct]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hwi : ((1 - G) *ᵥ w) i = (1 - G i i) * w i := by
        have hGi : G i i = s_P * hr i * ((p_X i).toReal ^ 2 / hr i ^ 3) *
            deriv (deriv f) ((p_X i).toReal / hr i) := by
          simp [G, namGammaMatrix_apply]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hGi]
        dsimp only [G]; rw [namGammaMatrix_def, Matrix.mulVec_diagonal]; ring
      rw [hwi]; have h1G_sq : (1 - G i i) ^ 2 ≤ 1 := by nlinarith [hG_nn i, hG i]
      calc ((1 - G i i) * w i) * ((1 - G i i) * w i) = (1 - G i i) ^ 2 * (w i * w i) := by ring
        _ ≤ 1 * (w i * w i) := mul_le_mul_of_nonneg_right h1G_sq (mul_self_nonneg _)
        _ = w i * w i := one_mul _
    exact hA_bd.trans (mul_le_mul_of_nonneg_left hG_bd (sq_nonneg α_max))
  let T : PMF X → PMF X := fun u ↦ rdpfTiltedMarginal d f p_X s_D s_P u (fun y ↦ (u y).toReal)
  have hS_fp : ramTiltedVec d f p_X s_D s_P hr = hr := by
    ext i; rw [ramTiltedVec_apply, rdpfCoeffC_fixedPoint_eq_one hf_cvx hf1 hdiff d s_D hsP hp
      hhstar hfp i, mul_one]
  have hS_fd := hasStrictFDerivAt_ramTiltedVec_fixedPoint hf_cvx hf1 hf_c2 d s_D hsP hp hhstar hfp
  dsimp only at hS_fd; rw [← ramJacobianMatrix_def] at hS_fd
  refine ⟨α_max, hα_mem, fun γ hγ ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, K, hK, hrate⟩ :=
    local_exp_rate_of_strictFDerivAt hhstar hα_mem.1 hJhat_sim hS_fd hS_fp one_pos
      (fun h _ ↦ funext fun i ↦ rdpfTiltedMarginal_self_toReal_eq_ramTiltedVec d f p_X s_D s_P h i)
      hγ.1 hγ.2
  let c_lo : ℝ := (Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr ⟨p_X.support_nonempty.some⟩) hr) / 2
  have hc_pos : 0 < c_lo := by
    dsimp [c_lo]
    have hlt := (Finset.lt_inf'_iff
      (Finset.univ_nonempty_iff.mpr ⟨p_X.support_nonempty.some⟩)).mpr fun i _ ↦ hr_pos i
    linarith
  let δ : ℝ := min δ₁ (c_lo / (K + 1))
  have hδ_pos : 0 < δ := lt_min hδ₁ (by positivity)
  refine ⟨δ, hδ_pos, K, hK, fun h₀ hh₀ ↦ ?_⟩
  have hseq (n : ℕ) : ramMarginalSeq d f p_X s_D s_P v h₀ n = T^[n] h₀ := by
    induction n with
    | zero => rw [ramMarginalSeq_zero, Function.iterate_zero_apply]
    | succ k ih => rw [ramMarginalSeq_succ, Function.iterate_succ_apply', ih]
  have hbd_all (n : ℕ) :
      ‖(fun i ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ n i).toReal) - hr‖ ≤
        K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n ∧
      ((fun i ↦ (h₀ i).toReal) ≠ hr →
        ‖(fun i ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ n i).toReal) - hr‖ <
          K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n) := by
    rw [hseq n]; exact hrate h₀ (hh₀.trans (min_le_left _ _)) n
  have hlo_all (n : ℕ) (y : X) : c_lo ≤ (ramMarginalSeq d f p_X s_D s_P v h₀ n y).toReal := by
    have h1 : |(ramMarginalSeq d f p_X s_D s_P v h₀ n y).toReal - hr y| ≤
        K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n :=
      (norm_le_pi_norm _ y).trans (hbd_all n).1
    have h2 : K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n ≤ c_lo := by
      have hKδ : K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ ≤ K * (c_lo / (K + 1)) :=
        mul_le_mul_of_nonneg_left (hh₀.trans (min_le_right _ _)) hK.le
      have hγ_le : γ ^ n ≤ 1 := pow_le_one₀ (hα_mem.1.trans hγ.1.le) hγ.2.le
      calc K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n
          ≤ K * (c_lo / (K + 1)) * 1 :=
            mul_le_mul hKδ hγ_le (pow_nonneg (hα_mem.1.trans hγ.1.le) n) (by positivity)
        _ = (K / (K + 1)) * c_lo := by ring
        _ ≤ 1 * c_lo :=
            mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) hc_pos.le
        _ = c_lo := one_mul _
    have hy_le : 2 * c_lo ≤ hr y := by
      dsimp [c_lo]; linarith [Finset.inf'_le hr (Finset.mem_univ y)]
    have h1' : -(K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n) ≤
        (ramMarginalSeq d f p_X s_D s_P v h₀ n y).toReal - hr y := (abs_le.mp h1).1
    linarith [h1', h2, hy_le]
  have hh0_ne : ∀ y, h₀ y ≠ 0 := fun y hy0 ↦ by
    have h0 := hlo_all 0 y
    rw [ramMarginalSeq_zero, hy0, ENNReal.toReal_zero] at h0
    linarith
  exact ⟨hh0_ne, hlo_all, hbd_all⟩

/-- **Full RAM exponential + RDPF convergence when `0 ≤ Γ* ≤ 2 I`**: combines local exponential
convergence of `ramMarginalSeq` with `th_RAM_of_lagged_contraction` to obtain summable Bregman
errors and full convergence of channel distortion, perception divergence, and mutual information
to $R(D_s, P_s)$. -/
theorem ram_local_exp_convergence_of_gamma_le_two [MeasurableSpace X] [MeasurableSingletonClass X]
    {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) {s_D s_P : ℝ} (hsD : 0 ≤ s_D)
    (hsP : 0 ≤ s_P) (hs_nondeg : 0 < s_P ∨ fRecessionSlope f ≠ ⊤) {p_X hstar : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hhstar : ∀ y, hstar y ≠ 0)
    (hfp : hstar = oamNextMarginal d f p_X s_D s_P hstar)
    (hD : IsUnit (namDistortionTiltMatrix d s_D))
    (hG : ∀ i : X,
      namGammaMatrix f p_X s_P (fun y ↦ (hstar y).toReal) (fun y ↦ (hstar y).toReal) i i ≤ 2) :
    let hr : X → ℝ := fun y ↦ (hstar y).toReal
    let v : PMF X → X → ℝ := fun u y ↦ (u y).toReal
    ∃ α_max ∈ Set.Ico (0 : ℝ) 1,
      ∀ γ ∈ Set.Ioo α_max 1, ∃ δ > 0, ∃ K > 0, ∀ h₀ : PMF X,
        ‖(fun i ↦ (h₀ i).toReal) - hr‖ ≤ δ →
          (∀ n : ℕ, ‖(fun i ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ n i).toReal) - hr‖ ≤
            K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n) ∧
          Summable (fun n ↦ s_P * pmfFDivBregman f p_X
            (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1))
            (v (ramMarginalSeq d f p_X s_D s_P v h₀ n))) ∧
          ∃ Q_inf : DiscreteChannel X X,
            let h_inf := channelOutputPMF p_X Q_inf
            let D_s := expectedDistortion p_X Q_inf d
            let P_s := pmfFDivReal f p_X h_inf
            pmfFDiv f p_X h_inf ≠ ⊤ ∧ Q_inf ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D_s P_s ∧
            channelMutualInfoNat p_X Q_inf = rdpfReal p_X d (pmfFDiv f) D_s P_s ∧
            Tendsto (fun n ↦ expectedDistortion p_X (ramChannelSeq d f p_X s_D s_P v h₀ n) d)
              atTop (𝓝 D_s) ∧
            Tendsto (fun n ↦ pmfFDivReal f p_X
              (channelOutputPMF p_X (ramChannelSeq d f p_X s_D s_P v h₀ n))) atTop (𝓝 P_s) ∧
            Tendsto (fun n ↦ channelMutualInfoNat p_X (ramChannelSeq d f p_X s_D s_P v h₀ n))
              atTop (𝓝 (rdpfReal p_X d (pmfFDiv f) D_s P_s)) := by
  intro hr v
  obtain ⟨α_max, hα_mem, hconv⟩ :=
    ram_marginal_exp_convergence_of_gamma_le_two hf_cvx hf1 hf_c2 d s_D hsP hp hhstar hfp hD hG
  refine ⟨α_max, hα_mem, fun γ hγ ↦ ?_⟩
  obtain ⟨δ, hδ, K, hK, hnear⟩ := hconv γ hγ
  obtain ⟨x₀⟩ := p_X.support_nonempty; have : Nonempty X := ⟨x₀⟩
  let c_lo : ℝ := (Finset.univ.inf'
    (Finset.univ_nonempty_iff.mpr ⟨p_X.support_nonempty.some⟩) hr) / 2
  have hc_pos : 0 < c_lo := by
    dsimp [c_lo]
    have hlt := (Finset.lt_inf'_iff
      (Finset.univ_nonempty_iff.mpr ⟨p_X.support_nonempty.some⟩)).mpr fun i _ ↦
      ENNReal.toReal_pos (hhstar i) (hstar.apply_ne_top i)
    linarith
  refine ⟨δ, hδ, K, hK, fun h₀ hh₀ ↦ ?_⟩
  obtain ⟨hh₀_ne, hlo_all, hbd⟩ := hnear h₀ hh₀
  let M_diff : ℝ := K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * (γ + 1)
  have hrate_diff (n : ℕ) :
      ‖(fun y ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) y).toReal) -
        (fun y ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ n y).toReal)‖ ≤ M_diff * γ ^ n := by
    have hsub : (fun y ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) y).toReal) -
          (fun y ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ n y).toReal) =
        ((fun y ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) y).toReal) - hr) -
          ((fun y ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ n y).toReal) - hr) := by
      ext y; simp only [Pi.sub_apply]; ring
    calc ‖(fun y ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) y).toReal) -
            (fun y ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ n y).toReal)‖
        = ‖((fun y ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) y).toReal) - hr) -
            ((fun y ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ n y).toReal) - hr)‖ := by rw [hsub]
      _ ≤ ‖(fun y ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ (n + 1) y).toReal) - hr‖ +
            ‖(fun y ↦ (ramMarginalSeq d f p_X s_D s_P v h₀ n y).toReal) - hr‖ :=
          norm_sub_le _ _
      _ ≤ K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ (n + 1) +
            K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n :=
          add_le_add (hbd (n + 1)).1 (hbd n).1
      _ = M_diff * γ ^ n := by dsimp [M_diff]; rw [pow_succ']; ring
  obtain ⟨hsum, Q_inf, hfin, hfeas, hrdpf, hD_t, hP_t, hI_t⟩ :=
    th_RAM_of_lagged_contraction hf_cvx hf1 hf_c2 d hsD hsP hs_nondeg hp hh₀_ne hc_pos
      (hα_mem.1.trans hγ.1.le) hγ.2 hlo_all hrate_diff
  exact ⟨fun n ↦ (hbd n).1, hsum, Q_inf, hfin, hfeas, hrdpf, hD_t, hP_t, hI_t⟩

/-- **Theorem `\ref{th: approximation_exponential_interval}` (`main.tex` lines 635–637)**:
along any continuous full-support fixed-point branch `s_P ↦ hBranch s_P` on `[0, sP_max]`
($s_{P,\max} > 0$), there exists `ε' ∈ (0, sP_max)` such that for every
`s_P ∈ [0, sP_max - ε']`, all eigenvalues of $\hat{J}[h^*(s_P)]$ lie in $[0, 1)$ and the lagged
RAM iterates converge locally exponentially fast. -/
theorem exists_interval_ram_exp_convergence_of_continuous_branch [MeasurableSpace X]
    [MeasurableSingletonClass X] {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi 0)) (d : X → X → ℝ) (s_D : ℝ) {sP_max : ℝ}
    (hsP_max : 0 < sP_max) {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0)
    (hD : IsUnit (namDistortionTiltMatrix d s_D)) (hBranch : ℝ → PMF X)
    (hBranch_cont : ContinuousOn (fun s y ↦ (hBranch s y).toReal) (Set.Icc 0 sP_max))
    (hBranch_pos : ∀ s ∈ Set.Icc 0 sP_max, ∀ y, hBranch s y ≠ 0)
    (hBranch_fp : ∀ s ∈ Set.Icc 0 sP_max,
      hBranch s = oamNextMarginal d f p_X s_D s (hBranch s)) :
    ∃ ε' ∈ Set.Ioo (0 : ℝ) sP_max, ∀ s_P ∈ Set.Icc 0 (sP_max - ε'),
      let hr : X → ℝ := fun y ↦ (hBranch s_P y).toReal
      (∀ μ ∈ spectrum ℂ ((ramJacobianMatrix d f p_X s_D s_P hr hr).map Complex.ofReal),
        μ.im = 0 ∧ 0 ≤ μ.re ∧ μ.re < 1) ∧
      ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ K > 0, ∀ h₀ : PMF X,
        ‖(fun i ↦ (h₀ i).toReal) - hr‖ ≤ δ → ∀ n : ℕ,
          ‖(fun i ↦ (ramMarginalSeq d f p_X s_D s_P (fun u y ↦ (u y).toReal) h₀ n i).toReal) -
            hr‖ ≤ K * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n := by
  have hf1_c : ContDiffOn ℝ 1 (deriv f) (Set.Ioi 0) :=
    hf_c2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hf2_cont : ContinuousOn (deriv (deriv f)) (Set.Ioi 0) :=
    (hf1_c.deriv_of_isOpen (m := (0 : ℕ∞)) isOpen_Ioi (by norm_num)).continuousOn
  let γEntry (i : X) (s : ℝ) : ℝ :=
    namGammaMatrix f p_X s (fun y ↦ (hBranch s y).toReal) (fun y ↦ (hBranch s y).toReal) i i
  have hγ_cont (i : X) : ContinuousWithinAt (γEntry i) (Set.Icc 0 sP_max) 0 := by
    have hbc : ContinuousWithinAt (fun s ↦ (hBranch s i).toReal) (Set.Icc 0 sP_max) 0 :=
      (continuous_apply i).continuousAt.comp_continuousWithinAt
        (hBranch_cont 0 ⟨le_rfl, hsP_max.le⟩)
    have h0_pos : 0 < (hBranch 0 i).toReal :=
      ENNReal.toReal_pos (hBranch_pos 0 ⟨le_rfl, hsP_max.le⟩ i) ((hBranch 0).apply_ne_top i)
    have hpi_pos : 0 < (p_X i).toReal := ENNReal.toReal_pos (hp i) (p_X.apply_ne_top i)
    have hcp : ContinuousWithinAt (fun _ : ℝ ↦ (p_X i).toReal) (Set.Icc 0 sP_max) 0 :=
      continuousWithinAt_const
    have hcp2 : ContinuousWithinAt (fun _ : ℝ ↦ (p_X i).toReal ^ 2) (Set.Icc 0 sP_max) 0 :=
      continuousWithinAt_const
    have hquot : ContinuousWithinAt (fun s ↦ (p_X i).toReal / (hBranch s i).toReal)
        (Set.Icc 0 sP_max) 0 := hcp.div hbc h0_pos.ne'
    have hderiv_c : ContinuousWithinAt
        (fun s ↦ deriv (deriv f) ((p_X i).toReal / (hBranch s i).toReal))
        (Set.Icc 0 sP_max) 0 :=
      (hf2_cont.continuousAt (Ioi_mem_nhds (div_pos hpi_pos h0_pos))).comp_continuousWithinAt
        (f := fun s ↦ (p_X i).toReal / (hBranch s i).toReal) hquot
    have hdiv_c : ContinuousWithinAt
        (fun s ↦ s * (hBranch s i).toReal * ((p_X i).toReal ^ 2 / (hBranch s i).toReal ^ 3) *
          deriv (deriv f) ((p_X i).toReal / (hBranch s i).toReal)) (Set.Icc 0 sP_max) 0 :=
      (((continuousWithinAt_id.mul hbc).mul
        (hcp2.div (hbc.pow 3) (pow_ne_zero 3 h0_pos.ne'))).mul hderiv_c)
    simpa only [γEntry, namGammaMatrix_apply, ↓reduceIte] using hdiv_c
  have hγ0 (i : X) : γEntry i 0 = 0 := by simp [γEntry, namGammaMatrix_apply]
  have hev : ∀ᶠ s in 𝓝[Set.Icc 0 sP_max] 0, ∀ i : X, γEntry i s ≤ 1 := by
    rw [eventually_all]; intro i
    have hlt : ∀ᶠ s in 𝓝[Set.Icc 0 sP_max] 0, γEntry i s < 1 :=
      (hγ_cont i).eventually (Iio_mem_nhds (by rw [hγ0 i]; exact zero_lt_one))
    exact hlt.mono fun _ h ↦ h.le
  obtain ⟨δ_s, hδ_s, hball_s⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
  let η : ℝ := min (sP_max / 2) (δ_s / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_lt : η < sP_max := (min_le_left _ _).trans_lt (half_lt_self hsP_max)
  refine ⟨sP_max - η, ⟨sub_pos.mpr hη_lt, sub_lt_self sP_max hη_pos⟩, fun s_P hs_P ↦ ?_⟩
  have hs_mem : s_P ∈ Set.Icc 0 sP_max := ⟨hs_P.1, hs_P.2.trans (by linarith)⟩
  have hs_ball : s_P ∈ Metric.ball 0 δ_s := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs_P.1]
    have hlt_δ : η < δ_s := (min_le_right _ _).trans_lt (half_lt_self hδ_s)
    have hs_le : s_P ≤ η := by linarith [hs_P.2]
    exact hs_le.trans_lt hlt_δ
  have hG1 : ∀ i : X, γEntry i s_P ≤ 1 := hball_s ⟨hs_ball, hs_mem⟩
  have hG2 : ∀ i : X, γEntry i s_P ≤ 2 := fun i ↦ (hG1 i).trans one_le_two
  refine ⟨spectrum_ramJacobianMatrix_mem_Ico hf_cvx hf1 hf_c2 d s_D hs_P.1 hp
    (hBranch_pos s_P hs_mem) (hBranch_fp s_P hs_mem) hD hG1, ?_⟩
  obtain ⟨α_max, hα_mem, hconv⟩ := ram_marginal_exp_convergence_of_gamma_le_two hf_cvx hf1 hf_c2
    d s_D hs_P.1 hp (hBranch_pos s_P hs_mem) (hBranch_fp s_P hs_mem) hD hG2
  let γ : ℝ := (1 + α_max) / 2
  have hγ_mem : γ ∈ Set.Ioo α_max 1 :=
    ⟨by dsimp [γ]; linarith [hα_mem.2], by dsimp [γ]; linarith [hα_mem.2]⟩
  obtain ⟨δ, hδ, K, hK, hnear⟩ := hconv γ hγ_mem
  exact ⟨γ, ⟨hα_mem.1.trans_lt hγ_mem.1, hγ_mem.2⟩, δ, hδ, K, hK,
    fun h₀ hh₀ n ↦ ((hnear h₀ hh₀).2.2 n).1⟩

/-- **Counterexample (`main.tex` lines 1285–1294)**: the explicit formula in
`\label{proof: approximation_exponential_interval}` setting
$\varepsilon' = \min\{s_{P,\max}, \frac{1}{f''(0)}(\theta_{\max}^{-1} - 1)\}$ does not
guarantee $0 \le \{\theta_{a,i}\} < 1$ on $I_{s_P}^{\varepsilon'} = [0, s_{P,\max} - \varepsilon']$.
Explicit counterexample on `Bool` with $p_X = \mathrm{Unif}(\mathrm{Bool})$, Hamming distortion,
$s_D = \log 3$, $f(t) = (t - 1)^2 + 10(t - 1)^4$, and $s_{P,\max} = 4$: at $s_P = 4$,
$h^* = p_X$ is a fixed point with $\theta_{\max} = 3/28$, giving $\varepsilon' = 25/366 < 4$; yet
at $s_P = 2 \in [0, 4 - 25/366]$, $\hat{J}[p_X]$ has real eigenvalue $-9/4 < 0$. -/
theorem not_approx_exp_interval_of_formula :
    ∃ (f : ℝ → ℝ) (d : Bool → Bool → ℝ) (p_X hstar : PMF Bool) (s_D sP_max θ_max : ℝ),
      ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧ ContDiff ℝ 2 f ∧ 0 < deriv (deriv f) 0 ∧
      (∀ x y, 0 ≤ d x y) ∧ (∀ x, p_X x ≠ 0) ∧ (∀ y, hstar y ≠ 0) ∧ hstar = p_X ∧
      0 < s_D ∧ 0 < sP_max ∧ IsUnit (namDistortionTiltMatrix d s_D) ∧
      hstar = oamNextMarginal d f p_X s_D sP_max hstar ∧
      θ_max ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsGreatest {r : ℝ | (r : ℂ) ∈ spectrum ℂ
        ((oamImplicitJacobian d f p_X s_D sP_max fun y ↦ (hstar y).toReal).map Complex.ofReal)}
        θ_max ∧
      let ε' : ℝ := min sP_max ((1 / deriv (deriv f) 0) * (1 / θ_max - 1))
      0 < ε' ∧ ε' < sP_max ∧
      ∃ s_P ∈ Set.Icc (0 : ℝ) (sP_max - ε'),
        hstar = oamNextMarginal d f p_X s_D s_P hstar ∧
        ∃ μ ∈ spectrum ℂ ((ramJacobianMatrix d f p_X s_D s_P
          (fun y ↦ (hstar y).toReal) (fun y ↦ (hstar y).toReal)).map Complex.ofReal),
          μ.im = 0 ∧ μ.re < 0 := by
  let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2 + 10 * (t - 1) ^ 4
  have hd1 (t : ℝ) : deriv f t = 2 * (t - 1) + 40 * (t - 1) ^ 3 := by
    have hd : HasDerivAt f (2 * (t - 1) ^ 1 * 1 + 10 * (4 * (t - 1) ^ 3 * 1)) t :=
      (((hasDerivAt_id t).sub_const 1).pow 2).add
        ((((hasDerivAt_id t).sub_const 1).pow 4).const_mul 10)
    rw [hd.deriv]; ring
  have hd2 (t : ℝ) : deriv (deriv f) t = 2 + 120 * (t - 1) ^ 2 := by
    rw [funext hd1]
    have hd : HasDerivAt (fun x : ℝ ↦ 2 * (x - 1) + 40 * (x - 1) ^ 3)
        (2 * 1 + 40 * (3 * (t - 1) ^ 2 * 1)) t :=
      (((hasDerivAt_id t).sub_const 1).const_mul 2).add
        ((((hasDerivAt_id t).sub_const 1).pow 3).const_mul 40)
    rw [hd.deriv]; ring
  have hf_c2 : ContDiff ℝ 2 f := by
    have hc2 : ContDiff ℝ 2 (fun t : ℝ ↦ (t - 1) ^ 2) := (contDiff_id.sub contDiff_const).pow 2
    have hc4 : ContDiff ℝ 2 (fun t : ℝ ↦ 10 * (t - 1) ^ 4) :=
      contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 4)
    exact hc2.add hc4
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) f := by
    have hc2 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ (t - 1) ^ 2) :=
      (Even.convexOn_pow (by decide : Even 2)).comp_affineMap
        (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1)
    have hc4 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ 10 * (t - 1) ^ 4) :=
      ((Even.convexOn_pow (by decide : Even 4)).comp_affineMap
        (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1)).smul (by norm_num)
    exact (hc2.add hc4).subset (Set.subset_univ _) (convex_Ioi 0)
  let d : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
  have hd_nn : ∀ x y : Bool, 0 ≤ d x y := fun x y ↦ by dsimp [d]; split_ifs <;> norm_num
  let p_X : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2))
    (bool_pmf_sum_local (by norm_num) (by norm_num) (by norm_num))
  let s_D : ℝ := Real.log 3
  let sP_max : ℝ := 4
  have hp_ne : ∀ x, p_X x ≠ 0 := by rintro (_ | _) <;> simp [p_X]
  have hp_val (x : Bool) : (p_X x).toReal = 1 / 2 := by simp [p_X]
  have hsD_pos : 0 < s_D := Real.log_pos (by norm_num)
  have hD : IsUnit (namDistortionTiltMatrix d s_D) :=
    isUnit_namDistortionTiltMatrix_hamming hsD_pos
  have hexp : Real.exp (-s_D) = 1 / 3 := by
    dsimp [s_D]; rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hA (s_P : ℝ) (x y : Bool) :
      rdpfTiltA d f p_X s_D s_P (fun b ↦ (p_X b).toReal) x y =
        if x = y then 1 else 1 / 3 := by
    rw [rdpfTiltA_def, fDivDualTilt_def, hp_val, div_self (by norm_num)]
    have hf1_eq : f 1 = 0 := by simp [f]
    have hd1_1 : deriv f 1 = 0 := by rw [hd1]; norm_num
    rw [hf1_eq, hd1_1, one_mul, sub_zero, mul_zero, sub_zero]
    by_cases hxy : x = y
    · simp [d, hxy]
    · simp [d, hxy, hexp]
  have hZ (s_P : ℝ) (x : Bool) :
      ∑ k : Bool, (p_X k).toReal * rdpfTiltA d f p_X s_D s_P (fun b ↦ (p_X b).toReal) x k =
        2 / 3 := by
    rw [Fintype.sum_bool, hp_val, hp_val, hA, hA]; cases x <;> norm_num
  have hc1 (s_P : ℝ) (y : Bool) :
      rdpfCoeffC d f p_X s_D s_P (fun b ↦ (p_X b).toReal) (fun b ↦ (p_X b).toReal) y = 1 := by
    rw [rdpfCoeffC_def, Fintype.sum_bool, hp_val, hp_val, hZ, hZ, hA, hA]
    cases y <;> norm_num
  have hfp (s_P : ℝ) (hsP : 0 ≤ s_P) : p_X = oamNextMarginal d f p_X s_D s_P p_X := by
    refine (namRootMap_oamNextMarginal (f := f) hf_cvx (by simp [f])
      (hf_c2.differentiable (by norm_num)).differentiableOn
      d (s_D := s_D) hsP hp_ne hp_ne).2 p_X ?_
    ext y; simp only [namRootMap_def, hc1 s_P y, Pi.zero_apply]; ring
  let hr : Bool → ℝ := fun y ↦ (p_X y).toReal
  have hM_val (s_P : ℝ) : namMMatrix d f p_X s_D s_P hr hr =
      Matrix.of fun i j : Bool ↦ if i = j then (5 / 8 : ℝ) else (3 / 8 : ℝ) := by
    ext i j; rw [namMMatrix_apply, Fintype.sum_bool]; dsimp only [hr]
    rw [hZ, hZ, hA, hA, hA, hA]; simp only [hp_val, Matrix.of_apply]
    cases i <;> cases j <;> simp <;> norm_num
  have hG_entries (s_P : ℝ) (i j : Bool) :
      namGammaMatrix f p_X s_P hr hr i j = if i = j then 2 * s_P else 0 := by
    rw [namGammaMatrix_apply]; dsimp only [hr]
    rw [hp_val, div_self (by norm_num), hd2]
    by_cases hij : i = j
    · simp [hij]; ring
    · simp [hij]
  let J4 := oamImplicitJacobian d f p_X s_D sP_max hr
  have hJ4_eq :
      J4 = Matrix.of fun i j : Bool ↦ if i = j then (3 / 56 : ℝ) else (-(3 / 56) : ℝ) := by
    have hinv :
        (1 + (1 - namMMatrix d f p_X s_D sP_max hr hr) * namGammaMatrix f p_X sP_max hr hr) *
          Matrix.of (fun i j : Bool ↦ if i = j then (3 / 56 : ℝ) else (-(3 / 56) : ℝ)) =
          1 - namMMatrix d f p_X s_D sP_max hr hr := by
      rw [hM_val sP_max]
      ext i j; rw [Matrix.mul_apply, Fintype.sum_bool]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Fintype.sum_bool,
        Matrix.sub_apply, hG_entries, Matrix.of_apply, sP_max]
      cases i <;> cases j <;> simp <;> norm_num
    have hu4 : IsUnit (1 + (1 - namMMatrix d f p_X s_D sP_max hr hr) *
        namGammaMatrix f p_X sP_max hr hr) :=
      isUnit_one_add_one_sub_namMMatrix_mul_gamma hf_cvx (by simp [f])
        hf_c2.contDiffOn d s_D (by norm_num) hp_ne hp_ne (hfp sP_max (by norm_num))
    dsimp only [J4]; rw [oamImplicitJacobian_def]
    conv_lhs => rhs; rw [← hinv]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu4),
      Matrix.one_mul]
  have hJ4_spec : IsGreatest {r : ℝ | (r : ℂ) ∈ spectrum ℂ (J4.map Complex.ofReal)} (3 / 28) := by
    have hv_ne : (fun b : Bool ↦ if b then (1 : ℂ) else -1) ≠ 0 := by
      intro h0; have h1 := congrFun h0 true; norm_num at h1
    have hv_eig : (J4.map Complex.ofReal) *ᵥ (fun b : Bool ↦ if b then (1 : ℂ) else -1) =
        ((3 / 28 : ℝ) : ℂ) • (fun b : Bool ↦ if b then (1 : ℂ) else -1) := by
      ext b; simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Matrix.map_apply, hJ4_eq,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      cases b <;> norm_num
    refine ⟨Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hv_ne, hv_eig⟩,
      fun r hr_mem ↦ ?_⟩
    obtain ⟨v, hv, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hr_mem
    have h0 := congrFun heig false; have h1 := congrFun heig true
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Matrix.map_apply, hJ4_eq,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte] at h0 h1
    push_cast at h0 h1
    by_cases hsum : v true + v false = 0
    · have hvt : v true ≠ 0 := fun ht ↦ hv (funext fun b ↦ by
        have hvf0 : v false = 0 := by linear_combination hsum - ht
        cases b <;> simp only [Pi.zero_apply]
        · exact hvf0
        · exact ht)
      have hvf : v false = -v true := eq_neg_of_add_eq_zero_right hsum
      rw [hvf] at h1
      have h3 : (((3 / 28 : ℝ) - r : ℝ) : ℂ) * v true = 0 := by push_cast; linear_combination h1
      rcases mul_eq_zero.mp h3 with hdiff | h0'
      · exact le_of_eq (by linarith [Complex.ofReal_eq_zero.mp hdiff])
      · exact absurd h0' hvt
    · have hsum_eq : (r : ℂ) * (v true + v false) = 0 := by linear_combination -(h0 + h1)
      have hr0 : r = 0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hsum_eq).resolve_right hsum)
      rw [hr0]; norm_num
  have hd2_0 : deriv (deriv f) 0 = 122 := by rw [hd2]; norm_num
  have hε_eq : min sP_max ((1 / deriv (deriv f) 0) * (1 / (3 / 28 : ℝ) - 1)) = 25 / 366 := by
    rw [hd2_0]; norm_num
  let Jhat2 := ramJacobianMatrix d f p_X s_D 2 hr hr
  have hJ2_eig : ((-(9 / 4 : ℝ) : ℝ) : ℂ) ∈ spectrum ℂ (Jhat2.map Complex.ofReal) := by
    have hv_ne : (fun b : Bool ↦ if b then (1 : ℂ) else -1) ≠ 0 := by
      intro h0; have h1 := congrFun h0 true; norm_num at h1
    refine Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hv_ne, ?_⟩
    dsimp only [Jhat2]; rw [ramJacobianMatrix_def, hM_val 2]
    ext b; simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, Matrix.map_apply,
      Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, hG_entries, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul]
    cases b <;> simp <;> norm_num
  refine ⟨f, d, p_X, p_X, s_D, sP_max, 3 / 28, hf_cvx, by simp [f], hf_c2,
    by rw [hd2_0]; norm_num, hd_nn, hp_ne, hp_ne, rfl, hsD_pos, by norm_num, hD,
    hfp sP_max (by norm_num), ⟨by norm_num, by norm_num⟩, hJ4_spec, ?_, ?_, 2, ?_,
    hfp 2 (by norm_num), -(9 / 4 : ℝ), ?_, ?_, by norm_num⟩
  · rw [hε_eq]; norm_num
  · rw [hε_eq]; norm_num
  · rw [hε_eq]; exact ⟨by norm_num, by norm_num⟩
  · simpa [Complex.ofReal_neg] using hJ2_eig
  · simp

end RAMConvergenceRate

end Papers.arxiv_2408_15015
end
