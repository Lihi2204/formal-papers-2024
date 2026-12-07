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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Weighted-Norm Spectral Contraction and Local Exponential Convergence

Abstract local exponential convergence results on `PMF X` for smooth fixed-point maps whose
Jacobian admits a symmetric $Q^{-1/2} J Q^{1/2}$ bound:
1. `isSymm_dotProduct_mulVec_norm_sq_le`: $\ell^2$ norm bound for real symmetric matrices.
2. `local_exp_rate_of_strictFDerivAt`: $C^1$ local exponential convergence at any rate
   $\gamma \in (\rho_J, 1)$.
3. `local_exp_rate_of_contDiff`: $C^2$ sharp endpoint convergence at any rate
   $\gamma \in [\rho_J, 1)$ via the telescoping product bound $\prod (1 + C \rho^m)$.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter Real Set
open scoped BigOperators Matrix Topology

section ContractionHelpers
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- For any real symmetric matrix $S$ whose eigenvalues all satisfy $|\lambda_j| \le \rho$,
we have $\|S w\|_2^2 \le \rho^2 \|w\|_2^2$. -/
theorem isSymm_dotProduct_mulVec_norm_sq_le {S : Matrix X X ℝ} (hS : S.IsSymm) {ρ : ℝ}
    (heig : ∀ j : X, |(Matrix.isHermitian_iff_isSymm.mpr hS).eigenvalues j| ≤ ρ)
    (w : X → ℝ) :
    (S *ᵥ w) ⬝ᵥ (S *ᵥ w) ≤ ρ ^ 2 * (w ⬝ᵥ w) := by
  let hSh := Matrix.isHermitian_iff_isSymm.mpr hS
  let b := hSh.eigenvectorBasis
  let wE : EuclideanSpace ℝ X := WithLp.toLp 2 w
  let c : X → ℝ := fun j ↦ inner ℝ (b j) wE
  have hwE : ∑ j : X, c j • b j = wE := b.sum_repr' wE
  have hSwE : Matrix.toEuclideanLin S wE = ∑ j : X, (c j * hSh.eigenvalues j) • b j := by
    calc Matrix.toEuclideanLin S wE
        = Matrix.toEuclideanLin S (∑ j : X, c j • b j) := by rw [hwE]
      _ = ∑ j : X, c j • Matrix.toEuclideanLin S (b j) := by simp [map_sum, map_smul]
      _ = ∑ j : X, (c j * hSh.eigenvalues j) • b j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply,
            show b j = hSh.eigenvectorBasis j from rfl,
            hSh.mulVec_eigenvectorBasis, WithLp.toLp_smul, smul_smul]
  have hnorm_sum (d : X → ℝ) :
      inner ℝ (∑ i : X, d i • b i) (∑ j : X, d j • b j) = ∑ i : X, d i ^ 2 := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    simp [real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal, mul_ite, sq]
  have hSw_dot : (S *ᵥ w) ⬝ᵥ (S *ᵥ w) = ∑ j : X, (c j * hSh.eigenvalues j) ^ 2 := by
    have hL : Matrix.toEuclideanLin S wE = WithLp.toLp 2 (S *ᵥ w) := by
      rw [Matrix.toEuclideanLin.eq_def, Matrix.toLpLin_apply]
    have h1 := congrArg (fun x ↦ inner ℝ x x) hSwE
    rw [hL, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hnorm_sum] at h1
    exact h1
  have hw_dot : w ⬝ᵥ w = ∑ j : X, c j ^ 2 := by
    have h1 := congrArg (fun x ↦ inner ℝ x x) hwE.symm
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hnorm_sum] at h1
    exact h1
  rw [hSw_dot, hw_dot, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_pow, mul_comm (ρ ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (c j))
  rw [← sq_abs (hSh.eigenvalues j)]
  exact pow_le_pow_left₀ (abs_nonneg _) (heig j) 2

private noncomputable def qWeightedNorm (h v : X → ℝ) : ℝ :=
  ‖WithLp.toLp 2 ((Matrix.diagonal fun i ↦ (Real.sqrt (h i))⁻¹) *ᵥ v)‖

private lemma qWeightedNorm_nonneg (h v : X → ℝ) : 0 ≤ qWeightedNorm h v := norm_nonneg _

private lemma qWeightedNorm_add_le (h u v : X → ℝ) :
    qWeightedNorm h (u + v) ≤ qWeightedNorm h u + qWeightedNorm h v := by
  dsimp only [qWeightedNorm]
  rw [Matrix.mulVec_add, WithLp.toLp_add]
  exact norm_add_le _ _

private lemma norm_mulVec_le_of_sim [Nonempty X] {h : X → ℝ} (hh : ∀ i, 0 < h i)
    {J : Matrix X X ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsim : let Qsqrt := Matrix.diagonal fun i ↦ Real.sqrt (h i)
      ∀ w : X → ℝ, ((Qsqrt⁻¹ * J * Qsqrt) *ᵥ w) ⬝ᵥ ((Qsqrt⁻¹ * J * Qsqrt) *ᵥ w) ≤
        ρ ^ 2 * (w ⬝ᵥ w)) :
    ∃ Rmax C_Q : ℝ, 0 < Rmax ∧ 0 < C_Q ∧
      (∀ v, ‖v‖ ≤ Rmax * qWeightedNorm h v) ∧
      (∀ v, qWeightedNorm h v ≤ C_Q * ‖v‖) ∧
      (∀ v, qWeightedNorm h (J *ᵥ v) ≤ ρ * qWeightedNorm h v) := by
  let Qsqrt := Matrix.diagonal fun i ↦ Real.sqrt (h i)
  let Qinv := Matrix.diagonal fun i ↦ (Real.sqrt (h i))⁻¹
  let Rmax : ℝ := Real.sqrt (Finset.univ.sup' Finset.univ_nonempty h)
  let C_Q : ℝ := Real.sqrt (∑ i : X, (h i)⁻¹)
  have hQ_u : IsUnit Qsqrt :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦
      isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mpr (hh i)).ne')
  have hQinv : Qsqrt⁻¹ = Qinv := Matrix.inv_eq_left_inv <| by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one
    simp [(Real.sqrt_pos.mpr (hh _)).ne']
  have hR_pos : 0 < Rmax := Real.sqrt_pos.mpr
    ((Finset.lt_sup'_iff Finset.univ_nonempty).mpr ⟨Classical.arbitrary X, Finset.mem_univ _,
      hh _⟩)
  have hC_pos : 0 < C_Q := Real.sqrt_pos.mpr <| by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty X)
    exact lt_of_lt_of_le (inv_pos.mpr (hh i₀))
      (Finset.single_le_sum (fun i _ ↦ (inv_pos.mpr (hh i)).le) (Finset.mem_univ i₀))
  have hq_sq (v : X → ℝ) : qWeightedNorm h v ^ 2 = (Qinv *ᵥ v) ⬝ᵥ (Qinv *ᵥ v) := by
    dsimp only [qWeightedNorm]; rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq, Qinv]
  have hq_le (v : X → ℝ) : ‖v‖ ≤ Rmax * qWeightedNorm h v := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hR_pos.le (qWeightedNorm_nonneg h v))).mpr
      fun i ↦ ?_
    have hi_le : (Qinv *ᵥ v) i ^ 2 ≤ (Qinv *ᵥ v) ⬝ᵥ (Qinv *ᵥ v) := by
      rw [dotProduct]; simp_rw [← sq]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hhi_le : h i ≤ Finset.univ.sup' Finset.univ_nonempty h :=
      Finset.le_sup' h (Finset.mem_univ i)
    have hvi : |v i| = Real.sqrt (h i) * |(Qinv *ᵥ v) i| := by
      dsimp only [Qinv]; rw [Matrix.mulVec_diagonal, abs_mul, abs_inv,
        abs_of_pos (Real.sqrt_pos.mpr (hh i)), ← mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hh i)).ne', one_mul]
    have hsq_abs : |(Qinv *ᵥ v) i| ≤ qWeightedNorm h v := by
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq (qWeightedNorm_nonneg h v), hq_sq]
      exact Real.sqrt_le_sqrt hi_le
    rw [Real.norm_eq_abs, hvi]
    exact mul_le_mul (Real.sqrt_le_sqrt hhi_le) hsq_abs (abs_nonneg _) hR_pos.le
  have hq_ge (v : X → ℝ) : qWeightedNorm h v ≤ C_Q * ‖v‖ := by
    have hsum : (Qinv *ᵥ v) ⬝ᵥ (Qinv *ᵥ v) ≤ (∑ i : X, (h i)⁻¹) * ‖v‖ ^ 2 := by
      rw [dotProduct, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [Qinv]; rw [Matrix.mulVec_diagonal]
      have hsq : ((Real.sqrt (h i))⁻¹ * v i) * ((Real.sqrt (h i))⁻¹ * v i) =
          (h i)⁻¹ * v i ^ 2 := by
        rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (hh i).le]; ring
      rw [hsq]
      exact mul_le_mul_of_nonneg_left (by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2)
        (inv_pos.mpr (hh i)).le
    rw [← Real.sqrt_sq (qWeightedNorm_nonneg h v), hq_sq]
    calc Real.sqrt ((Qinv *ᵥ v) ⬝ᵥ (Qinv *ᵥ v))
        ≤ Real.sqrt ((∑ i : X, (h i)⁻¹) * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsum
      _ = C_Q * ‖v‖ := by
          rw [Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (hh i)).le),
            Real.sqrt_sq (norm_nonneg _)]
  have hJ_q (v : X → ℝ) : qWeightedNorm h (J *ᵥ v) ≤ ρ * qWeightedNorm h v := by
    let w := Qinv *ᵥ v
    have hw_eq : Qsqrt *ᵥ w = v := by
      dsimp only [w]; rw [← hQinv, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u),
        Matrix.one_mulVec]
    have hJw : Qinv *ᵥ (J *ᵥ v) = (Qsqrt⁻¹ * J * Qsqrt) *ᵥ w := by
      rw [← hQinv]; conv_lhs => rw [← hw_eq]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hdot := hsim w
    rw [← hJw, ← hq_sq, ← hq_sq] at hdot
    rw [← Real.sqrt_sq (qWeightedNorm_nonneg h (J *ᵥ v))]
    exact (Real.sqrt_le_sqrt hdot).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ, Real.sqrt_sq (qWeightedNorm_nonneg h v)])
  exact ⟨Rmax, C_Q, hR_pos, hC_pos, hq_le, hq_ge, hJ_q⟩

/-- **Local exponential convergence for $C^1$ / strictly Fréchet-differentiable maps**
whenever $\gamma \in (\rho_J, 1)$. -/
theorem local_exp_rate_of_strictFDerivAt [Nonempty X] {T : PMF X → PMF X} {S : (X → ℝ) → (X → ℝ)}
    {hstar : PMF X} (hhstar : ∀ y, hstar y ≠ 0) {J : Matrix X X ℝ} {ρ_J : ℝ}
    (hρ0 : 0 ≤ ρ_J)
    (hsim : let Qsqrt := Matrix.diagonal fun i ↦ Real.sqrt (hstar i).toReal
      ∀ w : X → ℝ, ((Qsqrt⁻¹ * J * Qsqrt) *ᵥ w) ⬝ᵥ ((Qsqrt⁻¹ * J * Qsqrt) *ᵥ w) ≤
        ρ_J ^ 2 * (w ⬝ᵥ w))
    (hS_fd : HasStrictFDerivAt S (Matrix.toLin' J).toContinuousLinearMap fun i ↦ (hstar i).toReal)
    (hS_fp : S (fun i ↦ (hstar i).toReal) = fun i ↦ (hstar i).toReal)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hagree : ∀ h : PMF X, (fun i ↦ (h i).toReal) ∈ Metric.ball (fun i ↦ (hstar i).toReal) δ₀ →
      (fun i ↦ (T h i).toReal) = S (fun i ↦ (h i).toReal))
    {γ : ℝ} (hγ_lo : ρ_J < γ) (hγ_hi : γ < 1) :
    ∃ δ > 0, ∃ K > 0, ∀ h₀ : PMF X,
      ‖(fun i ↦ (h₀ i).toReal) - (fun i ↦ (hstar i).toReal)‖ ≤ δ → ∀ n : ℕ,
        ‖(fun i ↦ (T^[n] h₀ i).toReal) - (fun i ↦ (hstar i).toReal)‖ ≤
          K * ‖(fun i ↦ (h₀ i).toReal) - (fun i ↦ (hstar i).toReal)‖ * γ ^ n ∧
        ((fun i ↦ (h₀ i).toReal) ≠ (fun i ↦ (hstar i).toReal) →
          ‖(fun i ↦ (T^[n] h₀ i).toReal) - (fun i ↦ (hstar i).toReal)‖ <
            K * ‖(fun i ↦ (h₀ i).toReal) - (fun i ↦ (hstar i).toReal)‖ * γ ^ n) := by
  let hr : X → ℝ := fun i ↦ (hstar i).toReal
  have hh_pos : ∀ i, 0 < hr i := fun i ↦ ENNReal.toReal_pos (hhstar i) (hstar.apply_ne_top i)
  obtain ⟨Rmax, C_Q, hR_pos, hC_pos, hq_le, hq_ge, hJ_q⟩ :=
    norm_mulVec_le_of_sim hh_pos hρ0 hsim
  let ε : ℝ := (γ - ρ_J) / (2 * C_Q * Rmax)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hγ_lo) (by positivity)
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hS_fd.hasFDerivAt.isLittleO.bound hε_pos)
  let δ_q : ℝ := (min δ₀ δ₁) / (2 * Rmax)
  have hδq_pos : 0 < δ_q := div_pos (lt_min hδ₀ hδ₁) (by positivity)
  let δ : ℝ := δ_q / C_Q
  have hδ_pos : 0 < δ := div_pos hδq_pos hC_pos
  have hstep (v : X → ℝ) (hv : qWeightedNorm hr (v - hr) ≤ δ_q) :
      v ∈ Metric.ball hr (min δ₀ δ₁) ∧
      qWeightedNorm hr (S v - hr) ≤ γ * qWeightedNorm hr (v - hr) := by
    have hv_ball : v ∈ Metric.ball hr (min δ₀ δ₁) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖v - hr‖ ≤ Rmax * δ_q := (hq_le (v - hr)).trans (by gcongr)
      have h2 : Rmax * δ_q = min δ₀ δ₁ / 2 := by dsimp [δ_q]; field_simp [hR_pos.ne']
      linarith [lt_min hδ₀ hδ₁]
    refine ⟨hv_ball, ?_⟩
    have hrem : ‖S v - hr - J *ᵥ (v - hr)‖ ≤ ε * ‖v - hr‖ := by
      have h0 := hball₁ v (Metric.ball_subset_ball (min_le_right _ _) hv_ball)
      have hlin : (LinearMap.toContinuousLinearMap (Matrix.toLin' J))
          (v - fun i ↦ (hstar i).toReal) = J *ᵥ (v - hr) := rfl
      rw [hS_fp, hlin] at h0
      exact h0
    have hrem_q :
        qWeightedNorm hr (S v - hr - J *ᵥ (v - hr)) ≤
          ((γ - ρ_J) / 2) * qWeightedNorm hr (v - hr) := by
      have h1 : qWeightedNorm hr (S v - hr - J *ᵥ (v - hr)) ≤ C_Q * (ε * ‖v - hr‖) :=
        (hq_ge _).trans (mul_le_mul_of_nonneg_left hrem hC_pos.le)
      have h2 : C_Q * (ε * ‖v - hr‖) ≤ C_Q * (ε * (Rmax * qWeightedNorm hr (v - hr))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hq_le (v - hr)) hε_pos.le) hC_pos.le
      refine (h1.trans h2).trans_eq ?_
      dsimp [ε]; field_simp [hC_pos.ne', hR_pos.ne']
    have hsplit : S v - hr = J *ᵥ (v - hr) + (S v - hr - J *ᵥ (v - hr)) := by ext i; simp
    have hsplit_q : qWeightedNorm hr (S v - hr) ≤
        qWeightedNorm hr (J *ᵥ (v - hr)) + qWeightedNorm hr (S v - hr - J *ᵥ (v - hr)) := by
      calc qWeightedNorm hr (S v - hr)
          = qWeightedNorm hr (J *ᵥ (v - hr) + (S v - hr - J *ᵥ (v - hr))) := by rw [← hsplit]
        _ ≤ qWeightedNorm hr (J *ᵥ (v - hr)) + qWeightedNorm hr (S v - hr - J *ᵥ (v - hr)) :=
            qWeightedNorm_add_le hr _ _
    calc qWeightedNorm hr (S v - hr)
        ≤ qWeightedNorm hr (J *ᵥ (v - hr)) + qWeightedNorm hr (S v - hr - J *ᵥ (v - hr)) :=
          hsplit_q
      _ ≤ ρ_J * qWeightedNorm hr (v - hr) + ((γ - ρ_J) / 2) * qWeightedNorm hr (v - hr) :=
          add_le_add (hJ_q _) hrem_q
      _ = ((ρ_J + γ) / 2) * qWeightedNorm hr (v - hr) := by ring
      _ ≤ γ * qWeightedNorm hr (v - hr) :=
          mul_le_mul_of_nonneg_right (by linarith) (qWeightedNorm_nonneg hr _)
  let K : ℝ := 2 * Rmax * C_Q
  have hK_pos : 0 < K := by positivity
  refine ⟨δ, hδ_pos, K, hK_pos, fun h₀ hh₀ n ↦ ?_⟩
  have hq0_le : qWeightedNorm hr ((fun i ↦ (h₀ i).toReal) - hr) ≤ δ_q := by
    calc qWeightedNorm hr ((fun i ↦ (h₀ i).toReal) - hr)
        ≤ C_Q * ‖(fun i ↦ (h₀ i).toReal) - hr‖ := hq_ge _
      _ ≤ C_Q * δ := mul_le_mul_of_nonneg_left hh₀ hC_pos.le
      _ = δ_q := by dsimp [δ]; field_simp [hC_pos.ne']
  have hind : ∀ k : ℕ, qWeightedNorm hr ((fun i ↦ (T^[k] h₀ i).toReal) - hr) ≤
      γ ^ k * qWeightedNorm hr ((fun i ↦ (h₀ i).toReal) - hr) := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      have hm_q : qWeightedNorm hr ((fun i ↦ (T^[m] h₀ i).toReal) - hr) ≤ δ_q :=
        ih.trans (mul_le_of_le_one_left (qWeightedNorm_nonneg hr _)
          (pow_le_one₀ (hρ0.trans hγ_lo.le) hγ_hi.le)) |>.trans hq0_le
      obtain ⟨hm_ball, hm_step⟩ := hstep _ hm_q
      have hsucc : (fun i ↦ (T^[m + 1] h₀ i).toReal) = S (fun i ↦ (T^[m] h₀ i).toReal) := by
        rw [Function.iterate_succ_apply']
        exact hagree _ ((Metric.ball_subset_ball (min_le_left _ _)) hm_ball)
      rw [hsucc, pow_succ', mul_assoc]
      exact hm_step.trans (mul_le_mul_of_nonneg_left ih (hρ0.trans hγ_lo.le))
  have hmain : ‖(fun i ↦ (T^[n] h₀ i).toReal) - hr‖ ≤
      Rmax * C_Q * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n := by
    calc ‖(fun i ↦ (T^[n] h₀ i).toReal) - hr‖
        ≤ Rmax * qWeightedNorm hr ((fun i ↦ (T^[n] h₀ i).toReal) - hr) := hq_le _
      _ ≤ Rmax * (γ ^ n * qWeightedNorm hr ((fun i ↦ (h₀ i).toReal) - hr)) :=
          mul_le_mul_of_nonneg_left (hind n) hR_pos.le
      _ ≤ Rmax * (γ ^ n * (C_Q * ‖(fun i ↦ (h₀ i).toReal) - hr‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hq_ge _)
            (pow_nonneg (hρ0.trans hγ_lo.le) n)) hR_pos.le
      _ = Rmax * C_Q * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n := by ring
  refine ⟨hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [mul_pos hR_pos hC_pos]) (norm_nonneg _))
    (pow_nonneg (hρ0.trans hγ_lo.le) n)), fun hne ↦ ?_⟩
  have hpos_rhs : 0 < Rmax * C_Q * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n :=
    mul_pos (mul_pos (mul_pos hR_pos hC_pos) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
      (pow_pos (hρ0.trans_lt hγ_lo) n)
  exact hmain.trans_lt (by dsimp [K]; linarith)

/-- **Sharp-endpoint local exponential convergence for $C^2$ maps** whenever $0 < \rho_J < 1$
and $\gamma \in [\rho_J, 1)$. -/
theorem local_exp_rate_of_contDiff [Nonempty X] {T : PMF X → PMF X} {S : (X → ℝ) → (X → ℝ)}
    {hstar : PMF X} (hhstar : ∀ y, hstar y ≠ 0) {J : Matrix X X ℝ} {ρ_J : ℝ}
    (hρ0 : 0 < ρ_J) (hρ1 : ρ_J < 1)
    (hsim : let Qsqrt := Matrix.diagonal fun i ↦ Real.sqrt (hstar i).toReal
      ∀ w : X → ℝ, ((Qsqrt⁻¹ * J * Qsqrt) *ᵥ w) ⬝ᵥ ((Qsqrt⁻¹ * J * Qsqrt) *ᵥ w) ≤
        ρ_J ^ 2 * (w ⬝ᵥ w))
    (hS_c2 : ContDiffAt ℝ 2 S fun i ↦ (hstar i).toReal)
    (hS_fd : HasStrictFDerivAt S (Matrix.toLin' J).toContinuousLinearMap fun i ↦ (hstar i).toReal)
    (hS_fp : S (fun i ↦ (hstar i).toReal) = fun i ↦ (hstar i).toReal)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hagree : ∀ h : PMF X, (fun i ↦ (h i).toReal) ∈ Metric.ball (fun i ↦ (hstar i).toReal) δ₀ →
      (fun i ↦ (T h i).toReal) = S (fun i ↦ (h i).toReal))
    {γ : ℝ} (hγ_lo : ρ_J ≤ γ) (_hγ_hi : γ < 1) :
    ∃ δ > 0, ∃ K > 0, ∀ h₀ : PMF X,
      ‖(fun i ↦ (h₀ i).toReal) - (fun i ↦ (hstar i).toReal)‖ ≤ δ → ∀ n : ℕ,
        ‖(fun i ↦ (T^[n] h₀ i).toReal) - (fun i ↦ (hstar i).toReal)‖ ≤
          K * ‖(fun i ↦ (h₀ i).toReal) - (fun i ↦ (hstar i).toReal)‖ * γ ^ n ∧
        ((fun i ↦ (h₀ i).toReal) ≠ (fun i ↦ (hstar i).toReal) →
          ‖(fun i ↦ (T^[n] h₀ i).toReal) - (fun i ↦ (hstar i).toReal)‖ <
            K * ‖(fun i ↦ (h₀ i).toReal) - (fun i ↦ (hstar i).toReal)‖ * γ ^ n) := by
  let hr : X → ℝ := fun i ↦ (hstar i).toReal
  have hh_pos : ∀ i, 0 < hr i := fun i ↦ ENNReal.toReal_pos (hhstar i) (hstar.apply_ne_top i)
  obtain ⟨Rmax, C_Q, hR_pos, hC_pos, hq_le, hq_ge, hJ_q⟩ :=
    norm_mulVec_le_of_sim hh_pos hρ0.le hsim
  obtain ⟨U, hU_nhds, hU_c2⟩ := hS_c2.contDiffOn le_rfl (by simp)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let r₀ : ℝ := min (r₁ / 3) (δ₀ / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hS_cb : ContDiffOn ℝ 2 S (Metric.ball hr (2 * r₀)) :=
    hU_c2.mono ((Metric.ball_subset_ball (by linarith [min_le_left (r₁ / 3) (δ₀ / 2)])).trans
      hr₁_sub)
  have hf_c1 : ContDiffOn ℝ 1 (fderiv ℝ S) (Metric.ball hr (2 * r₀)) :=
    hS_cb.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  obtain ⟨L₂, hL₂⟩ :=
    (hf_c1.mono (Metric.closedBall_subset_ball (by linarith))).exists_lipschitzOnWith
      one_ne_zero (convex_closedBall hr r₀) (isCompact_closedBall hr r₀)
  let C₂ : ℝ := C_Q * ((L₂ : ℝ) + 1) * Rmax ^ 2
  have hC₂_pos : 0 < C₂ := by positivity
  let ρ : ℝ := (1 + ρ_J) / 2
  have hρ_lo : ρ_J < ρ := by dsimp [ρ]; linarith
  have hρ_hi : ρ < 1 := by dsimp [ρ]; linarith
  let δ_q : ℝ := min (r₀ / Rmax) ((1 - ρ_J) / (2 * C₂))
  have hδq_pos : 0 < δ_q := lt_min (by positivity) (div_pos (sub_pos.mpr hρ1) (by positivity))
  let δ : ℝ := δ_q / C_Q
  have hδ_pos : 0 < δ := div_pos hδq_pos hC_pos
  have hrem_quad (v : X → ℝ) (hv : v ∈ Metric.closedBall hr r₀) :
      ‖S v - hr - J *ᵥ (v - hr)‖ ≤ (L₂ : ℝ) * ‖v - hr‖ ^ 2 := by
    let d_v := v - hr
    let φ : ℝ → (X → ℝ) := fun t ↦ S (hr + t • d_v) - hr - t • (J *ᵥ d_v)
    let φ' : ℝ → (X → ℝ) := fun t ↦ (fderiv ℝ S (hr + t • d_v) - fderiv ℝ S hr) d_v
    have hdiff_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt φ (φ' t) (Set.Icc (0 : ℝ) 1) t := fun t ht ↦ by
      have hseg : hr + t • d_v ∈ Metric.closedBall hr r₀ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
          (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hv)
      have hS_at : DifferentiableAt ℝ S (hr + t • d_v) :=
        (hS_cb.differentiableOn (by norm_num)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by linarith) hseg))
      have hcomp := (hS_at.hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id t).smul_const d_v).const_add hr)).sub_const hr
      have hlin := ((hasDerivAt_id t).smul_const (J *ᵥ d_v))
      have hd := (hcomp.sub hlin).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
      refine hd.congr_deriv ?_
      have hfderiv : (fderiv ℝ S hr) d_v = J *ᵥ d_v := by
        rw [hS_fd.hasFDerivAt.fderiv]; rfl
      simp only [φ', sub_apply, hfderiv, one_smul]
    have hbd_seg : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ (L₂ : ℝ) * ‖d_v‖ ^ 2 := fun t ht ↦ by
      have hseg : hr + t • d_v ∈ Metric.closedBall hr r₀ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans
          (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hv)
      have hflip : ‖fderiv ℝ S (hr + t • d_v) - fderiv ℝ S hr‖ ≤ (L₂ : ℝ) * ‖t • d_v‖ := by
        simpa [dist_eq_norm] using hL₂.norm_sub_le hseg (Metric.mem_closedBall_self hr₀_pos.le)
      calc ‖φ' t‖
          = ‖(fderiv ℝ S (hr + t • d_v) - fderiv ℝ S hr) d_v‖ := rfl
        _ ≤ ‖fderiv ℝ S (hr + t • d_v) - fderiv ℝ S hr‖ * ‖d_v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((L₂ : ℝ) * ‖t • d_v‖) * ‖d_v‖ := mul_le_mul_of_nonneg_right hflip (norm_nonneg _)
        _ ≤ ((L₂ : ℝ) * ‖d_v‖) * ‖d_v‖ := by
            gcongr; rw [norm_smul, Real.norm_of_nonneg ht.1]
            exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
        _ = (L₂ : ℝ) * ‖d_v‖ ^ 2 := by ring
    have hφ0 : φ 0 = 0 := by simp [φ, hr, hS_fp]
    have hφ1 : φ 1 = S v - hr - J *ᵥ (v - hr) := by simp [φ, d_v]
    simpa [hφ1, hφ0] using norm_image_sub_le_of_norm_deriv_le_segment_01' hdiff_seg hbd_seg
  have hstep (v : X → ℝ) (hv : qWeightedNorm hr (v - hr) ≤ δ_q) :
      v ∈ Metric.ball hr δ₀ ∧
      qWeightedNorm hr (S v - hr) ≤
        ρ_J * qWeightedNorm hr (v - hr) + C₂ * qWeightedNorm hr (v - hr) ^ 2 ∧
      qWeightedNorm hr (S v - hr) ≤ ρ * qWeightedNorm hr (v - hr) := by
    have hv_r0 : v ∈ Metric.closedBall hr r₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : ‖v - hr‖ ≤ Rmax * δ_q := (hq_le _).trans (mul_le_mul_of_nonneg_left hv hR_pos.le)
      have h2 : δ_q ≤ r₀ / Rmax := min_le_left _ _
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hR_pos.le).trans_eq
        (by field_simp [hR_pos.ne']))
    have hv_ball : v ∈ Metric.ball hr δ₀ :=
      Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by linarith)) hv_r0
    have hq_quad : qWeightedNorm hr (S v - hr) ≤
        ρ_J * qWeightedNorm hr (v - hr) + C₂ * qWeightedNorm hr (v - hr) ^ 2 := by
      have hrem_q : qWeightedNorm hr (S v - hr - J *ᵥ (v - hr)) ≤
          C₂ * qWeightedNorm hr (v - hr) ^ 2 := by
        have h1 := (hq_ge _).trans (mul_le_mul_of_nonneg_left (hrem_quad v hv_r0) hC_pos.le)
        have h2 : (L₂ : ℝ) * ‖v - hr‖ ^ 2 ≤
            ((L₂ : ℝ) + 1) * (Rmax * qWeightedNorm hr (v - hr)) ^ 2 :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ (norm_nonneg _) (hq_le _) 2) (sq_nonneg _)
            (by positivity)
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 hC_pos.le).trans_eq (by dsimp [C₂]; ring))
      have hsplit : S v - hr = J *ᵥ (v - hr) + (S v - hr - J *ᵥ (v - hr)) := by ext i; simp
      have hsplit_q : qWeightedNorm hr (S v - hr) ≤
          qWeightedNorm hr (J *ᵥ (v - hr)) + qWeightedNorm hr (S v - hr - J *ᵥ (v - hr)) := by
        calc qWeightedNorm hr (S v - hr)
            = qWeightedNorm hr (J *ᵥ (v - hr) + (S v - hr - J *ᵥ (v - hr))) := by rw [← hsplit]
          _ ≤ qWeightedNorm hr (J *ᵥ (v - hr)) + qWeightedNorm hr (S v - hr - J *ᵥ (v - hr)) :=
              qWeightedNorm_add_le hr _ _
      calc qWeightedNorm hr (S v - hr)
          ≤ qWeightedNorm hr (J *ᵥ (v - hr)) + qWeightedNorm hr (S v - hr - J *ᵥ (v - hr)) :=
            hsplit_q
        _ ≤ ρ_J * qWeightedNorm hr (v - hr) + C₂ * qWeightedNorm hr (v - hr) ^ 2 :=
            add_le_add (hJ_q _) hrem_q
    have hq_lin : qWeightedNorm hr (S v - hr) ≤ ρ * qWeightedNorm hr (v - hr) := by
      have hCδ : C₂ * qWeightedNorm hr (v - hr) ≤ (1 - ρ_J) / 2 := by
        have h2 : δ_q ≤ (1 - ρ_J) / (2 * C₂) := min_le_right _ _
        calc C₂ * qWeightedNorm hr (v - hr) ≤ C₂ * δ_q := mul_le_mul_of_nonneg_left hv hC₂_pos.le
          _ ≤ C₂ * ((1 - ρ_J) / (2 * C₂)) := mul_le_mul_of_nonneg_left h2 hC₂_pos.le
          _ = (1 - ρ_J) / 2 := by field_simp [hC₂_pos.ne']
      calc qWeightedNorm hr (S v - hr) ≤
            ρ_J * qWeightedNorm hr (v - hr) + C₂ * qWeightedNorm hr (v - hr) ^ 2 := hq_quad
        _ = (ρ_J + C₂ * qWeightedNorm hr (v - hr)) * qWeightedNorm hr (v - hr) := by ring
        _ ≤ (ρ_J + (1 - ρ_J) / 2) * qWeightedNorm hr (v - hr) :=
            mul_le_mul_of_nonneg_right (by linarith) (qWeightedNorm_nonneg hr _)
        _ = ρ * qWeightedNorm hr (v - hr) := by dsimp [ρ]; ring
    exact ⟨hv_ball, hq_quad, hq_lin⟩
  let M_prod : ℝ := Real.exp (C₂ * δ_q / (ρ_J * (1 - ρ)))
  let K : ℝ := 2 * Rmax * C_Q * M_prod
  have hK_pos : 0 < K := by positivity
  refine ⟨δ, hδ_pos, K, hK_pos, fun h₀ hh₀ n ↦ ?_⟩
  have hq0_le : qWeightedNorm hr ((fun i ↦ (h₀ i).toReal) - hr) ≤ δ_q := by
    calc qWeightedNorm hr ((fun i ↦ (h₀ i).toReal) - hr)
        ≤ C_Q * ‖(fun i ↦ (h₀ i).toReal) - hr‖ := hq_ge _
      _ ≤ C_Q * δ := mul_le_mul_of_nonneg_left hh₀ hC_pos.le
      _ = δ_q := by dsimp [δ]; field_simp [hC_pos.ne']
  have hlin_bd : ∀ k : ℕ, qWeightedNorm hr ((fun i ↦ (T^[k] h₀ i).toReal) - hr) ≤ ρ ^ k * δ_q := by
    intro k; induction k with
    | zero => simpa using hq0_le
    | succ m ih =>
      have hm_q : qWeightedNorm hr ((fun i ↦ (T^[m] h₀ i).toReal) - hr) ≤ δ_q :=
        ih.trans (mul_le_of_le_one_left hδq_pos.le (pow_le_one₀ (by linarith [hρ0]) hρ_hi.le))
      obtain ⟨hm_ball, _, hm_lin⟩ := hstep _ hm_q
      have hsucc : (fun i ↦ (T^[m + 1] h₀ i).toReal) = S (fun i ↦ (T^[m] h₀ i).toReal) := by
        rw [Function.iterate_succ_apply']; exact hagree _ hm_ball
      rw [hsucc, pow_succ', mul_assoc]
      exact hm_lin.trans (mul_le_mul_of_nonneg_left ih (by linarith [hρ0]))
  have hprod_bd : ∀ k : ℕ, qWeightedNorm hr ((fun i ↦ (T^[k] h₀ i).toReal) - hr) ≤
      ρ_J ^ k * (∏ m ∈ Finset.range k, (1 + (C₂ * δ_q / ρ_J) * ρ ^ m)) *
        qWeightedNorm hr ((fun i ↦ (h₀ i).toReal) - hr) := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      have hm_q : qWeightedNorm hr ((fun i ↦ (T^[m] h₀ i).toReal) - hr) ≤ δ_q :=
        (hlin_bd m).trans (mul_le_of_le_one_left hδq_pos.le
          (pow_le_one₀ (by linarith [hρ0]) hρ_hi.le))
      obtain ⟨hm_ball, hm_quad, _⟩ := hstep _ hm_q
      have hsucc : (fun i ↦ (T^[m + 1] h₀ i).toReal) = S (fun i ↦ (T^[m] h₀ i).toReal) := by
        rw [Function.iterate_succ_apply']; exact hagree _ hm_ball
      rw [hsucc]
      have hstep_fac : qWeightedNorm hr (S (fun i ↦ (T^[m] h₀ i).toReal) - hr) ≤
          ρ_J * (1 + (C₂ * δ_q / ρ_J) * ρ ^ m) *
            qWeightedNorm hr ((fun i ↦ (T^[m] h₀ i).toReal) - hr) := by
        calc qWeightedNorm hr (S (fun i ↦ (T^[m] h₀ i).toReal) - hr)
            ≤ ρ_J * qWeightedNorm hr ((fun i ↦ (T^[m] h₀ i).toReal) - hr) +
                C₂ * (qWeightedNorm hr ((fun i ↦ (T^[m] h₀ i).toReal) - hr) *
                  qWeightedNorm hr ((fun i ↦ (T^[m] h₀ i).toReal) - hr)) := by
              simpa [sq] using hm_quad
          _ ≤ ρ_J * qWeightedNorm hr ((fun i ↦ (T^[m] h₀ i).toReal) - hr) +
                C₂ * ((ρ ^ m * δ_q) * qWeightedNorm hr ((fun i ↦ (T^[m] h₀ i).toReal) - hr)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (hlin_bd m) (qWeightedNorm_nonneg hr _)) hC₂_pos.le)
          _ = ρ_J * (1 + (C₂ * δ_q / ρ_J) * ρ ^ m) *
                qWeightedNorm hr ((fun i ↦ (T^[m] h₀ i).toReal) - hr) := by
              field_simp [hρ0.ne']
      refine hstep_fac.trans <| (mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_
      rw [Finset.prod_range_succ, pow_succ']; ring
  have hprod_le_M : ∏ m ∈ Finset.range n, (1 + (C₂ * δ_q / ρ_J) * ρ ^ m) ≤ M_prod := by
    have hterm : ∀ m, 1 + (C₂ * δ_q / ρ_J) * ρ ^ m ≤
        Real.exp ((C₂ * δ_q / ρ_J) * ρ ^ m) := fun m ↦
      by linarith [Real.add_one_le_exp ((C₂ * δ_q / ρ_J) * ρ ^ m)]
    have hprod_exp : ∀ k : ℕ, ∏ m ∈ Finset.range k, (1 + (C₂ * δ_q / ρ_J) * ρ ^ m) ≤
        ∏ m ∈ Finset.range k, Real.exp ((C₂ * δ_q / ρ_J) * ρ ^ m) := by
      intro k; induction k with
      | zero => simp
      | succ m ihm =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul ihm (hterm m) (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    calc ∏ m ∈ Finset.range n, (1 + (C₂ * δ_q / ρ_J) * ρ ^ m)
        ≤ ∏ m ∈ Finset.range n, Real.exp ((C₂ * δ_q / ρ_J) * ρ ^ m) := hprod_exp n
      _ = Real.exp (∑ m ∈ Finset.range n, (C₂ * δ_q / ρ_J) * ρ ^ m) :=
          (Real.exp_sum (Finset.range n) _).symm
      _ ≤ M_prod := by
          refine Real.exp_le_exp.mpr ?_
          rw [← Finset.mul_sum, geom_sum_eq hρ_hi.ne,
            show (ρ ^ n - 1) / (ρ - 1) = (1 - ρ ^ n) / (1 - ρ) by
              have hne : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ_hi.ne.symm
              have hne' : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ_hi.ne
              field_simp [hne, hne']; ring]
          refine (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg (by linarith [hρ0]) n))
              (by linarith)) (by positivity)).trans_eq ?_
          rw [mul_div_assoc', mul_one, div_div]
  have hmain : ‖(fun i ↦ (T^[n] h₀ i).toReal) - hr‖ ≤
      Rmax * C_Q * M_prod * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n := by
    calc ‖(fun i ↦ (T^[n] h₀ i).toReal) - hr‖
        ≤ Rmax * qWeightedNorm hr ((fun i ↦ (T^[n] h₀ i).toReal) - hr) := hq_le _
      _ ≤ Rmax * (ρ_J ^ n * (∏ m ∈ Finset.range n, (1 + (C₂ * δ_q / ρ_J) * ρ ^ m)) *
            qWeightedNorm hr ((fun i ↦ (h₀ i).toReal) - hr)) :=
          mul_le_mul_of_nonneg_left (hprod_bd n) hR_pos.le
      _ ≤ Rmax * (γ ^ n * M_prod * (C_Q * ‖(fun i ↦ (h₀ i).toReal) - hr‖)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hρ0.le hγ_lo n)
            hprod_le_M (Finset.prod_nonneg fun m _ ↦ by positivity)
            (pow_nonneg (hρ0.le.trans hγ_lo) n)) (hq_ge _) (qWeightedNorm_nonneg hr _)
            (mul_nonneg (pow_nonneg (hρ0.le.trans hγ_lo) n) (Real.exp_nonneg _))) hR_pos.le
      _ = Rmax * C_Q * M_prod * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n := by ring
  refine ⟨hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [show 0 < Rmax * C_Q * M_prod by positivity]) (norm_nonneg _))
    (pow_nonneg (hρ0.le.trans hγ_lo) n)), fun hne ↦ ?_⟩
  have hpos_rhs : 0 < Rmax * C_Q * M_prod * ‖(fun i ↦ (h₀ i).toReal) - hr‖ * γ ^ n :=
    mul_pos (mul_pos (by positivity) (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
      (pow_pos (lt_of_lt_of_le hρ0 hγ_lo) n)
  exact hmain.trans_lt (by dsimp [K]; linarith)

end ContractionHelpers

end Papers.arxiv_2408_15015
end
