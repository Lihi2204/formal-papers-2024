module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.BackwardRiccatiUniqueness

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Instances.Matrix

/-!
# Backward LQ Riccati Equations: Inverse-Limit Existence as $\lambda \to +\infty$

Matrix-inversion differentiation and absolute-continuity helpers, block-diagonal forward Riccati
reduction, and the $\lambda \to +\infty$ inverse-limit existence theorem for the coupled backward
LQ Riccati equations `\eqref{eq.RE1}` and `\eqref{eq.RE2}` (`\label{Th: solva RE backward}`,
`lines 913–1059`) of Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic control of
mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`), under standard
Lean axioms.

## Main declarations

- **Matrix-inversion differentiation & forward-backward equivalence**:
  `hasDerivAt_matrix_inv`, `absolutelyContinuousOnInterval_matrix_inv`,
  `neg_inv_mul_forwardRiccati2RHS_eq`, `inv_smul_one_of_ne_zero`,
  `isForwardRiccati2Sol_singlePop_iff`.
- **Inverse-limit existence (`\label{Th: solva RE backward}`, `lines 913–1059`)**:
  `exists_isBackwardRiccatiSol_of_forwardLimit`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 3 (`\label{Th: solva RE backward}`, `lines 913–1059`): inverse-limit existence of
    backward Riccati solutions from monotone forward Riccati solutions as $\lambda \to +\infty$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory Filter Set
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology MatrixOrder

/-! ### Inverse-Limit Existence as $\lambda \to +\infty$ -/

section InverseLimitExistence

/-- Derivative of matrix inversion `s ↦ (P s)⁻¹` at an invertible point `P t`. -/
theorem hasDerivAt_matrix_inv {n : ℕ} {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {P' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hP : HasDerivAt P P' t) (hu : IsUnit (P t)) :
    HasDerivAt (fun s ↦ (P s)⁻¹) (-(P t)⁻¹ * P' * (P t)⁻¹) t := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hsh : @ContinuousAt ℝ (Matrix (Fin n) (Fin n) ℝ) _ instTopologicalSpaceMatrix
      (fun h : ℝ ↦ P (t + h)) 0 :=
    (show @ContinuousAt ℝ (Matrix (Fin n) (Fin n) ℝ) _ instTopologicalSpaceMatrix P (t + 0) by
      rw [add_zero]; exact hP.continuousAt).comp (continuous_const.add continuous_id).continuousAt
  have hinv_tend : Tendsto (fun h : ℝ ↦ (P (t + h))⁻¹) (𝓝[≠] 0) (𝓝 (P t)⁻¹) := by
    have h1 := ContinuousAt.matrix_inv hsh (by simpa only [add_zero] using hd.ne_zero)
    exact (by simpa only [ContinuousAt, add_zero] using h1 :
      Tendsto (fun y ↦ (P (t + y))⁻¹) (𝓝 0) (𝓝 (P t)⁻¹)).mono_left nhdsWithin_le_nhds
  have hdet_ev : ∀ᶠ h : ℝ in 𝓝[≠] 0, IsUnit (P (t + h)).det :=
    (((Continuous.matrix_det (continuous_id : @Continuous (Matrix (Fin n) (Fin n) ℝ) _
        instTopologicalSpaceMatrix instTopologicalSpaceMatrix id)).continuousAt.comp
      hsh).eventually_ne (by simpa only [Function.comp_apply, id_eq, add_zero] using hd.ne_zero)
      |>.filter_mono nhdsWithin_le_nhds).mono fun _ hh ↦ isUnit_iff_ne_zero.mpr hh
  refine hasDerivAt_iff_tendsto_slope_zero.mpr
    ((Filter.Tendsto.mul (Filter.Tendsto.mul tendsto_const_nhds
      (hasDerivAt_iff_tendsto_slope_zero.mp hP)) hinv_tend).congr' (hdet_ev.mono fun h hh ↦ ?_))
  dsimp only
  have hdiff : (P (t + h))⁻¹ - (P t)⁻¹ = -(P t)⁻¹ * (P (t + h) - P t) * (P (t + h))⁻¹ := by
    calc (P (t + h))⁻¹ - (P t)⁻¹
        = (P t)⁻¹ * P t * (P (t + h))⁻¹ - (P t)⁻¹ * (P (t + h) * (P (t + h))⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hd, Matrix.one_mul, Matrix.mul_nonsing_inv _ hh,
            Matrix.mul_one]
      _ = -(P t)⁻¹ * (P (t + h) - P t) * (P (t + h))⁻¹ := by
          simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
  rw [hdiff, Matrix.mul_smul, Matrix.smul_mul]

/-- Absolute continuity on `[0, T]` of pointwise matrix inversion `t ↦ (P t)⁻¹`. -/
theorem absolutelyContinuousOnInterval_matrix_inv {n : ℕ} {T : ℝ≥0}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hP : AbsolutelyContinuousOnInterval P 0 T) (hu : ∀ t ∈ Icc (0 : ℝ) T, IsUnit (P t)) :
    AbsolutelyContinuousOnInterval (fun t ↦ (P t)⁻¹) 0 T := by
  have hcont : @Continuous (Icc (0 : ℝ) T) (Matrix (Fin n) (Fin n) ℝ) _ instTopologicalSpaceMatrix
      ((Icc (0 : ℝ) T).domRestrict P) :=
    continuousOn_iff_continuous_domRestrict.mp (uIcc_of_le T.coe_nonneg ▸ hP.continuousOn)
  have hinv_cont : ContinuousOn (fun t ↦ (P t)⁻¹) (Icc (0 : ℝ) T) :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.matrix_inv hcont.continuousAt
        (((Matrix.isUnit_iff_isUnit_det _).mp (hu t.1 t.2)).ne_zero))
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hinv_cont).isBounded.exists_norm_le
  let K : ℝ := max C 0; let S : Set (Matrix (Fin n) (Fin n) ℝ) := P '' uIcc (0 : ℝ) T
  have hS : ∀ M ∈ S, IsUnit M ∧ ‖M⁻¹‖ ≤ K := by
    rintro _ ⟨t, ht, rfl⟩; have ht' : t ∈ Icc (0 : ℝ) T := uIcc_of_le T.coe_nonneg ▸ ht
    exact ⟨hu t ht', (hC _ (mem_image_of_mem _ ht')).trans (le_max_left C 0)⟩
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (K ^ 2)) (s := S)
      (f := fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹) fun M hM N hN ↦
        ?_).comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hP
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (sq_nonneg K)]
  obtain ⟨huM, hbM⟩ := hS M hM; obtain ⟨huN, hbN⟩ := hS N hN
  have hid : M⁻¹ - N⁻¹ = M⁻¹ * (N - M) * N⁻¹ := by
    calc M⁻¹ - N⁻¹ = M⁻¹ * (N * N⁻¹) - (M⁻¹ * M) * N⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huN), Matrix.mul_one,
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huM), Matrix.one_mul]
      _ = M⁻¹ * (N - M) * N⁻¹ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hid]
  calc ‖M⁻¹ * (N - M) * N⁻¹‖ ≤ ‖M⁻¹‖ * ‖N - M‖ * ‖N⁻¹‖ := norm_mul3_le _ _ _
    _ ≤ K * ‖N - M‖ * K := by gcongr
    _ = K ^ 2 * ‖M - N‖ := by rw [norm_sub_rev]; ring

private lemma block_diag_quad_reindex {n m : ℕ}
    (D₁ : Matrix (Fin n) (Fin n) ℝ) (D₂ : Matrix (Fin m) (Fin m) ℝ)
    (M₁ : Matrix (Fin n) (Fin n) ℝ) (M₂ : Matrix (Fin m) (Fin n) ℝ)
    (hD₁ : IsUnit D₁) (hD₂ : IsUnit D₂) :
    let e := finSumFinEquiv (m := n) (n := m)
    let L := Matrix.reindex e (Equiv.refl (Fin n))
      (Matrix.of fun i j ↦ match i with | Sum.inl i₁ => M₁ i₁ j | Sum.inr i₂ => M₂ i₂ j)
    let B := Matrix.reindex e e (Matrix.fromBlocks D₁ 0 0 D₂)
    Lᵀ * B⁻¹ * L = M₁ᵀ * D₁⁻¹ * M₁ + M₂ᵀ * D₂⁻¹ * M₂ := by
  intro e L B; let Binv0 := Matrix.fromBlocks D₁⁻¹ 0 0 D₂⁻¹
  have hBinv : B⁻¹ = Matrix.reindex e e Binv0 := by
    refine Matrix.inv_eq_right_inv ?_
    have h1 : Matrix.fromBlocks D₁ 0 0 D₂ * Binv0 = 1 := by
      dsimp [Binv0]
      rw [Matrix.fromBlocks_multiply,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD₁),
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD₂)]
      ext (i | i) (j | j) <;> simp [Matrix.one_apply]
    ext i j
    simp only [B, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← e.sum_comp]
    simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using
      congrArg (fun X ↦ X (e.symm i) (e.symm j)) h1
  rw [hBinv]; ext i j
  simp only [L, Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply]
  rw [← e.sum_comp]; simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply]; congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ congrArg (· * M₁ a j) ?_
    rw [← e.sum_comp]; simp [Binv0, Fintype.sum_sum_type]
  · refine Finset.sum_congr rfl fun a _ ↦ congrArg (· * M₂ a j) ?_
    rw [← e.sum_comp]; simp [Binv0, Fintype.sum_sum_type]

private lemma forwardRiccati2RHS_simplified_quad {n m : ℕ} (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (t : ℝ) {PiMat PiTilde : Matrix (Fin n) (Fin n) ℝ}
    (hQ : w.QTilde t = 0) (hR12 : w.R12Tilde t = 0)
    (hPR : IsUnit (w.R11Tilde t + PiMat)) (hR22 : IsUnit (w.R22Tilde t)) :
    forwardRiccati2RHS c w t PiMat PiTilde =
      -(PiTilde * c.ATilde t + (c.ATilde t)ᵀ * PiTilde -
        (((c.CTilde t)ᵀ * PiTilde + (w.S1Tilde t)ᵀ)ᵀ * (w.R11Tilde t + PiMat)⁻¹ *
            ((c.CTilde t)ᵀ * PiTilde + (w.S1Tilde t)ᵀ) +
          ((c.BTilde t)ᵀ * PiTilde + (w.S2Tilde t)ᵀ)ᵀ * (w.R22Tilde t)⁻¹ *
            ((c.BTilde t)ᵀ * PiTilde + (w.S2Tilde t)ᵀ))) := by
  have hblk : forwardRiccatiBlockR2 w t PiMat = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (w.R11Tilde t + PiMat) 0 0 (w.R22Tilde t)) := by
    rw [forwardRiccatiBlockR2_def, hR12, Matrix.transpose_zero]
  rw [forwardRiccati2RHS_def, hQ, add_zero, hblk, forwardRiccatiColL2_def]
  exact congrArg (fun X ↦ -(PiTilde * c.ATilde t + (c.ATilde t)ᵀ * PiTilde - X))
    (block_diag_quad_reindex _ _ _ _ hPR hR22)

/-- Conjugation identity `-PiTilde⁻¹ * forwardRiccati2RHS c w t PiMat PiTilde * PiTilde⁻¹ =
backwardRiccati2RHS c w t PiMat⁻¹ PiTilde⁻¹` under simplified weights. -/
theorem neg_inv_mul_forwardRiccati2RHS_eq {n m : ℕ} (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (t : ℝ) {PiMat PiTilde : Matrix (Fin n) (Fin n) ℝ}
    (hQ : w.QTilde t = 0) (hR12 : w.R12Tilde t = 0)
    (hPi : IsUnit PiMat) (hPiT : IsUnit PiTilde) (hPiTs : PiTilde.IsSymm)
    (hPR : IsUnit (w.R11Tilde t + PiMat)) (hR22 : IsUnit (w.R22Tilde t)) :
    -PiTilde⁻¹ * forwardRiccati2RHS c w t PiMat PiTilde * PiTilde⁻¹ =
      backwardRiccati2RHS c w t PiMat⁻¹ PiTilde⁻¹ := by
  have hdT := (Matrix.isUnit_iff_isUnit_det _).mp hPiT
  have hTs_inv : (PiTilde⁻¹)ᵀ = PiTilde⁻¹ := by rw [Matrix.transpose_nonsing_inv, hPiTs.eq]
  rw [forwardRiccati2RHS_simplified_quad c w t hQ hR12 hPR hR22, backwardRiccati2RHS_factored]
  have hK : (w.R11Tilde t + PiMat)⁻¹ = (1 + PiMat⁻¹ * w.R11Tilde t)⁻¹ * PiMat⁻¹ := by
    rw [add_comm, inv_one_add_inv_mul_mul_inv hPi]
  have haff {k : ℕ} (D S : Matrix (Fin n) (Fin k) ℝ) :
      (Dᵀ * PiTilde + Sᵀ) * PiTilde⁻¹ = Dᵀ + Sᵀ * PiTilde⁻¹ ∧
        PiTilde⁻¹ * (Dᵀ * PiTilde + Sᵀ)ᵀ = (Dᵀ + Sᵀ * PiTilde⁻¹)ᵀ := by
    have h1 : (Dᵀ * PiTilde + Sᵀ) * PiTilde⁻¹ = Dᵀ + Sᵀ * PiTilde⁻¹ := by
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdT, Matrix.mul_one]
    exact ⟨h1, by rw [← h1, Matrix.transpose_mul, hTs_inv]⟩
  have hA1 : PiTilde⁻¹ * (PiTilde * c.ATilde t) * PiTilde⁻¹ = c.ATilde t * PiTilde⁻¹ := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdT, Matrix.one_mul]
  have hA2 : PiTilde⁻¹ * ((c.ATilde t)ᵀ * PiTilde) * PiTilde⁻¹ = PiTilde⁻¹ * (c.ATilde t)ᵀ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc (c.ATilde t)ᵀ, Matrix.mul_nonsing_inv _ hdT,
      Matrix.mul_one]
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add PiTilde⁻¹ (PiTilde * c.ATilde t), Matrix.add_mul _ _ PiTilde⁻¹, hA1, hA2,
    add_comm (c.ATilde t * PiTilde⁻¹), hK]
  congr 1; rw [Matrix.mul_add, Matrix.add_mul]; congr 1
  · simp only [← Matrix.mul_assoc, (haff (c.CTilde t) (w.S1Tilde t)).2]
    simp only [Matrix.mul_assoc, (haff (c.CTilde t) (w.S1Tilde t)).1]
  · simp only [← Matrix.mul_assoc, (haff (c.BTilde t) (w.S2Tilde t)).2]
    simp only [Matrix.mul_assoc, (haff (c.BTilde t) (w.S2Tilde t)).1]

private lemma isUniformlyPosDefOn_topLeft_of_blockR2 {n m : ℕ} {T : ℝ≥0}
    {w : MeanFieldWeights n m} {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hblk : IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t))) :
    IsUniformlyPosDefOn T (fun t ↦ w.R11Tilde t + PiMat t) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R11Tilde t + PiMat t).PosDef := by
  obtain ⟨hSymm, α, hα, hquad⟩ := hblk; let e := finSumFinEquiv (m := n) (n := m)
  let emb (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + m)) :=
    WithLp.toLp 2 fun k ↦ match e.symm k with | Sum.inl i => x.ofLp i | Sum.inr _ => 0
  have hnorm_emb (x : EuclideanSpace ℝ (Fin n)) : ‖emb x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq]; rw [← e.sum_comp]
    simp [emb, Fintype.sum_sum_type]
  have hinner_emb (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
      ⟪matVecMul (forwardRiccatiBlockR2 w t (PiMat t)) (emb x), emb x⟫_ℝ =
        ⟪matVecMul (w.R11Tilde t + PiMat t) x, x⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, matVecMul_def,
      WithLp.equiv_symm_apply, WithLp.equiv_apply, dotProduct]
    rw [← e.sum_comp]
    simp only [Fintype.sum_sum_type, emb, Equiv.symm_apply_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (x.ofLp i * ·) ?_
    simp only [forwardRiccatiBlockR2_def, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply]; rw [← e.sum_comp]; dsimp [e]; simp [Fintype.sum_sum_type]
  have htop_symm : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (w.R11Tilde t + PiMat t).IsSymm := by
    filter_upwards [hSymm] with t ht; ext i j
    have h := congrArg (fun M ↦ M (e (Sum.inl i)) (e (Sum.inl j))) ht.eq; dsimp [e] at h
    simpa [forwardRiccatiBlockR2_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁] using h
  have htop_quad : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ∀ x : EuclideanSpace ℝ (Fin n),
      α * ‖x‖ ^ 2 ≤ ⟪matVecMul (w.R11Tilde t + PiMat t) x, x⟫_ℝ := by
    filter_upwards [hquad] with t ht x; rw [← hnorm_emb x, ← hinner_emb t x]; exact ht (emb x)
  exact ⟨⟨htop_symm, α, hα, htop_quad⟩, by
    filter_upwards [htop_symm, htop_quad] with t hs hq
    exact (posDef_iff_isSymm_and_inner_pos _).mpr ⟨hs, fun x hx ↦
      lt_of_lt_of_le (mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hx))) (hq x)⟩⟩

private lemma pointwise_resolvent_limit {n : ℕ} {lam₀ : ℝ}
    {P : ℝ → Matrix (Fin n) (Fin n) ℝ} {P₀ R Υ_t : Matrix (Fin n) (Fin n) ℝ}
    (htend : Tendsto (fun lam ↦ (P lam)⁻¹) atTop (𝓝 Υ_t))
    (hpd : ∀ lam > lam₀, (P lam).PosDef ∧ (P lam - P₀).PosDef)
    (hmono : ∀ lam₁ lam₂, lam₀ < lam₁ → lam₁ < lam₂ → (P lam₂ - P lam₁).PosDef)
    (hRP₀ : (R + P₀).PosDef) :
    IsUnit (1 + Υ_t * R) ∧ ((1 + Υ_t * R)⁻¹ * Υ_t).PosSemidef ∧
      ‖(1 + Υ_t * R)⁻¹‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + (n : ℝ) * ‖(R + P₀)⁻¹‖ * ‖R‖ ∧
      (∀ lam ≥ lam₀ + 1, ‖(1 + (P lam)⁻¹ * R)⁻¹‖ ≤
        ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + (n : ℝ) * ‖(R + P₀)⁻¹‖ * ‖R‖) ∧
      Tendsto (fun lam ↦ (1 + (P lam)⁻¹ * R)⁻¹) atTop (𝓝 (1 + Υ_t * R)⁻¹) := by
  have hRP_pd (lam : ℝ) (hlam : lam > lam₀) :
      (R + P lam).PosDef ∧ ((R + P₀)⁻¹ - (R + P lam)⁻¹).PosSemidef := by
    have hdiff : ((R + P lam) - (R + P₀)).PosDef := by
      rw [show (R + P lam) - (R + P₀) = P lam - P₀ by abel]; exact (hpd lam hlam).2
    have hRP : (R + P lam).PosDef := by
      rw [show R + P lam = (R + P₀) + ((R + P lam) - (R + P₀)) by abel]; exact hRP₀.add hdiff
    exact ⟨hRP, (posDef_inv_and_posSemidef_inv_sub hRP₀ hRP hdiff.posSemidef).2.2⟩
  have hanti : ∀ ⦃μ ν : ℝ⦄, lam₀ + 1 ≤ μ → μ ≤ ν → ((R + P μ)⁻¹ - (R + P ν)⁻¹).PosSemidef := by
    intro μ ν hμ hμν; rcases hμν.eq_or_lt with rfl | hlt
    · simp [Matrix.PosSemidef.zero]
    · have hdiff : ((R + P ν) - (R + P μ)).PosSemidef := by
        rw [show (R + P ν) - (R + P μ) = P ν - P μ by abel]
        exact (hmono μ ν (by linarith) hlt).posSemidef
      exact (posDef_inv_and_posSemidef_inv_sub (hRP_pd μ (by linarith)).1
        (hRP_pd ν (by linarith)).1 hdiff).2.2
  obtain ⟨K, hK_tend, _, hK_psd, hFK_psd, _⟩ := exists_tendsto_posSemidef_of_antitoneOn
    (F := fun lam ↦ (R + P lam)⁻¹) (lam₁ := lam₀ + 1)
    (fun lam hlam ↦ (hRP_pd lam (by linarith)).1.inv.posSemidef) hanti
  have hK_norm : ‖K‖ ≤ (n : ℝ) * ‖(R + P₀)⁻¹‖ :=
    norm_le_of_posSemidef_of_sub_posSemidef hK_psd (by
      rw [show (R + P₀)⁻¹ - K = ((R + P₀)⁻¹ - (R + P (lam₀ + 1))⁻¹) +
        ((R + P (lam₀ + 1))⁻¹ - K) by abel]
      exact (hRP_pd (lam₀ + 1) (by linarith)).2.add (hFK_psd (lam₀ + 1) le_rfl))
  have hinv_eq (lam : ℝ) (hlam : lam > lam₀) :
      (1 + (P lam)⁻¹ * R)⁻¹ = 1 - (R + P lam)⁻¹ * R ∧
        (1 + (P lam)⁻¹ * R) * (1 - (R + P lam)⁻¹ * R) = 1 := by
    have huP := (hpd lam hlam).1.isUnit
    have hu1 := (isUnit_add_iff_isUnit_one_add_inv_mul huP R).mp (by
      rw [add_comm]; exact (hRP_pd lam hlam).1.isUnit)
    have hKlam : (R + P lam)⁻¹ = (1 + (P lam)⁻¹ * R)⁻¹ * (P lam)⁻¹ := by
      rw [add_comm, inv_one_add_inv_mul_mul_inv huP]
    have hprod : (1 + (P lam)⁻¹ * R) * (1 - (R + P lam)⁻¹ * R) = 1 := by
      rw [hKlam, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu1), Matrix.one_mul]; abel
    exact ⟨Matrix.inv_eq_right_inv hprod, hprod⟩
  have hlam_bnd (lam : ℝ) (hlam : lam ≥ lam₀ + 1) :
      ‖(1 + (P lam)⁻¹ * R)⁻¹‖ ≤
        ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + (n : ℝ) * ‖(R + P₀)⁻¹‖ * ‖R‖ := by
    have hgt : lam > lam₀ := by linarith
    rw [(hinv_eq lam hgt).1]
    have hkn := norm_le_of_posSemidef_of_sub_posSemidef (hRP_pd lam hgt).1.inv.posSemidef
      (hRP_pd lam hgt).2
    exact (norm_sub_le _ _).trans (add_le_add_right ((Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_right hkn (norm_nonneg R))) _)
  have h2_tend : Tendsto (fun lam ↦ 1 - (R + P lam)⁻¹ * R) atTop (𝓝 (1 - K * R)) :=
    tendsto_const_nhds.sub (hK_tend.mul tendsto_const_nhds)
  have hmul_lim : (1 + Υ_t * R) * (1 - K * R) = 1 :=
    tendsto_nhds_unique ((tendsto_const_nhds.add (htend.mul tendsto_const_nhds)).mul h2_tend)
      (tendsto_const_nhds.congr'
        ((eventually_gt_atTop lam₀).mono fun lam hlam ↦ ((hinv_eq lam hlam).2).symm))
  have hinv_lim : (1 + Υ_t * R)⁻¹ = 1 - K * R := Matrix.inv_eq_right_inv hmul_lim
  have hu_lim : IsUnit (1 + Υ_t * R) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hmul_lim, Matrix.det_one]))
  have hinv_tend : Tendsto (fun lam ↦ (1 + (P lam)⁻¹ * R)⁻¹) atTop (𝓝 (1 + Υ_t * R)⁻¹) := by
    rw [hinv_lim]
    exact h2_tend.congr'
      ((eventually_gt_atTop lam₀).mono fun lam hlam ↦ ((hinv_eq lam hlam).1).symm)
  have hK_eq : (1 + Υ_t * R)⁻¹ * Υ_t = K := tendsto_nhds_unique (hinv_tend.mul htend)
    (hK_tend.congr' ((eventually_gt_atTop lam₀).mono fun lam hlam ↦ by
      have h1 := inv_one_add_inv_mul_mul_inv (R := R) (hpd lam hlam).1.isUnit
      rw [add_comm (P lam) R] at h1; exact h1.symm))
  exact ⟨hu_lim, hK_eq ▸ hK_psd, by
    rw [hinv_lim]
    exact (norm_sub_le _ _).trans (add_le_add_right ((Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_right hK_norm (norm_nonneg R))) _), hlam_bnd, hinv_tend⟩

private lemma exists_pointwise_inv_limit {n : ℕ} {T : ℝ≥0} {lam₀ : ℝ}
    {P : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hac : ∀ lam > lam₀, AbsolutelyContinuousOnInterval (P lam) 0 T)
    (hpd : ∀ lam > lam₀, ∀ t ∈ Icc (0 : ℝ) T, (P lam t).PosDef)
    (hmono : ∀ lam₁ lam₂, lam₀ < lam₁ → lam₁ < lam₂ →
      ∀ t ∈ Icc (0 : ℝ) T, (P lam₂ t - P lam₁ t).PosDef) :
    ∃ Υ : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t ∈ Icc (0 : ℝ) T, Tendsto (fun lam ↦ (P lam t)⁻¹) atTop (𝓝 (Υ t)) ∧
        (Υ t).IsSymm ∧ (Υ t).PosSemidef ∧ ∀ lam ≥ lam₀ + 1, ((P lam t)⁻¹ - Υ t).PosSemidef) ∧
      MemDetLinfty T Υ ∧
      ∃ M ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, ‖Υ t‖ ≤ M ∧ ∀ lam ≥ lam₀ + 1, ‖(P lam t)⁻¹‖ ≤ M := by
  have hex (t : Icc (0 : ℝ) T) : ∃ L : Matrix (Fin n) (Fin n) ℝ,
      Tendsto (fun lam ↦ (P lam t.1)⁻¹) atTop (𝓝 L) ∧ L.IsSymm ∧ L.PosSemidef ∧
        ∀ lam ≥ lam₀ + 1, ((P lam t.1)⁻¹ - L).PosSemidef := by
    obtain ⟨L, h1, h2, h3, h4, _⟩ := exists_tendsto_posSemidef_of_antitoneOn
      (F := fun lam ↦ (P lam t.1)⁻¹) (lam₁ := lam₀ + 1)
      (fun lam hlam ↦ (hpd lam (by linarith) t.1 t.2).inv.posSemidef)
      (fun μ ν hμ hμν ↦ by
        rcases hμν.eq_or_lt with rfl | hlt
        · simp [Matrix.PosSemidef.zero]
        · exact (posDef_inv_and_posSemidef_inv_sub (hpd μ (by linarith) t.1 t.2)
            (hpd ν (by linarith) t.1 t.2) (hmono μ ν (by linarith) hlt t.1 t.2).posSemidef).2.2)
    exact ⟨L, h1, h2, h3, h4⟩
  choose Υ_sub hΥ_sub using hex; classical
  let Υ : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ if ht : t ∈ Icc (0 : ℝ) T then Υ_sub ⟨t, ht⟩ else 0
  have hΥ_on {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : Υ t = Υ_sub ⟨t, ht⟩ := by
    dsimp [Υ]; split_ifs; rfl
  have h1_ac := absolutelyContinuousOnInterval_matrix_inv (hac (lam₀ + 1) (by linarith))
    (fun t ht ↦ (hpd (lam₀ + 1) (by linarith) t ht).isUnit)
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn
    (uIcc_of_le T.coe_nonneg ▸ h1_ac.continuousOn)).isBounded.exists_norm_le
  let M : ℝ := (n : ℝ) * max C 0; have hM0 : 0 ≤ M := by positivity
  have hbnd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ‖Υ t‖ ≤ M ∧ ∀ lam ≥ lam₀ + 1, ‖(P lam t)⁻¹‖ ≤ M := by
    have hb1 : ‖(P (lam₀ + 1) t)⁻¹‖ ≤ max C 0 :=
      (hC _ (mem_image_of_mem _ ht)).trans (le_max_left _ _)
    rw [hΥ_on ht]
    refine ⟨(norm_le_of_posSemidef_of_sub_posSemidef (hΥ_sub ⟨t, ht⟩).2.2.1
      ((hΥ_sub ⟨t, ht⟩).2.2.2 (lam₀ + 1) le_rfl)).trans
        (mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg n)), fun lam hlam ↦ ?_⟩
    have hsub : ((P (lam₀ + 1) t)⁻¹ - (P lam t)⁻¹).PosSemidef := by
      rcases hlam.eq_or_lt with rfl | hlt
      · simp [Matrix.PosSemidef.zero]
      · exact (posDef_inv_and_posSemidef_inv_sub (hpd (lam₀ + 1) (by linarith) t ht)
          (hpd lam (by linarith) t ht)
          (hmono (lam₀ + 1) lam (by linarith) hlt t ht).posSemidef).2.2
    exact (norm_le_of_posSemidef_of_sub_posSemidef
      (hpd lam (by linarith) t ht).inv.posSemidef hsub).trans
      (mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg n))
  have hidx_tend : Tendsto (fun k : ℕ ↦ lam₀ + 1 + (k : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_add_const_left _ (lam₀ + 1) tendsto_natCast_atTop_atTop
  have hsm : StronglyMeasurable ((Icc (0 : ℝ) T).domRestrict Υ) := by
    let seq (k : ℕ) (t : Icc (0 : ℝ) T) : Matrix (Fin n) (Fin n) ℝ :=
      (P (lam₀ + 1 + (k : ℝ)) t.1)⁻¹
    refine stronglyMeasurable_of_tendsto atTop (f := seq) (fun k ↦ ?_)
      (tendsto_pi_nhds.mpr fun t ↦ ?_)
    · have hk : lam₀ + 1 + (k : ℝ) > lam₀ := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      exact (continuousOn_iff_continuous_domRestrict.mp (uIcc_of_le T.coe_nonneg ▸
        (absolutelyContinuousOnInterval_matrix_inv (hac _ hk)
          (fun t ht ↦ (hpd _ hk t ht).isUnit)).continuousOn)).stronglyMeasurable
    · change Tendsto (fun k ↦ seq k t) atTop (𝓝 (Υ t.1))
      rw [hΥ_on t.2]; exact (hΥ_sub t).1.comp hidx_tend
  exact ⟨Υ, fun t ht ↦ hΥ_on ht ▸ hΥ_sub ⟨t, ht⟩, (memDetLinfty_iff_exists_ae_norm_le T Υ).mpr
    ⟨hsm, M, hM0, (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ (hbnd t ht).1⟩,
    M, hM0, hbnd⟩

/-- Inverse of scalar identity `(lam • 1)⁻¹ = lam⁻¹ • 1` for nonzero `lam`. -/
theorem inv_smul_one_of_ne_zero {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) :
    (lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ hlam, one_smul])

private lemma inv_smul_one_of_posDef {n : ℕ} {lam : ℝ}
    (hpd : (lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef) :
    (lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have hpos := posDef_inner_matVecMul_pos hpd (x := e0) (fun h0 ↦ by
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp ⟨0, hn⟩) h0; simp [e0] at h1)
    rw [smul_matVecMul, one_matVecMul, inner_smul_left, conj_trivial,
      real_inner_self_eq_norm_sq] at hpos
    exact inv_smul_one_of_ne_zero (fun h0 ↦ by simp [h0] at hpos)

private lemma isBackwardRiccati2Sol_of_forwardLimit {n m : ℕ} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {lam₀ : ℝ}
    {P₀ PTilde₀ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {PiMat PiTilde : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hsimp : IsSimplifiedWeights T w) (hR22Tilde : IsUniformlyPosDefOn T w.R22Tilde)
    (hsol₀ : IsForwardRiccati2Sol T c w lam₀ P₀ PTilde₀)
    (hac_Pi : ∀ lam > lam₀, AbsolutelyContinuousOnInterval (PiMat lam) 0 T)
    (hsol : ∀ lam > lam₀, IsForwardRiccati2Sol T c w lam (PiMat lam) (PiTilde lam))
    (hpd : ∀ lam > lam₀, ∀ t ∈ Icc (0 : ℝ) T, (PiMat lam t).PosDef ∧ (PiTilde lam t).PosDef ∧
      (PiMat lam t - P₀ t).PosDef ∧ (PiTilde lam t - PTilde₀ t).PosDef)
    (hmono : ∀ lam₁ lam₂, lam₀ < lam₁ → lam₁ < lam₂ →
      ∀ t ∈ Icc (0 : ℝ) T, (PiMat lam₂ t - PiMat lam₁ t).PosDef)
    (hΥ_lim : ∀ t ∈ Icc (0 : ℝ) T, Tendsto (fun lam ↦ (PiMat lam t)⁻¹) atTop (𝓝 (Υ t)))
    (hΥT_lim : ∀ t ∈ Icc (0 : ℝ) T,
      Tendsto (fun lam ↦ (PiTilde lam t)⁻¹) atTop (𝓝 (ΥTilde t)) ∧ (ΥTilde t).IsSymm)
    (hΥ_mem : MemDetLinfty T Υ) (hΥT_mem : MemDetLinfty T ΥTilde)
    (hΥ_bnd : ∃ M₁ ≥ 0, ∀ t ∈ Icc (0 : ℝ) T,
      ‖Υ t‖ ≤ M₁ ∧ ∀ lam ≥ lam₀ + 1, ‖(PiMat lam t)⁻¹‖ ≤ M₁)
    (hΥT_bnd : ∃ M₂ ≥ 0, ∀ t ∈ Icc (0 : ℝ) T,
      ‖ΥTilde t‖ ≤ M₂ ∧ ∀ lam ≥ lam₀ + 1, ‖(PiTilde lam t)⁻¹‖ ≤ M₂) :
    IsBackwardRiccati2Sol T c w Υ ΥTilde ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ((1 + Υ t * w.R11Tilde t)⁻¹ * Υ t).PosSemidef) ∧
      (∀ t ∈ Icc (0 : ℝ) T, (w.R11Tilde t + P₀ t).PosDef →
        IsUnit (1 + Υ t * w.R11Tilde t) ∧ ((1 + Υ t * w.R11Tilde t)⁻¹ * Υ t).PosSemidef) := by
  have hpt_res := fun t (ht : t ∈ Icc (0 : ℝ) T) (hRP₀ : (w.R11Tilde t + P₀ t).PosDef) ↦
    pointwise_resolvent_limit (hΥ_lim t ht)
      (fun lam hlam ↦ ⟨(hpd lam hlam t ht).1, (hpd lam hlam t ht).2.2.1⟩)
      (fun l1 l2 h1 h2 ↦ hmono l1 l2 h1 h2 t ht) hRP₀
  obtain ⟨hTop₀_upd, hTop₀_pd⟩ := isUniformlyPosDefOn_topLeft_of_blockR2 hsol₀.2.2.2.1
  obtain ⟨C_R0, hC_R0, hae_R0⟩ := hTop₀_upd.ae_isUnit_and_inv_norm_le.2
  obtain ⟨C_R11, hC_R11, hae_R11⟩ := hw.memDetLinfty_R11Tilde.exists_ae_norm_le
  let C_inv : ℝ := ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + (n : ℝ) * C_R0 * C_R11
  have hC_inv0 : 0 ≤ C_inv := by positivity
  have hae_res : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      IsUnit (1 + Υ t * w.R11Tilde t) ∧ ((1 + Υ t * w.R11Tilde t)⁻¹ * Υ t).PosSemidef ∧
        ‖(1 + Υ t * w.R11Tilde t)⁻¹‖ ≤ C_inv ∧ ∀ lam ≥ lam₀ + 1,
          IsUnit (1 + (PiMat lam t)⁻¹ * w.R11Tilde t) ∧
            ‖(1 + (PiMat lam t)⁻¹ * w.R11Tilde t)⁻¹‖ ≤ C_inv := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hTop₀_pd, hae_R0, hae_R11]
      with t ht hpd0 hr0 hr11
    obtain ⟨hu, hpsd, hb1, hb2, _⟩ := hpt_res t ht hpd0
    have hmul_le :
        (n : ℝ) * ‖(w.R11Tilde t + P₀ t)⁻¹‖ * ‖w.R11Tilde t‖ ≤ (n : ℝ) * C_R0 * C_R11 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr0 (Nat.cast_nonneg n)) hr11 (norm_nonneg _)
        (by positivity)
    refine ⟨hu, hpsd, hb1.trans (add_le_add_right hmul_le _), fun lam hlam ↦ ⟨?_,
      (hb2 lam hlam).trans (add_le_add_right hmul_le _)⟩⟩
    have hgt : lam > lam₀ := by linarith
    have hRP_lam : (PiMat lam t + w.R11Tilde t).PosDef := by
      rw [show PiMat lam t + w.R11Tilde t = (w.R11Tilde t + P₀ t) + (PiMat lam t - P₀ t) by abel]
      exact hpd0.add (hpd lam hgt t ht).2.2.1
    exact (isUnit_add_iff_isUnit_one_add_inv_mul (hpd lam hgt t ht).1.isUnit _).mp hRP_lam.isUnit
  have hinv_mem : MemDetLinfty T (fun t ↦ (1 + Υ t * w.R11Tilde t)⁻¹) :=
    ((memDetLinfty_const T (1 : Matrix (Fin n) (Fin n) ℝ)).add
      (hΥ_mem.mul hw.memDetLinfty_R11Tilde)).inv_of_ae_norm_le
      ⟨C_inv, hC_inv0, hae_res.mono fun _ h ↦ h.2.2.1⟩
  have hrhs_lim := memDetLinfty_backwardRiccati2RHS hc hw hR22Tilde hΥ_mem hΥT_mem hinv_mem
  have hlam_int (lam : ℝ) (hlam : lam ≥ lam₀ + 1) :
      (∀ t ∈ Icc (0 : ℝ) T, (PiTilde lam t)⁻¹ = (lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) -
        ∫ s in t..(T : ℝ), backwardRiccati2RHS c w s (PiMat lam s)⁻¹ (PiTilde lam s)⁻¹) ∧
      MemDetLinfty T (fun s ↦ backwardRiccati2RHS c w s (PiMat lam s)⁻¹ (PiTilde lam s)⁻¹) := by
    have hgt : lam > lam₀ := by linarith
    have hs := hsol lam hgt
    have hac_PT := absolutelyContinuousOnInterval_matrix_inv hs.1
      (fun t ht ↦ (hpd lam hgt t ht).2.1.isUnit)
    have hac_P := absolutelyContinuousOnInterval_matrix_inv (hac_Pi lam hgt)
      (fun t ht ↦ (hpd lam hgt t ht).1.isUnit)
    have hm_P := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hac_P.continuousOn)
    have hm_PT := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hac_PT.continuousOn)
    have hrhs_lam := memDetLinfty_backwardRiccati2RHS hc hw hR22Tilde hm_P hm_PT
      (((memDetLinfty_const T (1 : Matrix (Fin n) (Fin n) ℝ)).add
        (hm_P.mul hw.memDetLinfty_R11Tilde)).inv_of_ae_norm_le
        ⟨C_inv, hC_inv0, hae_res.mono fun _ h ↦ (h.2.2.2 lam hlam).2⟩)
    have hd_lam : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt (fun r ↦ (PiTilde lam r)⁻¹)
        (backwardRiccati2RHS c w s (PiMat lam s)⁻¹ (PiTilde lam s)⁻¹) s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hs.2.2.2.2, hsimp.2.2,
        (isUniformlyPosDefOn_topLeft_of_blockR2 hs.2.2.2.1).2,
        hR22Tilde.ae_isUnit_and_inv_norm_le.1] with s hs_mem hd hsm htop hR22u
      have hd_inv := hasDerivAt_matrix_inv hd (hpd lam hgt s hs_mem).2.1.isUnit
      rwa [neg_inv_mul_forwardRiccati2RHS_eq c w s hsm.2.1 hsm.2.2.2
        (hpd lam hgt s hs_mem).1.isUnit (hpd lam hgt s hs_mem).2.1.isUnit
        (hs.2.1 s hs_mem) htop.isUnit hR22u] at hd_inv
    have hT_eq : (PiTilde lam T)⁻¹ = lam⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hs.2.2.1, inv_smul_one_of_posDef (by
        rw [← hs.2.2.1]; exact (hpd lam hgt T ⟨T.coe_nonneg, le_rfl⟩).2.1)]
    exact ⟨fun t ht ↦ by
      rw [← hT_eq]
      exact
        (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
          T.coe_nonneg hrhs_lam.integrableOn).mp ⟨hac_PT, hd_lam⟩ t ht, hrhs_lam⟩
  obtain ⟨M₁, hM₁0, hbnd₁⟩ := hΥ_bnd; obtain ⟨M₂, hM₂0, hbnd₂⟩ := hΥT_bnd
  obtain ⟨B₀, hB₀0, hB₀⟩ := exists_ae_coeff_weight_bound hc hw hR22Tilde
  obtain ⟨Cr, hCr0, hCr⟩ := hrhs_lim.exists_ae_norm_le
  let B : ℝ := B₀ + Cr + C_inv + M₁ + M₂; have hB0 : 0 ≤ B := by positivity
  let seq (k : ℕ) : ℝ := lam₀ + 1 + (k : ℝ)
  have hseq_ge (k : ℕ) : seq k ≥ lam₀ + 1 := by
    dsimp [seq]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hseq_tend : Tendsto seq atTop atTop :=
    Filter.tendsto_atTop_add_const_left _ (lam₀ + 1) tendsto_natCast_atTop_atTop
  have hae_diff : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      (∀ k : ℕ, ‖backwardRiccati2RHS c w s (PiMat (seq k) s)⁻¹ (PiTilde (seq k) s)⁻¹‖ ≤
        B + backwardRiccatiLipConst n B * (4 * B)) ∧
      Tendsto (fun k : ℕ ↦ backwardRiccati2RHS c w s (PiMat (seq k) s)⁻¹ (PiTilde (seq k) s)⁻¹)
        atTop (𝓝 (backwardRiccati2RHS c w s (Υ s) (ΥTilde s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hB₀, hCr, hae_res] with s hs hb hr hres
    have hstep (k : ℕ) :
        ‖backwardRiccati2RHS c w s (PiMat (seq k) s)⁻¹ (PiTilde (seq k) s)⁻¹ -
            backwardRiccati2RHS c w s (Υ s) (ΥTilde s)‖ ≤
          backwardRiccatiLipConst n B *
            (‖(PiMat (seq k) s)⁻¹ - Υ s‖ + ‖(PiTilde (seq k) s)⁻¹ - ΥTilde s‖) :=
      norm_backwardRiccati2RHS_sub_le hB0 (hres.2.2.2 (seq k) (hseq_ge k)).1 hres.1
        (hb.mono (by dsimp [B]; linarith))
        ((hres.2.2.2 (seq k) (hseq_ge k)).2.trans (by dsimp [B]; linarith))
        (hres.2.2.1.trans (by dsimp [B]; linarith))
        (((hbnd₁ s hs).2 (seq k) (hseq_ge k)).trans (by dsimp [B]; linarith))
        ((hbnd₁ s hs).1.trans (by dsimp [B]; linarith))
        (((hbnd₂ s hs).2 (seq k) (hseq_ge k)).trans (by dsimp [B]; linarith))
        ((hbnd₂ s hs).1.trans (by dsimp [B]; linarith))
    refine ⟨fun k ↦ ?_,
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hstep ?_)⟩
    · have hd1 : ‖(PiMat (seq k) s)⁻¹ - Υ s‖ ≤ 2 * B :=
        (norm_sub_le _ _).trans (by linarith [(hbnd₁ s hs).2 (seq k) (hseq_ge k), (hbnd₁ s hs).1])
      have hd2 : ‖(PiTilde (seq k) s)⁻¹ - ΥTilde s‖ ≤ 2 * B :=
        (norm_sub_le _ _).trans (by linarith [(hbnd₂ s hs).2 (seq k) (hseq_ge k), (hbnd₂ s hs).1])
      have htri := norm_add_le (backwardRiccati2RHS c w s (Υ s) (ΥTilde s))
        (backwardRiccati2RHS c w s (PiMat (seq k) s)⁻¹ (PiTilde (seq k) s)⁻¹ -
          backwardRiccati2RHS c w s (Υ s) (ΥTilde s))
      rw [add_sub_cancel] at htri
      have hlim_le : ‖backwardRiccati2RHS c w s (Υ s) (ΥTilde s)‖ ≤ B :=
        hr.trans (by dsimp [B]; linarith)
      nlinarith [hstep k, backwardRiccatiLipConst_nonneg n hB0]
    · simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp ((hΥ_lim s hs).comp hseq_tend)).add
        (tendsto_iff_norm_sub_tendsto_zero.mp ((hΥT_lim s hs).1.comp hseq_tend))).const_mul
        (backwardRiccatiLipConst n B)
  have hint_lim : ∀ t ∈ Icc (0 : ℝ) T,
      ΥTilde t = 0 - ∫ s in t..(T : ℝ), backwardRiccati2RHS c w s (Υ s) (ΥTilde s) := by
    intro t ht
    have hsub_set : Ioc t (T : ℝ) ⊆ Icc (0 : ℝ) T :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)
    have hae_Ioc := ae_restrict_of_ae_restrict_of_subset hsub_set hae_diff
    have hint_tend : Tendsto (fun k : ℕ ↦ ∫ s in t..(T : ℝ),
          backwardRiccati2RHS c w s (PiMat (seq k) s)⁻¹ (PiTilde (seq k) s)⁻¹)
        atTop (𝓝 (∫ s in t..(T : ℝ), backwardRiccati2RHS c w s (Υ s) (ΥTilde s))) := by
      simp_rw [intervalIntegral.integral_of_le ht.2]
      exact MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ ↦ B + backwardRiccatiLipConst n B * (4 * B))
        (fun k ↦ ((hlam_int (seq k) (hseq_ge k)).2.integrableOn.mono_set
          hsub_set).aestronglyMeasurable)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun k ↦ hae_Ioc.mono fun _ h ↦ h.1 k) (hae_Ioc.mono fun _ h ↦ h.2)
    have hterm_tend :
        Tendsto (fun k : ℕ ↦ (seq k)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hseq_tend).smul_const
        (1 : Matrix (Fin n) (Fin n) ℝ)
    exact tendsto_nhds_unique ((hΥT_lim t ht).1.comp hseq_tend)
      ((hterm_tend.sub hint_tend).congr fun k ↦ ((hlam_int (seq k) (hseq_ge k)).1 t ht).symm)
  have hΥT_T : ΥTilde T = 0 := by simpa using hint_lim T ⟨T.coe_nonneg, le_rfl⟩
  have hac_deriv :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      (x := ΥTilde) T.coe_nonneg hrhs_lim.integrableOn).mpr fun t ht ↦ by
        rw [hΥT_T]; exact hint_lim t ht
  exact ⟨⟨hac_deriv.1, fun t ht ↦ (hΥT_lim t ht).2, hΥT_T, hae_res.mono fun _ h ↦ h.1,
    hinv_mem, hac_deriv.2⟩, hae_res.mono fun _ h ↦ h.2.1,
    fun t ht hpd0 ↦ ⟨(hpt_res t ht hpd0).1, (hpt_res t ht hpd0).2.1⟩⟩

/-- Equivalence between `IsForwardRiccati1Sol` and the single-population reduction of
`IsForwardRiccati2Sol`. -/
theorem isForwardRiccati2Sol_singlePop_iff {n m : ℕ} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {lam : ℝ}
    {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsForwardRiccati1Sol T c w lam PiMat ↔
      IsForwardRiccati2Sol T c.singlePop w.singlePop lam PiMat PiMat := by
  have hblk : (fun t ↦ forwardRiccatiBlockR2 w.singlePop t (PiMat t)) =
      fun t ↦ forwardRiccatiBlockR1 w t (PiMat t) := by
    ext t i j; simp [forwardRiccatiBlockR2_def, forwardRiccatiBlockR1_def]
  have hrhs (t : ℝ) : forwardRiccati2RHS c.singlePop w.singlePop t (PiMat t) (PiMat t) =
      forwardRiccati1RHS c w t (PiMat t) := by
    have hcol : forwardRiccatiColL2 c.singlePop w.singlePop t (PiMat t) =
        forwardRiccatiColL1 c w t (PiMat t) := by
      ext i j
      simp only [forwardRiccatiColL2_def, forwardRiccatiColL1_def, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.of_apply]
      rcases finSumFinEquiv.symm i with i₁ | i₂ <;> simp
    rw [forwardRiccati2RHS_def, forwardRiccati1RHS_def, congrFun hblk t, hcol]; simp
  simp only [isForwardRiccati1Sol_iff, isForwardRiccati2Sol_iff, hblk, hrhs]

/-- **Inverse-limit existence theorem for the backward LQ Riccati equations**
(`\label{Th: solva RE backward}`, `lines 913–1059` of `main.tex`): a positive-definite,
strictly $\lambda$-increasing family of forward simplified Riccati solutions
`(PiMat λ, PiTilde λ)` for `λ > lam₀` dominating `(PiMat₀, PiTilde₀)` has pointwise inverse
limits `(Υ, ΥTilde)` on `[0, T]` solving `IsBackwardRiccati1Sol` and `IsBackwardRiccati2Sol`
with positive semidefinite resolvents. -/
theorem exists_isBackwardRiccatiSol_of_forwardLimit {n m : ℕ} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {lam₀ : ℝ}
    {PiMat₀ PiTilde₀ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {PiMat PiTilde : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (hsimp : IsSimplifiedWeights T w)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hR22Tilde : IsUniformlyPosDefOn T w.R22Tilde)
    (hsol1₀ : IsForwardRiccati1Sol T c w lam₀ PiMat₀)
    (hsol2₀ : IsForwardRiccati2Sol T c w lam₀ PiMat₀ PiTilde₀)
    (hsol1 : ∀ lam > lam₀, IsForwardRiccati1Sol T c w lam (PiMat lam))
    (hsol2 : ∀ lam > lam₀, IsForwardRiccati2Sol T c w lam (PiMat lam) (PiTilde lam))
    (hpd : ∀ lam > lam₀, ∀ t ∈ Icc (0 : ℝ) T, (PiMat lam t).PosDef ∧ (PiTilde lam t).PosDef ∧
      (PiMat lam t - PiMat₀ t).PosDef ∧ (PiTilde lam t - PiTilde₀ t).PosDef)
    (hmono : ∀ lam₁ lam₂, lam₀ < lam₁ → lam₁ < lam₂ → ∀ t ∈ Icc (0 : ℝ) T,
      (PiMat lam₂ t - PiMat lam₁ t).PosDef ∧ (PiTilde lam₂ t - PiTilde lam₁ t).PosDef) :
    ∃ Υ ΥTilde : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t ∈ Icc (0 : ℝ) T, Tendsto (fun lam ↦ (PiMat lam t)⁻¹) atTop (𝓝 (Υ t)) ∧
        Tendsto (fun lam ↦ (PiTilde lam t)⁻¹) atTop (𝓝 (ΥTilde t))) ∧
      IsBackwardRiccati1Sol T c w Υ ∧ IsBackwardRiccati2Sol T c w Υ ΥTilde ∧
      (∀ t ∈ Icc (0 : ℝ) T, (Υ t).PosSemidef ∧ (ΥTilde t).PosSemidef) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ((1 + Υ t * w.R11 t)⁻¹ * Υ t).PosSemidef ∧
        ((1 + Υ t * w.R11Tilde t)⁻¹ * Υ t).PosSemidef) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        ((w.R11 t + PiMat₀ t).PosDef →
          IsUnit (1 + Υ t * w.R11 t) ∧ ((1 + Υ t * w.R11 t)⁻¹ * Υ t).PosSemidef) ∧
        ((w.R11Tilde t + PiMat₀ t).PosDef →
          IsUnit (1 + Υ t * w.R11Tilde t) ∧ ((1 + Υ t * w.R11Tilde t)⁻¹ * Υ t).PosSemidef)) := by
  obtain ⟨Υ, hΥ_pt, hΥ_mem, hΥ_bnd⟩ := exists_pointwise_inv_limit
    (fun lam hlam ↦ (hsol1 lam hlam).1) (fun lam hlam t ht ↦ (hpd lam hlam t ht).1)
    (fun l1 l2 h1 h2 t ht ↦ (hmono l1 l2 h1 h2 t ht).1)
  obtain ⟨ΥTilde, hΥT_pt, hΥT_mem, hΥT_bnd⟩ := exists_pointwise_inv_limit
    (fun lam hlam ↦ (hsol2 lam hlam).1) (fun lam hlam t ht ↦ (hpd lam hlam t ht).2.1)
    (fun l1 l2 h1 h2 t ht ↦ (hmono l1 l2 h1 h2 t ht).2)
  have h2 := isBackwardRiccati2Sol_of_forwardLimit hc hw hsimp hR22Tilde hsol2₀
    (fun lam hlam ↦ (hsol1 lam hlam).1) hsol2 hpd
    (fun l1 l2 h1 h2 t ht ↦ (hmono l1 l2 h1 h2 t ht).1)
    (fun t ht ↦ (hΥ_pt t ht).1) (fun t ht ↦ ⟨(hΥT_pt t ht).1, (hΥT_pt t ht).2.1⟩)
    hΥ_mem hΥT_mem hΥ_bnd hΥT_bnd
  have hR22s : IsUniformlyPosDefOn T w.singlePop.R22Tilde := by simpa using hR22
  have h1_raw := isBackwardRiccati2Sol_of_forwardLimit hc.singlePop hw.singlePop hsimp.singlePop
    hR22s (isForwardRiccati2Sol_singlePop_iff.mp hsol1₀)
    (fun lam hlam ↦ (hsol1 lam hlam).1)
    (fun lam hlam ↦ isForwardRiccati2Sol_singlePop_iff.mp (hsol1 lam hlam))
    (fun lam hlam t ht ↦ ⟨(hpd lam hlam t ht).1, (hpd lam hlam t ht).1,
      (hpd lam hlam t ht).2.2.1, (hpd lam hlam t ht).2.2.1⟩)
    (fun l1 l2 h1 h2 t ht ↦ (hmono l1 l2 h1 h2 t ht).1)
    (fun t ht ↦ (hΥ_pt t ht).1) (fun t ht ↦ ⟨(hΥ_pt t ht).1, (hΥ_pt t ht).2.1⟩)
    hΥ_mem hΥ_mem hΥ_bnd hΥ_bnd
  refine ⟨Υ, ΥTilde, fun t ht ↦ ⟨(hΥ_pt t ht).1, (hΥT_pt t ht).1⟩,
    isPerturbedBackwardRiccati1Sol_iff_singlePop.mpr h1_raw.1, h2.1,
    fun t ht ↦ ⟨(hΥ_pt t ht).2.2.1, (hΥT_pt t ht).2.2.1⟩, ?_, fun t ht ↦ ⟨?_, h2.2.2 t ht⟩⟩
  · filter_upwards [h1_raw.2.1, h2.2.1] with t ht1 ht2; exact ⟨by simpa using ht1, ht2⟩
  · intro hpd0; simpa using h1_raw.2.2 t ht (by simpa using hpd0)

end InverseLimitExistence

end Papers.arxiv_2412_20650

end
