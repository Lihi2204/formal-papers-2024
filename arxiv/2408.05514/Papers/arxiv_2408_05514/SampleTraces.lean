module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.Moments

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

/-!
# Unit-Diagonal Rescaling and Subtuple Sample Trace Consistency

Unit-diagonal rescaling of elliptical null arrays and subtuple ratio consistency for first,
second-half, and full-sample covariance traces under standard Lean axioms.

## Main declarations

* `corrMatrix_eq_self_of_diag_one`, `exists_unitDiag_isEllipticalNullArray`,
  `corrMatrix_sampleCovFull_diagonal_mul`: unit-diagonal rescaling on `(Ω, P)` and diagonal
  scale-invariance of `corrMatrix ∘ sampleCovFull`.
* `tendstoInProb_sampleCovSecond_nu_one_div`, `tendstoInProb_sampleCovSecond_nu_one_sq_div`,
  `tendstoInProb_sampleCovSecond_corr_nu_two_div`, `tendstoInProb_vStatV_div`,
  `tendstoInProb_sampleCovFull_nu_one_div`, `tendstoInProb_sampleCovFull_nu_one_sq_div`,
  `tendstoInProb_sampleCovFull_corr_nu_two_div`, `tendstoInProb_hatSigmaSq2_denom_inv`: ratio
  consistency for second-half and full-sample traces and variance-estimator denominators.


## Source correspondence

Formalizes unit-diagonal scale reduction, `eq:consistencyofsigma1`, `eq:asymofV`,
`eq:consistencyofnu12ofallsample`, and `eq:sigma21` in
`JASA_resubmit.tex` (`arXiv:2408.05514`).
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

/-! ### 1. Unit-Diagonal Rescaling of Elliptical Null Arrays -/

section UnitDiagonalRescaling

private lemma inner_transpose_toEuclideanLin {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (x y : EuclideanSpace ℝ (Fin p)) : ⟪Mᵀ.toEuclideanLin x, y⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma exists_linearIsometryEquiv_toEuclideanLin_eq_of_transpose_norm_eq {p : ℕ}
    (A B : Matrix (Fin p) (Fin p) ℝ)
    (hnorm : ∀ v : EuclideanSpace ℝ (Fin p), ‖Aᵀ.toEuclideanLin v‖ = ‖Bᵀ.toEuclideanLin v‖) :
    ∃ U : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p),
      ∀ u : EuclideanSpace ℝ (Fin p), A.toEuclideanLin u = B.toEuclideanLin (U u) := by
  obtain ⟨V, hV⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq
    (v := Bᵀ.toEuclideanLin) (w := Aᵀ.toEuclideanLin) fun x y ↦ by
      have hxy : ‖Aᵀ.toEuclideanLin (x + y)‖ ^ 2 = ‖Bᵀ.toEuclideanLin (x + y)‖ ^ 2 := by rw [hnorm]
      rw [map_add, map_add, norm_add_sq_real, norm_add_sq_real, hnorm x, hnorm y] at hxy
      change ⟪Bᵀ.toEuclideanLin x, Bᵀ.toEuclideanLin y⟫_ℝ =
        ⟪Aᵀ.toEuclideanLin x, Aᵀ.toEuclideanLin y⟫_ℝ; linarith
  refine ⟨V.symm, fun u ↦ sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)⟩
  rw [inner_sub_right, ← inner_transpose_toEuclideanLin A, ← inner_transpose_toEuclideanLin B,
    ← hV _, ← V.inner_map_map (Bᵀ.toEuclideanLin _) (V.symm u), V.apply_symm_apply, sub_self]

private lemma norm_sq_sqrt_toEuclideanLin {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.PosSemidef) (z : EuclideanSpace ℝ (Fin p)) :
    ‖(CFC.sqrt M).toEuclideanLin z‖ ^ 2 = ⟪z, M.toEuclideanLin z⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, show ⟪(CFC.sqrt M).toEuclideanLin z,
      (CFC.sqrt M).toEuclideanLin z⟫_ℝ = ⟪(CFC.sqrt M).toEuclideanLin z,
        (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin ((CFC.sqrt M).toEuclideanLin z)⟫_ℝ by simp,
    Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.isSymm.eq, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self M hM.nonneg]

private lemma exists_isometry_diag_inv_sqrt_mul_sqrt {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hdiag : ∀ j, 0 < S j j) :
    ∃ U : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p), ∀ u,
      ((Matrix.diagonal fun j ↦ (√(S j j))⁻¹) * CFC.sqrt S).toEuclideanLin u =
        (CFC.sqrt (corrMatrix S)).toEuclideanLin (U u) := by
  let D : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal fun j ↦ (√(S j j))⁻¹
  have hR_eq : Dᴴ * S * D = corrMatrix S := by
    ext j l
    have hsj := Real.sqrt_ne_zero'.mpr (hdiag j); have hsl := Real.sqrt_ne_zero'.mpr (hdiag l)
    have hsqrt : √(S j j * S l l) = √(S j j) * √(S l l) := Real.sqrt_mul (hdiag j).le _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
    simp only [D, corrMatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [divOne_of_ne_zero (hsqrt ▸ mul_ne_zero hsj hsl), hsqrt]; field_simp [hsj, hsl]
  refine exists_linearIsometryEquiv_toEuclideanLin_eq_of_transpose_norm_eq
    (D * CFC.sqrt S) (CFC.sqrt (corrMatrix S)) fun v ↦ ?_
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose,
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.isSymm.eq,
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (corrMatrix S))).isHermitian.isSymm.eq]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [show (CFC.sqrt S * D).toEuclideanLin v = (CFC.sqrt S).toEuclideanLin (D.toEuclideanLin v) by
      change (Matrix.toLpLin 2 2 (CFC.sqrt S * D)) v = _; rw [Matrix.toLpLin_mul 2 2 2]; rfl,
    norm_sq_sqrt_toEuclideanLin hS, Matrix.inner_toEuclideanLin_toEuclideanLin, hR_eq,
    norm_sq_sqrt_toEuclideanLin (corrMatrix_posSemidef hS hdiag)]

/-- A matrix with unit diagonal entries equals its own correlation matrix. -/
theorem corrMatrix_eq_self_of_diag_one {p : ℕ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hdiag : ∀ j, R j j = 1) : corrMatrix R = R := by
  ext j l; rw [corrMatrix_apply, hdiag j, hdiag l, mul_one, Real.sqrt_one,
    divOne_of_ne_zero one_ne_zero, div_one]

/-- Unit-diagonal rescaling of an elliptical null array on the **same** sequence of probability
spaces `(Ω, P)`: replacing `S k` by `corrMatrix (S k)` and rotating `u k i` by a deterministic
orthogonal transformation preserves `IsEllipticalNullArray` while rescaling coordinate `j` of
every observation by `(√(S k j j))⁻¹`. -/
theorem exists_unitDiag_isEllipticalNullArray {n p : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ} (h : IsEllipticalNullArray n p P S u ξ τ) :
    ∃ u' : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1,
      IsEllipticalNullArray n p P (fun k ↦ corrMatrix (S k)) u' ξ τ ∧
      (∀ k j, corrMatrix (S k) j j = 1) ∧
      (∀ k, corrMatrix (corrMatrix (S k)) = corrMatrix (S k)) ∧
      ∀ k i ω j, obsVec (fun k ↦ corrMatrix (S k)) u' ξ k i ω j =
        (√(S k j j))⁻¹ * obsVec S u ξ k i ω j := by
  choose U hU using fun k ↦
    exists_isometry_diag_inv_sqrt_mul_sqrt (h.sigma_posSemidef k) (h.sigma_diag_pos k)
  let Usph (k : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1 :=
    Subtype.map (U k) fun _ hx ↦ by simpa using hx
  have hUsph (k : ℕ) : Measurable (Usph k) := (U k).continuous.measurable.subtype_map _
  let u' := fun k i ω ↦ Usph k (u k i ω)
  have hR_diag (k : ℕ) (j : Fin (p k)) : corrMatrix (S k) j j = 1 :=
    corrMatrix_diag_of_pos (h.sigma_diag_pos k) j
  refine ⟨u', ?_, hR_diag, fun k ↦ corrMatrix_eq_self_of_diag_one (hR_diag k), fun k i ω j ↦ ?_⟩
  · exact
      { isProbabilityMeasure := h.isProbabilityMeasure, n_even := h.n_even, n_pos := h.n_pos
        n_tendsto := h.n_tendsto, p_pos := h.p_pos, p_asymp_n := h.p_asymp_n
        sigma_posSemidef := fun k ↦
          corrMatrix_posSemidef (h.sigma_posSemidef k) (h.sigma_diag_pos k)
        sigma_diag_pos := fun k j ↦ by rw [hR_diag k j]; exact one_pos
        pair_iIndep := fun k ↦ (h.pair_iIndep k).comp
          (fun _ ↦ Prod.map (Usph k) id) (fun _ ↦ (hUsph k).prodMap measurable_id)
        pair_identDistrib := fun k i ↦ by
          simpa [u', Prod.map, Function.comp_def] using
            (h.pair_identDistrib k i).comp ((hUsph k).prodMap measurable_id)
        u_hasLaw := fun k ↦
          { aemeasurable := (hUsph k).comp_aemeasurable (h.u_hasLaw k).aemeasurable
            map_eq := by
              change Measure.map (Usph k ∘ u k ⟨0, h.n_pos k⟩) (P k) = _
              rw [← (hUsph k).aemeasurable.map_map_of_aemeasurable (h.u_hasLaw k).aemeasurable,
                (h.u_hasLaw k).map_eq]; exact (U k).map_uniformSphereMeasure }
        u_indep_xi := fun k ↦ by
          simpa [u', Function.comp_def] using (h.u_indep_xi k).comp (hUsph k) measurable_id
        xi_nonneg := h.xi_nonneg, xi_memLp := h.xi_memLp, xi_sq_integral := h.xi_sq_integral
        tau_nonneg := h.tau_nonneg, xi_std_var_tendsto := h.xi_std_var_tendsto
        xi_std_eighth_tendsto := h.xi_std_eighth_tendsto }
  · rw [obsVec_apply, obsVec_apply, ellipticalObs_apply, ellipticalObs_apply]
    change (ξ k i ω • (CFC.sqrt (corrMatrix (S k))).toEuclideanLin (U k (u k i ω))) j = _
    rw [← hU k (u k i ω)]
    let D : Matrix (Fin (p k)) (Fin (p k)) ℝ := Matrix.diagonal fun l ↦ (√(S k l l))⁻¹
    rw [show (D * CFC.sqrt (S k)).toEuclideanLin (u k i ω) =
        D.toEuclideanLin ((CFC.sqrt (S k)).toEuclideanLin (u k i ω)) by
      change (Matrix.toLpLin 2 2 (D * CFC.sqrt (S k))) (u k i ω) = _
      rw [Matrix.toLpLin_mul 2 2 2]; rfl]
    simp only [PiLp.smul_apply, smul_eq_mul, D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]; ring

/-- The sample correlation matrix `corrMatrix (sampleCovFull x)` is invariant under positive
diagonal rescaling of the coordinates of `x`, unconditionally for every sample `x` (including when
diagonal sample variances vanish). -/
theorem corrMatrix_sampleCovFull_diagonal_mul {n p : ℕ} {d : Fin p → ℝ} (hd : ∀ j, 0 < d j)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    corrMatrix (sampleCovFull fun i ↦ WithLp.toLp 2 fun j ↦ d j * x i j) =
      corrMatrix (sampleCovFull x) := by
  let y : Fin n → EuclideanSpace ℝ (Fin p) := fun i ↦ WithLp.toLp 2 fun j ↦ d j * x i j
  have hcov (j l : Fin p) : sampleCovFull y j l = d j * d l * sampleCovFull x j l := by
    rw [sampleCovFull_apply, sampleCovFull_apply]
    simp_rw [show ∀ i, y i j * y i l = (d j * d l) * (x i j * x i l) from fun i ↦ by
      change (d j * x i j) * (d l * x i l) = _; ring, ← Finset.mul_sum]; ring
  ext j l; rw [corrMatrix_apply, corrMatrix_apply, hcov j l, hcov j j, hcov l l]
  have hdd : 0 < d j * d l := mul_pos (hd j) (hd l)
  rw [show d j * d j * sampleCovFull x j j * (d l * d l * sampleCovFull x l l) =
      (d j * d l) ^ 2 * (sampleCovFull x j j * sampleCovFull x l l) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdd.le]
  by_cases h0 : √(sampleCovFull x j j * sampleCovFull x l l) = 0
  · rw [h0, mul_zero, divOne_zero, divOne_zero]
  · rw [divOne_of_ne_zero (mul_ne_zero hdd.ne' h0), divOne_of_ne_zero h0,
      mul_div_mul_left _ _ hdd.ne']

end UnitDiagonalRescaling

/-! ### 2. Subtuple Trace Consistency -/

section SubtupleTraceConsistency

/-- Subtuple second-moment sample covariance matrix over index set `s`. -/
def subSampleCov {n p : ℕ} (s : Finset (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j l ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, x i j * x i l

@[simp, grind =]
theorem subSampleCov_apply {n p : ℕ} (s : Finset (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (j l : Fin p) :
    subSampleCov s x j l = (s.card : ℝ)⁻¹ * ∑ i ∈ s, x i j * x i l := by simp [subSampleCov]

private lemma subSampleCov_isSymm {n p : ℕ} (s : Finset (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) : (subSampleCov s x).IsSymm := by
  ext j l; simp [subSampleCov, mul_comm]

/-- `sampleCovFirst` expressed as `subSampleCov` over `firstHalf n`. -/
theorem sampleCovFirst_eq_subSampleCov {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleCovFirst x = subSampleCov (firstHalf n) x := by
  ext j l; simp [subSampleCov, sampleCovFirst_apply, firstHalf_card]

private lemma sampleCovSecond_eq_subSampleCov {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleCovSecond x = subSampleCov (secondHalf n) x := by
  ext j l; simp [subSampleCov, sampleCovSecond_apply]

/-- `sampleCovFull` expressed as `subSampleCov` over `Finset.univ`. -/
theorem sampleCovFull_eq_subSampleCov {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleCovFull x = subSampleCov Finset.univ x := by
  ext j l; simp [subSampleCov, sampleCovFull_apply]

private lemma nu_one_subSampleCov {n p : ℕ} (s : Finset (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    nu (subSampleCov s x) 1 = (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖x i‖ ^ 2 := by
  rw [nu_one, Matrix.trace]; simp only [Matrix.diag_apply, subSampleCov, Matrix.of_apply,
    ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

private lemma nu_two_subSampleCov {n p : ℕ} (s : Finset (Fin n))
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    nu (subSampleCov s x) 2 = (s.card : ℝ)⁻¹ ^ 2 * ∑ i ∈ s, ∑ i' ∈ s, ⟪x i, x i'⟫_ℝ ^ 2 := by
  rw [nu_two_eq_matEntryL2Sq (subSampleCov_isSymm s x), matEntryL2Sq_def]
  have hjl (j l : Fin p) : ((subSampleCov s x) j l) ^ 2 =
      (s.card : ℝ)⁻¹ ^ 2 * ∑ i ∈ s, ∑ i' ∈ s, (x i j * x i' j) * (x i l * x i' l) := by
    simp only [subSampleCov, Matrix.of_apply, sq (∑ i ∈ s, _), Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hjl, ← Finset.mul_sum]; congr 1
  have hsw {f : Fin p → Fin p → Fin n → Fin n → ℝ} :
      ∑ j : Fin p, ∑ l : Fin p, ∑ i ∈ s, ∑ i' ∈ s, f j l i i' =
        ∑ i ∈ s, ∑ i' ∈ s, ∑ j : Fin p, ∑ l : Fin p, f j l i i' :=
    calc ∑ j : Fin p, ∑ l : Fin p, ∑ i ∈ s, ∑ i' ∈ s, f j l i i'
        = ∑ j : Fin p, ∑ i ∈ s, ∑ l : Fin p, ∑ i' ∈ s, f j l i i' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i ∈ s, ∑ j : Fin p, ∑ l : Fin p, ∑ i' ∈ s, f j l i i' := Finset.sum_comm
      _ = ∑ i ∈ s, ∑ j : Fin p, ∑ i' ∈ s, ∑ l : Fin p, f j l i i' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i ∈ s, ∑ i' ∈ s, ∑ j : Fin p, ∑ l : Fin p, f j l i i' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hsw]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma nu_two_subSampleCov_corr_eq {n p : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    nu (subSampleCov s x) 2 - (s.card : ℝ)⁻¹ * nu (subSampleCov s x) 1 ^ 2 =
      (s.card : ℝ)⁻¹ ^ 2 * ∑ q ∈ s.offDiag, ⟪x q.1, x q.2⟫_ℝ ^ 2 +
        (2 * (s.card : ℝ) ^ 3)⁻¹ * ∑ q ∈ s.offDiag, (‖x q.1‖ ^ 2 - ‖x q.2‖ ^ 2) ^ 2 := by
  have hm_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have hsplit_in : ∑ i ∈ s, ∑ i' ∈ s, ⟪x i, x i'⟫_ℝ ^ 2 =
      (∑ i ∈ s, ‖x i‖ ^ 4) + ∑ q ∈ s.offDiag, ⟪x q.1, x q.2⟫_ℝ ^ 2 := by
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag s), Finset.sum_diag]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_self_eq_norm_sq]; ring
  have hsplit_df : ∑ q ∈ s.offDiag, (‖x q.1‖ ^ 2 - ‖x q.2‖ ^ 2) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, ‖x i‖ ^ 4) - 2 * (∑ i ∈ s, ‖x i‖ ^ 2) ^ 2 := by
    have hd0 : ∑ q ∈ s.diag, (‖x q.1‖ ^ 2 - ‖x q.2‖ ^ 2) ^ 2 = 0 := by rw [Finset.sum_diag]; simp
    rw [show ∑ q ∈ s.offDiag, (‖x q.1‖ ^ 2 - ‖x q.2‖ ^ 2) ^ 2 =
        ∑ i ∈ s, ∑ i' ∈ s, (‖x i‖ ^ 2 - ‖x i'‖ ^ 2) ^ 2 by
      rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
        Finset.sum_union (Finset.disjoint_diag_offDiag s), hd0, zero_add]]
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [show ∀ i : Fin n, (‖x i‖ ^ 2) ^ 2 = ‖x i‖ ^ 4 from fun _ ↦ by ring,
      ← Finset.sum_mul]; rw [← Finset.mul_sum]; ring
  rw [nu_two_subSampleCov, nu_one_subSampleCov, hsplit_in, hsplit_df]; field_simp [hm_ne]; ring

private lemma memLp_of_integrable_abs_pow_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {k : ℕ} (hk : 0 < k) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ k) μ) : MemLp f (k : ℝ≥0∞) μ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hk.ne')
    (ENNReal.natCast_ne_top k) hf_meas, ENNReal.toReal_natCast]
  refine (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mpr ?_
  rw [show (fun ω ↦ ‖f ω‖ₑ ^ (k : ℝ)) = fun ω ↦ ENNReal.ofReal (|f ω| ^ k) from funext fun _ ↦ by
    rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_pow (abs_nonneg _)]]
  exact (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) k)).mp hf_int.hasFiniteIntegral

private lemma covariance_le_half_add_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ≤ (Var[X; μ] + Var[Y; μ]) / 2 := by
  have h0 : 0 ≤ Var[fun ω ↦ X ω - Y ω; μ] := variance_nonneg _ _; rw [variance_fun_sub hX hY] at h0
  linarith

private lemma offDiag_card_le_sq {α : Type*} (s : Finset α) :
    (s.offDiag.card : ℝ) ≤ (s.card : ℝ) ^ 2 := by
  rw [Finset.offDiag_card]; exact_mod_cast (Nat.sub_le _ _).trans_eq (sq _).symm

private lemma tendstoInProbZero_of_integral_sq_le {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)] {Z : ∀ k, Ω k → ℝ} (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0))
    (hb : ∀ᶠ k in atTop, Integrable (fun ω ↦ Z k ω ^ 2) (P k) ∧ ∫ ω, Z k ω ^ 2 ∂P k ≤ u k) :
    TendstoInProbZero P Z :=
  TendstoInProbZero.of_integral_sq_tendsto (hb.mono fun _ hk ↦ hk.1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (hb.mono fun _ hk ↦ hk.2))

private lemma tendstoInProbZero_of_integral_abs_le {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {Z : ∀ k, Ω k → ℝ} (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0))
    (hb : ∀ᶠ k in atTop, Integrable (Z k) (P k) ∧ ∫ ω, |Z k ω| ∂P k ≤ u k) :
    TendstoInProbZero P Z :=
  TendstoInProbZero.of_integral_abs_tendsto (hb.mono fun _ hk ↦ hk.1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (hb.mono fun _ hk ↦ hk.2))

section NullSubtupleLemmas

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

private lemma memLp_two_norm_sq_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) : MemLp (fun ω ↦ ‖obsVec S u ξ k i ω‖ ^ 2) 2 (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have h4 := ((h.memLp_obsVec k i).mono_exponent (by norm_num : (4 : ℝ≥0∞) ≤ 16))
    |>.integrable_norm_pow (by decide : 4 ≠ 0)
  exact memLp_of_integrable_abs_pow_local (by decide : 0 < 2)
    (((continuous_norm.pow 2).measurable.comp_aemeasurable
      (h.aemeasurable_obsVec k i)).aestronglyMeasurable)
    (h4.congr (Eventually.of_forall fun _ ↦ by dsimp only; rw [sq_abs]; ring))

/-- Coordinate even moments up to degree 16 of `obsVec` are integrable. -/
theorem integrable_obsVec_coord_even_pow (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) {m : ℕ} (hm1 : 1 ≤ m) (hm8 : m ≤ 8) :
    Integrable (fun ω ↦ obsVec S u ξ k i ω j ^ (2 * m)) (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  refine (((h.memLp_obsVec k i).mono_exponent
    (by exact_mod_cast (by omega : 2 * m ≤ 16))).integrable_norm_pow (by omega)).mono'
    ((((EuclideanSpace.proj j).continuous.pow (2 * m)).measurable.comp_aemeasurable
      (h.aemeasurable_obsVec k i)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (obsVec S u ξ k i ω) j) (2 * m)

/-- Pairwise coordinate products of `obsVec` are integrable. -/
theorem integrable_obsVec_coord_mul (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j l : Fin (p k)) :
    Integrable (fun ω ↦ obsVec S u ξ k i ω j * obsVec S u ξ k i ω l) (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  refine ((memLp_two_norm_sq_obsVec h k i).integrable one_le_two).mono'
    ((((EuclideanSpace.proj j).continuous.mul
      (EuclideanSpace.proj l).continuous).measurable.comp_aemeasurable
      (h.aemeasurable_obsVec k i)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (PiLp.norm_apply_le (obsVec S u ξ k i ω) j)
    (PiLp.norm_apply_le (obsVec S u ξ k i ω) l) (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm

private lemma integral_norm_sq_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) : ∫ ω, ‖obsVec S u ξ k i ω‖ ^ 2 ∂P k = nu (S k) 1 := by
  rw [show (fun ω ↦ ‖obsVec S u ξ k i ω‖ ^ 2) =
      fun ω ↦ ∑ j : Fin (p k), obsVec S u ξ k i ω j ^ 2 from funext fun _ ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs],
    MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
      integrable_obsVec_coord_even_pow h k i j le_rfl (by decide)]
  simp_rw [integral_obsVec_coord_sq h k i, nu_one, Matrix.trace, Matrix.diag_apply]

private lemma variance_norm_sq_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) :
    Var[fun ω ↦ ‖obsVec S u ξ k i ω‖ ^ 2; P k] =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 *
        (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) - nu (S k) 1 ^ 2 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  rw [← varsigmaSq_def, varsigmaSq_congr_identDistrib (h.identDistrib_obsVec k i),
    show obsVec S u ξ k ⟨0, h.n_pos k⟩ =
      fun ω ↦ ellipticalObs (S k) (ξ k ⟨0, h.n_pos k⟩ ω) (u k ⟨0, h.n_pos k⟩ ω) from
      funext fun _ ↦ obsVec_apply _ _ _ _ _ _]
  exact varsigmaSq_ellipticalObs (h.p_pos k) (h.sigma_posSemidef k) (h.u_hasLaw k)
    (h.xi_memLp k).aestronglyMeasurable.aemeasurable (h.xi_nonneg k _) (h.u_indep_xi k)
    ((h.xi_memLp k).mono_exponent (by norm_num)) (h.xi_sq_integral k)

/-- Expected product of two coordinates of `obsVec` equals the scatter matrix entry. -/
theorem integral_obsVec_coord_mul (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j l : Fin (p k)) :
    ∫ ω, obsVec S u ξ k i ω j * obsVec S u ξ k i ω l ∂P k = S k j l := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hid := ((h.identDistrib_obsVec k i).comp
    (u := fun v : EuclideanSpace ℝ (Fin (p k)) ↦ v j * v l)
    (((EuclideanSpace.proj j).continuous.mul
      (EuclideanSpace.proj l).continuous).measurable)).integral_eq
  dsimp only [Function.comp_def] at hid; rw [hid]
  let M : Matrix (Fin (p k)) (Fin (p k)) ℝ := Matrix.single j l 1
  have hquad (v : EuclideanSpace ℝ (Fin (p k))) : ⟪v, M.toEuclideanLin v⟫_ℝ = v j * v l := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j (fun a _ ha ↦ by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, M, Ne.symm ha]) (by simp)]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single l (fun b _ hb ↦ by simp [M, Ne.symm hb]) (by simp)]; simp [M, mul_comm]
  have htr : (M * S k).trace = S k j l := by
    rw [Matrix.trace, Finset.sum_eq_single j (fun a _ ha ↦ by
      simp [Matrix.diag_apply, Matrix.mul_apply, M, Ne.symm ha]) (by simp)]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single l (fun b _ hb ↦ by simp [M, Ne.symm hb]) (by simp)]
    simp [M, (h.sigma_posSemidef k).isHermitian.isSymm.apply l j]
  have hξ2 : Integrable (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 2) (P k) :=
    (((h.xi_memLp k).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 16)).integrable_norm_pow
      (by decide)).congr (Eventually.of_forall fun _ ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hr1 : ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 1 = 1 := by
    rw [ellipticalRatio_def, mul_one, h.xi_sq_integral k,
      integral_norm_pow_two_mul_stdGaussian (h.p_pos k) 1]
    simp [(Nat.cast_pos.mpr (h.p_pos k)).ne']
  simp_rw [obsVec_apply, ← hquad]
  rw [(integral_inner_toEuclideanLin_ellipticalObs (h.p_pos k) (h.sigma_posSemidef k)
    (h.u_hasLaw k) (h.xi_memLp k).aestronglyMeasurable.aemeasurable (h.xi_nonneg k _)
    (h.u_indep_xi k) hξ2 M).2, hr1, one_mul, htr]

private lemma memLp_two_inner_sq_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i i' : Fin (n k)) :
    MemLp (fun ω ↦ ⟪obsVec S u ξ k i ω, obsVec S u ξ k i' ω⟫_ℝ ^ 2) 2 (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have h8 (m : Fin (n k)) := ((h.memLp_obsVec k m).mono_exponent
    (by norm_num : (8 : ℝ≥0∞) ≤ 16)).integrable_norm_pow (by decide : 8 ≠ 0)
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ ⟪obsVec S u ξ k i ω, obsVec S u ξ k i' ω⟫_ℝ ^ 2) (P k) :=
    ((((continuous_fst.inner continuous_snd).pow 2).measurable.comp_aemeasurable
      ((h.aemeasurable_obsVec k i).prodMk (h.aemeasurable_obsVec k i'))).aestronglyMeasurable)
  refine memLp_of_integrable_abs_pow_local (by decide : 0 < 2) hmeas
    ((((h8 i).add (h8 i')).div_const 2).mono'
      ((continuous_abs.pow 2).comp_aestronglyMeasurable hmeas) (Eventually.of_forall fun ω ↦ ?_))
  rw [Real.norm_eq_abs, abs_pow, abs_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
  have hsq : ⟪obsVec S u ξ k i ω, obsVec S u ξ k i' ω⟫_ℝ ^ 2 ≤
      ‖obsVec S u ξ k i ω‖ ^ 2 * ‖obsVec S u ξ k i' ω‖ ^ 2 := by
    simpa only [sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hpow4 := (pow_le_pow_left₀ (sq_nonneg _) hsq 2).trans_eq (show (‖obsVec S u ξ k i ω‖ ^ 2 *
    ‖obsVec S u ξ k i' ω‖ ^ 2) ^ 2 = ‖obsVec S u ξ k i ω‖ ^ 4 * ‖obsVec S u ξ k i' ω‖ ^ 4 by ring)
  nlinarith [sq_nonneg (‖obsVec S u ξ k i ω‖ ^ 4 - ‖obsVec S u ξ k i' ω‖ ^ 4)]

private lemma integral_inner_sq_obsVec_of_ne (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {i i' : Fin (n k)} (hne : i ≠ i') :
    ∫ ω, ⟪obsVec S u ξ k i ω, obsVec S u ξ k i' ω⟫_ℝ ^ 2 ∂P k = nu (S k) 2 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hind := (h.iIndepFun_obsVec k).indepFun hne
  have hg (j l : Fin (p k)) : Measurable (fun v : EuclideanSpace ℝ (Fin (p k)) ↦ v j * v l) :=
    ((EuclideanSpace.proj j).continuous.mul (EuclideanSpace.proj l).continuous).measurable
  have h4_int (j l : Fin (p k)) : Integrable (fun ω ↦
      (obsVec S u ξ k i ω j * obsVec S u ξ k i ω l) *
        (obsVec S u ξ k i' ω j * obsVec S u ξ k i' ω l)) (P k) :=
    (hind.comp (hg j l) (hg j l)).integrable_mul
      (integrable_obsVec_coord_mul h k i j l) (integrable_obsVec_coord_mul h k i' j l)
  rw [show (fun ω ↦ ⟪obsVec S u ξ k i ω, obsVec S u ξ k i' ω⟫_ℝ ^ 2) = fun ω ↦
      ∑ j : Fin (p k), ∑ l : Fin (p k), (obsVec S u ξ k i ω j * obsVec S u ξ k i ω l) *
        (obsVec S u ξ k i' ω j * obsVec S u ξ k i' ω l) from funext fun _ ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦ h4_int j l,
    nu_two_eq_matEntryL2Sq (h.sigma_posSemidef k).isHermitian.isSymm, matEntryL2Sq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦ h4_int j l]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hi_jl : (fun ω ↦ obsVec S u ξ k i ω j * obsVec S u ξ k i ω l) ⟂ᵢ[P k]
      (fun ω ↦ obsVec S u ξ k i' ω j * obsVec S u ξ k i' ω l) := hind.comp (hg j l) (hg j l)
  rw [hi_jl.integral_fun_mul_eq_mul_integral
    (integrable_obsVec_coord_mul h k i j l).aestronglyMeasurable
    (integrable_obsVec_coord_mul h k i' j l).aestronglyMeasurable,
    integral_obsVec_coord_mul h k i j l, integral_obsVec_coord_mul h k i' j l, sq]

/-- Subtuple size diverges to `atTop` when bounded below by a positive multiple of `n k`. -/
theorem tendsto_subtuple_card_atTop (h : IsEllipticalNullArray n p P S u ξ τ)
    {s : ∀ k, Finset (Fin (n k))}
    (hs : ∃ c > (0 : ℝ), ∀ᶠ k in atTop, c * (n k : ℝ) ≤ ((s k).card : ℝ)) :
    Tendsto (fun k ↦ ((s k).card : ℝ)) atTop atTop :=
  let ⟨_, hc, hev⟩ := hs
  tendsto_atTop_mono' atTop hev ((tendsto_natCast_atTop_atTop.comp h.n_tendsto).const_mul_atTop hc)

private lemma centered_norm_sq_memLp_and_mean (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) :
    MemLp (fun ω ↦ ‖obsVec S u ξ k i ω‖ ^ 2 - nu (S k) 1) 2 (P k) ∧
      ∫ ω, (‖obsVec S u ξ k i ω‖ ^ 2 - nu (S k) 1) ∂P k = 0 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  refine ⟨(memLp_two_norm_sq_obsVec h k i).sub (memLp_const _), ?_⟩
  rw [integral_sub ((memLp_two_norm_sq_obsVec h k i).integrable one_le_two) (integrable_const _),
    integral_norm_sq_obsVec h k i, integral_const, probReal_univ, one_smul, sub_self]

private lemma tendstoInProb_subSampleCov_nu_one_div
    (h : IsEllipticalNullArray n p P S u ξ τ) {s : ∀ k, Finset (Fin (n k))}
    (hs : ∃ c > (0 : ℝ), ∀ᶠ k in atTop, c * (n k : ℝ) ≤ ((s k).card : ℝ)) :
    TendstoInProb P
      (fun k ω ↦ nu (subSampleCov (s k) (sampleArr S u ξ k ω)) 1 / nu (S k) 1) (fun _ ↦ 1) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  rw [tendstoInProb_def]
  let Z (k : ℕ) (ω : Ω k) : ℝ := nu (subSampleCov (s k) (sampleArr S u ξ k ω)) 1 / nu (S k) 1 - 1
  let r₂ (k : ℕ) : ℝ := ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2
  have hm_inf := tendsto_subtuple_card_atTop h hs
  refine tendstoInProbZero_of_integral_sq_le
    (fun k ↦ (3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) / ((s k).card : ℝ))
    (by simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
      (((tendsto_ellipticalRatio_one h 2 (by decide)).const_mul 3).mul
        (tendsto_inv_atTop_zero.comp hm_inf))) (Z := Z) ?_
  filter_upwards [(hm_inf.eventually_ge_atTop 1).mono fun _ hk ↦ by exact_mod_cast hk] with k hk
  have hm_pos : (0 : ℝ) < ((s k).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnu1_pos := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1
  let Y : Fin (n k) → Ω k → ℝ := fun i ω ↦ ‖obsVec S u ξ k i ω‖ ^ 2 - nu (S k) 1
  have hY (i : Fin (n k)) := centered_norm_sq_memLp_and_mean h k i
  have hZ_eq : Z k = fun ω ↦ (((s k).card : ℝ) * nu (S k) 1)⁻¹ * ∑ i ∈ s k, Y i ω :=
    funext fun ω ↦ by
      dsimp only [Z, Y]; rw [nu_one_subSampleCov]
      simp only [sampleArr_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp [hm_pos.ne', hnu1_pos.ne']
  have hZ_mem : MemLp (Z k) 2 (P k) :=
    hZ_eq ▸ (MeasureTheory.memLp_finsetSum (s k) fun i _ ↦ (hY i).1).const_mul _
  have hZ_mean : ∫ ω, Z k ω ∂P k = 0 := by
    rw [hZ_eq, integral_const_mul,
      MeasureTheory.integral_finsetSum (s k) fun i _ ↦ (hY i).1.integrable one_le_two,
      Finset.sum_eq_zero fun i _ ↦ (hY i).2, mul_zero]
  have hv := IndepFun.variance_sum (s := s k) (fun i _ ↦ (hY i).1) fun i _ j _ hij ↦
    ((h.iIndepFun_obsVec k).indepFun hij).comp
      ((continuous_norm.pow 2).sub continuous_const).measurable
      ((continuous_norm.pow 2).sub continuous_const).measurable
  rw [show (∑ i ∈ s k, Y i) = fun ω ↦ ∑ i ∈ s k, Y i ω from
    funext fun _ ↦ Finset.sum_apply _ _ _] at hv
  refine ⟨by simpa only [Real.norm_eq_abs, sq_abs] using hZ_mem.integrable_norm_pow (by decide), ?_⟩
  rw [← variance_of_integral_eq_zero hZ_mem.aestronglyMeasurable.aemeasurable hZ_mean,
    hZ_eq, variance_const_mul, hv]
  have hsum_var : ∑ i ∈ s k, Var[Y i; P k] =
      ((s k).card : ℝ) * (r₂ k * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) - nu (S k) 1 ^ 2) := by
    rw [Finset.sum_congr rfl fun i _ ↦ ?_, Finset.sum_const, nsmul_eq_mul]
    dsimp only [Y, r₂]
    rw [variance_sub_const (memLp_two_norm_sq_obsVec h k i).aestronglyMeasurable _,
      variance_norm_sq_obsVec h k i]
  rw [hsum_var]
  have hnum_le : r₂ k * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) - nu (S k) 1 ^ 2 ≤
      3 * r₂ k * nu (S k) 1 ^ 2 := by
    nlinarith [nu_two_le_nu_one_sq (h.sigma_posSemidef k),
      ellipticalRatio_nonneg (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2, sq_nonneg (nu (S k) 1)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnum_le hm_pos.le)
    (sq_nonneg _)).trans_eq (by dsimp only [r₂]; field_simp [hm_pos.ne', hnu1_pos.ne'])

private lemma tendstoInProb_sq_of_one {X : ∀ k, Ω k → ℝ} [∀ k, IsFiniteMeasure (P k)]
    (hX : TendstoInProb P X (fun _ ↦ 1)) :
    TendstoInProb P (fun k ω ↦ X k ω ^ 2) (fun _ ↦ 1) := by
  rw [tendstoInProb_def] at hX ⊢
  refine (hX.sq.add (hX.const_mul 2)).mono_const_mul_le one_pos (Eventually.of_forall fun _ _ ↦ ?_)
  rw [one_mul]; exact le_of_eq (congrArg abs (by ring))

private lemma card_not_disjoint_offDiag_le {α : Type*} [DecidableEq α] (s : Finset α) (p : α × α) :
    ((s.offDiag.filter fun q ↦ ¬ Disjoint ({p.1, p.2} : Finset α) {q.1, q.2})).card ≤
      4 * s.card := by
  let A₁ := s.image fun b ↦ (p.1, b); let A₂ := s.image fun b ↦ (p.2, b)
  let A₃ := s.image fun a ↦ (a, p.1); let A₄ := s.image fun a ↦ (a, p.2)
  have hsub : (s.offDiag.filter fun q ↦ ¬ Disjoint ({p.1, p.2} : Finset α) {q.1, q.2}) ⊆
      (A₁ ∪ A₂) ∪ (A₃ ∪ A₄) := fun q hq ↦ by
    rw [Finset.mem_filter, Finset.mem_offDiag, Finset.not_disjoint_iff] at hq
    obtain ⟨⟨hq1, hq2, _⟩, x, hx1, hx2⟩ := hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    simp only [Finset.mem_union, Finset.mem_image, A₁, A₂, A₃, A₄]
    rcases hx1 with rfl | rfl <;> rcases hx2 with h1 | h2
    · exact Or.inl (Or.inl ⟨q.2, hq2, Prod.ext h1 rfl⟩)
    · exact Or.inr (Or.inl ⟨q.1, hq1, Prod.ext rfl h2⟩)
    · exact Or.inl (Or.inr ⟨q.2, hq2, Prod.ext h1 rfl⟩)
    · exact Or.inr (Or.inr ⟨q.1, hq1, Prod.ext rfl h2⟩)
  exact (Finset.card_le_card hsub).trans (((Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _))).trans
    ((add_le_add (add_le_add Finset.card_image_le Finset.card_image_le)
      (add_le_add Finset.card_image_le Finset.card_image_le)).trans_eq (by omega)))

private lemma tendstoInProb_subSampleCov_corr_nu_two_div
    (h : IsEllipticalNullArray n p P S u ξ τ) {s : ∀ k, Finset (Fin (n k))}
    (hs : ∃ c > (0 : ℝ), ∀ᶠ k in atTop, c * (n k : ℝ) ≤ ((s k).card : ℝ)) :
    TendstoInProb P
      (fun k ω ↦ (nu (subSampleCov (s k) (sampleArr S u ξ k ω)) 2 -
        ((s k).card : ℝ)⁻¹ * nu (subSampleCov (s k) (sampleArr S u ξ k ω)) 1 ^ 2) / nu (S k) 2)
      (fun _ ↦ 1) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  rw [tendstoInProb_def]
  have hm_inf := tendsto_subtuple_card_atTop h hs
  have hev_card2 : ∀ᶠ k in atTop, 2 ≤ (s k).card :=
    (hm_inf.eventually_ge_atTop 2).mono fun _ hk ↦ by exact_mod_cast hk
  let r₂ (k : ℕ) : ℝ := ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2
  let D (k : ℕ) (ω : Ω k) : ℝ := (2 * ((s k).card : ℝ) ^ 3)⁻¹ *
    ∑ q ∈ (s k).offDiag, (‖obsVec S u ξ k q.1 ω‖ ^ 2 - ‖obsVec S u ξ k q.2 ω‖ ^ 2) ^ 2
  have hD_zero : TendstoInProbZero P (fun k ω ↦ D k ω / nu (S k) 2) := by
    refine tendstoInProbZero_of_integral_abs_le (Z := fun k ω ↦ D k ω / nu (S k) 2)
      (fun k ↦ (|(p k : ℝ) * (r₂ k - 1)| + 2 * r₂ k) / ((s k).card : ℝ))
      (by simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
        (((continuous_abs.tendsto _ |>.comp (tendsto_mul_ellipticalRatio_two_sub_one h)).add
          ((tendsto_ellipticalRatio_one h 2 (by decide)).const_mul 2)).mul
          (tendsto_inv_atTop_zero.comp hm_inf))) ?_
    filter_upwards [hev_card2] with k hk_card
    have hm_pos : (0 : ℝ) < ((s k).card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnu2_pos :=
      (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
    let A : Fin (n k) → Ω k → ℝ := fun i ω ↦ ‖obsVec S u ξ k i ω‖ ^ 2 - nu (S k) 1
    have hA (i : Fin (n k)) := centered_norm_sq_memLp_and_mean h k i
    have hsub_eq (q : Fin (n k) × Fin (n k)) :
        (fun ω ↦ (‖obsVec S u ξ k q.1 ω‖ ^ 2 - ‖obsVec S u ξ k q.2 ω‖ ^ 2) ^ 2) =
          fun ω ↦ ((A q.1 - A q.2) ω) ^ 2 := funext fun _ ↦ by dsimp only [A, Pi.sub_apply]; ring
    have hq_int : ∀ q ∈ (s k).offDiag, Integrable
        (fun ω ↦ (‖obsVec S u ξ k q.1 ω‖ ^ 2 - ‖obsVec S u ξ k q.2 ω‖ ^ 2) ^ 2) (P k) :=
      fun q _ ↦ hsub_eq q ▸ by simpa only [Real.norm_eq_abs, sq_abs] using
        ((hA q.1).1.sub (hA q.2).1).integrable_norm_pow (by decide)
    let v₀ : ℝ := Var[fun ω ↦ ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2; P k]
    have hq_exp : ∀ q ∈ (s k).offDiag,
        ∫ ω, (‖obsVec S u ξ k q.1 ω‖ ^ 2 - ‖obsVec S u ξ k q.2 ω‖ ^ 2) ^ 2 ∂P k = 2 * v₀ :=
      fun q hq ↦ by
        rw [hsub_eq q, ← variance_of_integral_eq_zero
          (((hA q.1).1.sub (hA q.2).1).aestronglyMeasurable.aemeasurable) (by
            change ∫ ω, (A q.1 ω - A q.2 ω) ∂P k = 0
            rw [integral_sub ((hA q.1).1.integrable one_le_two) ((hA q.2).1.integrable one_le_two),
              (hA q.1).2, (hA q.2).2, sub_self])]
        change Var[fun ω ↦ A q.1 ω - A q.2 ω; P k] = _
        have hcov0 : cov[A q.1, A q.2; P k] = 0 :=
          (((h.iIndepFun_obsVec k).indepFun (Finset.mem_offDiag.mp hq).2.2).comp
            ((continuous_norm.pow 2).sub continuous_const).measurable
            ((continuous_norm.pow 2).sub continuous_const).measurable).covariance_eq_zero
            (hA q.1).1 (hA q.2).1
        rw [variance_fun_sub (hA q.1).1 (hA q.2).1, hcov0,
          variance_sub_const (memLp_two_norm_sq_obsVec h k q.1).aestronglyMeasurable _,
          variance_sub_const (memLp_two_norm_sq_obsVec h k q.2).aestronglyMeasurable _]
        dsimp only [v₀]; rw [variance_norm_sq_obsVec h k q.1, variance_norm_sq_obsVec h k q.2,
          variance_norm_sq_obsVec h k ⟨0, h.n_pos k⟩]; ring
    refine ⟨((MeasureTheory.integrable_finsetSum (s k).offDiag hq_int).const_mul _).div_const _, ?_⟩
    rw [integral_congr_ae (Eventually.of_forall fun ω ↦ abs_of_nonneg (div_nonneg
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hnu2_pos.le)),
      integral_div, integral_const_mul, MeasureTheory.integral_finsetSum (s k).offDiag hq_int,
      Finset.sum_congr rfl hq_exp, Finset.sum_const, nsmul_eq_mul]
    have hv_nn : 0 ≤ v₀ := variance_nonneg _ _
    refine ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (offDiag_card_le_sq (s k)) (by positivity)) (by positivity)) hnu2_pos.le).trans_eq
      (show (2 * ((s k).card : ℝ) ^ 3)⁻¹ * (((s k).card : ℝ) ^ 2 * (2 * v₀)) / nu (S k) 2 =
        v₀ / (((s k).card : ℝ) * nu (S k) 2) by field_simp [hm_pos.ne', hnu2_pos.ne'])).trans ?_
    rw [show v₀ = r₂ k * (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) - nu (S k) 1 ^ 2 from
      variance_norm_sq_obsVec h k ⟨0, h.n_pos k⟩, div_le_div_iff₀ (mul_pos hm_pos hnu2_pos) hm_pos]
    have hdiff_le : (r₂ k - 1) * nu (S k) 1 ^ 2 ≤ |(p k : ℝ) * (r₂ k - 1)| * nu (S k) 2 :=
      ((mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left
        (nu_one_sq_le_card_mul_nu_two (h.sigma_posSemidef k)) (abs_nonneg _))).trans_eq (by
        conv_rhs => rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (p k))]
        ring)
    dsimp only [r₂] at hdiff_le ⊢; nlinarith
  let Wc (k : ℕ) (ω : Ω k) : ℝ := ((s k).card : ℝ)⁻¹ ^ 2 *
    ∑ q ∈ (s k).offDiag, (⟪obsVec S u ξ k q.1 ω, obsVec S u ξ k q.2 ω⟫_ℝ ^ 2 - nu (S k) 2)
  have hWc_zero : TendstoInProbZero P (fun k ω ↦ Wc k ω / nu (S k) 2) := by
    refine tendstoInProbZero_of_integral_sq_le (Z := fun k ω ↦ Wc k ω / nu (S k) 2)
      (fun k ↦ 36 * r₂ k ^ 2 / ((s k).card : ℝ))
      (by simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
        ((((tendsto_ellipticalRatio_one h 2 (by decide)).pow 2).const_mul 36).mul
          (tendsto_inv_atTop_zero.comp hm_inf))) ?_
    filter_upwards [hev_card2] with k hk_card
    have hm_pos : (0 : ℝ) < ((s k).card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnu2_pos :=
      (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
    let Y : (s k).offDiag → Ω k → ℝ := fun q ω ↦
      ⟪obsVec S u ξ k q.1.1 ω, obsVec S u ξ k q.1.2 ω⟫_ℝ ^ 2 - nu (S k) 2
    have hY_mem (q : (s k).offDiag) : MemLp (Y q) 2 (P k) :=
      (memLp_two_inner_sq_obsVec h k q.1.1 q.1.2).sub (memLp_const _)
    have hWc_eq : (fun ω ↦ Wc k ω / nu (S k) 2) = fun ω ↦
        (((s k).card : ℝ)⁻¹ ^ 2 / nu (S k) 2) * ∑ q : (s k).offDiag, Y q ω := funext fun ω ↦ by
      dsimp only [Wc, Y]; rw [← Finset.sum_coe_sort (s k).offDiag
        (fun q ↦ ⟪obsVec S u ξ k q.1 ω, obsVec S u ξ k q.2 ω⟫_ℝ ^ 2 - nu (S k) 2)]; ring
    have hdiv_mem : MemLp (fun ω ↦ Wc k ω / nu (S k) 2) 2 (P k) :=
      hWc_eq ▸ (MeasureTheory.memLp_finsetSum Finset.univ fun q _ ↦ hY_mem q).const_mul _
    have hdiv_mean : ∫ ω, Wc k ω / nu (S k) 2 ∂P k = 0 := by
      rw [hWc_eq, integral_const_mul,
        MeasureTheory.integral_finsetSum Finset.univ fun q _ ↦ (hY_mem q).integrable one_le_two,
        Finset.sum_eq_zero fun q _ ↦ by
          dsimp only [Y]; rw [integral_sub ((memLp_two_inner_sq_obsVec h k q.1.1 q.1.2).integrable
            one_le_two) (integrable_const _), integral_inner_sq_obsVec_of_ne h k
            (Finset.mem_offDiag.mp q.2).2.2, integral_const, probReal_univ, one_smul, sub_self],
        mul_zero]
    refine ⟨by simpa only [Real.norm_eq_abs, sq_abs] using hdiv_mem.integrable_norm_pow (by decide),
      ?_⟩
    let V : ℝ := 3 * r₂ k ^ 2 * (nu (S k) 2 ^ 2 + 2 * nu (S k) 4) - nu (S k) 2 ^ 2
    have hY_var (q : (s k).offDiag) : Var[Y q; P k] = V := by
      dsimp only [Y, V, r₂]; rw [variance_sub_const
        (memLp_two_inner_sq_obsVec h k q.1.1 q.1.2).aestronglyMeasurable _,
        var_inner_sq_obsVec h k (Finset.mem_offDiag.mp q.2).2.2]
    have hV_nn : 0 ≤ V := by
      obtain ⟨i₀, hi₀, i₁, hi₁, hne01⟩ := Finset.one_lt_card.mp (by omega : 1 < (s k).card)
      exact (hY_var ⟨(i₀, i₁), Finset.mem_offDiag.mpr ⟨hi₀, hi₁, hne01⟩⟩) ▸ variance_nonneg _ _
    have hinner_sum_le (q₁ : (s k).offDiag) :
        ∑ q₂ : (s k).offDiag, cov[Y q₁, Y q₂; P k] ≤ 4 * ((s k).card : ℝ) * V := by
      classical
      let B : Finset (s k).offDiag := Finset.univ.filter fun q₂ : (s k).offDiag ↦
        ¬ Disjoint ({q₁.1.1, q₁.1.2} : Finset (Fin (n k))) {q₂.1.1, q₂.1.2}
      have hcov_disj (q₂ : (s k).offDiag) (hnot : q₂ ∉ B) : cov[Y q₁, Y q₂; P k] = 0 := by
        let s₁ : Finset (Fin (n k)) := {q₁.1.1, q₁.1.2}
        let s₂ : Finset (Fin (n k)) := {q₂.1.1, q₂.1.2}
        exact (((h.iIndepFun_obsVec k).indepFun_finset₀ s₁ s₂
          (by simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hnot)
          (fun i ↦ h.aemeasurable_obsVec k i)).comp
          (by fun_prop : Measurable fun f : s₁ → EuclideanSpace ℝ (Fin (p k)) ↦
            ⟪f ⟨q₁.1.1, by simp [s₁]⟩, f ⟨q₁.1.2, by simp [s₁]⟩⟫_ℝ ^ 2 - nu (S k) 2)
          (by fun_prop : Measurable fun f : s₂ → EuclideanSpace ℝ (Fin (p k)) ↦
            ⟪f ⟨q₂.1.1, by simp [s₂]⟩, f ⟨q₂.1.2, by simp [s₂]⟩⟫_ℝ ^ 2 - nu (S k) 2))
          |>.covariance_eq_zero (hY_mem q₁) (hY_mem q₂)
      have hB_card : B.card ≤ 4 * (s k).card := by
        have hsub : B.image Subtype.val ⊆ (s k).offDiag.filter fun q₂ ↦
            ¬ Disjoint ({q₁.1.1, q₁.1.2} : Finset (Fin (n k))) {q₂.1, q₂.2} := fun q hq ↦ by
          rcases Finset.mem_image.mp hq with ⟨q₂, hq₂, rfl⟩
          exact Finset.mem_filter.mpr ⟨q₂.2, by simpa [B] using hq₂⟩
        exact (Finset.card_image_of_injective B Subtype.val_injective).symm.trans_le
          ((Finset.card_le_card hsub).trans (card_not_disjoint_offDiag_le (s k) q₁.1))
      calc ∑ q₂ : (s k).offDiag, cov[Y q₁, Y q₂; P k]
          = ∑ q₂ ∈ B, cov[Y q₁, Y q₂; P k] :=
            (Finset.sum_subset (Finset.subset_univ B) fun q₂ _ hnot ↦ hcov_disj q₂ hnot).symm
        _ ≤ ∑ _q₂ ∈ B, V := Finset.sum_le_sum fun q₂ _ ↦ by
            linarith [covariance_le_half_add_variance (hY_mem q₁) (hY_mem q₂), hY_var q₁, hY_var q₂]
        _ ≤ 4 * ((s k).card : ℝ) * V := by
            simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
              using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB_card) hV_nn
    have hvar_sum_le : Var[fun ω ↦ ∑ q : (s k).offDiag, Y q ω; P k] ≤
        4 * ((s k).card : ℝ) ^ 3 * V := by
      have hv := ProbabilityTheory.variance_sum (μ := P k) hY_mem
      rw [show (∑ q : (s k).offDiag, Y q) = fun ω ↦ ∑ q : (s k).offDiag, Y q ω from
        funext fun _ ↦ Finset.sum_apply _ _ _] at hv
      refine (hv ▸ Finset.sum_le_sum fun q₁ _ ↦ hinner_sum_le q₁).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (offDiag_card_le_sq (s k)) (by positivity)).trans_eq
        (by ring)
    have hV_le : V ≤ 9 * r₂ k ^ 2 * nu (S k) 2 ^ 2 := by
      dsimp only [V]; nlinarith [nu_four_le_nu_two_sq (h.sigma_posSemidef k), sq_nonneg (r₂ k),
        sq_nonneg (nu (S k) 2)]
    rw [← variance_of_integral_eq_zero hdiv_mem.aestronglyMeasurable.aemeasurable hdiv_mean,
      hWc_eq, variance_const_mul]
    exact (mul_le_mul_of_nonneg_left (hvar_sum_le.trans (mul_le_mul_of_nonneg_left hV_le
      (by positivity))) (sq_nonneg _)).trans_eq (by
        dsimp only [r₂]; field_simp [hm_pos.ne', hnu2_pos.ne']; ring)
  have hbias_zero : TendstoInProbZero P (fun k _ ↦ -(((s k).card : ℝ))⁻¹) :=
    tendstoInProbZero_of_tendsto_zero (by simpa using (tendsto_inv_atTop_zero.comp hm_inf).neg)
  refine ((hWc_zero.add hbias_zero).add hD_zero).mono_const_mul_le one_pos ?_
  filter_upwards [hev_card2] with k hk_card ω
  rw [one_mul]
  have hm_pos : (0 : ℝ) < ((s k).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnu2_pos := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
  have hoff_card : ((s k).offDiag.card : ℝ) = ((s k).card : ℝ) * (((s k).card : ℝ) - 1) := by
    rw [Finset.offDiag_card, Nat.cast_sub (by nlinarith : (s k).card ≤ (s k).card * (s k).card),
      Nat.cast_mul]; ring
  rw [nu_two_subSampleCov_corr_eq (Finset.card_pos.mp (by omega))]; dsimp only [Wc, D]
  simp only [sampleArr_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hoff_card]
  exact le_of_eq (congrArg abs (by field_simp [hm_pos.ne', hnu2_pos.ne']; ring))

/-- `firstHalf (n k)` has cardinality at least `(1 / 2) * n k`. -/
theorem firstHalf_card_asymp (h : IsEllipticalNullArray n p P S u ξ τ) :
    ∃ c > (0 : ℝ), ∀ᶠ k in atTop, c * (n k : ℝ) ≤ ((firstHalf (n k)).card : ℝ) :=
  ⟨1 / 2, by norm_num, Eventually.of_forall fun k ↦ by
    obtain ⟨m, hm⟩ := h.n_even k; rw [firstHalf_card, show n k / 2 = m by omega, hm]
    push_cast; linarith⟩

private lemma secondHalf_card_asymp (h : IsEllipticalNullArray n p P S u ξ τ) :
    ∃ c > (0 : ℝ), ∀ᶠ k in atTop, c * (n k : ℝ) ≤ ((secondHalf (n k)).card : ℝ) :=
  ⟨1 / 2, by norm_num, Eventually.of_forall fun k ↦ by
    obtain ⟨m, hm⟩ := h.n_even k; rw [secondHalf_card (h.n_even k), show n k / 2 = m by omega, hm]
    push_cast; linarith⟩

/-- Full index set `Finset.univ` has cardinality at least `1 * n k`. -/
theorem univ_card_asymp {n : ℕ → ℕ} :
    ∃ c > (0 : ℝ), ∀ᶠ k in atTop, c * (n k : ℝ) ≤ ((Finset.univ : Finset (Fin (n k))).card : ℝ) :=
  ⟨1, one_pos, Eventually.of_forall fun _ ↦ by simp⟩

/-- Ratio consistency `ν̌₁ / ν₁ →_P 1` for the second-half sample covariance trace. -/
theorem tendstoInProb_sampleCovSecond_nu_one_div (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProb P
      (fun k ω ↦ nu (sampleCovSecond (sampleArr S u ξ k ω)) 1 / nu (S k) 1) (fun _ ↦ 1) := by
  simp_rw [sampleCovSecond_eq_subSampleCov]
  exact tendstoInProb_subSampleCov_nu_one_div h (secondHalf_card_asymp h)

/-- Ratio consistency `ν̌₁² / ν₁² →_P 1` for the squared second-half sample covariance trace. -/
theorem tendstoInProb_sampleCovSecond_nu_one_sq_div (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProb P
      (fun k ω ↦ nu (sampleCovSecond (sampleArr S u ξ k ω)) 1 ^ 2 / nu (S k) 1 ^ 2)
      (fun _ ↦ 1) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  simpa only [div_pow] using tendstoInProb_sq_of_one (tendstoInProb_sampleCovSecond_nu_one_div h)

/-- Ratio consistency `(ν̌₂ - (n/2)⁻¹ ν̌₁²) / ν₂ →_P 1` for the bias-corrected second-half sample
covariance trace. -/
theorem tendstoInProb_sampleCovSecond_corr_nu_two_div (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProb P
      (fun k ω ↦ (nu (sampleCovSecond (sampleArr S u ξ k ω)) 2 -
        divOne (nu (sampleCovSecond (sampleArr S u ξ k ω)) 1 ^ 2) ((n k / 2 : ℕ) : ℝ)) / nu (S k) 2)
      (fun _ ↦ 1) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  have hbase := tendstoInProb_subSampleCov_corr_nu_two_div h (secondHalf_card_asymp h)
  rw [tendstoInProb_def] at hbase ⊢
  refine hbase.mono_const_mul_le one_pos (Eventually.of_forall fun k _ ↦ ?_)
  have hm_pos : 0 < n k / 2 := by obtain ⟨m, hm⟩ := h.n_even k; have := h.n_pos k; omega
  rw [one_mul, sampleCovSecond_eq_subSampleCov, secondHalf_card (h.n_even k),
    divOne_of_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne')]
  exact le_of_eq (congrArg abs (by ring))

private lemma tendstoInProb_nu_denom_div (h : IsEllipticalNullArray n p P S u ξ τ)
    {Ahat Bhat : ∀ k, Ω k → ℝ}
    (hA : TendstoInProb P (fun k ω ↦ Ahat k ω / nu (S k) 1 ^ 2) (fun _ ↦ 1))
    (hB : TendstoInProb P (fun k ω ↦ Bhat k ω / nu (S k) 2) (fun _ ↦ 1)) :
    TendstoInProb P
      (fun k ω ↦ (Ahat k ω + 2 * Bhat k ω) / (nu (S k) 1 ^ 2 + 2 * nu (S k) 2)) (fun _ ↦ 1) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  rw [tendstoInProb_def] at hA hB ⊢
  let a (k : ℕ) : ℝ := nu (S k) 1 ^ 2; let b (k : ℕ) : ℝ := 2 * nu (S k) 2
  have ha (k : ℕ) : 0 < a k := sq_pos_of_pos
    (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1
  have hb (k : ℕ) : 0 < b k := mul_pos zero_lt_two
    (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
  have hwA := hA.mono_const_mul_le (Y := fun k ω ↦ (a k / (a k + b k)) * (Ahat k ω / a k - 1))
    one_pos (Eventually.of_forall fun k _ ↦ by
      rw [one_mul, abs_mul, abs_of_pos (div_pos (ha k) (add_pos (ha k) (hb k)))]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((div_le_one (add_pos (ha k) (hb k))).mpr (by linarith [hb k])))
  have hwB := hB.mono_const_mul_le
    (Y := fun k ω ↦ (b k / (a k + b k)) * (Bhat k ω / nu (S k) 2 - 1)) one_pos
    (Eventually.of_forall fun k _ ↦ by
      rw [one_mul, abs_mul, abs_of_pos (div_pos (hb k) (add_pos (ha k) (hb k)))]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((div_le_one (add_pos (ha k) (hb k))).mpr (by linarith [ha k])))
  refine (hwA.add hwB).mono_const_mul_le one_pos (Eventually.of_forall fun k _ ↦ ?_)
  rw [one_mul]; change |((Ahat k _ + 2 * Bhat k _) / (a k + b k) - 1)| ≤ _
  have hn2 : nu (S k) 2 ≠ 0 := (by dsimp only [b] at hb; linarith [hb k] : 0 < nu (S k) 2).ne'
  have hadd : a k + b k ≠ 0 := (add_pos (ha k) (hb k)).ne'
  dsimp only [b] at hadd ⊢
  exact le_of_eq (congrArg abs (by field_simp [(ha k).ne', hn2, hadd]; ring))

/-- Ratio consistency `V / (ν₁² + 2ν₂) →_P 1` for the second-half denominator statistic `V`. -/
theorem tendstoInProb_vStatV_div (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProb P
      (fun k ω ↦ vStatV (sampleArr S u ξ k ω) / (nu (S k) 1 ^ 2 + 2 * nu (S k) 2))
      (fun _ ↦ 1) := by
  simp_rw [vStatV_def]
  exact tendstoInProb_nu_denom_div h (tendstoInProb_sampleCovSecond_nu_one_sq_div h)
    (tendstoInProb_sampleCovSecond_corr_nu_two_div h)

/-- Ratio consistency `ν̂₁ / ν₁ →_P 1` for the full-sample covariance trace. -/
theorem tendstoInProb_sampleCovFull_nu_one_div (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProb P
      (fun k ω ↦ nu (sampleCovFull (sampleArr S u ξ k ω)) 1 / nu (S k) 1) (fun _ ↦ 1) := by
  simp_rw [sampleCovFull_eq_subSampleCov]
  exact tendstoInProb_subSampleCov_nu_one_div h univ_card_asymp

/-- Ratio consistency `ν̂₁² / ν₁² →_P 1` for the squared full-sample covariance trace. -/
theorem tendstoInProb_sampleCovFull_nu_one_sq_div (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProb P
      (fun k ω ↦ nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2 / nu (S k) 1 ^ 2)
      (fun _ ↦ 1) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  simpa only [div_pow] using tendstoInProb_sq_of_one (tendstoInProb_sampleCovFull_nu_one_div h)

/-- Ratio consistency `(ν̂₂ - n⁻¹ ν̂₁²) / ν₂ →_P 1` for the bias-corrected full-sample covariance
trace. -/
theorem tendstoInProb_sampleCovFull_corr_nu_two_div (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProb P
      (fun k ω ↦ (nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
        divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2) (n k : ℝ)) / nu (S k) 2)
      (fun _ ↦ 1) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  have hbase := tendstoInProb_subSampleCov_corr_nu_two_div h univ_card_asymp
  rw [tendstoInProb_def] at hbase ⊢
  refine hbase.mono_const_mul_le one_pos (Eventually.of_forall fun k _ ↦ ?_)
  rw [one_mul, sampleCovFull_eq_subSampleCov, Finset.card_univ, Fintype.card_fin,
    divOne_of_ne_zero (Nat.cast_ne_zero.mpr (h.n_pos k).ne')]
  exact le_of_eq (congrArg abs (by ring))

/-- Inverse-square denominator consistency
`(ν₁² + 2ν₂)² / (ν̂₁² + 2(ν̂₂ - n⁻¹ ν̂₁²))² →_P 1`. -/
theorem tendstoInProb_hatSigmaSq2_denom_inv (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProb P
      (fun k ω ↦ (nu (S k) 1 ^ 2 + 2 * nu (S k) 2) ^ 2 /
        (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2 +
          2 * (nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
            divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2) (n k : ℝ))) ^ 2)
      (fun _ ↦ 1) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  have hsq := tendstoInProb_sq_of_one (tendstoInProb_nu_denom_div h
    (tendstoInProb_sampleCovFull_nu_one_sq_div h) (tendstoInProb_sampleCovFull_corr_nu_two_div h))
  rw [tendstoInProb_def] at hsq ⊢
  refine ((boundedInProb_of_eventually_abs_le (P := P) (c := fun _ ↦ (1 : ℝ)) one_pos
    (Eventually.of_forall fun _ ↦ by norm_num)).div_sub_self_of_tendsto_one hsq).mono_const_mul_le
    one_pos (Eventually.of_forall fun _ _ ↦ ?_)
  rw [one_mul]; exact le_of_eq (congrArg abs (by rw [div_pow, one_div_div]))

end NullSubtupleLemmas

end SubtupleTraceConsistency

end Papers.arxiv_2408_05514
