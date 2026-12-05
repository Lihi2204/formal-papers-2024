module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Frame and Aaron Towne, "Nonlinear space-time model reduction in the frequency domain",
arXiv:2411.13531 (2025-10-30), https://arxiv.org/abs/2411.13531. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/


public import PaperLib.NumericalAnalysis.ModelReduction.SpectralPod.Ensemble

/-!
# Spatial POD Encoding, SPOD Frequencies, and Space-Time Trajectory Representation

Formalization of Section 2 (§2.1–§2.3) of Frame and Towne (`arXiv:2411.13531`, 2025-10-30):
weighted spatial POD encoding/decoding and Eckart–Young optimality over arbitrary linear encoder/
decoder pairs, SPOD temporal frequencies and discrete Fourier character bridges, SPOD space-time
encoding/decoding with Parseval decomposition and optimal cross-frequency mode allocation, and
empirical SVD normalization.

## Main declarations

- **Trajectory & spatial encoding (§2.1)**: `Papers.arxiv_2411_13531.spatialEncoder`,
  `Papers.arxiv_2411_13531.spatialDecoder`,
  `Papers.arxiv_2411_13531.spatialDecoder_spatialEncoder_eq_wOrthProj`,
  `Papers.arxiv_2411_13531.spatial_pod_optimality`,
  `Papers.arxiv_2411_13531.spatial_pod_linear_pair_optimality`,
  `Papers.arxiv_2411_13531.timeGrid`, `Papers.arxiv_2411_13531.trajectoryPodApprox`,
  `Papers.arxiv_2411_13531.stNormSq_sub_trajectoryPodApprox_le`.
- **SPOD frequencies, transforms, and mode allocation (§2.2–§2.3)**:
  `Papers.arxiv_2411_13531.spodFreq`,
  `Papers.arxiv_2411_13531.exp_I_spodFreq_mul_timeGrid`,
  `Papers.arxiv_2411_13531.exp_neg_I_spodFreq_mul_timeGrid`,
  `Papers.arxiv_2411_13531.exp_I_spodFreq_mul_period`,
  `Papers.arxiv_2411_13531.dft_eq_sum_exp_neg_I_spodFreq`,
  `Papers.arxiv_2411_13531.invDFT_eq_sum_exp_I_spodFreq`,
  `Papers.arxiv_2411_13531.spodEncoder`, `Papers.arxiv_2411_13531.spodDecoder`,
  `Papers.arxiv_2411_13531.spodDecoder_eq_invDFT`,
  `Papers.arxiv_2411_13531.spod_spaceTime_error_parseval`,
  `Papers.arxiv_2411_13531.spod_freq_empirical_energy_error`,
  `Papers.arxiv_2411_13531.spod_empirical_energy_error`,
  `Papers.arxiv_2411_13531.spod_mode_allocation_optimal`,
  `Papers.arxiv_2411_13531.spod_empirical_svd_normalization`.
- **Source discrepancy verification**: `Papers.arxiv_2411_13531.spod_svd_one_over_nd_discrepancy`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13531`, 2025-10-30):
- Section `\label{sec:preliminaries}`, §2.1 (lines 226–240): `\eqref{eq:trajrep:stip}`
  (`SpectralPod.stInner`), spatial encoder/decoder (`Papers.arxiv_2411_13531.spatialEncoder`,
  `Papers.arxiv_2411_13531.spatialDecoder`, `Papers.arxiv_2411_13531.spatial_pod_optimality`,
  `Papers.arxiv_2411_13531.spatial_pod_linear_pair_optimality`), time grid
  (`Papers.arxiv_2411_13531.timeGrid`), and trajectory POD approximation
  (`Papers.arxiv_2411_13531.trajectoryPodApprox`).
- §2.2–§2.3 (lines 241–302): `\eqref{eq:SPOD:DFT}` (`Papers.arxiv_2411_13531.spodFreq`,
  `Papers.arxiv_2411_13531.dft_eq_sum_exp_neg_I_spodFreq`), `\eqref{eq:SPOD:ex_err_w}`
  (`Papers.arxiv_2411_13531.spod_freq_empirical_energy_error`),
  `\eqref{eq:SPOD:coefs_from_qhat}` (`Papers.arxiv_2411_13531.spodEncoder`),
  empirical SVD (`Papers.arxiv_2411_13531.spod_empirical_svd_normalization`),
  `\eqref{eq:SPOD:SPOD_st_rep}` (`Papers.arxiv_2411_13531.spodDecoder`,
  `Papers.arxiv_2411_13531.invDFT_eq_sum_exp_I_spodFreq`), `\eqref{eq:SPOD:sterror}`
  (`Papers.arxiv_2411_13531.spod_spaceTime_error_parseval`), space-time energy error
  (`Papers.arxiv_2411_13531.spod_empirical_energy_error`), and `\eqref{eq:SPOD:rk}`
  (`Papers.arxiv_2411_13531.spod_mode_allocation_optimal`).

## Formalization Notes

- **SVD normalization (Section 2.2, line 277)**: the text writes the SVD of
  $\frac{1}{N_d} \mathbf{W}^{1/2} \hat{\mathbf{Q}}_k$ with $\mathbf{\Lambda}_k^{N_d} =
  \mathbf{\Sigma}_k^2$. Matching $\frac{1}{N_d} \sum_{d=1}^{N_d} |\langle \hat{\mathbf{q}}_k^d,
  \psi \rangle_W|^2$ requires $N_d^{-1/2}$
  (`Papers.arxiv_2411_13531.spod_empirical_svd_normalization`,
  `Papers.arxiv_2411_13531.spod_svd_one_over_nd_discrepancy`).
-/

@[expose] public section

open PaperLib
open scoped BigOperators ComplexOrder Matrix MatrixOrder ZMod

namespace Papers.arxiv_2411_13531

/-! ### 1. Spatial Encoding, Time Grid, and Trajectory POD Representation (§2.1) -/

section SpatialAndTrajectory

/-- Spatial POD encoder $e^x(q) = \Phi^* W q$ mapping `q : Fin Nx → ℂ` to `Fin r → ℂ`. -/
def spatialEncoder {Nx r : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Φ : Matrix (Fin Nx) (Fin r) ℂ)
    (q : Fin Nx → ℂ) : Fin r → ℂ := Φᴴ *ᵥ (W *ᵥ q)
/-- Definitional formula for `Papers.arxiv_2411_13531.spatialEncoder`. -/
theorem spatialEncoder_def {Nx r : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Φ : Matrix (Fin Nx) (Fin r) ℂ) (q : Fin Nx → ℂ) :
    spatialEncoder W Φ q = Φᴴ *ᵥ (W *ᵥ q) := rfl
@[simp, grind =] theorem spatialEncoder_apply {Nx r : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Φ : Matrix (Fin Nx) (Fin r) ℂ) (q : Fin Nx → ℂ) :
    spatialEncoder W Φ q = Φᴴ *ᵥ (W *ᵥ q) := rfl

/-- Spatial POD decoder $d^x(a) = \Phi a$ reconstructing a state in `Fin Nx → ℂ` from `a`. -/
def spatialDecoder {Nx r : ℕ} (Φ : Matrix (Fin Nx) (Fin r) ℂ) (a : Fin r → ℂ) : Fin Nx → ℂ := Φ *ᵥ a
/-- Definitional formula for `Papers.arxiv_2411_13531.spatialDecoder`. -/
theorem spatialDecoder_def {Nx r : ℕ} (Φ : Matrix (Fin Nx) (Fin r) ℂ) (a : Fin r → ℂ) :
    spatialDecoder Φ a = Φ *ᵥ a := rfl
@[simp, grind =] theorem spatialDecoder_apply {Nx r : ℕ} (Φ : Matrix (Fin Nx) (Fin r) ℂ)
    (a : Fin r → ℂ) : spatialDecoder Φ a = Φ *ᵥ a := rfl

/-- Composing `Papers.arxiv_2411_13531.spatialDecoder` and
`Papers.arxiv_2411_13531.spatialEncoder` yields $\Pi_{\Phi, W} q$. -/
theorem spatialDecoder_spatialEncoder_eq_wOrthProj {Nx r : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Φ : Matrix (Fin Nx) (Fin r) ℂ) (q : Fin Nx → ℂ) :
    spatialDecoder Φ (spatialEncoder W Φ q) = Matrix.wOrthProj W Φ *ᵥ q := by
  rw [spatialDecoder_apply, spatialEncoder_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.wOrthProj_def, Matrix.mul_assoc]

/-- For $W$-orthonormal $\Phi$, `Papers.arxiv_2411_13531.spatialEncoder` left-inverts
`Papers.arxiv_2411_13531.spatialDecoder`. -/
theorem spatialEncoder_spatialDecoder_eq_of_isWOrthonormal {Nx r : ℕ}
    {W : Matrix (Fin Nx) (Fin Nx) ℂ} {Φ : Matrix (Fin Nx) (Fin r) ℂ}
    (hΦ : Matrix.IsWOrthonormal W Φ) (a : Fin r → ℂ) :
    spatialEncoder W Φ (spatialDecoder Φ a) = a := by
  rw [spatialEncoder_apply, spatialDecoder_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.isWOrthonormal_iff.mp hΦ, Matrix.one_mulVec]

/-- **Spatial POD Eckart–Young optimality**: for positive-definite `W` and an ensemble `Q` whose
weighted covariance operator is unitarily diagonalized with antitone nonnegative eigenvalues `lam`,
the leading `r` $W$-orthonormal modes $\Phi_r$ minimize the mean squared weighted reconstruction
error over all $W$-orthonormal `r`-frames. -/
theorem spatial_pod_optimality {Nx Nd : ℕ} {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef)
    (Q : Matrix (Fin Nx) (Fin Nd) ℂ) (U : Matrix.unitaryGroup (Fin Nx) ℂ) (lam : Fin Nx → ℝ)
    (hanti : Antitone lam) (hlam : ∀ m, 0 ≤ lam m)
    (hdiag : SpectralPod.weightedCovOp W Q =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ (lam m : ℂ)) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ)
    {r : ℕ} (hr : r ≤ Nx) (Φ' : Matrix (Fin Nx) (Fin r) ℂ) (hΦ' : Matrix.IsWOrthonormal W Φ') :
    let Φ : Matrix (Fin Nx) (Fin Nx) ℂ := (CFC.sqrt W)⁻¹ * (U : Matrix (Fin Nx) (Fin Nx) ℂ)
    let Φ_r : Matrix (Fin Nx) (Fin r) ℂ := Matrix.of fun i (m : Fin r) ↦ Φ i (Fin.castLE hr m)
    (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
        Matrix.wNormSq W (Q.col d - spatialDecoder Φ_r (spatialEncoder W Φ_r (Q.col d))) ≤
      (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
        Matrix.wNormSq W (Q.col d - spatialDecoder Φ' (spatialEncoder W Φ' (Q.col d))) := by
  intro Φ Φ_r; simp_rw [spatialDecoder_spatialEncoder_eq_wOrthProj]
  exact SpectralPod.spod_eckart_young_optimality hW Q U lam hanti hlam hdiag hr Φ' hΦ'

private lemma exists_wOrthonormal_frame_containing_range {Nx r : ℕ}
    {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef) (hr : r ≤ Nx)
    (T : (Fin Nx → ℂ) →ₗ[ℂ] (Fin Nx → ℂ)) (hT : Module.finrank ℂ (LinearMap.range T) ≤ r) :
    ∃ Φ' : Matrix (Fin Nx) (Fin r) ℂ, Matrix.IsWOrthonormal W Φ' ∧
      ∀ q : Fin Nx → ℂ, T q ∈ LinearMap.range Φ'.mulVecLin := by
  let toE : (Fin Nx → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin Nx) :=
    (WithLp.linearEquiv 2 ℂ (Fin Nx → ℂ)).symm.toLinearMap
  let ofE : EuclideanSpace ℂ (Fin Nx) →ₗ[ℂ] (Fin Nx → ℂ) :=
    (WithLp.linearEquiv 2 ℂ (Fin Nx → ℂ)).toLinearMap
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin Nx)) :=
    LinearMap.range (toE.comp ((CFC.sqrt W).mulVecLin.comp (T.comp ofE)))
  have hS_fin : Module.finrank ℂ S ≤ r := by
    have hL_range : S = Submodule.map (toE.comp (CFC.sqrt W).mulVecLin) (LinearMap.range T) := by
      ext x; simp only [S, LinearMap.mem_range, LinearMap.comp_apply, Submodule.mem_map]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨T (ofE y), ⟨ofE y, rfl⟩, hy⟩, fun ⟨_, ⟨z, rfl⟩, hz⟩ ↦ ⟨toE z, hz⟩⟩
    exact hL_range ▸ (Submodule.finrank_map_le _ _).trans hT
  have hadd : Module.finrank ℂ S + Module.finrank ℂ Sᗮ = Nx := by
    simpa [finrank_euclideanSpace_fin] using S.finrank_add_finrank_orthogonal
  let b1 := stdOrthonormalBasis ℂ S; let b2 := stdOrthonormalBasis ℂ Sᗮ
  let v : Fin r → EuclideanSpace ℂ (Fin Nx) := fun m ↦
    if hm : m.val < Module.finrank ℂ S then (b1 ⟨m.val, hm⟩ : EuclideanSpace ℂ (Fin Nx))
    else (b2 ⟨m.val - Module.finrank ℂ S, by omega⟩ : EuclideanSpace ℂ (Fin Nx))
  have hv_orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro i j; dsimp only [v]
    by_cases hi : i.val < Module.finrank ℂ S <;> by_cases hj : j.val < Module.finrank ℂ S
    · simp only [hi, hj, ↓reduceDIte]
      simpa [Fin.ext_iff] using orthonormal_iff_ite.mp b1.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      exact S.inner_right_of_mem_orthogonal (b1 ⟨i.val, hi⟩).property (b2 _).property
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      exact S.inner_left_of_mem_orthogonal (b1 ⟨j.val, hj⟩).property (b2 _).property
    · simp only [hi, hj, ↓reduceDIte]
      have hiff : (⟨i.val - Module.finrank ℂ S, by omega⟩ :
            Fin (Module.finrank ℂ Sᗮ)) = ⟨j.val - Module.finrank ℂ S, by omega⟩ ↔ i = j := by
        rw [Fin.ext_iff, Fin.ext_iff]; dsimp only; omega
      simpa [hiff] using orthonormal_iff_ite.mp b2.orthonormal
        ⟨i.val - Module.finrank ℂ S, by omega⟩ ⟨j.val - Module.finrank ℂ S, by omega⟩
  let U' : Matrix (Fin Nx) (Fin r) ℂ := Matrix.of fun i m ↦ v m i
  have hU' : U'.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext a b
    have horth := orthonormal_iff_ite.mp hv_orth a b; rw [PiLp.inner_apply] at horth
    simp only [U', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    simpa [RCLike.inner_apply, RCLike.star_def, mul_comm] using horth
  refine ⟨(CFC.sqrt W)⁻¹ * U', (Matrix.isWOrthonormal_inv_cfcSqrt_mul_iff hW).mpr hU', fun q ↦ ?_⟩
  let w : S := ⟨toE ((CFC.sqrt W) *ᵥ T q), ⟨toE q, rfl⟩⟩
  let coeff : Fin (Module.finrank ℂ S) → ℂ := fun k ↦ (b1.repr w).ofLp k
  let c : Fin r → ℂ := fun m ↦ if hm : m.val < Module.finrank ℂ S then coeff ⟨m.val, hm⟩ else 0
  refine ⟨c, ?_⟩
  have hU'c : U' *ᵥ c = (CFC.sqrt W) *ᵥ T q := by
    have hval : (w : EuclideanSpace ℂ (Fin Nx)) =
        ∑ k : Fin (Module.finrank ℂ S), coeff k • (b1 k : EuclideanSpace ℂ (Fin Nx)) := by
      have hrp := congrArg Subtype.val (b1.sum_repr w).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul, coeff] using hrp
    have heq : (∑ k : Fin (Module.finrank ℂ S), coeff k • (b1 k : EuclideanSpace ℂ (Fin Nx))) =
        ∑ m : Fin r, c m • v m := by
      have hsplit : ∑ m : Fin r, c m • v m =
          ∑ m ∈ Finset.univ.filter (fun m : Fin r ↦ m.val < Module.finrank ℂ S), c m • v m := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
        simp [c, not_lt.mpr hm]
      rw [hsplit]
      let emb : Fin (Module.finrank ℂ S) → Fin r := fun k ↦ ⟨k.val, by omega⟩
      refine Finset.sum_nbij emb
        (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h))
        (fun m hm ↦ ⟨⟨m.val, (Finset.mem_filter.mp hm).2⟩, Finset.mem_univ _, rfl⟩)
        (fun k _ ↦ by simp [emb, c, v, k.isLt])
    rw [heq] at hval; ext i
    simpa [w, toE, U', Matrix.mulVec, dotProduct, mul_comm] using
      (congr_fun (congrArg WithLp.ofLp hval) i).symm
  have hunit : IsUnit (CFC.sqrt W).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hW.isStrictlyPositive.isUnit_cfcSqrt W)
  calc ((CFC.sqrt W)⁻¹ * U') *ᵥ c = (CFC.sqrt W)⁻¹ *ᵥ (U' *ᵥ c) := by rw [Matrix.mulVec_mulVec]
    _ = ((CFC.sqrt W)⁻¹ * CFC.sqrt W) *ᵥ T q := by rw [hU'c, Matrix.mulVec_mulVec]
    _ = T q := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- **Optimality of spatial POD over all linear encoder/decoder pairs**: for positive-definite `W`,
the leading `r` $W$-orthonormal POD modes minimize the empirical mean squared weighted
reconstruction error among all linear encoders `e : (Fin Nx → ℂ) →ₗ[ℂ] (Fin r → ℂ)` and linear
decoders `d : (Fin r → ℂ) →ₗ[ℂ] (Fin Nx → ℂ)`. -/
theorem spatial_pod_linear_pair_optimality {Nx Nd : ℕ} {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    (hW : W.PosDef) (Q : Matrix (Fin Nx) (Fin Nd) ℂ) (U : Matrix.unitaryGroup (Fin Nx) ℂ)
    (lam : Fin Nx → ℝ) (hanti : Antitone lam) (hlam : ∀ m, 0 ≤ lam m)
    (hdiag : SpectralPod.weightedCovOp W Q =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ (lam m : ℂ)) *
        (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ)
    {r : ℕ} (hr : r ≤ Nx) (e : (Fin Nx → ℂ) →ₗ[ℂ] (Fin r → ℂ))
    (d : (Fin r → ℂ) →ₗ[ℂ] (Fin Nx → ℂ)) :
    let Φ : Matrix (Fin Nx) (Fin Nx) ℂ := (CFC.sqrt W)⁻¹ * (U : Matrix (Fin Nx) (Fin Nx) ℂ)
    let Φ_r : Matrix (Fin Nx) (Fin r) ℂ := Matrix.of fun i (m : Fin r) ↦ Φ i (Fin.castLE hr m)
    (Nd : ℝ)⁻¹ * ∑ idx : Fin Nd,
        Matrix.wNormSq W (Q.col idx - spatialDecoder Φ_r (spatialEncoder W Φ_r (Q.col idx))) ≤
      (Nd : ℝ)⁻¹ * ∑ idx : Fin Nd,
        Matrix.wNormSq W (Q.col idx - d (e (Q.col idx))) := by
  have hsub : LinearMap.range (d.comp e) ≤ LinearMap.range d := by
    rintro _ ⟨x, rfl⟩; exact ⟨e x, rfl⟩
  have hrank : Module.finrank ℂ (LinearMap.range (d.comp e)) ≤ r :=
    (Submodule.finrank_mono hsub).trans
      ((LinearMap.finrank_range_le d).trans_eq (Module.finrank_fin_fun ℂ))
  obtain ⟨Φ', hΦ', hmem⟩ := exists_wOrthonormal_frame_containing_range hW hr (d.comp e) hrank
  refine (spatial_pod_optimality hW Q U lam hanti hlam hdiag hr Φ' hΦ').trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg Nd)))
  obtain ⟨a, ha⟩ := hmem (Q.col idx); rw [Matrix.mulVecLin_apply] at ha
  have hsq := pow_le_pow_left₀ (Matrix.wNorm_nonneg _ _)
    (hΦ'.wNorm_sub_wOrthProj_le hW.posSemidef (Q.col idx) a) 2
  rwa [Matrix.wNorm_sq hW.posSemidef, Matrix.wNorm_sq hW.posSemidef, ha,
    ← spatialDecoder_spatialEncoder_eq_wOrthProj] at hsq

/-- Uniform discrete time grid $t_j = j \Delta t$ indexed by $j \in \mathbb{Z}/N_\omega\mathbb{Z}$.
-/
def timeGrid {Nω : ℕ} (Δt : ℝ) (j : ZMod Nω) : ℝ := (j.val : ℝ) * Δt
/-- Definitional formula for `Papers.arxiv_2411_13531.timeGrid`. -/
theorem timeGrid_def {Nω : ℕ} (Δt : ℝ) (j : ZMod Nω) : timeGrid Δt j = (j.val : ℝ) * Δt := rfl
@[simp] theorem timeGrid_zero {Nω : ℕ} (Δt : ℝ) : timeGrid Δt (0 : ZMod Nω) = 0 := by
  simp [timeGrid_def]
/-- Nonnegativity of `Papers.arxiv_2411_13531.timeGrid` when `0 ≤ Δt`. -/
theorem timeGrid_nonneg {Nω : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt) (j : ZMod Nω) : 0 ≤ timeGrid Δt j :=
  mul_nonneg (Nat.cast_nonneg _) hΔt
/-- Every discrete grid time `Papers.arxiv_2411_13531.timeGrid Δt j` is strictly less than
`T = Nω * Δt` when
`[NeZero Nω]` and `0 < Δt`. -/
theorem timeGrid_lt_period {Nω : ℕ} [NeZero Nω] {Δt T : ℝ} (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (j : ZMod Nω) : timeGrid Δt j < T := by
  rw [timeGrid_def, hT]; exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (ZMod.val_lt j)) hΔt

/-- Space-only POD approximation of a discrete trajectory $q$ at time $j$:
$\tilde{q}_j = \Phi \Phi^* W q_j$. -/
def trajectoryPodApprox {Nω Nx r : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Φ : Matrix (Fin Nx) (Fin r) ℂ) (q : ZMod Nω → (Fin Nx → ℂ)) (j : ZMod Nω) : Fin Nx → ℂ :=
  spatialDecoder Φ (spatialEncoder W Φ (q j))
/-- Definitional formula for `Papers.arxiv_2411_13531.trajectoryPodApprox`. -/
theorem trajectoryPodApprox_def {Nω Nx r : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Φ : Matrix (Fin Nx) (Fin r) ℂ) (q : ZMod Nω → (Fin Nx → ℂ)) (j : ZMod Nω) :
    trajectoryPodApprox W Φ q j = spatialDecoder Φ (spatialEncoder W Φ (q j)) := rfl
@[simp, grind =] theorem trajectoryPodApprox_apply {Nω Nx r : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Φ : Matrix (Fin Nx) (Fin r) ℂ) (q : ZMod Nω → (Fin Nx → ℂ)) (j : ZMod Nω) :
    trajectoryPodApprox W Φ q j = Φ *ᵥ (Φᴴ *ᵥ (W *ᵥ q j)) := rfl

/-- Pointwise identification of `Papers.arxiv_2411_13531.trajectoryPodApprox` with $\Pi_{\Phi, W}
q_j$. -/
theorem trajectoryPodApprox_eq_wOrthProj {Nω Nx r : ℕ} (W : Matrix (Fin Nx) (Fin Nx) ℂ)
    (Φ : Matrix (Fin Nx) (Fin r) ℂ) (q : ZMod Nω → (Fin Nx → ℂ)) (j : ZMod Nω) :
    trajectoryPodApprox W Φ q j = Matrix.wOrthProj W Φ *ᵥ q j :=
  spatialDecoder_spatialEncoder_eq_wOrthProj W Φ (q j)

/-- Space-time best-approximation optimality of `Papers.arxiv_2411_13531.trajectoryPodApprox` over
all time-varying
coefficient trajectories `a : ZMod Nω → (Fin r → ℂ)`. -/
theorem stNormSq_sub_trajectoryPodApprox_le {Nω Nx r : ℕ} [NeZero Nω]
    {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosSemidef) {Φ : Matrix (Fin Nx) (Fin r) ℂ}
    (hΦ : Matrix.IsWOrthonormal W Φ) (q : ZMod Nω → (Fin Nx → ℂ))
    (a : ZMod Nω → (Fin r → ℂ)) :
    SpectralPod.stNormSq W (q - trajectoryPodApprox W Φ q) ≤
      SpectralPod.stNormSq W (q - fun j ↦ spatialDecoder Φ (a j)) := by
  rw [SpectralPod.stNormSq_def, SpectralPod.stNormSq_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Pi.sub_apply, trajectoryPodApprox_eq_wOrthProj, spatialDecoder_apply]
  have hsq := pow_le_pow_left₀ (Matrix.wNorm_nonneg _ _)
    (hΦ.wNorm_sub_wOrthProj_le hW (q j) (a j)) 2
  rwa [Matrix.wNorm_sq hW, Matrix.wNorm_sq hW] at hsq

end SpatialAndTrajectory

/-! ### 2. SPOD Frequencies, Fourier Bridges, and Mode Allocation (§2.2–§2.3) -/

section SpodFrequencyAndAllocation

/-- Signed SPOD angular frequency $\omega_k = 2\pi(k - N_\omega \Theta(k - N_\omega/2)) / T$
on `ZMod Nω`. -/
noncomputable def spodFreq (Nω : ℕ) (T : ℝ) (k : ZMod Nω) : ℝ :=
  2 * Real.pi * ((k.val : ℝ) - if (Nω : ℝ) / 2 ≤ (k.val : ℝ) then (Nω : ℝ) else 0) / T
/-- Definitional formula for `Papers.arxiv_2411_13531.spodFreq`. -/
theorem spodFreq_def (Nω : ℕ) (T : ℝ) (k : ZMod Nω) :
    spodFreq Nω T k =
      2 * Real.pi * ((k.val : ℝ) - if (Nω : ℝ) / 2 ≤ (k.val : ℝ) then (Nω : ℝ) else 0) / T := rfl
@[simp] theorem spodFreq_zero (Nω : ℕ) (T : ℝ) : spodFreq Nω T (0 : ZMod Nω) = 0 := by
  rw [spodFreq_def, ZMod.val_zero, Nat.cast_zero]
  by_cases h : Nω = 0
  · subst h; simp
  · simp [not_le.mpr (by positivity : (0 : ℝ) < (Nω : ℝ) / 2)]

/-- Exact Fourier character bridge: $\exp(i \omega_k t_j) = \chi(j k)$ on `ZMod Nω` whenever
`[NeZero Nω]`, `0 < Δt`, and `T = Nω * Δt`. -/
theorem exp_I_spodFreq_mul_timeGrid {Nω : ℕ} [NeZero Nω] {Δt T : ℝ} (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (k j : ZMod Nω) :
    Complex.exp (Complex.I * spodFreq Nω T k * timeGrid Δt j) = ZMod.stdAddChar (j * k) := by
  let c : ℤ := if (Nω : ℝ) / 2 ≤ (k.val : ℝ) then 1 else 0
  have hc : (if (Nω : ℝ) / 2 ≤ (k.val : ℝ) then (Nω : ℝ) else 0) = (c : ℝ) * (Nω : ℝ) := by
    dsimp only [c]; split_ifs <;> simp
  have hreal : spodFreq Nω T k * timeGrid Δt j =
      2 * Real.pi * ((j.val : ℝ) * (k.val : ℝ)) / (Nω : ℝ) +
        ((-(c * (j.val : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [spodFreq_def, timeGrid_def, hT, hc]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne Nω), hΔt.ne']; push_cast; ring
  have harg : Complex.I * (spodFreq Nω T k : ℂ) * (timeGrid Δt j : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((j.val * k.val : ℕ) : ℤ) : ℂ) / (Nω : ℂ) +
        ((-(c * (j.val : ℤ)) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [mul_assoc Complex.I, ← Complex.ofReal_mul, hreal]; push_cast; ring
  have hjk : ((((j.val * k.val : ℕ) : ℤ) : ZMod Nω)) = j * k := by
    rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one,
    ← ZMod.stdAddChar_coe, hjk]

/-- Conjugate Fourier character bridge: $\exp(-i \omega_k t_j) = \chi(-(j k))$ on `ZMod Nω`. -/
theorem exp_neg_I_spodFreq_mul_timeGrid {Nω : ℕ} [NeZero Nω] {Δt T : ℝ} (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (k j : ZMod Nω) :
    Complex.exp (-Complex.I * spodFreq Nω T k * timeGrid Δt j) = ZMod.stdAddChar (-(j * k)) := by
  have hneg : -Complex.I * (spodFreq Nω T k : ℂ) * (timeGrid Δt j : ℂ) =
      -(Complex.I * (spodFreq Nω T k : ℂ) * (timeGrid Δt j : ℂ)) := by ring
  rw [hneg, Complex.exp_neg, exp_I_spodFreq_mul_timeGrid hΔt hT k j, AddChar.map_neg_eq_inv]

/-- Exact periodicity of the SPOD harmonic over the time window $T$:
$\exp(i \omega_k T) = 1$ whenever $T \neq 0$. -/
theorem exp_I_spodFreq_mul_period (Nω : ℕ) {T : ℝ} (hT : T ≠ 0) (k : ZMod Nω) :
    Complex.exp (Complex.I * spodFreq Nω T k * T) = 1 := by
  let m : ℤ := (k.val : ℤ) - if (Nω : ℝ) / 2 ≤ (k.val : ℝ) then (Nω : ℤ) else 0
  have hm : ((k.val : ℝ) - if (Nω : ℝ) / 2 ≤ (k.val : ℝ) then (Nω : ℝ) else 0) = (m : ℝ) := by
    dsimp only [m]; split_ifs <;> simp
  have hreal : spodFreq Nω T k * T = (m : ℝ) * (2 * Real.pi) := by
    rw [spodFreq_def, hm]; field_simp [hT]
  have harg : Complex.I * (spodFreq Nω T k : ℂ) * (T : ℂ) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [mul_assoc Complex.I, ← Complex.ofReal_mul, hreal]; push_cast; ring
  rw [harg, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

/-- Exact discrete Fourier transform formula in terms of `Papers.arxiv_2411_13531.spodFreq` and
`Papers.arxiv_2411_13531.timeGrid`:
$\hat{q}_k = \sum_{j=0}^{N_\omega - 1} e^{-i \omega_k t_j} q_j$. -/
theorem dft_eq_sum_exp_neg_I_spodFreq {Nω : ℕ} [NeZero Nω] {E : Type*} [AddCommGroup E]
    [Module ℂ E] {Δt T : ℝ} (hΔt : 0 < Δt) (hT : T = (Nω : ℝ) * Δt) (q : ZMod Nω → E)
    (k : ZMod Nω) :
    𝓕 q k = ∑ j : ZMod Nω,
      Complex.exp (-Complex.I * spodFreq Nω T k * timeGrid Δt j) • q j := by
  rw [ZMod.dft_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [exp_neg_I_spodFreq_mul_timeGrid hΔt hT k j]

/-- Exact inverse discrete Fourier transform formula in terms of
`Papers.arxiv_2411_13531.spodFreq` and
`Papers.arxiv_2411_13531.timeGrid`: $(\mathcal{F}^{-1} \hat{q})_j = \frac{1}{N_\omega}
\sum_{k=0}^{N_\omega - 1}
e^{i \omega_k t_j} \hat{q}_k$. -/
theorem invDFT_eq_sum_exp_I_spodFreq {Nω : ℕ} [NeZero Nω] {E : Type*} [AddCommGroup E]
    [Module ℂ E] {Δt T : ℝ} (hΔt : 0 < Δt) (hT : T = (Nω : ℝ) * Δt) (qhat : ZMod Nω → E)
    (j : ZMod Nω) :
    𝓕⁻ qhat j = ((Nω : ℂ)⁻¹) • ∑ k : ZMod Nω,
      Complex.exp (Complex.I * spodFreq Nω T k * timeGrid Δt j) • qhat k := by
  rw [ZMod.invDFT_apply]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [exp_I_spodFreq_mul_timeGrid hΔt hT k j, mul_comm k j]

/-- Space-time SPOD encoder $e_k^{x,t}(q) = \Psi_k^* W \, \mathrm{DFT}_k[q]$ returning the
expansion coefficients in `Fin (r k) → ℂ` at frequency `k`. -/
noncomputable def spodEncoder {Nω Nx : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    (q : ZMod Nω → (Fin Nx → ℂ)) (k : ZMod Nω) : Fin (r k) → ℂ := (Ψ k)ᴴ *ᵥ (W *ᵥ 𝓕 q k)
/-- Definitional formula for `Papers.arxiv_2411_13531.spodEncoder`. -/
theorem spodEncoder_def {Nω Nx : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    (q : ZMod Nω → (Fin Nx → ℂ)) (k : ZMod Nω) :
    spodEncoder r W Ψ q k = (Ψ k)ᴴ *ᵥ (W *ᵥ 𝓕 q k) := rfl
@[simp, grind =] theorem spodEncoder_apply {Nω Nx : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    (q : ZMod Nω → (Fin Nx → ℂ)) (k : ZMod Nω) :
    spodEncoder r W Ψ q k = (Ψ k)ᴴ *ᵥ (W *ᵥ 𝓕 q k) := rfl

/-- Identification of `Papers.arxiv_2411_13531.spodEncoder` with
`Papers.arxiv_2411_13531.spatialEncoder` on $\mathcal{F} q(k)$. -/
theorem spodEncoder_eq_spatialEncoder_dft {Nω Nx : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    (q : ZMod Nω → (Fin Nx → ℂ)) (k : ZMod Nω) :
    spodEncoder r W Ψ q k = spatialEncoder W (Ψ k) (𝓕 q k) := rfl

/-- Space-time inner-product characterization of `Papers.arxiv_2411_13531.spodEncoder`:
$a_{km} = \langle q, \psi_{km} e^{i \omega_k t_{\mathcal{J}}} \rangle_{x,t}$. -/
theorem spodEncoder_eq_stInner {Nω Nx : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    {Δt T : ℝ} (hΔt : 0 < Δt) (hT : T = (Nω : ℝ) * Δt) (q : ZMod Nω → (Fin Nx → ℂ))
    (k : ZMod Nω) (m : Fin (r k)) :
    spodEncoder r W Ψ q k m =
      SpectralPod.stInner W q
        (fun j ↦ Complex.exp (Complex.I * spodFreq Nω T k * timeGrid Δt j) • (Ψ k).col m) := by
  rw [SpectralPod.stInner_def, spodEncoder_apply, ZMod.dft_apply, Matrix.mulVec_sum,
    Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [exp_I_spodFreq_mul_timeGrid hΔt hT k j, Matrix.wInner_smul_right]
  have hstar : star (ZMod.stdAddChar (j * k)) = ZMod.stdAddChar (-(j * k)) := by
    have hmul : star (ZMod.stdAddChar (j * k)) * ZMod.stdAddChar (j * k) = 1 := by
      rw [RCLike.star_def, RCLike.conj_mul, (ZMod.stdAddChar (N := Nω)).norm_apply]; norm_num
    exact (eq_inv_of_mul_eq_one_left hmul).trans (AddChar.map_neg_eq_inv _ _).symm
  rw [hstar, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; congr 1
  simp only [Matrix.wInner_def, dotProduct, Matrix.mulVec, Matrix.col_apply,
    Matrix.conjTranspose_apply, Function.comp_apply, RCLike.star_def, Finset.mul_sum]

/-- Space-time SPOD decoder $d_j^{x,t}(a) = \frac{1}{N_\omega} \sum_{k=0}^{N_\omega - 1}
\Psi_k a_k e^{i \omega_k t_j}$. -/
noncomputable def spodDecoder {Nω Nx : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ) (Δt T : ℝ)
    (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (j : ZMod Nω) : Fin Nx → ℂ :=
  ((Nω : ℂ)⁻¹) • ∑ k : ZMod Nω,
    Complex.exp (Complex.I * spodFreq Nω T k * timeGrid Δt j) • (Ψ k *ᵥ a k)
/-- Definitional formula for `Papers.arxiv_2411_13531.spodDecoder`. -/
theorem spodDecoder_def {Nω Nx : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ) (Δt T : ℝ)
    (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (j : ZMod Nω) :
    spodDecoder r Ψ Δt T a j = ((Nω : ℂ)⁻¹) • ∑ k : ZMod Nω,
      Complex.exp (Complex.I * spodFreq Nω T k * timeGrid Δt j) • (Ψ k *ᵥ a k) := rfl
@[simp, grind =] theorem spodDecoder_apply {Nω Nx : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ) (Δt T : ℝ)
    (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (j : ZMod Nω) :
    spodDecoder r Ψ Δt T a j = ((Nω : ℂ)⁻¹) • ∑ k : ZMod Nω,
      Complex.exp (Complex.I * spodFreq Nω T k * timeGrid Δt j) • (Ψ k *ᵥ a k) := rfl

/-- Under `0 < Δt` and `T = Nω * Δt`, `Papers.arxiv_2411_13531.spodDecoder` equals
`𝓕⁻ (fun k ↦ Ψ k *ᵥ a k)`. -/
theorem spodDecoder_eq_invDFT {Nω Nx : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ) {Δt T : ℝ} (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (j : ZMod Nω) :
    spodDecoder r Ψ Δt T a j = 𝓕⁻ (fun k ↦ Ψ k *ᵥ a k) j := by
  rw [spodDecoder_def, invDFT_eq_sum_exp_I_spodFreq hΔt hT]

/-- **Space-time SPOD Parseval residual identity**:
$\|\tilde{q}_{\mathcal{J}} - q_{\mathcal{J}}\|_{x,t}^2 =
\frac{1}{N_\omega} \sum_{k=0}^{N_\omega - 1} \|\Psi_k a_k - \hat{q}_k\|_x^2$. -/
theorem spod_spaceTime_error_parseval {Nω Nx : ℕ} [NeZero Nω] (r : ZMod Nω → ℕ)
    (W : Matrix (Fin Nx) (Fin Nx) ℂ) (Ψ : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ)
    {Δt T : ℝ} (hΔt : 0 < Δt) (hT : T = (Nω : ℝ) * Δt)
    (a : ∀ k : ZMod Nω, Fin (r k) → ℂ) (q : ZMod Nω → (Fin Nx → ℂ)) :
    SpectralPod.stNormSq W (spodDecoder r Ψ Δt T a - q) =
      (Nω : ℝ)⁻¹ * ∑ k : ZMod Nω, Matrix.wNormSq W (Ψ k *ᵥ a k - 𝓕 q k) := by
  rw [funext (spodDecoder_eq_invDFT r Ψ hΔt hT a), SpectralPod.stNormSq_invDFT_sub_eq]

/-- **Frequency-wise empirical SPOD truncation error**: for positive-definite `W` and an
empirical frequency ensemble `Qhat_k`, encoding/decoding with the leading `r_k` SPOD modes yields
mean squared weighted error equal to the truncated tail energy $\sum_{m \ge r_k} \lambda_{k,m}$. -/
theorem spod_freq_empirical_energy_error {Nx Nd : ℕ} {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    (hW : W.PosDef) (Qhat_k : Matrix (Fin Nx) (Fin Nd) ℂ) (U_k : Matrix.unitaryGroup (Fin Nx) ℂ)
    (lam_k : Fin Nx → ℝ)
    (hdiag : SpectralPod.weightedCovOp W Qhat_k =
      (U_k : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ (lam_k m : ℂ)) *
        (U_k : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ)
    {r_k : ℕ} (hr : r_k ≤ Nx) :
    let Ψ_k : Matrix (Fin Nx) (Fin Nx) ℂ := (CFC.sqrt W)⁻¹ * (U_k : Matrix (Fin Nx) (Fin Nx) ℂ)
    let Ψ_kr : Matrix (Fin Nx) (Fin r_k) ℂ :=
      Matrix.of fun i (m : Fin r_k) ↦ Ψ_k i (Fin.castLE hr m)
    (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
        Matrix.wNormSq W
          (Qhat_k.col d - spatialDecoder Ψ_kr (spatialEncoder W Ψ_kr (Qhat_k.col d))) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ r_k ≤ m.val), lam_k m := by
  intro Ψ_k Ψ_kr; simp_rw [spatialDecoder_spatialEncoder_eq_wOrthProj]
  exact SpectralPod.spod_truncation_error_eq hW Qhat_k U_k lam_k hdiag hr

/-- **Space-time empirical SPOD reconstruction error**: for a trajectory ensemble `Q` of `Nd`
realizations, encoding/decoding via `r k ≤ Nx` SPOD modes at each frequency gives empirical mean
squared space-time error $N_\omega^{-1} \sum_k \sum_{m \ge r_k} \lambda_{km}$. -/
theorem spod_empirical_energy_error {Nω Nx Nd : ℕ} [NeZero Nω]
    {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef)
    (Q : Fin Nd → ZMod Nω → (Fin Nx → ℂ)) {Δt T : ℝ} (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (U : ZMod Nω → Matrix.unitaryGroup (Fin Nx) ℂ)
    (lam : ZMod Nω → Fin Nx → ℝ)
    (hdiag : ∀ k : ZMod Nω,
      let Qhat_k : Matrix (Fin Nx) (Fin Nd) ℂ := Matrix.of fun i d ↦ 𝓕 (Q d) k i
      SpectralPod.weightedCovOp W Qhat_k =
        (U k : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ (lam k m : ℂ)) *
          (U k : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ)
    (r : ZMod Nω → ℕ) (hr : ∀ k : ZMod Nω, r k ≤ Nx) :
    let Ψ : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ :=
      fun k ↦ (CFC.sqrt W)⁻¹ * (U k : Matrix (Fin Nx) (Fin Nx) ℂ)
    let Ψ_r : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r k)) ℂ :=
      fun k ↦ Matrix.of fun i (m : Fin (r k)) ↦ Ψ k i (Fin.castLE (hr k) m)
    (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
        SpectralPod.stNormSq W (spodDecoder r Ψ_r Δt T (spodEncoder r W Ψ_r (Q d)) - Q d) =
      (Nω : ℝ)⁻¹ * ∑ k : ZMod Nω,
        ∑ m ∈ Finset.univ.filter (fun m : Fin Nx ↦ r k ≤ m.val), lam k m := by
  intro Ψ Ψ_r
  have hd (d : Fin Nd) :
      SpectralPod.stNormSq W (spodDecoder r Ψ_r Δt T (spodEncoder r W Ψ_r (Q d)) - Q d) =
        (Nω : ℝ)⁻¹ * ∑ k : ZMod Nω,
          Matrix.wNormSq W (𝓕 (Q d) k - Matrix.wOrthProj W (Ψ_r k) *ᵥ 𝓕 (Q d) k) := by
    rw [spod_spaceTime_error_parseval r W Ψ_r hΔt hT]
    refine congrArg ((Nω : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [spodEncoder_eq_spatialEncoder_dft, ← spatialDecoder_apply,
      spatialDecoder_spatialEncoder_eq_wOrthProj, ← neg_sub, Matrix.wNormSq_neg]
  simp_rw [hd]
  let f : Fin Nd → ZMod Nω → ℝ := fun d k ↦
    Matrix.wNormSq W (𝓕 (Q d) k - Matrix.wOrthProj W (Ψ_r k) *ᵥ 𝓕 (Q d) k)
  have hswap : (Nd : ℝ)⁻¹ * ∑ d : Fin Nd, (Nω : ℝ)⁻¹ * ∑ k : ZMod Nω, f d k =
      (Nω : ℝ)⁻¹ * ∑ k : ZMod Nω, (Nd : ℝ)⁻¹ * ∑ d : Fin Nd, f d k := by
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Nd : ℝ)⁻¹, mul_assoc, Finset.sum_comm,
      ← Finset.mul_sum]
  rw [hswap]
  refine congrArg ((Nω : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  let Qhat_k : Matrix (Fin Nx) (Fin Nd) ℂ := Matrix.of fun i d ↦ 𝓕 (Q d) k i
  have hcol (d : Fin Nd) : Qhat_k.col d = 𝓕 (Q d) k := by ext i; rfl
  simpa only [f, hcol] using SpectralPod.spod_truncation_error_eq hW Qhat_k (U k) (lam k)
    (hdiag k) (hr k)

/-- **Optimal cross-frequency SPOD mode allocation**: given antitone nonnegative SPOD energies
`lam k` across frequencies and any threshold `τ : ℝ`, the allocation
`rOpt k = SpectralPod.thresholdCount lam τ k` minimizes the empirical space-time SPOD
reconstruction error among all mode-count allocations `r'` satisfying `∀ k, r' k ≤ Nx` and
`∑ k, r' k ≤ ∑ k, rOpt k`. -/
theorem spod_mode_allocation_optimal {Nω Nx Nd : ℕ} [NeZero Nω]
    {W : Matrix (Fin Nx) (Fin Nx) ℂ} (hW : W.PosDef)
    (Q : Fin Nd → ZMod Nω → (Fin Nx → ℂ)) {Δt T : ℝ} (hΔt : 0 < Δt)
    (hT : T = (Nω : ℝ) * Δt) (U : ZMod Nω → Matrix.unitaryGroup (Fin Nx) ℂ)
    (lam : ZMod Nω → Fin Nx → ℝ) (hanti : ∀ k, Antitone (lam k)) (hnn : ∀ k m, 0 ≤ lam k m)
    (hdiag : ∀ k : ZMod Nω,
      let Qhat_k : Matrix (Fin Nx) (Fin Nd) ℂ := Matrix.of fun i d ↦ 𝓕 (Q d) k i
      SpectralPod.weightedCovOp W Qhat_k =
        (U k : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ (lam k m : ℂ)) *
          (U k : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ)
    (τ : ℝ) (r' : ZMod Nω → ℕ) (hr' : ∀ k, r' k ≤ Nx)
    (hbudget : ∑ k : ZMod Nω, r' k ≤ ∑ k : ZMod Nω, SpectralPod.thresholdCount lam τ k) :
    let Ψ : ZMod Nω → Matrix (Fin Nx) (Fin Nx) ℂ :=
      fun k ↦ (CFC.sqrt W)⁻¹ * (U k : Matrix (Fin Nx) (Fin Nx) ℂ)
    let rOpt : ZMod Nω → ℕ := SpectralPod.thresholdCount lam τ
    let Ψ_opt : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (rOpt k)) ℂ :=
      fun k ↦ Matrix.of fun i (m : Fin (rOpt k)) ↦
        Ψ k i (Fin.castLE (SpectralPod.thresholdCount_le lam τ k) m)
    let Ψ_r' : ∀ k : ZMod Nω, Matrix (Fin Nx) (Fin (r' k)) ℂ :=
      fun k ↦ Matrix.of fun i (m : Fin (r' k)) ↦ Ψ k i (Fin.castLE (hr' k) m)
    (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
        SpectralPod.stNormSq W
          (spodDecoder rOpt Ψ_opt Δt T (spodEncoder rOpt W Ψ_opt (Q d)) - Q d) ≤
      (Nd : ℝ)⁻¹ * ∑ d : Fin Nd,
        SpectralPod.stNormSq W (spodDecoder r' Ψ_r' Δt T (spodEncoder r' W Ψ_r' (Q d)) - Q d) := by
  intro Ψ rOpt Ψ_opt Ψ_r'
  have hopt_err := spod_empirical_energy_error hW Q hΔt hT U lam hdiag rOpt
    (fun k ↦ SpectralPod.thresholdCount_le lam τ k)
  have hr'_err := spod_empirical_energy_error hW Q hΔt hT U lam hdiag r' hr'
  dsimp only at hopt_err hr'_err; rw [hopt_err, hr'_err]
  exact SpectralPod.global_mode_allocation_optimal hanti hnn τ hr' hbudget

/-- **Empirical SPOD SVD normalization**: using `SpectralPod.weightedDataMatrix W Qhat`, any
unitary SVD $N_d^{-1/2} W^{1/2} \hat{Q} = U S V^*$ recovers $W$-orthonormal SPOD modes
$\Psi = W^{-1/2} U$ with `empEnergy W Qhat (Ψ.col m) = σ m ^ 2`. -/
theorem spod_empirical_svd_normalization {Nx Nd : ℕ} {W : Matrix (Fin Nx) (Fin Nx) ℂ}
    (hW : W.PosDef) {Qhat : Matrix (Fin Nx) (Fin Nd) ℂ}
    {U : Matrix.unitaryGroup (Fin Nx) ℂ} {V : Matrix.unitaryGroup (Fin Nd) ℂ}
    {Smat : Matrix (Fin Nx) (Fin Nd) ℂ} {σ : Fin Nx → ℝ}
    (hS : ∀ i j, Smat i j = if i.val = j.val then (σ i : ℂ) else 0)
    (hσ_nn : ∀ m, 0 ≤ σ m) (hσ_anti : Antitone σ)
    (hσ_tail : ∀ m : Fin Nx, Nd ≤ m.val → σ m = 0)
    (hSVD : SpectralPod.weightedDataMatrix W Qhat =
      (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Smat * (V : Matrix (Fin Nd) (Fin Nd) ℂ)ᴴ) :
    let Ψ : Matrix (Fin Nx) (Fin Nx) ℂ := (CFC.sqrt W)⁻¹ * (U : Matrix (Fin Nx) (Fin Nx) ℂ)
    Matrix.IsWOrthonormal W Ψ ∧ (∀ m : Fin Nx, SpectralPod.empEnergy W Qhat (Ψ.col m) = σ m ^ 2) ∧
      SpectralPod.weightedCovOp W Qhat =
        (U : Matrix (Fin Nx) (Fin Nx) ℂ) * Matrix.diagonal (fun m ↦ ((σ m ^ 2 : ℝ) : ℂ)) *
          (U : Matrix (Fin Nx) (Fin Nx) ℂ)ᴴ := by
  have h := SpectralPod.spodEigensystem_of_svd hW hS hσ_nn hσ_anti hσ_tail hSVD
  exact ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.1⟩

end SpodFrequencyAndAllocation

/-! ### 3. Empirical SVD Normalization Witness (§2.2, line 277) -/

section SvdWitness

private lemma cfcSqrt_diag_one_four :
    CFC.sqrt (Matrix.diagonal ![(1 : ℂ), 4]) = Matrix.diagonal ![(1 : ℂ), 2] := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 2]
  have hS : S.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hsq : S ^ 2 = Matrix.diagonal ![(1 : ℂ), 4] := by
    rw [sq, Matrix.diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> norm_num
  exact hsq ▸ CFC.sqrt_sq S (Matrix.PosSemidef.nonneg hS)

/-- **Empirical SVD normalization witness (`N_d⁻¹` vs `N_d^{-1/2}`)**: on $W = \mathrm{diag}(1, 4)$
and the $N_d = 2$ ensemble from `SpectralPod.spodEigensystem_svd_witness_fin_two`, normalizing by
$N_d^{-1} = 1/2$ instead of $N_d^{-1/2} = 1/\sqrt{2}$ gives squared singular value
$\tilde{\sigma}_0^2 = 4 \neq 8 = \lambda_0$. -/
theorem spod_svd_one_over_nd_discrepancy :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 4]
    let Qhat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(12 / 5 : ℂ), -8 / 5], ![8 / 5, 3 / 5]]
    let Umat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(3 / 5 : ℂ), -4 / 5], ![4 / 5, 3 / 5]]
    let Ψ : Matrix (Fin 2) (Fin 2) ℂ := (CFC.sqrt W)⁻¹ * Umat
    let S_wrong : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i.val = j.val then (![(2 : ℝ), 1] i : ℂ) else 0
    ((2 : ℂ)⁻¹ • (CFC.sqrt W * Qhat)) = Umat * S_wrong * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ ∧
      ((2 : ℝ) ^ 2 : ℝ) ≠ SpectralPod.empEnergy W Qhat (Ψ.col 0) := by
  extract_lets W Qhat Umat Ψ S_wrong
  have hSVD : ((2 : ℂ)⁻¹ • (CFC.sqrt W * Qhat)) = Umat * S_wrong * (1 : Matrix _ _ ℂ)ᴴ := by
    rw [cfcSqrt_diag_one_four, Matrix.conjTranspose_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Umat, Qhat, S_wrong, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] <;>
      norm_num
  have hinvSqrt : (CFC.sqrt W)⁻¹ = Matrix.diagonal ![(1 : ℂ), 1 / 2] := by
    rw [cfcSqrt_diag_one_four]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have henergy : SpectralPod.empEnergy W Qhat (Ψ.col 0) = 8 := by
    rw [SpectralPod.empEnergy_def, Fin.sum_univ_two]
    have h0 : Matrix.wInner W (Qhat.col 0) (Ψ.col 0) = 4 := by
      simp [Ψ, hinvSqrt, Matrix.wInner_def, dotProduct, Matrix.mulVec, Matrix.col_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, W, Qhat, Umat, map_ofNat]
      norm_num
    have h1 : Matrix.wInner W (Qhat.col 1) (Ψ.col 0) = 0 := by
      simp [Ψ, hinvSqrt, Matrix.wInner_def, dotProduct, Matrix.mulVec, Matrix.col_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, W, Qhat, Umat, map_ofNat]
      norm_num
    rw [h0, h1]; norm_num
  exact ⟨hSVD, by rw [henergy]; norm_num⟩

end SvdWitness

end Papers.arxiv_2411_13531

