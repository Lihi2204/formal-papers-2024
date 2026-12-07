module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Foligno, Bruno Bertini,
   "Entanglement of Disjoint Intervals in Dual-Unitary Circuits: Exact Results",
   arXiv:2408.16750 (v3), https://arxiv.org/abs/2408.16750, DOI:
   https://doi.org/10.22331/q-2025-03-26-1678. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FreeGroup.UnitaryGeneric
public import PaperLib.GroupTheory.FreeGroup.UnitaryWitness
public import Papers.arxiv_2408_16750.Defs
public import Papers.arxiv_2408_16750.TransferSpectrum

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Polynomial Peripheral-Eigenvalue Criterion and Generic Qubit Right-Transfer Gap

This module formalizes the polynomial determinant criterion on $R \otimes R^* - r^2 \mathbf{1}$
for strict spectral-radius gap and exponential convergence, coordinatewise real-analytic
null-set propagation for transfer matrices, and the almost-sure spectral gap of qubit ($d = 2$)
right spatial transfer matrices `rightTransferMatrix (leftDUGate p) z` on `genericDUMeasure 2`
simultaneously for all $z \in \mathbb{N}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_16750.det_kronecker_sub_sq_ne_zero_iff_spectralRadius_lt`,
  `Papers.arxiv_2408_16750.peripheral_eigenvectors_of_det_kronecker_ne_zero`:
  polynomial determinant criterion on $R \otimes R^* - r^2 \mathbf{1}$ for strict spectral-radius
  gap and exponential power relaxation to a Hermitian projector $P$.
* `Papers.arxiv_2408_16750.bulletProj`,
  `Papers.arxiv_2408_16750.ae_spectralGap_rightTransferMatrix_qubit`:
  almost-sure spectral gap and exponential relaxation of `rightTransferMatrix (leftDUGate p) z`
  on `genericDUMeasure 2` simultaneously for all $z \in \mathbb{N}$.

## Source correspondence

* Generic $d = 2$ spatial reflection completeness and Appendix C determinant criterion supporting
  Theorem 1 and Theorem 3 of `arXiv:2408.16750v3`.
-/

public section

namespace Papers.arxiv_2408_16750

open Filter
open scoped ComplexOrder ENNReal Kronecker Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### 1. Reusable Polynomial Peripheral-Eigenvalue Criterion -/

/-- The complementary orthogonal projector `1 - P` of any Hermitian idempotent matrix `P` is a
contraction in the `L²` operator norm. -/
theorem norm_sub_proj_le_one {N : Type*} [Fintype N] [DecidableEq N]
    {P : Matrix N N ℂ} (hP_idem : P * P = P) (hP_herm : Pᴴ = P) :
    ‖(1 : Matrix N N ℂ) - P‖ ≤ 1 := by
  let Q : Matrix N N ℂ := 1 - P
  have hQh : Qᴴ = Q := by simp [Q, hP_herm]
  have hQidem : Q * Q = Q := by simp [Q, sub_mul, mul_sub, hP_idem]
  have hsq : ‖Q‖ * ‖Q‖ = ‖Q‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hQh, hQidem]
  by_contra! hgt; nlinarith [norm_nonneg Q]

/-- The deflated matrix `M - r • P` satisfies `‖M - r • P‖ ≤ r` whenever `‖M‖ ≤ r`,
`M * P = r • P`, and `P` is a Hermitian idempotent. -/
theorem norm_deflated_le {N : Type*} [Fintype N] [DecidableEq N]
    {M P : Matrix N N ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hP_idem : P * P = P) (hP_herm : Pᴴ = P) (hMP : M * P = (r : ℂ) • P)
    (hnorm : ‖M‖ ≤ r) : ‖M - (r : ℂ) • P‖ ≤ r := by
  rw [show M - (r : ℂ) • P = M * ((1 : Matrix N N ℂ) - P) by
    rw [Matrix.mul_sub, Matrix.mul_one, hMP]]
  calc ‖M * (1 - P)‖ ≤ ‖M‖ * ‖(1 : Matrix N N ℂ) - P‖ := norm_mul_le M (1 - P)
    _ ≤ r * 1 := mul_le_mul hnorm (norm_sub_proj_le_one hP_idem hP_herm) (norm_nonneg _) hr
    _ = r := mul_one r

/-- Orthogonal power decomposition `M ^ x = r ^ x • P + (M - r • P) ^ x` for `1 ≤ x` whenever
`P * P = P` and `M * P = P * M = r • P`. -/
theorem pow_eq_smul_proj_add_deflated_pow {N : Type*} [Fintype N] [DecidableEq N]
    {M P : Matrix N N ℂ} {r : ℂ} (hP_idem : P * P = P)
    (hMP : M * P = r • P) (hPM : P * M = r • P) {x : ℕ} (hx : 1 ≤ x) :
    M ^ x = r ^ x • P + (M - r • P) ^ x := by
  set R := M - r • P
  have hPR : P * R = 0 := by rw [Matrix.mul_sub, Matrix.mul_smul, hPM, hP_idem, sub_self]
  have hRP : R * P = 0 := by rw [Matrix.sub_mul, Matrix.smul_mul, hMP, hP_idem, sub_self]
  have hM : M = r • P + R := by simp [R]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx; clear hx
  induction k with
  | zero => simp [hM]
  | succ k ih =>
    have hRkP : R ^ (1 + k) * P = 0 := by
      rw [Nat.add_comm 1 k, pow_succ, Matrix.mul_assoc, hRP, Matrix.mul_zero]
    rw [← Nat.add_assoc, pow_succ, ih, hM, add_mul, mul_add, mul_add, smul_mul_smul_comm,
      hP_idem, smul_mul_assoc, hPR, smul_zero, add_zero, mul_smul_comm, hRkP, smul_zero,
      zero_add, ← pow_succ, ← pow_succ]

private lemma l2_opNorm_map_star {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℂ) : ‖A.map star‖ ≤ ‖A‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  let sx : EuclideanSpace ℂ N := WithLp.toLp 2 (star x.ofLp)
  have hsx_norm : ‖sx‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [sx]
  have hvec : (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (A.map star) x).ofLp =
      star (A *ᵥ sx.ofLp) := by
    ext i; simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Pi.star_apply, star_sum, star_mul', star_star, sx]
  have hnorm_eq : ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (A.map star) x‖ =
      ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) A sx‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hvec, Matrix.ofLp_toEuclideanCLM, Pi.star_apply, norm_star]
  rw [hnorm_eq, ← hsx_norm]; exact Matrix.l2_opNorm_mulVec A sx

private lemma kronecker_map_star_pow {N : Type*} [Fintype N] [DecidableEq N]
    (R : Matrix N N ℂ) (k : ℕ) : (R ⊗ₖ R.map star) ^ k = (R ^ k) ⊗ₖ ((R ^ k).map star) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, ← Matrix.mul_kronecker_mul]
    congr 1; exact (Matrix.map_mul (f := (starRingEnd ℂ : ℂ →+* ℂ))).symm

private lemma norm_le_of_mulVec_eq_smul {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℂ} {μ : ℂ} {v : N → ℂ} (hv : v ≠ 0) (hAv : A *ᵥ v = μ • v) :
    ‖μ‖ ≤ ‖A‖ := by
  let x : EuclideanSpace ℂ N := WithLp.toLp 2 v
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦
    hv (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h) i)
  have hlin : Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) A x = μ • x := by
    ext i; simpa [x, Matrix.ofLp_toEuclideanCLM] using congr_fun hAv i
  have hbound := Matrix.l2_opNorm_mulVec A x
  have hnorm_lhs : ‖(EuclideanSpace.equiv N ℂ).symm (A *ᵥ x.ofLp)‖ = ‖μ‖ * ‖x‖ := by
    change ‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) A x‖ = _; rw [hlin, norm_smul]
  rw [hnorm_lhs] at hbound; exact le_of_mul_le_mul_right hbound hx_pos

/-- **Polynomial Peripheral-Eigenvalue Criterion**: for `R = M - r • P` (`r > 0`) where `P` is a
Hermitian idempotent commuting with `M` (`M * P = P * M = r • P`) and `‖M‖ ≤ r`, the determinant
`det (R ⊗ R* - r² • 1)` is nonzero if and only if `spectralRadius ℂ R < ENNReal.ofReal r`. -/
theorem det_kronecker_sub_sq_ne_zero_iff_spectralRadius_lt {N : Type*} [Fintype N] [DecidableEq N]
    {M P : Matrix N N ℂ} {r : ℝ} (hr : 0 < r) (hP_idem : P * P = P) (hP_herm : Pᴴ = P)
    (hMP : M * P = (r : ℂ) • P) (hnorm : ‖M‖ ≤ r) :
    ((M - (r : ℂ) • P) ⊗ₖ (M - (r : ℂ) • P).map star - ((r ^ 2 : ℝ) : ℂ) • 1).det ≠ 0 ↔
      spectralRadius ℂ (M - (r : ℂ) • P) < ENNReal.ofReal r := by
  set R := M - (r : ℂ) • P
  have hR_norm : ‖R‖ ≤ r := norm_deflated_le hr.le hP_idem hP_herm hMP hnorm
  constructor
  · intro hdet
    have hspec : ∀ μ ∈ spectrum ℂ R, ‖μ‖ < r := fun μ hμ ↦ by
      obtain ⟨v, hv, hRv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
      refine lt_of_le_of_ne ((norm_le_of_mulVec_eq_smul hv hRv).trans hR_norm) fun hμ_eq ↦ hdet ?_
      refine Matrix.exists_mulVec_eq_zero_iff.mp ?_
      let w : N × N → ℂ := fun p ↦ v p.1 * star (v p.2)
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      refine ⟨w, fun h0 ↦ hi₀ (by simpa [w] using congr_fun h0 (i₀, i₀)), ?_⟩
      have hmul_kron : (R ⊗ₖ R.map star) *ᵥ w = ((r ^ 2 : ℝ) : ℂ) • w := by
        ext ⟨i, j⟩
        have h1 : (∑ p : N × N, (R ⊗ₖ R.map star) (i, j) p * w p) =
            (R *ᵥ v) i * star ((R *ᵥ v) j) := by
          rw [Fintype.sum_prod_type]
          simp only [Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.mulVec, dotProduct,
            w, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [RCLike.star_def]; ring
        have hμ2 : μ * star μ = ((r ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ_eq,
            Complex.ofReal_pow]
        change (∑ p : N × N, (R ⊗ₖ R.map star) (i, j) p * w p) = _
        rw [h1, hRv]; simp only [Pi.smul_apply, smul_eq_mul, star_mul', w, ← hμ2]; ring
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul_kron, sub_self]
    rcases isEmpty_or_nonempty N with hN | hN
    · rw [Subsingleton.elim R 0, spectrum.spectralRadius_zero]; exact ENNReal.ofReal_pos.mpr hr
    · rw [ENNReal.ofReal_eq_coe_nnreal hr.le]
      exact spectrum.spectralRadius_lt_of_forall_lt R fun μ hμ ↦
        by rw [← NNReal.coe_lt_coe, coe_nnNorm]; exact hspec μ hμ
  · intro hsrad hdet0
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have heig : (R ⊗ₖ R.map star) *ᵥ w = ((r ^ 2 : ℝ) : ℂ) • w :=
      sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hw0)
    have hpow : ∀ k : ℕ, ((R ^ k) ⊗ₖ ((R ^ k).map star)) *ᵥ w =
        (((r ^ 2 : ℝ) : ℂ) ^ k) • w := fun k ↦ by
      rw [← kronecker_map_star_pow]; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig,
          smul_smul, mul_comm (((r ^ 2 : ℝ) : ℂ) ^ k), ← pow_succ']
    rw [spectrum.spectralRadius_eq_gelfandRadius R] at hsrad
    have hg_lt : gelfandRadius R < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hsrad
    set ρ : ℝ := (gelfandRadius R + r) / 2
    have hρ_nn : 0 ≤ ρ := div_nonneg (add_nonneg (gelfandRadius_nonneg R) hr.le) (by norm_num)
    have hρ_lt : ρ < r := by dsimp [ρ]; linarith
    obtain ⟨C, hC_pos, hR_pow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt R
      (show gelfandRadius R < ρ by dsimp [ρ]; linarith)
    let x : EuclideanSpace ℂ (N × N) := WithLp.toLp 2 w
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦
      hw_ne (funext fun p ↦ congr_fun (congrArg WithLp.ofLp h) p)
    have hle_k : ∀ k : ℕ, 1 ≤ C ^ 2 * ((ρ / r) ^ 2) ^ k := fun k ↦ by
      have hvec := Matrix.l2_opNorm_mulVec ((R ^ k) ⊗ₖ ((R ^ k).map star)) x
      have hlin_eq : (EuclideanSpace.equiv (N × N) ℂ).symm
          (((R ^ k) ⊗ₖ ((R ^ k).map star)) *ᵥ x.ofLp) = (((r ^ 2 : ℝ) : ℂ) ^ k) • x := by
        ext p; simpa [x] using congr_fun (hpow k) p
      have hnorm_lhs : ‖(((r ^ 2 : ℝ) : ℂ) ^ k) • x‖ = (r ^ 2) ^ k * ‖x‖ := by
        rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)]
      rw [hlin_eq, hnorm_lhs, Matrix.l2_opNorm_kronecker] at hvec
      have hnorm_sq : ‖R ^ k‖ * ‖(R ^ k).map star‖ ≤ (C * ρ ^ k) ^ 2 := by
        rw [sq]; exact mul_le_mul (hR_pow k) ((l2_opNorm_map_star (R ^ k)).trans (hR_pow k))
          (norm_nonneg _) (mul_nonneg hC_pos.le (pow_nonneg hρ_nn k))
      have hr2_pos : 0 < (r ^ 2) ^ k := pow_pos (sq_pos_of_pos hr) k
      have hstep : (r ^ 2) ^ k ≤ C ^ 2 * (ρ ^ 2) ^ k := by
        have hle' := le_of_mul_le_mul_right
          (hvec.trans (mul_le_mul_of_nonneg_right hnorm_sq hx_pos.le)) hx_pos
        calc (r ^ 2) ^ k ≤ (C * ρ ^ k) ^ 2 := hle'
          _ = C ^ 2 * (ρ ^ 2) ^ k := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      calc 1 = (r ^ 2) ^ k / (r ^ 2) ^ k := (div_self hr2_pos.ne').symm
        _ ≤ (C ^ 2 * (ρ ^ 2) ^ k) / (r ^ 2) ^ k := div_le_div_of_nonneg_right hstep hr2_pos.le
        _ = C ^ 2 * ((ρ / r) ^ 2) ^ k := by
          rw [mul_div_assoc, ← div_pow ((ρ ^ 2)) (r ^ 2) k, div_pow ρ r 2]
    have hlim0 : Tendsto (fun k : ℕ ↦ C ^ 2 * ((ρ / r) ^ 2) ^ k) atTop (𝓝 0) := by
      have hbase1 : (ρ / r) ^ 2 < 1 := by
        rw [div_pow, div_lt_one (sq_pos_of_pos hr)]
        exact pow_lt_pow_left₀ hρ_lt hρ_nn two_ne_zero
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hbase1).const_mul (C ^ 2)
    obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hlim0) (1 / 2) (by norm_num)).exists
    have hk' : C ^ 2 * ((ρ / r) ^ 2) ^ k < 1 / 2 := by
      have hnn := mul_nonneg (sq_nonneg C) (pow_nonneg (sq_nonneg (ρ / r)) k)
      simpa [Real.dist_eq, sub_zero, Real.norm_of_nonneg hnn] using hk
    linarith [hle_k k]

private lemma spectrum_empty_of_spectralRadius_lt {N : Type*} [Fintype N] [DecidableEq N]
    {R : Matrix N N ℂ} {r : ℝ} (hsrad : spectralRadius ℂ R < ENNReal.ofReal r)
    {μ : ℂ} (hμ : r ≤ ‖μ‖) : μ ∉ spectrum ℂ R := fun hmem ↦ by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ R := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ R) ↦ (‖k‖₊ : ℝ≥0∞)) μ hmem
  have hlt : ENNReal.ofReal ‖μ‖ < ENNReal.ofReal r :=
    (ENNReal.coe_nnreal_eq ‖μ‖₊ ▸ hle).trans_lt hsrad
  linarith [(ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg μ)).1 hlt]

private lemma peripheral_mulVec_of_srad_lt {N : Type*} [Fintype N]
    {M P : Matrix N N ℂ} {r : ℝ} (hr : 0 < r) (hP_idem : P * P = P)
    (hMP : M * P = (r : ℂ) • P) (hPM : P * M = (r : ℂ) • P)
    (hsrad : spectralRadius ℂ (M - (r : ℂ) • P) < ENNReal.ofReal r) :
    ∀ (μ : ℂ) (v : N → ℂ), v ≠ 0 → M *ᵥ v = μ • v → r ≤ ‖μ‖ → μ = (r : ℂ) ∧ P *ᵥ v = v := by
  classical
  set R := M - (r : ℂ) • P
  have hno_eig : ∀ (ν : ℂ) (u : N → ℂ), R *ᵥ u = ν • u → r ≤ ‖ν‖ → u = 0 := fun ν u hRu hν ↦
    by_contra fun hu ↦ spectrum_empty_of_spectralRadius_lt hsrad hν
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨u, hu, hRu⟩)
  intro μ v hv hMv hμ
  have hPv_eq : (r : ℂ) • (P *ᵥ v) = μ • (P *ᵥ v) := by
    rw [← Matrix.smul_mulVec, ← hPM, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul]
  have hPv_ne : P *ᵥ v ≠ 0 := fun h0 ↦ hv <| hno_eig μ v
    (by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hMv, h0, smul_zero, sub_zero]) hμ
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hPv_ne
  have hμr : μ = (r : ℂ) :=
    mul_right_cancel₀ hi₀ (by simpa [Pi.smul_apply, smul_eq_mul] using (congr_fun hPv_eq i₀).symm)
  have hdiff : R *ᵥ (v - P *ᵥ v) = (r : ℂ) • (v - P *ᵥ v) := by
    have hRP : R * P = 0 := by rw [Matrix.sub_mul, Matrix.smul_mul, hMP, hP_idem, sub_self]
    rw [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, hMv, hμr, Matrix.mulVec_mulVec,
      hRP, Matrix.zero_mulVec, sub_zero, smul_sub]
  exact ⟨hμr, (sub_eq_zero.mp (hno_eig (r : ℂ) _ hdiff (by simp [abs_of_pos hr]))).symm⟩

/-- Consequences of `det (R ⊗ R* - r² • 1) ≠ 0`: absence of peripheral spectrum for `R`, exact
characterization of peripheral right and left eigenvectors of `M` via `range P`, quantitative
exponential relaxation `‖M ^ x - r ^ x • P‖ ≤ C * lam₂ ^ x`, and convergence of `(r⁻¹ • M) ^ x` to
`P`. -/
theorem peripheral_eigenvectors_of_det_kronecker_ne_zero {N : Type*} [Fintype N] [DecidableEq N]
    {M P : Matrix N N ℂ} {r : ℝ} (hr : 0 < r) (hP_idem : P * P = P) (hP_herm : Pᴴ = P)
    (hMP : M * P = (r : ℂ) • P) (hPM : P * M = (r : ℂ) • P) (hnorm : ‖M‖ ≤ r)
    (hdet : ((M - (r : ℂ) • P) ⊗ₖ (M - (r : ℂ) • P).map star - ((r ^ 2 : ℝ) : ℂ) • 1).det ≠ 0) :
    spectralRadius ℂ (M - (r : ℂ) • P) < ENNReal.ofReal r ∧
      (∀ μ : ℂ, r ≤ ‖μ‖ → μ ∉ spectrum ℂ (M - (r : ℂ) • P)) ∧
      (∀ (μ : ℂ) (v : N → ℂ), v ≠ 0 → M *ᵥ v = μ • v → r ≤ ‖μ‖ →
        μ = (r : ℂ) ∧ P *ᵥ v = v) ∧
      (∀ (μ : ℂ) (Ψ : N → ℂ), Ψ ≠ 0 → Ψ ᵥ* M = μ • Ψ → r ≤ ‖μ‖ →
        μ = (r : ℂ) ∧ Ψ ᵥ* P = Ψ) ∧
      (∃ lam₂ ∈ Set.Ico (0 : ℝ) r, ∃ C > 0, ∀ x : ℕ,
        ‖M ^ x - (r : ℂ) ^ x • P‖ ≤ C * lam₂ ^ x) ∧
      Tendsto (fun x : ℕ ↦ (((r : ℂ)⁻¹ • M) ^ x)) atTop (𝓝 P) := by
  set R := M - (r : ℂ) • P
  have hsrad : spectralRadius ℂ R < ENNReal.ofReal r :=
    (det_kronecker_sub_sq_ne_zero_iff_spectralRadius_lt hr hP_idem hP_herm hMP hnorm).mp hdet
  have hright := peripheral_mulVec_of_srad_lt hr hP_idem hMP hPM hsrad
  have hleft : ∀ (μ : ℂ) (Ψ : N → ℂ), Ψ ≠ 0 → Ψ ᵥ* M = μ • Ψ → r ≤ ‖μ‖ →
      μ = (r : ℂ) ∧ Ψ ᵥ* P = Ψ := by
    have hMP_H : Mᴴ * P = (r : ℂ) • P := by
      simpa [hP_herm, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, RCLike.star_def] using
        congr_arg Matrix.conjTranspose hPM
    have hPM_H : P * Mᴴ = (r : ℂ) • P := by
      simpa [hP_herm, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, RCLike.star_def] using
        congr_arg Matrix.conjTranspose hMP
    have hdetH : ((Mᴴ - (r : ℂ) • P) ⊗ₖ (Mᴴ - (r : ℂ) • P).map star -
        ((r ^ 2 : ℝ) : ℂ) • 1).det ≠ 0 := by
      have heq : (Mᴴ - (r : ℂ) • P) ⊗ₖ (Mᴴ - (r : ℂ) • P).map star - ((r ^ 2 : ℝ) : ℂ) • 1 =
          (R ⊗ₖ R.map star - ((r ^ 2 : ℝ) : ℂ) • 1)ᴴ := by
        have hRH : Rᴴ = Mᴴ - (r : ℂ) • P := by simp [R, hP_herm, Matrix.conjTranspose_smul]
        have hRmap : (Rᴴ).map star = (R.map star)ᴴ := by ext i j; simp
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_kronecker, ← hRH, hRmap,
          Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
        congr 1; simp [RCLike.star_def]
      rwa [heq, Matrix.det_conjTranspose, star_ne_zero]
    have hsradH := (det_kronecker_sub_sq_ne_zero_iff_spectralRadius_lt hr hP_idem hP_herm hMP_H
      (by simpa [Matrix.l2_opNorm_conjTranspose] using hnorm)).mp hdetH
    intro μ Ψ hΨ hΨM hμ
    have hMH : Mᴴ *ᵥ star Ψ = star μ • star Ψ := by
      have hst := congr_arg star hΨM; rwa [Matrix.star_vecMul, star_smul] at hst
    obtain ⟨hstar_μ, hPstar⟩ := peripheral_mulVec_of_srad_lt hr hP_idem hMP_H hPM_H hsradH
      (star μ) (star Ψ) (star_ne_zero.mpr hΨ) hMH (by simpa using hμ)
    have hstP := congr_arg star hPstar
    rw [Matrix.star_mulVec, hP_herm, star_star] at hstP
    exact ⟨by simpa using congr_arg star hstar_μ, hstP⟩
  rw [spectrum.spectralRadius_eq_gelfandRadius R] at hsrad
  have hg_lt : gelfandRadius R < r := (ENNReal.ofReal_lt_ofReal_iff hr).mp hsrad
  set lam₂ : ℝ := (gelfandRadius R + r) / 2
  have hlam₂_nn : 0 ≤ lam₂ := div_nonneg (add_nonneg (gelfandRadius_nonneg R) hr.le) (by norm_num)
  have hlam₂_lt : lam₂ < r := by dsimp [lam₂]; linarith
  obtain ⟨C₀, hC₀_pos, hR_pow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt R
    (show gelfandRadius R < lam₂ by dsimp [lam₂]; linarith)
  set C : ℝ := max C₀ ‖(1 : Matrix N N ℂ) - P‖
  have hC_pos : 0 < C := hC₀_pos.trans_le (le_max_left _ _)
  have hbound : ∀ x : ℕ, ‖M ^ x - (r : ℂ) ^ x • P‖ ≤ C * lam₂ ^ x := by
    rintro (_ | k)
    · simp only [pow_zero, one_smul, mul_one]; exact le_max_right C₀ _
    · rw [pow_eq_smul_proj_add_deflated_pow hP_idem hMP hPM (Nat.succ_pos k), add_sub_cancel_left]
      exact (hR_pow (k + 1)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hlam₂_nn _))
  refine ⟨by rw [spectrum.spectralRadius_eq_gelfandRadius]; exact hsrad,
    fun μ hμ ↦ spectrum_empty_of_spectralRadius_lt
      (by rw [spectrum.spectralRadius_eq_gelfandRadius]; exact hsrad) hμ,
    hright, hleft, ⟨lam₂, ⟨hlam₂_nn, hlam₂_lt⟩, C, hC_pos, hbound⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun x : ℕ ↦ C * (lam₂ / r) ^ x) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hlam₂_nn hr.le) ((div_lt_one hr).mpr hlam₂_lt)).const_mul C
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
  refine Filter.eventually_atTop.mpr ⟨1, fun x _ ↦ ?_⟩
  have hsmul_sub : (((r : ℂ)⁻¹ • M) ^ x) - P = ((r : ℂ)⁻¹ ^ x) • (M ^ x - (r : ℂ) ^ x • P) := by
    rw [smul_pow, smul_sub, smul_smul, ← mul_pow,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_pow, one_smul]
  rw [hsmul_sub, norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
  calc r⁻¹ ^ x * ‖M ^ x - (r : ℂ) ^ x • P‖
      ≤ r⁻¹ ^ x * (C * lam₂ ^ x) :=
        mul_le_mul_of_nonneg_left (hbound x) (pow_nonneg (inv_nonneg.mpr hr.le) x)
    _ = C * (lam₂ / r) ^ x := by rw [div_eq_mul_inv, mul_pow]; ring

/-! ### 2. Coordinatewise Real-Analytic Determinant Nullity Infrastructure -/

/-- Coordinatewise real-analytic matrix family on `Fin L → ℝ`, exposed within this paper's
transfer-matrix modules. -/
def isCoordAnalyticMat {L : ℕ} {J : Type*} (Φ : (Fin L → ℝ) → Matrix J J ℂ) : Prop :=
  ∀ (x : Fin L → ℝ) (k : Fin L) (p q : J),
    AnalyticOnNhd ℝ (fun t : ℝ ↦ (Φ (Function.update x k t) p q).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t : ℝ ↦ (Φ (Function.update x k t) p q).im) Set.univ

theorem isCoordAnalyticMat_def {L : ℕ} {J : Type*} (Φ : (Fin L → ℝ) → Matrix J J ℂ) :
    isCoordAnalyticMat Φ = ∀ (x : Fin L → ℝ) (k : Fin L) (p q : J),
      AnalyticOnNhd ℝ (fun t : ℝ ↦ (Φ (Function.update x k t) p q).re) Set.univ ∧
        AnalyticOnNhd ℝ (fun t : ℝ ↦ (Φ (Function.update x k t) p q).im) Set.univ := by rfl

private lemma analyticOnNhd_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, AnalyticOnNhd ℝ (f i) Set.univ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ ∑ i ∈ s, f i t) Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).fun_add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma analyticOnNhd_complex_mul {f g : ℝ → ℂ}
    (hf : AnalyticOnNhd ℝ (fun t ↦ (f t).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t ↦ (f t).im) Set.univ)
    (hg : AnalyticOnNhd ℝ (fun t ↦ (g t).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t ↦ (g t).im) Set.univ) :
    AnalyticOnNhd ℝ (fun t ↦ (f t * g t).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t ↦ (f t * g t).im) Set.univ :=
  ⟨by simpa [Complex.mul_re] using (hf.1.mul hg.1).fun_sub (hf.2.mul hg.2),
   by simpa [Complex.mul_im] using (hf.1.mul hg.2).fun_add (hf.2.mul hg.1)⟩

private lemma analyticOnNhd_finset_prod_complex {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, AnalyticOnNhd ℝ (fun t ↦ (f i t).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t ↦ (f i t).im) Set.univ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ (∏ i ∈ s, f i t).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t ↦ (∏ i ∈ s, f i t).im) Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨analyticOnNhd_const, analyticOnNhd_const⟩
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact analyticOnNhd_complex_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Constant matrix families are coordinatewise real-analytic. -/
theorem isCoordAnalyticMat_const {L : ℕ} {J : Type*} (C : Matrix J J ℂ) :
    isCoordAnalyticMat (fun _ : Fin L → ℝ ↦ C) := by
  rw [isCoordAnalyticMat_def]; exact fun _ _ _ _ ↦ ⟨analyticOnNhd_const, analyticOnNhd_const⟩

/-- Difference of coordinatewise real-analytic matrix families is coordinatewise real-analytic. -/
theorem isCoordAnalyticMat_sub {L : ℕ} {J : Type*}
    {Φ₁ Φ₂ : (Fin L → ℝ) → Matrix J J ℂ}
    (h₁ : isCoordAnalyticMat Φ₁) (h₂ : isCoordAnalyticMat Φ₂) :
    isCoordAnalyticMat (fun x ↦ Φ₁ x - Φ₂ x) := by
  rw [isCoordAnalyticMat_def] at h₁ h₂ ⊢
  exact fun x k p q ↦
    ⟨by simpa using (h₁ x k p q).1.fun_sub (h₂ x k p q).1,
     by simpa using (h₁ x k p q).2.fun_sub (h₂ x k p q).2⟩

/-- Product of coordinatewise real-analytic matrix families is coordinatewise real-analytic. -/
theorem isCoordAnalyticMat_mul {L : ℕ} {J : Type*} [Fintype J]
    {Φ₁ Φ₂ : (Fin L → ℝ) → Matrix J J ℂ}
    (h₁ : isCoordAnalyticMat Φ₁) (h₂ : isCoordAnalyticMat Φ₂) :
    isCoordAnalyticMat (fun x ↦ Φ₁ x * Φ₂ x) := by
  rw [isCoordAnalyticMat_def] at h₁ h₂ ⊢
  exact fun x k p q ↦
    ⟨by simp_rw [Matrix.mul_apply, Complex.re_sum]
        exact analyticOnNhd_finset_sum_real Finset.univ fun r _ ↦
          (analyticOnNhd_complex_mul (h₁ x k p r) (h₂ x k r q)).1,
     by simp_rw [Matrix.mul_apply, Complex.im_sum]
        exact analyticOnNhd_finset_sum_real Finset.univ fun r _ ↦
          (analyticOnNhd_complex_mul (h₁ x k p r) (h₂ x k r q)).2⟩

/-- Entrywise conjugation preserves coordinatewise real-analyticity. -/
theorem isCoordAnalyticMat_map_star {L : ℕ} {J : Type*}
    {Φ : (Fin L → ℝ) → Matrix J J ℂ} (hΦ : isCoordAnalyticMat Φ) :
    isCoordAnalyticMat (fun x ↦ (Φ x).map star) := by
  rw [isCoordAnalyticMat_def] at hΦ ⊢
  exact fun x k p q ↦
    ⟨by simpa [Matrix.map_apply] using (hΦ x k p q).1,
     by simpa [Matrix.map_apply] using (hΦ x k p q).2.fun_neg⟩

/-- Kronecker product of coordinatewise real-analytic matrix families is coordinatewise
real-analytic. -/
theorem isCoordAnalyticMat_kronecker {L : ℕ} {J₁ J₂ : Type*}
    {Φ₁ : (Fin L → ℝ) → Matrix J₁ J₁ ℂ} {Φ₂ : (Fin L → ℝ) → Matrix J₂ J₂ ℂ}
    (h₁ : isCoordAnalyticMat Φ₁) (h₂ : isCoordAnalyticMat Φ₂) :
    isCoordAnalyticMat (fun x ↦ Φ₁ x ⊗ₖ Φ₂ x) := by
  rw [isCoordAnalyticMat_def] at h₁ h₂ ⊢
  exact fun x k p q ↦ by
    simpa [Matrix.kroneckerMap_apply] using
      analyticOnNhd_complex_mul (h₁ x k p.1 q.1) (h₂ x k p.2 q.2)

/-- Pulling back a coordinatewise real-analytic matrix family along an injective coordinate map
preserves coordinatewise real-analyticity. -/
theorem isCoordAnalyticMat_comp_injective {L M : ℕ} {J : Type*}
    {Φ : (Fin M → ℝ) → Matrix J J ℂ} (hΦ : isCoordAnalyticMat Φ)
    {σ : Fin M → Fin L} (hσ : Function.Injective σ) :
    isCoordAnalyticMat (fun x : Fin L → ℝ ↦ Φ (x ∘ σ)) := by
  rw [isCoordAnalyticMat_def] at hΦ ⊢
  intro x k p q
  by_cases hk : ∃ k₀ : Fin M, σ k₀ = k
  · rcases hk with ⟨k₀, rfl⟩
    have hupd : ∀ t : ℝ, Function.update x (σ k₀) t ∘ σ = Function.update (x ∘ σ) k₀ t :=
      fun t ↦ by
        ext j; by_cases hj : j = k₀
        · subst hj; simp
        · simp [Function.update, hj, hσ.ne hj]
    simpa [hupd] using hΦ (x ∘ σ) k₀ p q
  · simp_rw [show ∀ t : ℝ, Function.update x k t ∘ σ = x ∘ σ from fun t ↦ by
      ext j; simp [Function.update, show σ j ≠ k from fun h ↦ hk ⟨j, h⟩]]
    exact ⟨analyticOnNhd_const, analyticOnNhd_const⟩

/-- Left transfer matrix of a coordinatewise real-analytic family of local gates is
coordinatewise real-analytic. -/
theorem isCoordAnalyticMat_leftTransferMatrix {L d : ℕ}
    {U : (Fin L → ℝ) → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : isCoordAnalyticMat U) (z : ℕ) :
    isCoordAnalyticMat (fun x ↦ leftTransferMatrix (U x) z) := by
  rw [isCoordAnalyticMat_def] at hU ⊢
  intro x k σ τ
  have hterm : ∀ w : Fin (z + 1) → FoldedSite d,
      AnalyticOnNhd ℝ (fun t ↦ ((bulletVec d (w 0) *
        (∏ a : Fin z, foldedGate (U (Function.update x k t))
          (σ a, w a.castSucc) (w a.succ, τ a)) *
        bulletVec d (w (Fin.last z)))).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t ↦ ((bulletVec d (w 0) *
        (∏ a : Fin z, foldedGate (U (Function.update x k t))
          (σ a, w a.castSucc) (w a.succ, τ a)) *
        bulletVec d (w (Fin.last z)))).im) Set.univ := fun w ↦ by
    refine analyticOnNhd_complex_mul (analyticOnNhd_complex_mul
      ⟨analyticOnNhd_const, analyticOnNhd_const⟩ ?_) ⟨analyticOnNhd_const, analyticOnNhd_const⟩
    refine analyticOnNhd_finset_prod_complex Finset.univ fun a _ ↦ ?_
    simp only [foldedGate_apply]
    refine analyticOnNhd_complex_mul
      (hU x k ((σ a).1, (w a.castSucc).1) ((w a.succ).1, (τ a).1)) ?_
    rcases hU x k ((σ a).2, (w a.castSucc).2) ((w a.succ).2, (τ a).2) with ⟨hre, him⟩
    exact ⟨by simpa using hre, by simpa using him.fun_neg⟩
  exact ⟨by simp only [leftTransferMatrix_apply, Complex.re_sum]
            exact analyticOnNhd_finset_sum_real Finset.univ fun w _ ↦ (hterm w).1,
         by simp only [leftTransferMatrix_apply, Complex.im_sum]
            exact analyticOnNhd_finset_sum_real Finset.univ fun w _ ↦ (hterm w).2⟩

/-- Right transfer matrix of a coordinatewise real-analytic family of local gates is
coordinatewise real-analytic. -/
theorem isCoordAnalyticMat_rightTransferMatrix {L d : ℕ}
    {U : (Fin L → ℝ) → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : isCoordAnalyticMat U) (z : ℕ) :
    isCoordAnalyticMat (fun x ↦ rightTransferMatrix (U x) z) := by
  simp_rw [rightTransferMatrix_def]
  exact isCoordAnalyticMat_leftTransferMatrix
    (isCoordAnalyticMat_mul
      (isCoordAnalyticMat_mul (isCoordAnalyticMat_const (swapGate d)) hU)
      (isCoordAnalyticMat_const (swapGate d))) z

/-- Squared determinant norm of a coordinatewise real-analytic matrix family is coordinatewise
real-analytic. -/
theorem analyticOnNhd_normSq_det {L : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {Φ : (Fin L → ℝ) → Matrix J J ℂ} (hΦ : isCoordAnalyticMat Φ) (x : Fin L → ℝ) (k : Fin L) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ Complex.normSq (Φ (Function.update x k t)).det) Set.univ := by
  rw [isCoordAnalyticMat_def] at hΦ
  have hterm : ∀ σ : Equiv.Perm J,
      AnalyticOnNhd ℝ (fun t : ℝ ↦ ((Equiv.Perm.sign σ : ℂ) *
        ∏ i : J, Φ (Function.update x k t) (σ i) i).re) Set.univ ∧
      AnalyticOnNhd ℝ (fun t : ℝ ↦ ((Equiv.Perm.sign σ : ℂ) *
        ∏ i : J, Φ (Function.update x k t) (σ i) i).im) Set.univ := fun σ ↦
    analyticOnNhd_complex_mul ⟨analyticOnNhd_const, analyticOnNhd_const⟩
      (analyticOnNhd_finset_prod_complex Finset.univ fun i _ ↦ hΦ x k (σ i) i)
  have hre : AnalyticOnNhd ℝ (fun t : ℝ ↦ (Φ (Function.update x k t)).det.re) Set.univ := by
    simp_rw [Matrix.det_apply', Complex.re_sum]
    exact analyticOnNhd_finset_sum_real Finset.univ fun σ _ ↦ (hterm σ).1
  have him : AnalyticOnNhd ℝ (fun t : ℝ ↦ (Φ (Function.update x k t)).det.im) Set.univ := by
    simp_rw [Matrix.det_apply', Complex.im_sum]
    exact analyticOnNhd_finset_sum_real Finset.univ fun σ _ ↦ (hterm σ).2
  rw [show (fun t : ℝ ↦ Complex.normSq (Φ (Function.update x k t)).det) =
      fun t ↦ (Φ (Function.update x k t)).det.re * (Φ (Function.update x k t)).det.re +
        (Φ (Function.update x k t)).det.im * (Φ (Function.update x k t)).det.im by
    ext t; simp [Complex.normSq_apply]]
  exact (hre.mul hre).fun_add (him.mul him)

/-- Entrywise continuity of `leftTransferMatrix` along a continuous family of local gates. -/
theorem continuous_leftTransferMatrix_of_continuous {X : Type*} {d : ℕ}
    [TopologicalSpace X] {U : X → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : ∀ p q, Continuous (fun x ↦ U x p q)) (z : ℕ) (σ τ : Fin z → FoldedSite d) :
    Continuous (fun x ↦ leftTransferMatrix (U x) z σ τ) := by
  simp only [leftTransferMatrix_apply]
  refine continuous_finsetSum Finset.univ fun w _ ↦
    (continuous_const.mul (continuous_finsetProd Finset.univ fun a _ ↦ ?_)).mul continuous_const
  simp only [foldedGate_apply]
  exact (hU ((σ a).1, (w a.castSucc).1) ((w a.succ).1, (τ a).1)).mul
    (continuous_star.comp (hU ((σ a).2, (w a.castSucc).2) ((w a.succ).2, (τ a).2)))

/-- Entrywise continuity of `rightTransferMatrix` along a continuous family of local gates. -/
theorem continuous_rightTransferMatrix_of_continuous {X : Type*} {d : ℕ}
    [TopologicalSpace X] {U : X → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : ∀ p q, Continuous (fun x ↦ U x p q)) (z : ℕ) (σ τ : Fin z → FoldedSite d) :
    Continuous (fun x ↦ rightTransferMatrix (U x) z σ τ) := by
  simp_rw [rightTransferMatrix_def]
  refine continuous_leftTransferMatrix_of_continuous (fun p q ↦ ?_) z σ τ
  simp_rw [Matrix.mul_apply, Fintype.sum_prod_type]
  exact continuous_finsetSum Finset.univ fun r₁ _ ↦ continuous_finsetSum Finset.univ fun r₂ _ ↦
    (continuous_finsetSum Finset.univ fun s₁ _ ↦ continuous_finsetSum Finset.univ fun s₂ _ ↦
      continuous_const.mul (hU (s₁, s₂) (r₁, r₂))).mul continuous_const

/-- Continuity of `Complex.normSq (det (R x ⊗ (R x)* - c • 1))` for an entrywise continuous
matrix family `R`. -/
theorem continuous_normSq_det_kronecker_sub {X J : Type*} [TopologicalSpace X]
    [Fintype J] [DecidableEq J] {R : X → Matrix J J ℂ}
    (hR : ∀ i j : J, Continuous (fun x ↦ R x i j)) (c : ℂ) :
    Continuous (fun x : X ↦ Complex.normSq ((R x ⊗ₖ (R x).map star - c • 1).det)) := by
  refine Complex.continuous_normSq.comp ?_
  rw [show (fun x : X ↦ (R x ⊗ₖ (R x).map star - c • 1).det) = fun x ↦
      ∑ σ : Equiv.Perm (J × J), (Equiv.Perm.sign σ : ℂ) *
        ∏ p : J × J, (R x ⊗ₖ (R x).map star - c • 1) (σ p) p by ext x; simp [Matrix.det_apply']]
  refine continuous_finsetSum Finset.univ fun σ _ ↦
    continuous_const.mul (continuous_finsetProd Finset.univ fun p _ ↦ ?_)
  simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul]
  exact ((hR (σ p).1 p.1).mul (continuous_star.comp (hR (σ p).2 p.2))).sub continuous_const

/-- Right-multiplication measure preservation on `DUParams 2` with `genericDUMeasure 2`. -/
theorem measurePreserving_mul_right_genericDUMeasure (h : DUParams 2) :
    MeasureTheory.MeasurePreserving (· * h) (genericDUMeasure 2) (genericDUMeasure 2) := by
  have : SecondCountableTopology (Matrix.unitaryGroup (Fin 2) ℂ) :=
    TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val
  have hhaar : ∀ g : Matrix.unitaryGroup (Fin 2) ℂ,
      MeasureTheory.MeasurePreserving (· * g)
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ))
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ)) := fun g ↦
    ⟨(continuous_id.mul continuous_const).measurable,
      MeasureTheory.map_mul_right_eq_self (TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ)) g⟩
  rw [genericDUMeasure_def]
  exact (hhaar h.1).prod (MeasureTheory.measurePreserving_pi _ _ fun j ↦ hhaar (h.2 j))

/-- Entrywise continuity of matrix evaluation on `Matrix.unitaryGroup (Fin d) ℂ`. -/
theorem continuous_unitaryGroup_entry {d : ℕ} (i j : Fin d) :
    Continuous (fun v : Matrix.unitaryGroup (Fin d) ℂ ↦ (v : Matrix (Fin d) (Fin d) ℂ) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

/-- Entrywise continuity of `leftDUGate` on `DUParams 2`. -/
theorem continuous_leftDUGate_entry (p q : Fin 2 × Fin 2) :
    Continuous (fun g : DUParams 2 ↦ leftDUGate g p q) := by
  simp only [leftDUGate_apply]
  exact ((continuous_unitaryGroup_entry p.2 q.1).comp
      ((continuous_apply p.1).comp continuous_snd)).mul
    ((continuous_unitaryGroup_entry p.1 q.2).comp continuous_fst)

/-- Surjective continuous coordinatewise real-analytic parameterization of `DUParams 2` whose
left-translated `leftDUGate` family is coordinatewise real-analytic. -/
theorem exists_surjective_coordAnalytic_duParams :
    ∃ (L : ℕ) (Ψ : (Fin L → ℝ) → DUParams 2), Function.Surjective Ψ ∧ Continuous Ψ ∧
      ∀ g : DUParams 2, isCoordAnalyticMat (fun x ↦ leftDUGate (g * Ψ x)) := by
  obtain ⟨N, Φ, hsurj, hcont, hana⟩ := Matrix.UnitaryGroup.exists_surjective_coordAnalytic 2
  have hΦ_ana : isCoordAnalyticMat (fun x ↦ (Φ x : Matrix (Fin 2) (Fin 2) ℂ)) := hana
  let e : Fin 3 × Fin N ≃ Fin (3 * N) := finProdFinEquiv
  let Ψ : (Fin (3 * N) → ℝ) → DUParams 2 := fun x ↦
    (Φ (fun r ↦ x (e (0, r))), fun j ↦ Φ (fun r ↦ x (e (j.succ, r))))
  refine ⟨3 * N, Ψ, ?_, ?_, ?_⟩
  · rintro ⟨v, u⟩
    obtain ⟨yv, hyv⟩ := hsurj v; obtain ⟨yu0, hyu0⟩ := hsurj (u 0)
    obtain ⟨yu1, hyu1⟩ := hsurj (u 1)
    let f : Fin 3 → Fin N → ℝ := ![yv, yu0, yu1]
    refine ⟨fun k ↦ f (e.symm k).1 (e.symm k).2, Prod.ext (by simp [Ψ, f, hyv])
      (funext fun j ↦ by fin_cases j <;> simp [Ψ, f, hyu0, hyu1])⟩
  · exact (hcont.comp (continuous_pi fun r ↦ continuous_apply _)).prodMk
      (continuous_pi fun j ↦ hcont.comp (continuous_pi fun r ↦ continuous_apply _))
  · intro g
    have hcomp_v : isCoordAnalyticMat
        (fun y : Fin (3 * N) → ℝ ↦ ((g * Ψ y).1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
      isCoordAnalyticMat_mul (isCoordAnalyticMat_const _)
        (isCoordAnalyticMat_comp_injective hΦ_ana
          fun _ _ h ↦ ((Prod.mk.injEq ..).mp (e.injective h)).2)
    have hcomp_u : ∀ j : Fin 2, isCoordAnalyticMat
        (fun y : Fin (3 * N) → ℝ ↦ ((g * Ψ y).2 j : Matrix (Fin 2) (Fin 2) ℂ)) := fun j ↦
      isCoordAnalyticMat_mul (isCoordAnalyticMat_const _)
        (isCoordAnalyticMat_comp_injective hΦ_ana
          fun _ _ h ↦ ((Prod.mk.injEq ..).mp (e.injective h)).2)
    rw [isCoordAnalyticMat_def] at hcomp_v ⊢
    simp_rw [isCoordAnalyticMat_def] at hcomp_u
    intro x k r s
    simp only [leftDUGate_apply]
    exact analyticOnNhd_complex_mul (hcomp_u r.1 x k r.2 s.1) (hcomp_v x k r.1 s.2)

/-! ### 3. Generic Qubit ($d = 2$) Right-Transfer-Matrix Spectral Gap -/

/-- Normalized rank-1 orthogonal projector
$P_{\circ, z} = |\circ^{\otimes z}\rangle\langle \circ^{\otimes z}| / d^z$ onto the maximal
trace state in `Fin z → FoldedSite d`. -/
noncomputable def bulletProj (d z : ℕ) :
    Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ :=
  let u₀ : (Fin z → FoldedSite d) → ℂ :=
    ((((Real.sqrt d : ℝ) ^ z : ℝ) : ℂ)⁻¹) • bulletTensorVec d z
  Matrix.vecMulVec u₀ (star u₀)

theorem bulletProj_def (d z : ℕ) : bulletProj d z =
    let u₀ : (Fin z → FoldedSite d) → ℂ :=
      ((((Real.sqrt d : ℝ) ^ z : ℝ) : ℂ)⁻¹) • bulletTensorVec d z
    Matrix.vecMulVec u₀ (star u₀) := by rfl

@[simp] theorem bulletProj_apply (d z : ℕ) (σ τ : Fin z → FoldedSite d) :
    bulletProj d z σ τ =
      ((((Real.sqrt d : ℝ) ^ z : ℝ) : ℂ)⁻¹ * ((((Real.sqrt d : ℝ) ^ z : ℝ) : ℂ)⁻¹)) *
        (bulletTensorVec d z σ * bulletTensorVec d z τ) := by
  simp only [bulletProj_def, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
    star_mul', RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  have hbt : (starRingEnd ℂ) (bulletTensorVec d z τ) = bulletTensorVec d z τ := by simp
  rw [hbt]; ring

private lemma bulletVecNorm_dotProduct (d z : ℕ) (hd : 1 ≤ d) :
    let u₀ : (Fin z → FoldedSite d) → ℂ :=
      ((((Real.sqrt d : ℝ) ^ z : ℝ) : ℂ)⁻¹) • bulletTensorVec d z
    star u₀ ⬝ᵥ u₀ = 1 := by
  dsimp only
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : (((Real.sqrt d : ℝ) ^ z : ℝ) ^ 2 : ℝ) = (d : ℝ) ^ z := by
    rw [← pow_mul, mul_comm z 2, pow_mul, Real.sq_sqrt hd_pos.le]
  set s : ℂ := ((((Real.sqrt d : ℝ) ^ z : ℝ) : ℂ)⁻¹)
  have hss : star s * s = (((d : ℂ) ^ z)⁻¹) := by
    simp only [s, map_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← mul_inv, ← sq, ← Complex.ofReal_pow, hsq, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [star_smul, dotProduct_smul, smul_dotProduct, star_bulletTensorVec,
    dotProduct_bulletTensorVec_self, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm s (star s),
    hss, inv_mul_cancel₀ (pow_ne_zero z (Nat.cast_ne_zero.mpr (by omega)))]

/-- `bulletProj d z` is Hermitian. -/
@[simp] theorem bulletProj_conjTranspose (d z : ℕ) : (bulletProj d z)ᴴ = bulletProj d z := by
  rw [bulletProj_def]; exact Matrix.vecMulVec_star_conjTranspose _

/-- For `1 ≤ d`, `bulletProj d z` is idempotent. -/
@[simp] theorem bulletProj_mul_self {d : ℕ} (hd : 1 ≤ d) (z : ℕ) :
    bulletProj d z * bulletProj d z = bulletProj d z := by
  rw [bulletProj_def]; exact Matrix.vecMulVec_star_mul_self (bulletVecNorm_dotProduct d z hd)

/-- For any unitary gate `U`, `leftTransferMatrix U z * bulletProj d z = d • bulletProj d z`. -/
theorem leftTransferMatrix_mul_bulletProj {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ) :
    leftTransferMatrix U z * bulletProj d z = (d : ℂ) • bulletProj d z := by
  rw [bulletProj_def, Matrix.mul_vecMulVec, Matrix.mulVec_smul,
    leftTransferMatrix_mulVec_bulletTensorVec hU z, smul_comm, Matrix.smul_vecMulVec]

/-- For any unitary gate `U`, `bulletProj d z * leftTransferMatrix U z = d • bulletProj d z`. -/
theorem bulletProj_mul_leftTransferMatrix {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ) :
    bulletProj d z * leftTransferMatrix U z = (d : ℂ) • bulletProj d z := by
  rw [bulletProj_def, Matrix.vecMulVec_mul]
  set s : ℂ := ((((Real.sqrt d : ℝ) ^ z : ℝ) : ℂ)⁻¹)
  set u₀ : (Fin z → FoldedSite d) → ℂ := s • bulletTensorVec d z
  have hstar_u₀ : star u₀ = u₀ := by ext σ; simp [u₀, s, Pi.star_apply, RCLike.star_def]
  have hmul : (leftTransferMatrix U z)ᴴ *ᵥ u₀ = (d : ℂ) • u₀ := by
    dsimp only [u₀]
    rw [Matrix.mulVec_smul,
      conjTranspose_leftTransferMatrix_mulVec_bulletTensorVec hU z, smul_comm]
  have hrow : star u₀ ᵥ* leftTransferMatrix U z = (d : ℂ) • star u₀ := by
    have hst := congr_arg star hmul
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, star_smul] at hst
    simpa [hstar_u₀, show star s = s by simp [s], RCLike.star_def] using hst
  rw [hrow, Matrix.vecMulVec_smul]

/-- For any unitary gate `U`, `rightTransferMatrix U z * bulletProj d z = d • bulletProj d z`. -/
theorem rightTransferMatrix_mul_bulletProj {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ) :
    rightTransferMatrix U z * bulletProj d z = (d : ℂ) • bulletProj d z :=
  rightTransferMatrix_def U z ▸ leftTransferMatrix_mul_bulletProj
    (mul_mem (mul_mem (swapGate_mem_unitaryGroup d) hU) (swapGate_mem_unitaryGroup d)) z

/-- For any unitary gate `U`, `bulletProj d z * rightTransferMatrix U z = d • bulletProj d z`. -/
theorem bulletProj_mul_rightTransferMatrix {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ) :
    bulletProj d z * rightTransferMatrix U z = (d : ℂ) • bulletProj d z :=
  rightTransferMatrix_def U z ▸ bulletProj_mul_leftTransferMatrix
    (mul_mem (mul_mem (swapGate_mem_unitaryGroup d) hU) (swapGate_mem_unitaryGroup d)) z

private lemma list_ofFn_freeGroup_of_inj {ι : Type*} {z : ℕ} {f g : Fin z → ι}
    (h : (List.ofFn fun a : Fin z ↦ FreeGroup.of (f a)).prod =
      (List.ofFn fun a : Fin z ↦ FreeGroup.of (g a)).prod) : f = g := by
  classical
  have hmk : ∀ (n : ℕ) (k : Fin n → ι),
      (List.ofFn fun a : Fin n ↦ FreeGroup.of (k a)).prod =
        FreeGroup.mk (List.ofFn fun a : Fin n ↦ (k a, true)) := fun n ↦ by
    induction n with
    | zero => intro _; simp [FreeGroup.one_eq_mk]
    | succ n ih => intro k; rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ k i.succ),
        FreeGroup.of, List.ofFn_succ, ← List.singleton_append, FreeGroup.mul_mk]; rfl
  have hred : ∀ (n : ℕ) (k : Fin n → ι),
      FreeGroup.reduce (List.ofFn fun a : Fin n ↦ (k a, true)) =
        List.ofFn fun a : Fin n ↦ (k a, true) := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ n ih => intro k; rw [List.ofFn_succ, FreeGroup.reduce.cons, ih (fun i ↦ k i.succ)]
                   cases n with | zero => simp | succ n => simp [List.ofFn_succ]
  have hw := congr_arg FreeGroup.toWord h
  rw [hmk z f, hmk z g, FreeGroup.toWord_mk, FreeGroup.toWord_mk, hred z f, hred z g] at hw
  have hmap : List.map (fun x ↦ (x, true)) (List.ofFn f) =
      List.map (fun x ↦ (x, true)) (List.ofFn g) := by
    rw [List.map_ofFn, List.map_ofFn]; exact hw
  exact List.ofFn_inj.mp (List.map_injective_iff.mpr (fun a b hab ↦ (Prod.mk.inj hab).1) hmap)

private lemma diag_one_exp_mem_unitaryGroup (z : ℂ) (hz : ‖z‖ = 1) :
    Matrix.diagonal ![1, z] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  have hzz : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  ext i j; fin_cases i <;> fin_cases j <;> simp [hzz]

private lemma rightDUGate_diag_refl (v W : Matrix.unitaryGroup (Fin 2) ℂ) (z₀ z₁ : ℂ)
    (hz₀ : ‖z₀‖ = 1) (hz₁ : ‖z₁‖ = 1)
    (u : Fin 2 → Matrix.unitaryGroup (Fin 2) ℂ)
    (hu0 : (u 0 : Matrix (Fin 2) (Fin 2) ℂ) = (W : Matrix (Fin 2) (Fin 2) ℂ))
    (hu1 : (u 1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (W : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![z₀, z₁]) :
    let p' : DUParams 2 :=
      (1, ![⟨Matrix.diagonal ![1, z₀] * (v : Matrix (Fin 2) (Fin 2) ℂ),
          mul_mem (diag_one_exp_mem_unitaryGroup z₀ hz₀) v.2⟩,
        ⟨Matrix.diagonal ![1, z₁] * (v : Matrix (Fin 2) (Fin 2) ℂ),
          mul_mem (diag_one_exp_mem_unitaryGroup z₁ hz₁) v.2⟩])
    swapGate 2 * leftDUGate (v, u) * swapGate 2 =
      ((W : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1) * leftDUGate p' := by
  intro p'; rw [← rightDUGate_def]; ext ⟨a, b⟩ ⟨c, e⟩
  rw [rightDUGate_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hrhs : (∑ k : Fin 2, ∑ r : Fin 2,
      ((W : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (a, b) (k, r) *
        leftDUGate p' (k, r) (c, e)) =
      ∑ k : Fin 2, (W : Matrix (Fin 2) (Fin 2) ℂ) a k * leftDUGate p' (k, b) (c, e) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single b (fun r _ hr ↦ by simp [Matrix.kroneckerMap_apply, Ne.symm hr])
      (by simp)]
    simp [Matrix.kroneckerMap_apply]
  rw [hrhs]; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp [hu0, hu1, Matrix.mul_apply, Fin.sum_univ_two, leftDUGate_apply, Matrix.one_apply, p']
      <;> ring

private lemma hadamard2_entries_ne_zero : ∀ i j : Fin 2, hadamard2 i j ≠ 0 := fun i j ↦ by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 := by
    simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  fin_cases i <;> fin_cases j <;> simp [hadamard2_def, hs]

private noncomputable def qubitRightWitness : DUParams 2 :=
  let h := Matrix.UnitaryGroup.exists_diagonal_exp_lift_ne_smul_one
  let φ := h.choose
  let v_w := h.choose_spec.choose_spec.choose
  have hD_norm : ‖Complex.exp (-(φ * Complex.I))‖ = 1 := by
    rw [show -(φ * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-φ)
  (v_w, ![⟨hadamard2, hadamard2_mem_unitaryGroup⟩,
    ⟨hadamard2 * Matrix.diagonal ![1, Complex.exp (-(φ * Complex.I))],
      mul_mem hadamard2_mem_unitaryGroup (diag_one_exp_mem_unitaryGroup _ hD_norm)⟩])

private lemma conj_unitary_spectralRadius_eq {N : Type*} [Fintype N] [DecidableEq N]
    {K A B : Matrix N N ℂ} (hK : K ∈ Matrix.unitaryGroup N ℂ) (hconj : Kᴴ * A * K = B) :
    spectralRadius ℂ A = spectralRadius ℂ B := by
  have hKH : Kᴴ * K = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hK
  have hspec : spectrum ℂ A = spectrum ℂ B := by
    ext μ; simp only [spectrum.mem_iff]; rw [← hconj]
    have hcs : algebraMap ℂ _ μ - Kᴴ * A * K = Kᴴ * (algebraMap ℂ _ μ - A) * K := by
      calc algebraMap ℂ _ μ - Kᴴ * A * K
          = Kᴴ * (μ • (1 : Matrix N N ℂ)) * K - Kᴴ * A * K := by
            rw [Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, hKH]
            simp [Algebra.algebraMap_eq_smul_one]
        _ = Kᴴ * (algebraMap ℂ _ μ - A) * K := by
            rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_sub, Matrix.sub_mul]
    rw [hcs]
    have hKd : IsUnit K.det := Matrix.UnitaryGroup.det_isUnit ⟨K, hK⟩
    have hKHd : IsUnit (Kᴴ).det := by rw [Matrix.det_conjTranspose]; exact hKd.map (starRingEnd ℂ)
    constructor
    · intro hnot hu; apply hnot
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul] at hu
      exact (Matrix.isUnit_iff_isUnit_det _).mpr ((IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hu).1).2)
    · intro hnot hu; apply hnot
      rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢; rw [Matrix.det_mul, Matrix.det_mul]
      exact (hKHd.mul hu).mul hKd
  simp [spectralRadius_eq_of_unital, hspec]

private lemma spectralRadius_rightTransferMatrix_qubitWitness_lt (z : ℕ) :
    spectralRadius ℂ (rightTransferMatrix (leftDUGate qubitRightWitness) z -
      (2 : ℂ) • bulletProj 2 z) < ENNReal.ofReal 2 := by
  have hspec := Matrix.UnitaryGroup.exists_diagonal_exp_lift_ne_smul_one.choose_spec
  set φ := Matrix.UnitaryGroup.exists_diagonal_exp_lift_ne_smul_one.choose
  set d_w := hspec.choose; set v_w := hspec.choose_spec.choose
  have hdw_coe : (d_w : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (φ * Complex.I), 1] := hspec.choose_spec.choose_spec.1
  have hfree_mul : ∀ w : FreeGroup (Fin 2), w ≠ 1 → ¬∃ c : ℂ,
      ((FreeGroup.lift ![v_w, d_w * v_w] w : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = c • 1 := hspec.choose_spec.choose_spec.2.2.1
  let W : Matrix.unitaryGroup (Fin 2) ℂ := ⟨hadamard2, hadamard2_mem_unitaryGroup⟩
  let ζ : ℂ := Complex.exp (-(φ * Complex.I))
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, ζ]
  have hD_norm : ‖ζ‖ = 1 := by
    rw [show ζ = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) by simp [ζ]]
    exact Complex.norm_exp_ofReal_mul_I (-φ)
  have hD_eq : D = ζ • (d_w : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hdw_coe]; ext i j; fin_cases i <;> fin_cases j <;> simp [D, ζ, ← Complex.exp_add]
  have hrefl := rightDUGate_diag_refl v_w W 1 ζ (by simp) hD_norm qubitRightWitness.2 rfl rfl
  let p_eff : DUParams 2 := (W, ![v_w, ⟨D * (v_w : Matrix (Fin 2) (Fin 2) ℂ),
    mul_mem (diag_one_exp_mem_unitaryGroup ζ hD_norm) v_w.2⟩])
  let KW : Matrix (Fin z → FoldedSite 2) (Fin z → FoldedSite 2) ℂ :=
    Matrix.piKronecker fun _ : Fin z ↦ foldedSingle hadamard2
  have hKW_unit : KW ∈ Matrix.unitaryGroup (Fin z → FoldedSite 2) ℂ :=
    Matrix.piKronecker_mem_unitaryGroup fun _ ↦
      foldedSingle_mem_unitaryGroup hadamard2_mem_unitaryGroup
  have hKW_H : KWᴴ * KW = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hKW_unit
  have hKW_P : KWᴴ * bulletProj 2 z * KW = bulletProj 2 z := by
    set s : ℂ := ((((Real.sqrt (2 : ℕ) : ℝ) ^ z : ℝ) : ℂ)⁻¹)
    set u₀ : (Fin z → FoldedSite 2) → ℂ := s • bulletTensorVec 2 z
    have hstar_u₀ : star u₀ = u₀ := by ext σ; simp [u₀, s, Pi.star_apply, RCLike.star_def]
    have hfixH : KWᴴ *ᵥ bulletTensorVec 2 z = bulletTensorVec 2 z := by
      calc KWᴴ *ᵥ bulletTensorVec 2 z = (KWᴴ * KW) *ᵥ bulletTensorVec 2 z := by
            rw [← Matrix.mulVec_mulVec,
              piKronecker_foldedSingle_mulVec_bulletTensorVec hadamard2_mem_unitaryGroup z]
        _ = bulletTensorVec 2 z := by rw [hKW_H, Matrix.one_mulVec]
    have hrow : star u₀ ᵥ* KW = star u₀ := by
      have hst := congr_arg star (by rw [Matrix.mulVec_smul, hfixH] : KWᴴ *ᵥ u₀ = u₀)
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose] at hst
      simpa [hstar_u₀, show star s = s by simp [s], RCLike.star_def] using hst
    have hbu : bulletProj 2 z = Matrix.vecMulVec u₀ (star u₀) := bulletProj_def 2 z
    rw [hbu, Matrix.mul_assoc, Matrix.vecMulVec_mul, hrow, Matrix.mul_vecMulVec]
    change Matrix.vecMulVec (KWᴴ *ᵥ u₀) (star u₀) = _; rw [Matrix.mulVec_smul, hfixH]
  have hconj : KWᴴ * (rightTransferMatrix (leftDUGate qubitRightWitness) z -
      (2 : ℂ) • bulletProj 2 z) * KW =
      leftTransferMatrix (leftDUGate p_eff) z - (2 : ℂ) • bulletProj 2 z := by
    have hT : KWᴴ * rightTransferMatrix (leftDUGate qubitRightWitness) z * KW =
        leftTransferMatrix (leftDUGate p_eff) z := by
      have hrefl' : swapGate 2 * leftDUGate qubitRightWitness * swapGate 2 =
          (hadamard2 ⊗ₖ 1) * leftDUGate (1, p_eff.2) := by
        rw [show qubitRightWitness = (v_w, qubitRightWitness.2) by ext <;> rfl, hrefl]
        congr 1; ext ⟨a, b⟩ ⟨c, e⟩; simp only [leftDUGate_apply]
        have hD0 : ∀ b' c' : Fin 2, (Matrix.diagonal ![1, ζ] * (v_w : Matrix (Fin 2) (Fin 2) ℂ))
            b' c' = (D * (v_w : Matrix (Fin 2) (Fin 2) ℂ)) b' c' := fun _ _ ↦ rfl
        fin_cases a <;> fin_cases b <;> simp [p_eff, hD0]
      rw [rightTransferMatrix_def, hrefl', leftTransferMatrix_kronecker_one_mul,
        leftTransferMatrix_leftDUGate]
      have h1 : Matrix.piKronecker (fun _ : Fin z ↦
          foldedSingle ((1 : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
        simp [Matrix.piKronecker_one]
      rw [h1, Matrix.mul_one]
      change KWᴴ * (KW * bareLeftTransferMatrix p_eff.2 z) * KW = _
      rw [← Matrix.mul_assoc KWᴴ KW, hKW_H, one_mul, leftTransferMatrix_leftDUGate]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hKW_P, hT]
  have hfree : ∀ σ : Fin z → FoldedSite 2, (∃ a : Fin z, (σ a).1 ≠ (σ a).2) →
      ¬∃ c : ℂ, (List.ofFn fun a : Fin z ↦
        (p_eff.2 (σ a).1 : Matrix (Fin 2) (Fin 2) ℂ)).prod *
        ((List.ofFn fun a : Fin z ↦
          (p_eff.2 (σ a).2 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ = c • 1 := by
    intro σ ⟨a₀, ha₀⟩ ⟨c, hc⟩
    have hprod_eq : ∀ (n : ℕ) (f : Fin n → Fin 2), ∃ α : ℂ, α ≠ 0 ∧
        (List.ofFn fun a : Fin n ↦ (p_eff.2 (f a) : Matrix (Fin 2) (Fin 2) ℂ)).prod =
          α • ((FreeGroup.lift ![v_w, d_w * v_w]
            (List.ofFn fun a : Fin n ↦ FreeGroup.of (f a)).prod :
              Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      intro n; induction n with
      | zero => intro _; exact ⟨1, one_ne_zero, by simp⟩
      | succ n ih =>
        intro f; obtain ⟨α', hα', ih'⟩ := ih (fun i ↦ f i.succ)
        rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, map_mul,
          Submonoid.coe_mul, ih', Matrix.mul_smul]
        have h0 : ∃ β : ℂ, β ≠ 0 ∧ (p_eff.2 (f 0) : Matrix (Fin 2) (Fin 2) ℂ) =
            β • ((FreeGroup.lift ![v_w, d_w * v_w] (FreeGroup.of (f 0)) :
              Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
          rcases (by omega : (f 0).1 = 0 ∨ (f 0).1 = 1) with h0 | h1
          · exact ⟨1, one_ne_zero, by simp [show f 0 = 0 from Fin.ext h0, p_eff]⟩
          · exact ⟨ζ, Complex.exp_ne_zero _, by simp [show f 0 = 1 from Fin.ext h1, p_eff, hD_eq]⟩
        obtain ⟨β, hβ, h0_eq⟩ := h0
        exact ⟨α' * β, mul_ne_zero hα' hβ, by rw [h0_eq, smul_mul_assoc, smul_smul]⟩
    obtain ⟨α₁, hα₁, hP₁⟩ := hprod_eq z (fun a ↦ (σ a).1)
    obtain ⟨α₂, hα₂, hP₂⟩ := hprod_eq z (fun a ↦ (σ a).2)
    let w₁ := (List.ofFn fun a : Fin z ↦ FreeGroup.of (σ a).1).prod
    let w₂ := (List.ofFn fun a : Fin z ↦ FreeGroup.of (σ a).2).prod
    have hP₂H : ((List.ofFn fun a : Fin z ↦
        (p_eff.2 (σ a).2 : Matrix (Fin 2) (Fin 2) ℂ)).prod)ᴴ =
        star α₂ • ((FreeGroup.lift ![v_w, d_w * v_w] w₂⁻¹ :
          Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hP₂, Matrix.conjTranspose_smul, map_inv, ← Matrix.star_eq_conjTranspose]; rfl
    rw [hP₁, hP₂H, smul_mul_assoc, Matrix.mul_smul, smul_smul, ← Submonoid.coe_mul,
      ← map_mul] at hc
    have hprod_ne : α₁ * star α₂ ≠ 0 := mul_ne_zero hα₁ (star_ne_zero.mpr hα₂)
    have hw_ne : w₁ * w₂⁻¹ ≠ 1 := fun heq ↦
      ha₀ (congr_fun (list_ofFn_freeGroup_of_inj (mul_inv_eq_one.mp heq)) a₀)
    have hsc : ((FreeGroup.lift ![v_w, d_w * v_w] (w₁ * w₂⁻¹) :
        Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        ((α₁ * star α₂)⁻¹ * c) • 1 := by
      calc _ = (α₁ * star α₂)⁻¹ • ((α₁ * star α₂) • ((FreeGroup.lift ![v_w, d_w * v_w]
            (w₁ * w₂⁻¹) : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) := by
              rw [smul_smul, inv_mul_cancel₀ hprod_ne, one_smul]
        _ = ((α₁ * star α₂)⁻¹ * c) • 1 := by rw [hc, smul_smul]
    exact hfree_mul (w₁ * w₂⁻¹) hw_ne ⟨_, hsc⟩
  have hrem := norm_remLeftTransferMatrix_lt (by decide) hfree
  have hp_u := (isDualUnitary_leftDUGate p_eff).mem_unitaryGroup
  set u₀ : (Fin z → FoldedSite 2) → ℂ :=
    ((((Real.sqrt 2 : ℝ) ^ z : ℝ) : ℂ)⁻¹) • bulletTensorVec 2 z
  have hL_eff : (leftTransferMatrix (leftDUGate p_eff) z)ᴴ *ᵥ u₀ = ((2 : ℝ) : ℂ) • u₀ := by
    dsimp only [u₀]; rw [Matrix.mulVec_smul,
      conjTranspose_leftTransferMatrix_mulVec_bulletTensorVec hp_u z, smul_comm]; rfl
  have hsrad_eff : spectralRadius ℂ (leftTransferMatrix (leftDUGate p_eff) z -
      (2 : ℂ) • bulletProj 2 z) < ENNReal.ofReal 2 := by
    rw [bulletProj_def]
    exact Matrix.spectralRadius_sub_smul_vecMulVec_star_lt (by norm_num : (0 : ℝ) < 2)
      (bulletVecNorm_dotProduct 2 z (by decide)) hL_eff (fun μ v hv heig hμ ↦ by
        obtain ⟨rfl, c, _, rfl⟩ :=
          peripheral_mulVec_leftTransferMatrix_of_rem_lt_of_entry_ne_zero (by decide) hrem
            hadamard2_entries_ne_zero hv heig hμ
        have hs0 : ((((Real.sqrt (2 : ℕ) : ℝ) ^ z : ℝ) : ℂ)) ≠ 0 := by
          simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
        refine ⟨rfl, c * ((((Real.sqrt (2 : ℕ) : ℝ) ^ z : ℝ) : ℂ)), ?_⟩
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hs0, mul_one])
  rwa [conj_unitary_spectralRadius_eq hKW_unit hconj]

/-- **Almost-sure qubit ($d = 2$) right-transfer-matrix spectral gap**: for
`genericDUMeasure 2`-a.e. `p : DUParams 2` and simultaneously for every `z : ℕ`,
`rightTransferMatrix (leftDUGate p) z` has unique peripheral eigenvalue `2` with one-dimensional
right and left eigenspaces spanned by `bulletTensorVec 2 z`, satisfies
`‖(rightTransferMatrix (leftDUGate p) z)^x - 2^x • P_∘‖ ≤ C * lam₂^x` for some `0 ≤ lam₂ < 2` and
`C > 0`, and `(2⁻¹ • rightTransferMatrix (leftDUGate p) z)^x → P_∘`. -/
theorem ae_spectralGap_rightTransferMatrix_qubit :
    ∀ᵐ p : DUParams 2 ∂genericDUMeasure 2, ∀ z : ℕ,
      (∀ (μ : ℂ) (v : (Fin z → FoldedSite 2) → ℂ), v ≠ 0 →
        rightTransferMatrix (leftDUGate p) z *ᵥ v = μ • v → (2 : ℝ) ≤ ‖μ‖ →
        μ = (2 : ℂ) ∧ bulletProj 2 z *ᵥ v = v) ∧
      (∀ (μ : ℂ) (Ψ : (Fin z → FoldedSite 2) → ℂ), Ψ ≠ 0 →
        Ψ ᵥ* rightTransferMatrix (leftDUGate p) z = μ • Ψ → (2 : ℝ) ≤ ‖μ‖ →
        μ = (2 : ℂ) ∧ Ψ ᵥ* bulletProj 2 z = Ψ) ∧
      (∃ lam₂ ∈ Set.Ico (0 : ℝ) 2, ∃ C > 0, ∀ x : ℕ,
        ‖(rightTransferMatrix (leftDUGate p) z) ^ x - (2 : ℂ) ^ x • bulletProj 2 z‖ ≤
          C * lam₂ ^ x) ∧
      Tendsto (fun x : ℕ ↦ (((2 : ℂ)⁻¹ • rightTransferMatrix (leftDUGate p) z) ^ x))
        atTop (𝓝 (bulletProj 2 z)) := by
  have : SecondCountableTopology (Matrix.unitaryGroup (Fin 2) ℂ) :=
    TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin 2) (Fin 2) ℂ) Subtype.val
  have : BorelSpace (DUParams 2) := inferInstance
  rw [MeasureTheory.ae_all_iff]; intro z
  obtain ⟨L, Ψ, hΨ_surj, hΨ_cont, hΨ_ana⟩ := exists_surjective_coordAnalytic_duParams
  let R : DUParams 2 → Matrix (Fin z → FoldedSite 2) (Fin z → FoldedSite 2) ℂ := fun p ↦
    rightTransferMatrix (leftDUGate p) z - (2 : ℂ) • bulletProj 2 z
  let F : DUParams 2 → ℝ := fun p ↦
    Complex.normSq ((R p ⊗ₖ (R p).map star - (((2 : ℝ) ^ 2 : ℝ) : ℂ) • 1).det)
  have hF_cont : Continuous F := continuous_normSq_det_kronecker_sub
    (fun σ τ ↦
      (continuous_rightTransferMatrix_of_continuous continuous_leftDUGate_entry z σ τ).sub
        continuous_const)
    (((2 : ℝ) ^ 2 : ℝ) : ℂ)
  have hF_ana : ∀ (g : DUParams 2) (x : Fin L → ℝ) (k : Fin L),
      AnalyticOnNhd ℝ (fun t : ℝ ↦ F (g * Ψ (Function.update x k t))) Set.univ := fun g x k ↦ by
    have hR_ana : isCoordAnalyticMat (fun y ↦ R (g * Ψ y)) :=
      isCoordAnalyticMat_sub (isCoordAnalyticMat_rightTransferMatrix (hΨ_ana g) z)
        (isCoordAnalyticMat_const _)
    exact analyticOnNhd_normSq_det (isCoordAnalyticMat_sub
      (isCoordAnalyticMat_kronecker hR_ana (isCoordAnalyticMat_map_star hR_ana))
      (isCoordAnalyticMat_const _)) x k
  have hdet_w : (R qubitRightWitness ⊗ₖ (R qubitRightWitness).map star -
      (((2 : ℝ) ^ 2 : ℝ) : ℂ) • 1).det ≠ 0 := by
    have hpu := (isDualUnitary_leftDUGate qubitRightWitness).mem_unitaryGroup
    exact (det_kronecker_sub_sq_ne_zero_iff_spectralRadius_lt (by norm_num : (0 : ℝ) < 2)
      (bulletProj_mul_self (by decide) z) (bulletProj_conjTranspose 2 z)
      (rightTransferMatrix_mul_bulletProj hpu z) (norm_rightTransferMatrix_le hpu z)).mpr
      (spectralRadius_rightTransferMatrix_qubitWitness_lt z)
  have hnull : genericDUMeasure 2 {p : DUParams 2 | F p = 0} = 0 :=
    MeasureTheory.measure_eq_zero_of_surjective_coordAnalytic
      measurePreserving_mul_right_genericDUMeasure hΨ_cont hΨ_surj hF_cont hF_ana
      ⟨qubitRightWitness, (Complex.normSq_pos.mpr hdet_w).ne'⟩
  filter_upwards [(MeasureTheory.ae_iff.mpr (by simpa using hnull) :
    ∀ᵐ p : DUParams 2 ∂genericDUMeasure 2, F p ≠ 0)] with p hp
  have hdet_p : (R p ⊗ₖ (R p).map star - (((2 : ℝ) ^ 2 : ℝ) : ℂ) • 1).det ≠ 0 :=
    fun h0 ↦ hp (by dsimp only [F]; rw [h0, map_zero])
  have hpu := (isDualUnitary_leftDUGate p).mem_unitaryGroup
  obtain ⟨_, _, hright, hleft, hdecay, htend⟩ :=
    peripheral_eigenvectors_of_det_kronecker_ne_zero (by norm_num : (0 : ℝ) < 2)
      (bulletProj_mul_self (by decide) z) (bulletProj_conjTranspose 2 z)
      (rightTransferMatrix_mul_bulletProj hpu z) (bulletProj_mul_rightTransferMatrix hpu z)
      (norm_rightTransferMatrix_le hpu z) hdet_p
  exact ⟨hright, hleft, hdecay, htend⟩

end Papers.arxiv_2408_16750
