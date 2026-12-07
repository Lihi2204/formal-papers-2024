module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2402_08288.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Auxiliary Lemmas for the Theorem `thm:main_result` Counterexample

Provides the rank-one spiked covariance `v vᵀ + I_d`, the deterministic matrix contradiction
for arbitrary Hermitian estimators when Remark `remark_N_large` fails, and the Gaussian norm /
directional concentration and reflection-symmetry estimates used by `MainResultCounterexample`.
-/

public section

namespace Papers.arxiv_2402_08288

open MeasureTheory ProbabilityTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

/-! ### 1. Rank-One Spiked Covariance `v vᵀ + I_d` -/

/-- Rank-one spiked covariance matrix `v vᵀ + I_d` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def spikeCov {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j ↦ v.ofLp i * v.ofLp j) + 1

lemma spikeCov_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    spikeCov v i j = v.ofLp i * v.ofLp j + (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  rw [spikeCov, Matrix.add_apply, Matrix.of_apply]

lemma continuous_spikeCov (d : ℕ) : Continuous (spikeCov (d := d)) := by
  change Continuous (fun (v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) ↦ spikeCov v i j)
  rw [continuous_pi_iff]
  intro i
  rw [continuous_pi_iff]
  intro j
  simp only [spikeCov_apply]
  exact (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))).add continuous_const

lemma spikeCov_isHermitian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (spikeCov v).IsHermitian := by
  ext i j
  simp [spikeCov, Matrix.one_apply, mul_comm, eq_comm]

lemma quadForm_spikeCov {d : ℕ} (v u : EuclideanSpace ℝ (Fin d)) :
    quadForm (spikeCov v) u = ⟪u, v⟫ ^ 2 + ‖u‖ ^ 2 := by
  rw [quadForm_eq_dotProduct]
  have hdot : u.ofLp ⬝ᵥ (spikeCov v).mulVec u.ofLp =
      (∑ i : Fin d, u.ofLp i * v.ofLp i) ^ 2 + ∑ i : Fin d, u.ofLp i ^ 2 := by
    rw [spikeCov, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    congr 1
    · simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  have hin : ⟪u, v⟫ = ∑ i : Fin d, u.ofLp i * v.ofLp i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hnorm : ‖u‖ ^ 2 = ∑ i : Fin d, u.ofLp i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hdot, hin, hnorm]

lemma spikeCov_posDef {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : (spikeCov v).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨spikeCov_isHermitian v, fun x hx ↦ ?_⟩
  set u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hu : u ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
  have hdot : star x ⬝ᵥ spikeCov v *ᵥ x = quadForm (spikeCov v) u := by
    rw [star_trivial, ← quadForm_eq_dotProduct]
  rw [hdot, quadForm_spikeCov]
  have hnp : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  linarith [sq_nonneg ⟪u, v⟫]

lemma spikeCov_trace {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (spikeCov v).trace = ‖v‖ ^ 2 + (d : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply, spikeCov, Matrix.add_apply, Matrix.of_apply,
    Matrix.one_apply, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs, ← sq]

private lemma one_le_orderedEigenvalue_spikeCov {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    1 ≤ orderedEigenvalue (spikeCov v) k := by
  have hHerm := spikeCov_isHermitian v
  rw [orderedEigenvalue_of_mem hHerm hk1 hkd]
  set j : Fin (Fintype.card (Fin d)) := ⟨k - 1, by simp [Fintype.card_fin]; omega⟩
  set i : Fin d := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))) j
  have heig0 : hHerm.eigenvalues₀ j = hHerm.eigenvalues i := by
    simp [i, Matrix.IsHermitian.eigenvalues]
  rw [heig0]
  set u := hHerm.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
  have heig : quadForm (spikeCov v) u = hHerm.eigenvalues i := by
    rw [quadForm_def, hHerm.toEuclideanLin_eigenvectorBasis, inner_smul_right,
      real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← heig, quadForm_spikeCov, hu_norm, one_pow]
  linarith [sq_nonneg ⟪u, v⟫]

private lemma norm_sq_add_one_le_orderedEigenvalue_one {d : ℕ} (hd : 0 < d)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 + 1 ≤ orderedEigenvalue (spikeCov v) 1 := by
  by_cases hv : v = 0
  · subst hv
    simpa using one_le_orderedEigenvalue_spikeCov (0 : EuclideanSpace ℝ (Fin d)) le_rfl hd
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have hu_sph : u ∈ unitSphere d := by
      rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
    have hq_eq : quadForm (spikeCov v) u = ‖v‖ ^ 2 + 1 := by
      rw [quadForm_spikeCov, mem_unitSphere_iff.mp hu_sph, one_pow]
      have hin : ⟪u, v⟫ = ‖v‖ := by
        simp only [u, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
        field_simp [hv_pos.ne']
      rw [hin]
    have hq_le : quadForm (spikeCov v) u ≤ opNorm (spikeCov v) := by
      have h := abs_inner_toEuclideanLin_le_opNorm (spikeCov v) u u
      rw [← quadForm_def, mem_unitSphere_iff.mp hu_sph, mul_one, mul_one] at h
      exact (le_abs_self _).trans h
    rw [← orderedEigenvalue_one_eq_opNorm hd (spikeCov_posDef v).posSemidef] at hq_le
    linarith

lemma orderedEigenvalue_spikeCov_eq_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d) :
    orderedEigenvalue (spikeCov v) k = 1 := by
  have hd : 0 < d := by omega
  have hHerm := spikeCov_isHermitian v
  have hsum : ∑ i : Fin d, orderedEigenvalue (spikeCov v) (i.1 + 1) = ‖v‖ ^ 2 + (d : ℝ) := by
    rw [sum_orderedEigenvalue_eq_trace hHerm, spikeCov_trace]
  let i₀ : Fin d := ⟨0, hd⟩
  let ik : Fin d := ⟨k - 1, by omega⟩
  have hik_ne : ik ≠ i₀ := by
    intro h
    have : (ik.1 : ℕ) = i₀.1 := congr_arg Fin.val h
    simp [ik, i₀] at this
    omega
  have hge : ∀ i ∈ Finset.univ.erase i₀,
      (1 : ℝ) ≤ orderedEigenvalue (spikeCov v) (i.1 + 1) := fun i _ ↦
    one_le_orderedEigenvalue_spikeCov v (by omega) (by omega)
  have hsum_split : ∑ i : Fin d, orderedEigenvalue (spikeCov v) (i.1 + 1) =
      orderedEigenvalue (spikeCov v) 1 +
        ∑ i ∈ Finset.univ.erase i₀, orderedEigenvalue (spikeCov v) (i.1 + 1) :=
    (Finset.add_sum_erase Finset.univ
      (fun i : Fin d ↦ orderedEigenvalue (spikeCov v) (i.1 + 1)) (Finset.mem_univ i₀)).symm
  have htop := norm_sq_add_one_le_orderedEigenvalue_one hd v
  have hsum_rest_le :
      ∑ i ∈ Finset.univ.erase i₀, orderedEigenvalue (spikeCov v) (i.1 + 1) ≤
        ((d - 1 : ℕ) : ℝ) := by
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd, Nat.cast_one]
    rw [hcast]
    linarith
  have hsum_rest_ge :
      ((d - 1 : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.univ.erase i₀, orderedEigenvalue (spikeCov v) (i.1 + 1) := by
    have hcard : (Finset.univ.erase i₀).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    calc ((d - 1 : ℕ) : ℝ) = ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) := by
          simp [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, orderedEigenvalue (spikeCov v) (i.1 + 1) :=
          Finset.sum_le_sum hge
  have hsum_eq :
      ∑ i ∈ Finset.univ.erase i₀, orderedEigenvalue (spikeCov v) (i.1 + 1) =
        ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) := by
    have hcard : (Finset.univ.erase i₀).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    linarith
  have hterm := (Finset.sum_eq_sum_iff_of_le hge).mp hsum_eq.symm ik
    (Finset.mem_erase.mpr ⟨hik_ne, Finset.mem_univ _⟩)
  have hik_eq : ik.1 + 1 = k := by simp [ik]; omega
  rw [hik_eq] at hterm
  exact hterm.symm

/-! ### 2. Deterministic Matrix Contradiction -/

/-- Upper-bound envelope RHS used in the literal `thm:main_result` counterexample
for the rank-one spiked covariance `spikeCov v`. -/
noncomputable def goodRhsSimple (d N : ℕ) (κ_up δ : ℝ)
    (v u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  κ_up * ((⟪u, v⟫ ^ 2 + 1) * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
    Real.sqrt (⟪u, v⟫ ^ 2 + 1) * Real.sqrt ((d : ℝ) / (N : ℝ)))

lemma goodRhsSimple_eq (d N : ℕ) (κ_up δ : ℝ) (v u : EuclideanSpace ℝ (Fin d)) :
    goodRhsSimple d N κ_up δ v u =
      κ_up * ((⟪u, v⟫ ^ 2 + 1) * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
        Real.sqrt (⟪u, v⟫ ^ 2 + 1) * Real.sqrt ((d : ℝ) / (N : ℝ))) := by
  rw [goodRhsSimple]

lemma continuous_goodRhsSimple_right (d N : ℕ) (κ_up δ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Continuous (goodRhsSimple d N κ_up δ v) := by
  change Continuous fun u ↦ goodRhsSimple d N κ_up δ v u
  simp_rw [goodRhsSimple_eq]
  fun_prop

lemma continuous_goodRhsSimple_left (d N : ℕ) (κ_up δ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun v ↦ goodRhsSimple d N κ_up δ v u) := by
  simp_rw [goodRhsSimple_eq]
  fun_prop

/-- Selects an eigenvector index of Hermitian matrix `A` with eigenvalue strictly below `-B`
when one exists, defaulting to index `0` otherwise. -/
noncomputable def badEigIdx {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (B : ℝ) : Fin d :=
  if h : ∃ i : Fin d, hA.eigenvalues i < -B then Classical.choose h else ⟨0, hd⟩

lemma badEigIdx_def {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (B : ℝ) :
    badEigIdx hd hA B =
      if h : ∃ i : Fin d, hA.eigenvalues i < -B then Classical.choose h else ⟨0, hd⟩ := by
  unfold badEigIdx; rfl

private lemma quadForm_eq_sum_eigenvectorBasis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (u : EuclideanSpace ℝ (Fin d)) :
    quadForm A u = ∑ i : Fin d, ⟪hA.eigenvectorBasis i, u⟫ ^ 2 * hA.eigenvalues i := by
  let b := hA.eigenvectorBasis
  have hu : u = ∑ i : Fin d, ⟪b i, u⟫ • b i := (b.sum_repr' u).symm
  have hAu : A.toEuclideanLin u = ∑ i : Fin d, (⟪b i, u⟫ * hA.eigenvalues i) • b i := by
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hA.toEuclideanLin_eigenvectorBasis, smul_smul]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rfl
  rw [quadForm_def, hAu, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, real_inner_comm]
  ring

lemma spikeCov_det_contradiction {d N : ℕ} (hd : 100 ≤ d) (hN : 1 ≤ N)
    {δ κ_up : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hκup : 1 ≤ κ_up)
    (hN_log : 10000 * κ_up ^ 2 * Real.log (1 / δ) ≤ (N : ℝ))
    (hd_N : 100000000 * κ_up ^ 2 * (N : ℝ) ≤ (d : ℝ))
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {mHat η : EuclideanSpace ℝ (Fin d)}
    (hmHat : 100 * κ_up * Real.sqrt ((d : ℝ) / (N : ℝ)) ≤ ‖mHat‖)
    (hη_par : |⟪η, ‖mHat‖⁻¹ • mHat⟫| ≤ ‖mHat‖ / 2)
    (hη_perp_lo : (d : ℝ) / (6 * (N : ℝ)) ≤
      ‖η - ⟪η, ‖mHat‖⁻¹ • mHat⟫ • (‖mHat‖⁻¹ • mHat)‖ ^ 2)
    (hη_perp_hi : ‖η - ⟪η, ‖mHat‖⁻¹ • mHat⟫ • (‖mHat‖⁻¹ • mHat)‖ ^ 2 ≤ 4 * (d : ℝ) / (N : ℝ))
    (hη_z : ⟪A.toEuclideanLin (‖mHat‖⁻¹ • mHat),
      η - ⟪η, ‖mHat‖⁻¹ • mHat⟫ • (‖mHat‖⁻¹ • mHat)⟫ ≤ 0)
    (hη_emin : ⟪hA.eigenvectorBasis (badEigIdx (by omega) hA
      (1 + 2 * κ_up * Real.sqrt ((d : ℝ) / (N : ℝ)))),
      η - ⟪η, ‖mHat‖⁻¹ • mHat⟫ • (‖mHat‖⁻¹ • mHat)⟫ ^ 2 ≤ 400 / (N : ℝ))
    (hGood : ∀ u ∈ unitSphere d,
      |quadForm A u - (⟪u, mHat + η⟫ ^ 2 + 1)| ≤ goodRhsSimple d N κ_up δ (mHat + η) u) :
    False := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hκ_pos : 0 < κ_up := lt_of_lt_of_le zero_lt_one hκup
  have hmHat_pos : 0 < ‖mHat‖ := by
    have : 0 < 100 * κ_up * Real.sqrt ((d : ℝ) / (N : ℝ)) := by positivity
    linarith
  set vHat : EuclideanSpace ℝ (Fin d) := ‖mHat‖⁻¹ • mHat
  have hvHat_norm : ‖vHat‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hmHat_pos.ne']
  have hvHat_sph : vHat ∈ unitSphere d := mem_unitSphere_iff.mpr hvHat_norm
  set vTilde : EuclideanSpace ℝ (Fin d) := mHat + η
  set B : ℝ := 1 + 2 * κ_up * Real.sqrt ((d : ℝ) / (N : ℝ))
  set L : ℝ := 2 * κ_up ^ 2 * ((d : ℝ) / (N : ℝ))
  have hB_pos : 0 < B := by positivity
  have hL_nn : 0 ≤ L := by positivity
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  have hsqrt_logN : κ_up * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ≤ 1 / 100 := by
    have hsq : (κ_up * Real.sqrt (Real.log (1 / δ) / (N : ℝ))) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hN_pos.le), mul_div_assoc',
        div_le_iff₀ hN_pos]
      linarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hrhs_bound : ∀ u ∈ unitSphere d,
      goodRhsSimple d N κ_up δ vTilde u ≤ (1 / 2 : ℝ) * (⟪u, vTilde⟫ ^ 2 + 1) + L := by
    intro u _
    rw [goodRhsSimple]
    set s2 : ℝ := ⟪u, vTilde⟫ ^ 2 + 1
    have hs2_nn : 0 ≤ s2 := by positivity
    have h1 : κ_up * (s2 * Real.sqrt (Real.log (1 / δ) / (N : ℝ))) ≤ (1 / 100 : ℝ) * s2 := by
      calc κ_up * (s2 * Real.sqrt (Real.log (1 / δ) / (N : ℝ)))
          = (κ_up * Real.sqrt (Real.log (1 / δ) / (N : ℝ))) * s2 := by ring
        _ ≤ (1 / 100 : ℝ) * s2 := mul_le_mul_of_nonneg_right hsqrt_logN hs2_nn
    have h2 : κ_up * (Real.sqrt s2 * Real.sqrt ((d : ℝ) / (N : ℝ))) ≤
        (1 / 8 : ℝ) * s2 + L := by
      have ham := two_mul_le_add_sq (Real.sqrt s2 / 2)
        (2 * κ_up * Real.sqrt ((d : ℝ) / (N : ℝ)))
      have hsq1 : (Real.sqrt s2 / 2) ^ 2 = (1 / 4 : ℝ) * s2 := by
        rw [div_pow, Real.sq_sqrt hs2_nn]; ring
      have hsq2 : (2 * κ_up * Real.sqrt ((d : ℝ) / (N : ℝ))) ^ 2 = 2 * L := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hd_pos.le hN_pos.le)]
        dsimp only [L]; ring
      have hprod : 2 * (Real.sqrt s2 / 2) * (2 * κ_up * Real.sqrt ((d : ℝ) / (N : ℝ))) =
          2 * (κ_up * (Real.sqrt s2 * Real.sqrt ((d : ℝ) / (N : ℝ)))) := by ring
      linarith
    rw [mul_add]
    linarith
  have hquad_lo : ∀ u ∈ unitSphere d,
      (1 / 2 : ℝ) * (⟪u, vTilde⟫ ^ 2 + 1) - L ≤ quadForm A u := by
    intro u hu
    have hg := (abs_le.mp ((hGood u hu).trans (hrhs_bound u hu))).1
    linarith
  have heig_lo : ∀ i : Fin d, -L ≤ hA.eigenvalues i := fun i ↦ by
    set bi := hA.eigenvectorBasis i
    have hbi_sph : bi ∈ unitSphere d :=
      mem_unitSphere_iff.mpr (hA.eigenvectorBasis.orthonormal.1 i)
    have heig : quadForm A bi = hA.eigenvalues i := by
      rw [quadForm_def, hA.toEuclideanLin_eigenvectorBasis, inner_smul_right,
        real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hq := hquad_lo bi hbi_sph
    rw [heig] at hq
    linarith [sq_nonneg ⟪bi, vTilde⟫]
  have hdN_ge : (1 : ℝ) ≤ (d : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    have hκ2 : 1 ≤ κ_up ^ 2 := one_le_pow₀ hκup
    nlinarith
  have hsqrt_dN_ge : 1 ≤ Real.sqrt ((d : ℝ) / (N : ℝ)) := Real.one_le_sqrt.mpr hdN_ge
  have hrhs_perp : ∀ w ∈ unitSphere d, ⟪w, vTilde⟫ = 0 → |quadForm A w - 1| ≤ B - 1 := by
    intro w hw hwp
    have hg := hGood w hw
    rw [goodRhsSimple, hwp] at hg
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Real.sqrt_one, one_mul] at hg
    have hle : κ_up * (Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
        Real.sqrt ((d : ℝ) / (N : ℝ))) ≤ B - 1 := by
      rw [mul_add]
      have h2 : 1 / 100 ≤ κ_up * Real.sqrt ((d : ℝ) / (N : ℝ)) := by nlinarith
      dsimp only [B]
      linarith
    exact hg.trans hle
  have hbad_uniq : ∀ i j : Fin d,
      hA.eigenvalues i < -B → hA.eigenvalues j < -B → i = j := by
    intro i j hi hj
    by_contra hij
    let b := hA.eigenvectorBasis
    have hij_in : ⟪b i, b j⟫ = 0 := b.orthonormal.2 hij
    have hji_in : ⟪b j, b i⟫ = 0 := b.orthonormal.2 (Ne.symm hij)
    have hbi_n : ‖b i‖ = 1 := b.orthonormal.1 i
    have hbj_n : ‖b j‖ = 1 := b.orthonormal.1 j
    by_cases hbi0 : ⟪b i, vTilde⟫ = 0
    · have hw := hrhs_perp (b i) (mem_unitSphere_iff.mpr hbi_n) hbi0
      have heig : quadForm A (b i) = hA.eigenvalues i := by
        rw [quadForm_def, hA.toEuclideanLin_eigenvectorBasis, inner_smul_right,
          real_inner_self_eq_norm_sq, hbi_n, one_pow, mul_one]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
      have hlo := (abs_le.mp hw).1
      rw [heig] at hlo
      linarith
    · set a : ℝ := ⟪b j, vTilde⟫
      set c : ℝ := -⟪b i, vTilde⟫
      set u₀ : EuclideanSpace ℝ (Fin d) := a • b i + c • b j
      have hu₀_sq : ‖u₀‖ ^ 2 = a ^ 2 + c ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [u₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial, real_inner_self_eq_norm_sq, hbi_n, hbj_n, hij_in, hji_in]
        ring
      have hu₀_pos : 0 < ‖u₀‖ := by
        have hpos : 0 < a ^ 2 + c ^ 2 := by
          have hc : 0 < c ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hbi0)
          linarith [sq_nonneg a]
        have hsq : 0 < ‖u₀‖ ^ 2 := by rw [hu₀_sq]; exact hpos
        exact norm_pos_iff.mpr fun h0 ↦ by
          rw [h0, norm_zero, sq, mul_zero] at hsq
          exact lt_irrefl 0 hsq
      set w : EuclideanSpace ℝ (Fin d) := ‖u₀‖⁻¹ • u₀
      have hw_sph : w ∈ unitSphere d := by
        rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu₀_pos.ne']
      have hw_perp : ⟪w, vTilde⟫ = 0 := by
        simp only [w, u₀, inner_smul_left, conj_trivial, inner_add_left, a, c]
        ring
      have hq_w : quadForm A w =
          (a / ‖u₀‖) ^ 2 * hA.eigenvalues i + (c / ‖u₀‖) ^ 2 * hA.eigenvalues j := by
        have hq_sum : quadForm A w = ∑ k : Fin d, ⟪b k, w⟫ ^ 2 * hA.eigenvalues k :=
          quadForm_eq_sum_eigenvectorBasis hA w
        rw [hq_sum]
        have hcoord : ∀ k : Fin d, ⟪b k, w⟫ =
            if k = i then a / ‖u₀‖ else if k = j then c / ‖u₀‖ else 0 := by
          intro k
          simp only [w, u₀, inner_smul_right, inner_add_right]
          by_cases hki : k = i
          · subst hki
            simp only [↓reduceIte, real_inner_self_eq_norm_sq, hbi_n, hij_in]
            ring
          · simp only [hki, ↓reduceIte]
            by_cases hkj : k = j
            · subst hkj
              simp only [↓reduceIte, hji_in, real_inner_self_eq_norm_sq, hbj_n]
              ring
            · simp only [hkj, ↓reduceIte, b.orthonormal.2 hki, b.orthonormal.2 hkj]
              ring
        simp_rw [hcoord]
        rw [Finset.sum_eq_add i j hij (fun k _ h ↦ by
            simp only [h.1, h.2, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, zero_mul])
          (fun hi ↦ absurd (Finset.mem_univ _) hi) (fun hj ↦ absurd (Finset.mem_univ _) hj)]
        simp [Ne.symm hij]
      have hsum_coeff : (a / ‖u₀‖) ^ 2 + (c / ‖u₀‖) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, ← hu₀_sq, div_self (sq_pos_of_pos hu₀_pos).ne']
      have hq_lt : quadForm A w < -B := by
        have h1 : (a / ‖u₀‖) ^ 2 * hA.eigenvalues i + (c / ‖u₀‖) ^ 2 * hA.eigenvalues j <
            (a / ‖u₀‖) ^ 2 * (-B) + (c / ‖u₀‖) ^ 2 * (-B) := by
          by_cases ha0 : a = 0
          · simp only [ha0, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              zero_mul, zero_add]
            have hc_pos : 0 < (c / ‖u₀‖) ^ 2 := by
              rw [div_pow]
              exact div_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr hbi0)) (sq_pos_of_pos hu₀_pos)
            exact mul_lt_mul_of_pos_left hj hc_pos
          · have ha_pos : 0 < (a / ‖u₀‖) ^ 2 := by
              rw [div_pow]
              exact div_pos (sq_pos_of_ne_zero ha0) (sq_pos_of_pos hu₀_pos)
            have hc_pos : 0 < (c / ‖u₀‖) ^ 2 := by
              rw [div_pow]
              exact div_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr hbi0)) (sq_pos_of_pos hu₀_pos)
            exact add_lt_add (mul_lt_mul_of_pos_left hi ha_pos) (mul_lt_mul_of_pos_left hj hc_pos)
        rw [hq_w]
        calc (a / ‖u₀‖) ^ 2 * hA.eigenvalues i + (c / ‖u₀‖) ^ 2 * hA.eigenvalues j
            < ((a / ‖u₀‖) ^ 2 + (c / ‖u₀‖) ^ 2) * (-B) := by linarith only [h1]
          _ = -B := by rw [hsum_coeff, one_mul]
      have hlo := (abs_le.mp (hrhs_perp w hw_sph hw_perp)).1
      linarith only [hlo, hq_lt]
  set i₀ : Fin d := badEigIdx (by omega) hA B
  have heig_ge_B : ∀ i : Fin d, i ≠ i₀ → -B ≤ hA.eigenvalues i := by
    intro i hi_ne
    by_contra hlt
    push Not at hlt
    have hex : ∃ j : Fin d, hA.eigenvalues j < -B := ⟨i, hlt⟩
    have hi₀_bad : hA.eigenvalues i₀ < -B := by
      simp only [i₀, badEigIdx, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    exact hi_ne (hbad_uniq i i₀ hlt hi₀_bad)
  set η_par : ℝ := ⟪η, vHat⟫
  set η_perp : EuclideanSpace ℝ (Fin d) := η - η_par • vHat
  have hη_perp_pos : 0 < ‖η_perp‖ := by
    have hsq : 0 < ‖η_perp‖ ^ 2 := lt_of_lt_of_le (by positivity) hη_perp_lo
    exact norm_pos_iff.mpr fun h0 ↦ by
      rw [h0, norm_zero, sq, mul_zero] at hsq
      exact lt_irrefl 0 hsq
  set u_perp : EuclideanSpace ℝ (Fin d) := ‖η_perp‖⁻¹ • η_perp
  have hu_perp_sph : u_perp ∈ unitSphere d := by
    rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hη_perp_pos.ne']
  have hvHat_u_perp : ⟪vHat, u_perp⟫ = 0 := by
    have h1 : ⟪vHat, η_perp⟫ = 0 := by
      simp only [η_perp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hvHat_norm, one_pow, mul_one, real_inner_comm vHat η, η_par, sub_self]
    simp only [u_perp, inner_smul_right, h1, mul_zero]
  have hu_perp_vHat : ⟪u_perp, vHat⟫ = 0 := by
    rw [real_inner_comm]
    exact hvHat_u_perp
  have hquad_u_perp_lo : -B - 4800 * κ_up ^ 2 / (N : ℝ) ≤ quadForm A u_perp := by
    rw [quadForm_eq_sum_eigenvectorBasis hA u_perp,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hcoeff_i₀ : ⟪hA.eigenvectorBasis i₀, u_perp⟫ ^ 2 ≤ 2400 / (d : ℝ) := by
      have heq : ⟪hA.eigenvectorBasis i₀, u_perp⟫ ^ 2 =
          ⟪hA.eigenvectorBasis i₀, η_perp⟫ ^ 2 / ‖η_perp‖ ^ 2 := by
        simp only [u_perp, inner_smul_right, mul_pow, inv_pow, div_eq_mul_inv, mul_comm]
      rw [heq, div_le_div_iff₀ (sq_pos_of_pos hη_perp_pos) hd_pos]
      have hnum : ⟪hA.eigenvectorBasis i₀, η_perp⟫ ^ 2 ≤ 400 / (N : ℝ) := hη_emin
      calc ⟪hA.eigenvectorBasis i₀, η_perp⟫ ^ 2 * (d : ℝ)
          ≤ (400 / (N : ℝ)) * (d : ℝ) := mul_le_mul_of_nonneg_right hnum hd_pos.le
        _ = 2400 * ((d : ℝ) / (6 * (N : ℝ))) := by field_simp [hN_pos.ne']; ring
        _ ≤ 2400 * ‖η_perp‖ ^ 2 := mul_le_mul_of_nonneg_left hη_perp_lo (by norm_num)
    have hterm1 : -4800 * κ_up ^ 2 / (N : ℝ) ≤
        ⟪hA.eigenvectorBasis i₀, u_perp⟫ ^ 2 * hA.eigenvalues i₀ := by
      have h1 : ⟪hA.eigenvectorBasis i₀, u_perp⟫ ^ 2 * (-L) ≤
          ⟪hA.eigenvectorBasis i₀, u_perp⟫ ^ 2 * hA.eigenvalues i₀ :=
        mul_le_mul_of_nonneg_left (heig_lo i₀) (sq_nonneg _)
      have h2 : (2400 / (d : ℝ)) * (-L) ≤ ⟪hA.eigenvectorBasis i₀, u_perp⟫ ^ 2 * (-L) := by
        have := mul_le_mul_of_nonneg_right hcoeff_i₀ hL_nn
        linarith only [this]
      have h3 : (2400 / (d : ℝ)) * (-L) = -4800 * κ_up ^ 2 / (N : ℝ) := by
        dsimp only [L]
        field_simp [hd_pos.ne', hN_pos.ne']
        ring
      linarith only [h1, h2, h3]
    have hterm2 : -B ≤ ∑ i ∈ Finset.univ.erase i₀,
        ⟪hA.eigenvectorBasis i, u_perp⟫ ^ 2 * hA.eigenvalues i := by
      have hsum_le1 : ∑ i ∈ Finset.univ.erase i₀, ⟪hA.eigenvectorBasis i, u_perp⟫ ^ 2 ≤ 1 := by
        have htot : ∑ i : Fin d, ⟪hA.eigenvectorBasis i, u_perp⟫ ^ 2 = 1 := by
          have := hA.eigenvectorBasis.sum_sq_norm_inner_right u_perp
          rw [mem_unitSphere_iff.mp hu_perp_sph, one_pow] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        calc ∑ i ∈ Finset.univ.erase i₀, ⟪hA.eigenvectorBasis i, u_perp⟫ ^ 2
            ≤ ∑ i : Fin d, ⟪hA.eigenvectorBasis i, u_perp⟫ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun _ _ _ ↦ sq_nonneg _
          _ = 1 := htot
      calc -B = (-B) * 1 := by ring
        _ ≤ (-B) * ∑ i ∈ Finset.univ.erase i₀, ⟪hA.eigenvectorBasis i, u_perp⟫ ^ 2 := by
            have := mul_le_mul_of_nonneg_left hsum_le1 hB_pos.le
            linarith only [this]
        _ = ∑ i ∈ Finset.univ.erase i₀, ⟪hA.eigenvectorBasis i, u_perp⟫ ^ 2 * (-B) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i ∈ Finset.univ.erase i₀,
              ⟪hA.eigenvectorBasis i, u_perp⟫ ^ 2 * hA.eigenvalues i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact mul_le_mul_of_nonneg_left (heig_ge_B i (Finset.mem_erase.mp hi).1) (sq_nonneg _)
    calc -B - 4800 * κ_up ^ 2 / (N : ℝ)
        = -4800 * κ_up ^ 2 / (N : ℝ) + (-B) := by ring
      _ ≤ ⟪hA.eigenvectorBasis i₀, u_perp⟫ ^ 2 * hA.eigenvalues i₀ +
            ∑ i ∈ Finset.univ.erase i₀, ⟪hA.eigenvectorBasis i, u_perp⟫ ^ 2 * hA.eigenvalues i :=
          add_le_add hterm1 hterm2
  have hmHat_add_ge : ‖mHat‖ / 2 ≤ ‖mHat‖ + η_par := by
    have := (abs_le.mp hη_par).1
    linarith only [this]
  have hmHat_add_le : ‖mHat‖ + η_par ≤ 3 * ‖mHat‖ / 2 := by
    have := (abs_le.mp hη_par).2
    linarith only [this]
  have hvtilde_eq : vTilde = (‖mHat‖ + η_par) • vHat + ‖η_perp‖ • u_perp := by
    have hm_eq : ‖mHat‖ • vHat = mHat := by
      simp only [vHat, smul_smul, mul_inv_cancel₀ hmHat_pos.ne', one_smul]
    have hη_eq : η_par • vHat + ‖η_perp‖ • u_perp = η := by
      have hu : ‖η_perp‖ • u_perp = η_perp := by
        simp only [u_perp, smul_smul, mul_inv_cancel₀ hη_perp_pos.ne', one_smul]
      rw [hu, add_comm, sub_add_cancel]
    calc vTilde = mHat + η := rfl
      _ = ‖mHat‖ • vHat + η := by congr 1; exact hm_eq.symm
      _ = ‖mHat‖ • vHat + (η_par • vHat + ‖η_perp‖ • u_perp) := by congr 1; exact hη_eq.symm
      _ = (‖mHat‖ + η_par) • vHat + ‖η_perp‖ • u_perp := by rw [← add_assoc, add_smul]
  set R2 : ℝ := ‖η_perp‖ ^ 2 + (‖mHat‖ + η_par) ^ 2
  have hR2_pos : 0 < R2 := by positivity
  set R : ℝ := Real.sqrt R2
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2_pos
  set w_η : EuclideanSpace ℝ (Fin d) :=
    R⁻¹ • (-‖η_perp‖ • vHat + (‖mHat‖ + η_par) • u_perp)
  have hw_η_sph : w_η ∈ unitSphere d := by
    rw [mem_unitSphere_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR_pos.le]
    have hnorm_sq : ‖-‖η_perp‖ • vHat + (‖mHat‖ + η_par) • u_perp‖ ^ 2 = R2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, hvHat_norm,
        mem_unitSphere_iff.mp hu_perp_sph, hvHat_u_perp, hu_perp_vHat]
      ring
    have hnorm : ‖-‖η_perp‖ • vHat + (‖mHat‖ + η_par) • u_perp‖ = R := by
      calc ‖-‖η_perp‖ • vHat + (‖mHat‖ + η_par) • u_perp‖
          = Real.sqrt (‖-‖η_perp‖ • vHat + (‖mHat‖ + η_par) • u_perp‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ = R := by rw [hnorm_sq]
    rw [hnorm, inv_mul_cancel₀ hR_pos.ne']
  have hw_η_perp : ⟪w_η, vTilde⟫ = 0 := by
    rw [hvtilde_eq]
    simp only [w_η, inner_smul_left, inner_add_left, inner_add_right, inner_smul_right,
      conj_trivial, real_inner_self_eq_norm_sq, hvHat_norm,
      mem_unitSphere_iff.mp hu_perp_sph, hvHat_u_perp, hu_perp_vHat]
    ring
  have hq_w_le : quadForm A w_η ≤ B := by
    have h1 := (abs_le.mp (hrhs_perp w_η hw_η_sph hw_η_perp)).2
    linarith only [h1]
  have hq_w_expand : quadForm A w_η =
      (‖η_perp‖ ^ 2 / R2) * quadForm A vHat -
        (2 * ‖η_perp‖ * (‖mHat‖ + η_par) / R2) * ⟪A.toEuclideanLin vHat, u_perp⟫ +
        ((‖mHat‖ + η_par) ^ 2 / R2) * quadForm A u_perp := by
    have hsym : ⟪A.toEuclideanLin u_perp, vHat⟫ = ⟪A.toEuclideanLin vHat, u_perp⟫ := by
      have h := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) u_perp vHat
      rw [h, real_inner_comm]
    rw [quadForm_def]
    simp only [w_η, map_smul, map_add, map_neg, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, conj_trivial]
    have hR_sq : R⁻¹ * R⁻¹ = R2⁻¹ := by
      rw [← mul_inv, ← sq, Real.sq_sqrt hR2_pos.le]
    have h1 : ⟪vHat, A.toEuclideanLin vHat⟫ = quadForm A vHat := (quadForm_def A vHat).symm
    have h2 : ⟪u_perp, A.toEuclideanLin u_perp⟫ = quadForm A u_perp := (quadForm_def A u_perp).symm
    have h3 : ⟪vHat, A.toEuclideanLin u_perp⟫ = ⟪A.toEuclideanLin vHat, u_perp⟫ := by
      rw [real_inner_comm, hsym]
    have h4 : ⟪u_perp, A.toEuclideanLin vHat⟫ = ⟪A.toEuclideanLin vHat, u_perp⟫ := by
      rw [real_inner_comm u_perp (A.toEuclideanLin vHat)]
    rw [h1, h2, h3, h4]
    calc R⁻¹ * (-‖η_perp‖ * (R⁻¹ * (-‖η_perp‖ * quadForm A vHat +
            (‖mHat‖ + η_par) * ⟪A.toEuclideanLin vHat, u_perp⟫)) +
          (‖mHat‖ + η_par) * (R⁻¹ * (-‖η_perp‖ * ⟪A.toEuclideanLin vHat, u_perp⟫ +
            (‖mHat‖ + η_par) * quadForm A u_perp)))
        = (R⁻¹ * R⁻¹) * (‖η_perp‖ ^ 2 * quadForm A vHat -
            2 * ‖η_perp‖ * (‖mHat‖ + η_par) * ⟪A.toEuclideanLin vHat, u_perp⟫ +
            (‖mHat‖ + η_par) ^ 2 * quadForm A u_perp) := by ring
      _ = R2⁻¹ * (‖η_perp‖ ^ 2 * quadForm A vHat -
            2 * ‖η_perp‖ * (‖mHat‖ + η_par) * ⟪A.toEuclideanLin vHat, u_perp⟫ +
            (‖mHat‖ + η_par) ^ 2 * quadForm A u_perp) := by rw [hR_sq]
      _ = (‖η_perp‖ ^ 2 / R2) * quadForm A vHat -
            (2 * ‖η_perp‖ * (‖mHat‖ + η_par) / R2) * ⟪A.toEuclideanLin vHat, u_perp⟫ +
            ((‖mHat‖ + η_par) ^ 2 / R2) * quadForm A u_perp := by ring
  have hmid_nn : 0 ≤
      -(2 * ‖η_perp‖ * (‖mHat‖ + η_par) / R2) * ⟪A.toEuclideanLin vHat, u_perp⟫ := by
    have hin_le : ⟪A.toEuclideanLin vHat, u_perp⟫ ≤ 0 := by
      simp only [u_perp, inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hη_perp_pos.le) hη_z
    have hadd_nn : 0 ≤ ‖mHat‖ + η_par := by linarith only [hmHat_add_ge, norm_nonneg mHat]
    have hcoef_nn : 0 ≤ 2 * ‖η_perp‖ * (‖mHat‖ + η_par) / R2 :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hadd_nn) hR2_pos.le
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hcoef_nn) hin_le
  have hL_le_mHat : L ≤ ‖mHat‖ ^ 2 / 5000 := by
    have h1 : (100 * κ_up * Real.sqrt ((d : ℝ) / (N : ℝ))) ^ 2 ≤ ‖mHat‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmHat 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hd_pos.le hN_pos.le)] at h1
    dsimp only [L]
    linarith only [h1]
  have hq_vHat_lo : ‖mHat‖ ^ 2 / 16 ≤ quadForm A vHat := by
    have hq := hquad_lo vHat hvHat_sph
    have hin1 : ⟪vHat, (‖mHat‖ + η_par) • vHat⟫ = ‖mHat‖ + η_par := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hvHat_norm, one_pow, mul_one]
    have hin2 : ⟪vHat, ‖η_perp‖ • u_perp⟫ = 0 := by
      rw [inner_smul_right, hvHat_u_perp, mul_zero]
    have hin : ⟪vHat, vTilde⟫ = ‖mHat‖ + η_par := by
      rw [hvtilde_eq, inner_add_right, hin1, hin2, add_zero]
    rw [hin] at hq
    have hsq : ‖mHat‖ ^ 2 / 4 ≤ (‖mHat‖ + η_par) ^ 2 := by
      have hsub : (‖mHat‖ / 2) ^ 2 ≤ (‖mHat‖ + η_par) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmHat_add_ge 2
      have heq4 : (‖mHat‖ / 2) ^ 2 = ‖mHat‖ ^ 2 / 4 := by ring
      linarith only [hsub, heq4]
    have hm2_nn : 0 ≤ ‖mHat‖ ^ 2 := sq_nonneg _
    have hlo1 : (1 / 2 : ℝ) * (‖mHat‖ ^ 2 / 4 + 1) - ‖mHat‖ ^ 2 / 5000 ≤ quadForm A vHat :=
      le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add hsq le_rfl) (by norm_num))
        hL_le_mHat) hq
    have hlo2 : ‖mHat‖ ^ 2 / 16 ≤ (1 / 2 : ℝ) * (‖mHat‖ ^ 2 / 4 + 1) - ‖mHat‖ ^ 2 / 5000 := by
      have hid : (1 / 2 : ℝ) * (‖mHat‖ ^ 2 / 4 + 1) - ‖mHat‖ ^ 2 / 5000 - ‖mHat‖ ^ 2 / 16 =
          1 / 2 + (1 / 8 - 1 / 5000 - 1 / 16) * ‖mHat‖ ^ 2 := by ring
      nlinarith only [hid, hm2_nn]
    exact hlo2.trans hlo1
  have hR2_le : R2 ≤ 3 * ‖mHat‖ ^ 2 := by
    have hη_perp_mHat : ‖η_perp‖ ^ 2 ≤ ‖mHat‖ ^ 2 / 2500 := by
      have hκ2 : 1 ≤ κ_up ^ 2 := one_le_pow₀ hκup
      have h4L : 4 * ((d : ℝ) / (N : ℝ)) ≤ 2 * L := by
        dsimp only [L]
        have hdN_nn : 0 ≤ (d : ℝ) / (N : ℝ) := div_nonneg hd_pos.le hN_pos.le
        nlinarith only [hκ2, hdN_nn]
      have hdiv : 4 * (d : ℝ) / (N : ℝ) = 4 * ((d : ℝ) / (N : ℝ)) := by ring
      linarith only [hη_perp_hi, h4L, hdiv, hL_le_mHat]
    have hsq : (‖mHat‖ + η_par) ^ 2 ≤ (3 * ‖mHat‖ / 2) ^ 2 := by
      have hadd_nn : 0 ≤ ‖mHat‖ + η_par := by linarith only [hmHat_add_ge, norm_nonneg mHat]
      exact pow_le_pow_left₀ hadd_nn hmHat_add_le 2
    dsimp only [R2]
    linarith only [hη_perp_mHat, hsq, sq_nonneg ‖mHat‖]
  have hfirst_lo : (d : ℝ) / (288 * (N : ℝ)) ≤ (‖η_perp‖ ^ 2 / R2) * quadForm A vHat := by
    have hq_nn : 0 ≤ quadForm A vHat := by linarith only [hq_vHat_lo, sq_nonneg ‖mHat‖]
    have h1 : (d : ℝ) / (6 * (N : ℝ)) / (3 * ‖mHat‖ ^ 2) ≤ ‖η_perp‖ ^ 2 / R2 :=
      div_le_div₀ (by positivity) hη_perp_lo hR2_pos hR2_le
    have h2 : ((d : ℝ) / (6 * (N : ℝ)) / (3 * ‖mHat‖ ^ 2)) * (‖mHat‖ ^ 2 / 16) ≤
        (‖η_perp‖ ^ 2 / R2) * quadForm A vHat :=
      mul_le_mul h1 hq_vHat_lo (by positivity) (by positivity)
    have heq : ((d : ℝ) / (6 * (N : ℝ)) / (3 * ‖mHat‖ ^ 2)) * (‖mHat‖ ^ 2 / 16) =
        (d : ℝ) / (288 * (N : ℝ)) := by
      field_simp [hmHat_pos.ne', hN_pos.ne']
      ring
    linarith only [h2, heq]
  have hlast_lo : -B - 4800 * κ_up ^ 2 / (N : ℝ) ≤
      ((‖mHat‖ + η_par) ^ 2 / R2) * quadForm A u_perp := by
    have hratio_le1 : (‖mHat‖ + η_par) ^ 2 / R2 ≤ 1 := by
      rw [div_le_one hR2_pos]
      dsimp only [R2]
      linarith only [sq_nonneg ‖η_perp‖]
    have hratio_nn : 0 ≤ (‖mHat‖ + η_par) ^ 2 / R2 := by positivity
    have hneg : -B - 4800 * κ_up ^ 2 / (N : ℝ) ≤ 0 := by
      have : 0 ≤ 4800 * κ_up ^ 2 / (N : ℝ) := by positivity
      linarith only [hB_pos, this]
    calc -B - 4800 * κ_up ^ 2 / (N : ℝ)
        ≤ ((‖mHat‖ + η_par) ^ 2 / R2) * (-B - 4800 * κ_up ^ 2 / (N : ℝ)) := by
          have := mul_le_mul_of_nonpos_right hratio_le1 hneg
          linarith only [this]
      _ ≤ ((‖mHat‖ + η_par) ^ 2 / R2) * quadForm A u_perp :=
          mul_le_mul_of_nonneg_left hquad_u_perp_lo hratio_nn
  have htot_lo : (d : ℝ) / (288 * (N : ℝ)) - B - 4800 * κ_up ^ 2 / (N : ℝ) ≤ quadForm A w_η := by
    linarith only [hq_w_expand, hmid_nn, hfirst_lo, hlast_lo]
  have hcontra : 2 * B + 4800 * κ_up ^ 2 / (N : ℝ) < (d : ℝ) / (288 * (N : ℝ)) := by
    have hdN_big : 100000000 * κ_up ^ 2 ≤ (d : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]; exact hd_N
    have hsqrt_le :
        4 * κ_up * Real.sqrt ((d : ℝ) / (N : ℝ)) ≤ (1 / 2500 : ℝ) * ((d : ℝ) / (N : ℝ)) := by
      have hsq_ge : 10000 * κ_up ≤ Real.sqrt ((d : ℝ) / (N : ℝ)) := by
        rw [Real.le_sqrt (by positivity) (div_nonneg hd_pos.le hN_pos.le)]
        nlinarith only [hdN_big]
      have hmul := mul_le_mul_of_nonneg_right hsq_ge (Real.sqrt_nonneg ((d : ℝ) / (N : ℝ)))
      rw [← sq, Real.sq_sqrt (div_nonneg hd_pos.le hN_pos.le)] at hmul
      linarith only [hmul]
    have h2_le : (2 : ℝ) ≤ (1 / 10000 : ℝ) * ((d : ℝ) / (N : ℝ)) := by
      have hκ2 : 1 ≤ κ_up ^ 2 := one_le_pow₀ hκup
      nlinarith only [hdN_big, hκ2]
    have hk2_le : 4800 * κ_up ^ 2 / (N : ℝ) ≤ (1 / 10000 : ℝ) * ((d : ℝ) / (N : ℝ)) := by
      have h1 : 4800 * κ_up ^ 2 / (N : ℝ) ≤ 4800 * κ_up ^ 2 :=
        div_le_self (by positivity) (by exact_mod_cast hN)
      nlinarith only [h1, hdN_big]
    dsimp only [B]
    have heq : (d : ℝ) / (288 * (N : ℝ)) = (1 / 288 : ℝ) * ((d : ℝ) / (N : ℝ)) := by ring
    have hdN_pos : 0 < (d : ℝ) / (N : ℝ) := div_pos hd_pos hN_pos
    linarith only [hsqrt_le, h2_le, hk2_le, heq, hdN_pos]
  linarith only [hq_w_le, htot_lo, hcontra]

/-! ### 3. Gaussian Moments, Concentration, and Reflection Symmetry -/

private lemma integral_inner_sq_stdGaussian {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) :
    ∫ x : EuclideanSpace ℝ (Fin k), ⟪w, x⟫ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) =
      ‖w‖ ^ 2 := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin k))
  have heq : (fun x : EuclideanSpace ℝ (Fin k) ↦ ⟪w, x⟫ ^ 2) =
      fun x ↦ (innerSL ℝ w x - γ[innerSL ℝ w]) ^ 2 := by
    ext x
    rw [integral_strongDual_stdGaussian (innerSL ℝ w), sub_zero, innerSL_apply_apply]
  rw [heq, ← variance_eq_integral (IsGaussian.memLp_dual _ _ 2 (by simp)).aemeasurable,
    variance_dual_stdGaussian, innerSL_apply_norm]

private lemma integrable_inner_sq_stdGaussian {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ ⟪w, x⟫ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  have hmem : MemLp (innerSL ℝ w) 2 (stdGaussian (EuclideanSpace ℝ (Fin k))) :=
    IsGaussian.memLp_dual _ _ 2 (by simp)
  simpa [innerSL_apply_apply] using hmem.integrable_sq

private lemma integral_norm_sq_sub_sq_stdGaussian (k : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin k), (‖x‖ ^ 2 - (k : ℝ)) ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) = 2 * (k : ℝ) := by
  let π := Measure.pi (fun _ : Fin k ↦ (gaussianReal 0 1 : Measure ℝ))
  have hlaw_std : stdGaussian (EuclideanSpace ℝ (Fin k)) = π.map (WithLp.toLp 2) := by
    rw [← multivariateGaussian_zero_one, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
    rfl
  have hchg : ∫ x : EuclideanSpace ℝ (Fin k), (‖x‖ ^ 2 - (k : ℝ)) ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin k))) =
      ∫ y : Fin k → ℝ, (∑ i : Fin k, (y i ^ 2 - 1)) ^ 2 ∂π := by
    have hmap : ∫ x : EuclideanSpace ℝ (Fin k), (‖x‖ ^ 2 - (k : ℝ)) ^ 2 ∂π.map (WithLp.toLp 2) =
        ∫ y : Fin k → ℝ, (‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin k))‖ ^ 2 - (k : ℝ)) ^ 2
          ∂π :=
      integral_map (PiLp.continuous_toLp 2 (fun _ : Fin k ↦ ℝ)).measurable.aemeasurable
        ((continuous_norm.pow 2).sub continuous_const |>.pow 2).aestronglyMeasurable
    rw [hlaw_std, hmap]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : (∑ i : Fin k, ‖y i‖ ^ 2) - (k : ℝ) = ∑ i : Fin k, (y i ^ 2 - 1) := by
      simp [Finset.sum_sub_distrib, Real.norm_eq_abs, sq_abs]
    rw [hsum]
  rw [hchg]
  have hlaw : ∀ i : Fin k, π.map (fun y : Fin k → ℝ ↦ y i) = gaussianReal 0 1 := fun i ↦
    (measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) i).map_eq
  have hsq_gauss : MemLp (fun r : ℝ ↦ r ^ 2) 2 (gaussianReal 0 1) := by
    have h4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) :=
      memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top
    have hp : (4 : ℝ≥0∞) / 2 = 2 := by
      calc (4 : ℝ≥0∞) / 2 = (2 * 2 : ℝ≥0∞) / 2 := by norm_num
      _ = 2 := ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
    have h := h4.norm_rpow_div 2
    rw [hp] at h
    convert h using 1
    ext r
    simp [Real.norm_eq_abs, sq_abs]
  have hmem4 : ∀ i : Fin k, MemLp (fun y : Fin k → ℝ ↦ y i ^ 2 - 1) 2 π := fun i ↦ by
    have hbase : MemLp (fun r : ℝ ↦ r ^ 2 - 1) 2 (gaussianReal 0 1) :=
      hsq_gauss.sub (memLp_const 1)
    rw [← hlaw i] at hbase
    exact (memLp_map_measure_iff hbase.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp hbase
  have hint_prod : ∀ i j : Fin k,
      Integrable (fun y : Fin k → ℝ ↦ (y i ^ 2 - 1) * (y j ^ 2 - 1)) π := fun i j ↦
    (hmem4 i).integrable_mul (hmem4 j)
  have hsq_sum : ∀ y : Fin k → ℝ, (∑ i : Fin k, (y i ^ 2 - 1)) ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k, (y i ^ 2 - 1) * (y j ^ 2 - 1) := fun y ↦ by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hsq_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j]
  have hmean0 : ∀ i : Fin k, ∫ y : Fin k → ℝ, (y i ^ 2 - 1) ∂π = 0 := fun i ↦ by
    have hmap_i : ∫ y : Fin k → ℝ, (y i ^ 2 - 1) ∂π =
        ∫ r : ℝ, (r ^ 2 - 1) ∂(gaussianReal 0 1) := by
      rw [← hlaw i, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
    rw [hmap_i]
    have hsub : Integrable (fun r : ℝ ↦ r ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq
    rw [integral_sub hsub (integrable_const 1), TauCeti.Probability.integral_sq_gaussianReal]
    simp
  have hdiag : ∀ i : Fin k, ∫ y : Fin k → ℝ, (y i ^ 2 - 1) * (y i ^ 2 - 1) ∂π = 2 := fun i ↦ by
    have hmap_i : ∫ y : Fin k → ℝ, (y i ^ 2 - 1) * (y i ^ 2 - 1) ∂π =
        ∫ r : ℝ, (r ^ 2 - 1) * (r ^ 2 - 1) ∂(gaussianReal 0 1) := by
      rw [← hlaw i, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
    rw [hmap_i]
    have heq : (fun r : ℝ ↦ (r ^ 2 - 1) * (r ^ 2 - 1)) = fun r ↦ r ^ 4 - 2 * r ^ 2 + 1 := by
      ext r; ring
    rw [heq]
    have h4 : Integrable (fun r : ℝ ↦ r ^ 4) (gaussianReal 0 1) := by
      convert hsq_gauss.integrable_sq using 2
      ring
    have h2 : Integrable (fun r : ℝ ↦ 2 * r ^ 2) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2
        ENNReal.ofNat_ne_top).integrable_sq).const_mul 2
    rw [integral_add (f := fun r : ℝ ↦ r ^ 4 - 2 * r ^ 2) (g := fun _ ↦ (1 : ℝ))
      (h4.sub h2) (integrable_const 1), integral_sub h4 h2, integral_const_mul,
      integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hcm4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal (m := 0) (v := 1)
    have hcm2 := TauCeti.Probability.integral_sq_gaussianReal (m := 0) (v := 1)
    simp only [sub_zero, NNReal.coe_one] at hcm4 hcm2
    linarith
  have hoff : ∀ i j : Fin k, i ≠ j →
      ∫ y : Fin k → ℝ, (y i ^ 2 - 1) * (y j ^ 2 - 1) ∂π = 0 := fun i j hij ↦ by
    have hind_ij : IndepFun (fun y : Fin k → ℝ ↦ y i) (fun y : Fin k → ℝ ↦ y j) π :=
      (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin k ↦ (gaussianReal 0 1 : Measure ℝ))
        fun _ ↦ aemeasurable_id).indepFun hij
    have hind_sq : IndepFun (fun y : Fin k → ℝ ↦ y i ^ 2 - 1)
        (fun y : Fin k → ℝ ↦ y j ^ 2 - 1) π :=
      hind_ij.comp (by fun_prop : Measurable fun r : ℝ ↦ r ^ 2 - 1)
        (by fun_prop : Measurable fun r : ℝ ↦ r ^ 2 - 1)
    rw [hind_sq.integral_fun_mul_eq_mul_integral (hmem4 i).aestronglyMeasurable
      (hmem4 j).aestronglyMeasurable, hmean0 i, hmean0 j, mul_zero]
  have hrow : ∀ i : Fin k,
      ∫ y : Fin k → ℝ, ∑ j : Fin k, (y i ^ 2 - 1) * (y j ^ 2 - 1) ∂π = 2 := fun i ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_prod i j,
      Finset.sum_eq_single i (fun j _ hji ↦ hoff i j (Ne.symm hji))
        (fun hm ↦ absurd (Finset.mem_univ _) hm), hdiag i]
  simp [hrow, mul_comm]

private lemma integrable_norm_sq_sub_sq_stdGaussian (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ (‖x‖ ^ 2 - (k : ℝ)) ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
  have h4 : MemLp (fun x : EuclideanSpace ℝ (Fin k) ↦ ‖x‖ ^ 2) 2
      (stdGaussian (EuclideanSpace ℝ (Fin k))) := by
    have h := IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin k))) 4 (by simp)
    have hp : (4 : ℝ≥0∞) / 2 = 2 := by
      calc (4 : ℝ≥0∞) / 2 = (2 * 2 : ℝ≥0∞) / 2 := by norm_num
      _ = 2 := ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
    have h2 := h.norm_rpow_div 2
    rw [hp] at h2
    simpa [Real.rpow_two] using h2
  exact (h4.sub (memLp_const (k : ℝ))).integrable_sq

lemma measureReal_norm_sq_sub_gt_le {k : ℕ} {τ c : ℝ} (hc : 0 < c) :
    ((stdGaussian (EuclideanSpace ℝ (Fin k))).map (τ • ·)).real
        {x : EuclideanSpace ℝ (Fin k) | c < |‖x‖ ^ 2 - τ ^ 2 * (k : ℝ)|} ≤
      2 * (k : ℝ) * τ ^ 4 / c ^ 2 := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin k))
  have hmeas_smul : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ τ • x) := by fun_prop
  have hset_meas : MeasurableSet
      {x : EuclideanSpace ℝ (Fin k) | c < |‖x‖ ^ 2 - τ ^ 2 * (k : ℝ)|} :=
    (isOpen_lt continuous_const (((continuous_norm.pow 2).sub continuous_const).abs)).measurableSet
  rw [measureReal_def, Measure.map_apply hmeas_smul hset_meas, ← measureReal_def]
  set f : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ τ ^ 4 * (‖x‖ ^ 2 - (k : ℝ)) ^ 2
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by positivity
  have hf_int : Integrable f γ := (integrable_norm_sq_sub_sq_stdGaussian k).const_mul (τ ^ 4)
  have hf_exp : ∫ x, f x ∂γ = 2 * (k : ℝ) * τ ^ 4 := by
    rw [integral_const_mul, integral_norm_sq_sub_sq_stdGaussian k]; ring
  have hsub : (fun x : EuclideanSpace ℝ (Fin k) ↦ τ • x) ⁻¹'
        {x | c < |‖x‖ ^ 2 - τ ^ 2 * (k : ℝ)|} ⊆ {x | c ^ 2 ≤ f x} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    have hnorm : ‖τ • x‖ ^ 2 - τ ^ 2 * (k : ℝ) = τ ^ 2 * (‖x‖ ^ 2 - (k : ℝ)) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [hnorm, abs_mul, abs_of_nonneg (sq_nonneg τ)] at hx
    have hsq : c ^ 2 ≤ (τ ^ 2 * |‖x‖ ^ 2 - (k : ℝ)|) ^ 2 :=
      pow_le_pow_left₀ hc.le hx.le 2
    have hfeq : f x = (τ ^ 2 * |‖x‖ ^ 2 - (k : ℝ)|) ^ 2 := by
      dsimp only [f]; rw [mul_pow, sq_abs]; ring
    linarith
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := γ) (ae_of_all γ hf_nn) hf_int (c ^ 2)
  rw [hf_exp] at hmk
  calc γ.real ((fun x : EuclideanSpace ℝ (Fin k) ↦ τ • x) ⁻¹'
        {x | c < |‖x‖ ^ 2 - τ ^ 2 * (k : ℝ)|})
      ≤ γ.real {x | c ^ 2 ≤ f x} := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ 2 * (k : ℝ) * τ ^ 4 / c ^ 2 := (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by linarith)

lemma measureReal_inner_sq_gt_le {k : ℕ} {τ c : ℝ} (hc : 0 < c)
    {w : EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ ≤ 1) :
    ((stdGaussian (EuclideanSpace ℝ (Fin k))).map (τ • ·)).real
        {x : EuclideanSpace ℝ (Fin k) | c < ⟪w, x⟫ ^ 2} ≤
      τ ^ 2 / c := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin k))
  have hmeas_smul : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ τ • x) := by fun_prop
  have hset_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin k) | c < ⟪w, x⟫ ^ 2} :=
    (isOpen_lt continuous_const ((continuous_const.inner continuous_id).pow 2)).measurableSet
  rw [measureReal_def, Measure.map_apply hmeas_smul hset_meas, ← measureReal_def]
  set f : EuclideanSpace ℝ (Fin k) → ℝ := fun x ↦ τ ^ 2 * ⟪w, x⟫ ^ 2
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ by positivity
  have hf_int : Integrable f γ := (integrable_inner_sq_stdGaussian w).const_mul (τ ^ 2)
  have hf_exp : ∫ x, f x ∂γ = τ ^ 2 * ‖w‖ ^ 2 := by
    rw [integral_const_mul, integral_inner_sq_stdGaussian w]
  have hsub : (fun x : EuclideanSpace ℝ (Fin k) ↦ τ • x) ⁻¹'
        {x | c < ⟪w, x⟫ ^ 2} ⊆ {x | c ≤ f x} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    rw [inner_smul_right, mul_pow] at hx
    exact hx.le
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := γ) (ae_of_all γ hf_nn) hf_int c
  rw [hf_exp] at hmk
  have hle_real : c * γ.real {x | c ≤ f x} ≤ τ ^ 2 := by
    have hw2 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    calc c * γ.real {x | c ≤ f x} ≤ τ ^ 2 * ‖w‖ ^ 2 := hmk
      _ ≤ τ ^ 2 * 1 := mul_le_mul_of_nonneg_left hw2 (sq_nonneg τ)
      _ = τ ^ 2 := mul_one _
  calc γ.real ((fun x : EuclideanSpace ℝ (Fin k) ↦ τ • x) ⁻¹' {x | c < ⟪w, x⟫ ^ 2})
      ≤ γ.real {x | c ≤ f x} := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ τ ^ 2 / c := (le_div_iff₀ hc).mpr (by linarith)

lemma measureReal_inner_perp_le_zero_ge_half {d : ℕ} {τ : ℝ}
    (vHat z : EuclideanSpace ℝ (Fin d)) (hvHat : ‖vHat‖ = 1) :
    (1 / 2 : ℝ) ≤
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (τ • ·)).real
        {x : EuclideanSpace ℝ (Fin d) | ⟪z, x - ⟪x, vHat⟫ • vHat⟫ ≤ 0} := by
  let Rlin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ (2 * ⟪x, vHat⟫) • vHat - x
      map_add' := fun x y ↦ by simp only [inner_add_left]; module
      map_smul' := fun r x ↦ by
        simp only [inner_smul_left, conj_trivial, RingHom.id_apply, smul_sub, smul_smul]; ring_nf }
  let R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearEquiv :=
        { toLinearMap := Rlin
          invFun := Rlin
          left_inv := fun x ↦ by
            simp only [Rlin, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_smul_left,
              conj_trivial, real_inner_self_eq_norm_sq, hvHat, one_pow, mul_one]
            module
          right_inv := fun x ↦ by
            simp only [Rlin, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_smul_left,
              conj_trivial, real_inner_self_eq_norm_sq, hvHat, one_pow, mul_one]
            module }
      norm_map' := fun x ↦ by
        change ‖Rlin x‖ = ‖x‖
        have hsq : ‖Rlin x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          simp only [Rlin, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
            inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, hvHat,
            one_pow, mul_one, real_inner_comm vHat x]
          ring
        have h1 : ‖Rlin x‖ = Real.sqrt (‖Rlin x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        have h2 : ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        rw [h1, h2, hsq] }
  let μ := (stdGaussian (EuclideanSpace ℝ (Fin d))).map (τ • ·)
  have hmp : MeasurePreserving R μ μ := R.measurePreserving_map_smul_stdGaussian τ
  set S_le : Set (EuclideanSpace ℝ (Fin d)) := {x | ⟪z, x - ⟪x, vHat⟫ • vHat⟫ ≤ 0}
  set S_ge : Set (EuclideanSpace ℝ (Fin d)) := {x | 0 ≤ ⟪z, x - ⟪x, vHat⟫ • vHat⟫}
  have hpre : R ⁻¹' S_le = S_ge := by
    ext x
    simp only [Set.mem_preimage, S_le, S_ge, Set.mem_ofPred_eq]
    have hRx : R x - ⟪R x, vHat⟫ • vHat = -(x - ⟪x, vHat⟫ • vHat) := by
      change ((2 * ⟪x, vHat⟫) • vHat - x) -
        ⟪(2 * ⟪x, vHat⟫) • vHat - x, vHat⟫ • vHat = -(x - ⟪x, vHat⟫ • vHat)
      simp only [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hvHat,
        one_pow, mul_one]
      module
    rw [hRx, inner_neg_right, neg_nonpos]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪z, x - ⟪x, vHat⟫ • vHat⟫) := by
    fun_prop
  have hS_le_meas : MeasurableSet S_le := (isClosed_le hcont continuous_const).measurableSet
  have heq : μ.real S_le = μ.real S_ge := by
    rw [measureReal_def, measureReal_def, ← hmp.measure_preimage hS_le_meas.nullMeasurableSet,
      hpre]
  have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ⊆ S_le ∪ S_ge := fun x _ ↦ by
    simpa [S_le, S_ge] using le_total ⟪z, x - ⟪x, vHat⟫ • vHat⟫ 0
  have h1 : (1 : ℝ) ≤ μ.real (S_le ∪ S_ge) := by
    rw [← probReal_univ (μ := μ)]
    exact measureReal_mono huniv (measure_ne_top _ _)
  have h2 : μ.real (S_le ∪ S_ge) ≤ μ.real S_le + μ.real S_ge :=
    measureReal_union_le S_le S_ge
  linarith

end Papers.arxiv_2402_08288
