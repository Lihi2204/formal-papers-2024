module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08288/README.md.
-/

public import Papers.arxiv_2402_08288.Defs

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Spectral, Trace, and Gaussian Witness Preliminaries

Operator-norm characterizations, ordered eigenvalue monotonicity and tail-sum bounds, projected
covariance trace inequalities, and the standard Gaussian witness for `SatisfiesBasicAssumption`
in the formalization of `arXiv:2402.08288`.

## Main declarations

* `opNorm_le_of_forall_quadForm`, `opNorm_eq_sSup_quadForm`: variational operator norm for real
  symmetric matrices.
* `orderedEigenvalue_nonneg`, `orderedEigenvalue_antitone`, `sum_orderedEigenvalue_eq_trace`,
  `orderedEigenvalue_one_eq_opNorm`: spectral identities for positive semi-definite matrices.
* `tailEigenSum_nonneg`, `tailEigenSum_one`, `tailEigenSum_antitone`,
  `mul_orderedEigenvalue_le_two_mul_tailEigenSum`: eigenvalue tail-sum inequalities.
* `effectiveRank_nonneg`, `opNorm_mul_effectiveRank_eq_trace`, `effectiveRank_one`: effective rank
  properties.
* `marginalStd_add_le`, `supportNorm_unitBall`: triangle inequality for `σ` and Euclidean support
  functional.
* `trace_proj_cov_le`: trace projection estimate (`main.tex:910-924`, `\label{ineq:trace_Eperp}`).
* `satisfiesBasicAssumption_stdGaussian`: intended-domain Gaussian witness for
  `SatisfiesBasicAssumption`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2402_08288

private lemma transpose_eq_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : Aᵀ = A := by
  ext i j
  have h := congrFun (congrFun hA i) j
  simpa [Matrix.conjTranspose] using h

lemma opNorm_le_of_forall_quadForm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u ∈ unitSphere d, |quadForm A u| ≤ M) :
    opNorm A ≤ M := by
  rw [opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM (fun x ↦ ?_)
  by_cases hx : x = 0
  · simp [hx]
  have hquad_all : ∀ w : EuclideanSpace ℝ (Fin d), |⟪w, A.toEuclideanLin w⟫| ≤ M * ‖w‖ ^ 2 := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hu : (‖w‖⁻¹ • w) ∈ unitSphere d := by
      rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
    have hbu := hbound _ hu
    rw [quadForm_smul] at hbu
    have hmul : |‖w‖⁻¹ ^ 2 * quadForm A w| = ‖w‖⁻¹ ^ 2 * |quadForm A w| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    rw [hmul] at hbu
    calc |⟪w, A.toEuclideanLin w⟫|
        = ‖w‖ ^ 2 * (‖w‖⁻¹ ^ 2 * |quadForm A w|) := by
          rw [quadForm_def]
          field_simp [hwn.ne']
      _ ≤ ‖w‖ ^ 2 * M := by gcongr
      _ = M * ‖w‖ ^ 2 := mul_comm _ _
  have hbilin : ∀ u v : EuclideanSpace ℝ (Fin d),
      |⟪u, A.toEuclideanLin v⟫| ≤ M * ‖u‖ * ‖v‖ := by
    intro u v
    by_cases hu : u = 0
    · simp [hu]
    by_cases hv : v = 0
    · simp [hv]
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u' : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
    set v' : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have hu' : ‖u'‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hun.ne']
    have hv' : ‖v'‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
    have hpol : 4 * ⟪u', A.toEuclideanLin v'⟫ =
        quadForm A (u' + v') - quadForm A (u' - v') := by
      have h1 := quadForm_add_eq hA u' v'
      have h2 := quadForm_add_eq hA u' (-v')
      simp only [sub_eq_add_neg, quadForm_def, map_neg, inner_neg_left, inner_neg_right,
        neg_neg] at h1 h2 ⊢
      linarith
    have hpar : ‖u' + v'‖ ^ 2 + ‖u' - v'‖ ^ 2 = 4 := by
      have hp := parallelogram_law_with_norm ℝ u' v'
      rw [hu', hv'] at hp
      linarith
    have h4 : |4 * ⟪u', A.toEuclideanLin v'⟫| ≤ 4 * M := by
      rw [hpol]
      calc |quadForm A (u' + v') - quadForm A (u' - v')|
          ≤ |quadForm A (u' + v')| + |quadForm A (u' - v')| := abs_sub _ _
        _ ≤ M * ‖u' + v'‖ ^ 2 + M * ‖u' - v'‖ ^ 2 := add_le_add (hquad_all _) (hquad_all _)
        _ = M * (‖u' + v'‖ ^ 2 + ‖u' - v'‖ ^ 2) := by ring
        _ = 4 * M := by rw [hpar]; ring
    have huv' : |⟪u', A.toEuclideanLin v'⟫| ≤ M := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4
      linarith
    have hscale : ⟪u', A.toEuclideanLin v'⟫ = (‖u‖⁻¹ * ‖v‖⁻¹) * ⟪u, A.toEuclideanLin v⟫ := by
      simp only [u', v', map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    rw [hscale, abs_mul, abs_of_nonneg (by positivity)] at huv'
    calc |⟪u, A.toEuclideanLin v⟫|
        = (‖u‖ * ‖v‖) * (‖u‖⁻¹ * ‖v‖⁻¹ * |⟪u, A.toEuclideanLin v⟫|) := by
          field_simp [hun.ne', hvn.ne']
      _ ≤ (‖u‖ * ‖v‖) * M := by gcongr
      _ = M * ‖u‖ * ‖v‖ := by ring
  set y : EuclideanSpace ℝ (Fin d) := (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x
  by_cases hy : y = 0
  · simp only [hy, norm_zero]
    positivity
  have hy_eq : ⟪y, A.toEuclideanLin x⟫ = ‖y‖ ^ 2 := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact real_inner_self_eq_norm_sq y
  have hle := hbilin y x
  rw [hy_eq, abs_of_nonneg (sq_nonneg ‖y‖)] at hle
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  nlinarith

lemma opNorm_eq_sSup_quadForm {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    opNorm A = sSup ((fun u ↦ |quadForm A u|) '' unitSphere d) := by
  have hne : (unitSphere d).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
    simp [mem_unitSphere_iff]
  have hbdd : BddAbove ((fun u ↦ |quadForm A u|) '' unitSphere d) := by
    refine ⟨opNorm A, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have h := abs_inner_toEuclideanLin_le_opNorm A u u
    rw [mem_unitSphere_iff] at hu
    simpa [quadForm_def, hu] using h
  refine le_antisymm ?_ ?_
  · refine opNorm_le_of_forall_quadForm hA ?_ ?_
    · obtain ⟨u₀, hu₀⟩ := hne
      exact le_trans (abs_nonneg _) (le_csSup hbdd ⟨u₀, hu₀, rfl⟩)
    · intro u hu
      exact le_csSup hbdd ⟨u, hu, rfl⟩
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have h := abs_inner_toEuclideanLin_le_opNorm A u u
    rw [mem_unitSphere_iff] at hu
    simpa [quadForm_def, hu] using h

private lemma eigenvalues₀_eq_eigenvalues_equiv {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (j : Fin (Fintype.card (Fin d))) :
    hS.eigenvalues₀ j =
      hS.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))) j) := by
  simp [Matrix.IsHermitian.eigenvalues]

lemma orderedEigenvalue_nonneg {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (k : ℕ) :
    0 ≤ orderedEigenvalue S k := by
  rw [orderedEigenvalue_def]
  split_ifs with h1 h2
  · rw [eigenvalues₀_eq_eigenvalues_equiv h1]
    exact hS.eigenvalues_nonneg _
  · exact le_rfl
  · exact le_rfl

lemma orderedEigenvalue_antitone {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    orderedEigenvalue S k ≤ orderedEigenvalue S j := by
  by_cases hkd : k ≤ d
  · rw [orderedEigenvalue_of_mem hS.isHermitian hj (le_trans hjk hkd),
      orderedEigenvalue_of_mem hS.isHermitian (le_trans hj hjk) hkd]
    exact hS.isHermitian.eigenvalues₀_antitone (by simp only [Fin.mk_le_mk]; omega)
  · rw [orderedEigenvalue_of_gt S (by omega)]
    exact orderedEigenvalue_nonneg hS j

lemma sum_orderedEigenvalue_eq_trace {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) :
    (∑ i : Fin d, orderedEigenvalue S (i.1 + 1)) = S.trace := by
  rw [hS.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  let e : Fin d ≃ Fin d :=
    (finCongr (Fintype.card_fin d).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
  refine Finset.sum_equiv e (fun _ ↦ by simp) (fun i _ ↦ ?_)
  rw [orderedEigenvalue_of_mem hS (by omega) (by omega), eigenvalues₀_eq_eigenvalues_equiv hS]
  rfl

lemma orderedEigenvalue_one_eq_opNorm {d : ℕ} (hd : 0 < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    orderedEigenvalue S 1 = opNorm S := by
  have hHerm := hS.isHermitian
  let j₀ : Fin (Fintype.card (Fin d)) := ⟨0, by simp [Fintype.card_fin]; omega⟩
  have hle_eig : ∀ i : Fin d, hHerm.eigenvalues i ≤ orderedEigenvalue S 1 := by
    intro i
    rw [orderedEigenvalue_of_mem hHerm le_rfl hd]
    have hi : hHerm.eigenvalues i =
        hHerm.eigenvalues₀
          ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))).symm i) := rfl
    rw [hi]
    exact hHerm.eigenvalues₀_antitone (by simp [Fin.le_def])
  refine le_antisymm ?_ ?_
  · let i₀ : Fin d :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))) j₀
    have hi₀ : hHerm.eigenvalues i₀ = orderedEigenvalue S 1 := by
      rw [orderedEigenvalue_of_mem hHerm le_rfl hd, eigenvalues₀_eq_eigenvalues_equiv hHerm]
    set v : EuclideanSpace ℝ (Fin d) := hHerm.eigenvectorBasis i₀
    have hv_norm : ‖v‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i₀
    have hq : quadForm S v = orderedEigenvalue S 1 := by
      rw [quadForm_def, hHerm.toEuclideanLin_eigenvectorBasis, inner_smul_right,
        real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, hi₀]
      rfl
    have hle := abs_inner_toEuclideanLin_le_opNorm S v v
    rw [hv_norm, mul_one, mul_one] at hle
    rw [← quadForm_def, hq, abs_of_nonneg (orderedEigenvalue_nonneg hS 1)] at hle
    exact hle
  · refine opNorm_le_of_forall_quadForm hHerm (orderedEigenvalue_nonneg hS 1) (fun u hu ↦ ?_)
    rw [mem_unitSphere_iff] at hu
    have hrep := (hHerm.eigenvectorBasis.sum_repr u).symm
    have hq : quadForm S u =
        ∑ i : Fin d, hHerm.eigenvalues i * (hHerm.eigenvectorBasis.repr u i) ^ 2 := by
      conv_lhs => rw [quadForm_def, hrep]
      simpa [Real.norm_eq_abs, sq_abs] using
        hHerm.inner_toEuclideanLin_sum_smul_eigenvectorBasis
          (fun i ↦ hHerm.eigenvectorBasis.repr u i)
    have hsum_sq : (∑ i : Fin d, (hHerm.eigenvectorBasis.repr u i) ^ 2) = 1 := by
      have hn : ‖hHerm.eigenvectorBasis.repr u‖ ^ 2 = 1 := by
        rw [LinearIsometryEquiv.norm_map, hu, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    rw [abs_of_nonneg (quadForm_nonneg_of_posSemidef hS u), hq]
    calc ∑ i : Fin d, hHerm.eigenvalues i * (hHerm.eigenvectorBasis.repr u i) ^ 2
        ≤ ∑ i : Fin d, orderedEigenvalue S 1 * (hHerm.eigenvectorBasis.repr u i) ^ 2 := by
          refine Finset.sum_le_sum (fun i _ ↦ ?_)
          exact mul_le_mul_of_nonneg_right (hle_eig i) (sq_nonneg _)
      _ = orderedEigenvalue S 1 * ∑ i : Fin d, (hHerm.eigenvectorBasis.repr u i) ^ 2 := by
          rw [Finset.mul_sum]
      _ = orderedEigenvalue S 1 := by rw [hsum_sq, mul_one]

lemma tailEigenSum_nonneg {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (k : ℕ) :
    0 ≤ tailEigenSum S k := by
  refine Finset.sum_nonneg (fun i _ ↦ ?_)
  split_ifs
  · exact orderedEigenvalue_nonneg hS _
  · exact le_rfl

lemma tailEigenSum_one {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsHermitian) :
    tailEigenSum S 1 = S.trace := by
  rw [tailEigenSum_def, ← sum_orderedEigenvalue_eq_trace hS]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  simp

lemma tailEigenSum_antitone {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {j k : ℕ} (hjk : j ≤ k) :
    tailEigenSum S k ≤ tailEigenSum S j := by
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact orderedEigenvalue_nonneg hS _
  · exact le_rfl

lemma mul_orderedEigenvalue_le_two_mul_tailEigenSum {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) {r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) :
    (r : ℝ) * orderedEigenvalue S r ≤ 2 * tailEigenSum S ((r + 1) / 2) := by
  set a : ℕ := (r + 1) / 2
  set F : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ a ≤ i.1 + 1 ∧ i.1 + 1 ≤ r)
  have hcard : r ≤ 2 * F.card := by
    have hF : F.card = r - a + 1 := by
      have hbij : F.card = (Finset.Icc (a - 1) (r - 1)).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
        · intro i hi
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_Icc]
          omega
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          refine ⟨⟨m, by omega⟩, ?_, rfl⟩
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [hbij, Nat.card_Icc]
      omega
    omega
  have hsum_le : (F.card : ℝ) * orderedEigenvalue S r ≤ tailEigenSum S a := by
    calc (F.card : ℝ) * orderedEigenvalue S r
        = ∑ _i ∈ F, orderedEigenvalue S r := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ F, orderedEigenvalue S (i.1 + 1) := by
          refine Finset.sum_le_sum (fun i hi ↦ ?_)
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact orderedEigenvalue_antitone hS (by omega) hi.2
      _ = ∑ i ∈ F, (if a ≤ i.1 + 1 then orderedEigenvalue S (i.1 + 1) else 0) := by
          refine Finset.sum_congr rfl (fun i hi ↦ ?_)
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [hi.1]
      _ ≤ tailEigenSum S a := by
          refine Finset.sum_le_univ_sum_of_nonneg (fun i ↦ ?_)
          split_ifs
          · exact orderedEigenvalue_nonneg hS _
          · exact le_rfl
  have hcard_r : (r : ℝ) ≤ 2 * (F.card : ℝ) := by exact_mod_cast hcard
  have hnn : 0 ≤ orderedEigenvalue S r := orderedEigenvalue_nonneg hS r
  calc (r : ℝ) * orderedEigenvalue S r
      ≤ (2 * (F.card : ℝ)) * orderedEigenvalue S r :=
        mul_le_mul_of_nonneg_right hcard_r hnn
    _ = 2 * ((F.card : ℝ) * orderedEigenvalue S r) := by ring
    _ ≤ 2 * tailEigenSum S a := by gcongr

lemma effectiveRank_nonneg {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    0 ≤ effectiveRank S := by
  rw [effectiveRank_def]
  exact div_nonneg (by
    rw [← sum_orderedEigenvalue_eq_trace hS.isHermitian]
    exact Finset.sum_nonneg fun i _ ↦ orderedEigenvalue_nonneg hS _)
    (orderedEigenvalue_nonneg hS 1)

lemma opNorm_mul_effectiveRank_eq_trace {d : ℕ} (hd : 0 < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hpos : 0 < opNorm S) :
    opNorm S * effectiveRank S = S.trace := by
  rw [effectiveRank_def, orderedEigenvalue_one_eq_opNorm hd hS]
  exact mul_div_cancel₀ _ hpos.ne'

lemma effectiveRank_one {d : ℕ} (hd : 0 < d) :
    effectiveRank (1 : Matrix (Fin d) (Fin d) ℝ) = (d : ℝ) := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hne : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ≠ 0 := by
    intro h
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd⟩) h
    simp at hc
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨_, 0, hne⟩
  have hnorm : opNorm (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    rw [opNorm_def, map_one]
    exact ContinuousLinearMap.norm_id
  rw [effectiveRank_def, orderedEigenvalue_one_eq_opNorm hd h1, hnorm]
  simp

lemma marginalStd_add_le {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0)
    (u v : EuclideanSpace ℝ (Fin d)) :
    marginalStd μ (u + v) ≤ marginalStd μ u + marginalStd μ v := by
  have hcov : (TauCeti.covMatrix μ).PosSemidef := TauCeti.posSemidef_covMatrix μ hμ2
  set R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt (TauCeti.covMatrix μ)
  have hSq : ∀ w : EuclideanSpace ℝ (Fin d), marginalStd μ w = ‖R.toEuclideanLin w‖ := by
    intro w
    rw [marginalStd_def, marginalVar_eq_quadForm_covMatrix hμ2 hmean w, quadForm_def]
    have hmul : Rᵀ * R = TauCeti.covMatrix μ := by
      have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
      have hRt : Rᵀ = R := transpose_eq_of_isHermitian hR_psd.isHermitian
      have h := hcov.sqrt_mul_transpose_sqrt
      simpa [R, hRt] using h
    have hin : ⟪R.toEuclideanLin w, R.toEuclideanLin w⟫ =
        ⟪w, (TauCeti.covMatrix μ).toEuclideanLin w⟫ := by
      have h := Matrix.inner_toEuclideanLin_toEuclideanLin R (1 : Matrix (Fin d) (Fin d) ℝ) w
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hmul] using h
    rw [← hin, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hSq (u + v), hSq u, hSq v, map_add]
  exact norm_add_le _ _

lemma supportNorm_unitBall {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    supportNorm (unitBall d) x = ‖x‖ := by
  rw [supportNorm_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · exact ⟨0, ⟨0, by simp, by simp⟩⟩
    · rintro _ ⟨t, ht, rfl⟩
      rw [mem_unitBall_iff] at ht
      calc ⟪t, x⟫ ≤ |⟪t, x⟫| := le_abs_self _
        _ ≤ ‖t‖ * ‖x‖ := abs_real_inner_le_norm t x
        _ ≤ 1 * ‖x‖ := by gcongr
        _ = ‖x‖ := one_mul _
  · by_cases hx : x = 0
    · simp only [hx, norm_zero]
      refine le_csSup ?_ ⟨0, by simp, by simp⟩
      refine ⟨0, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      simp
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hbdd : BddAbove ((fun t ↦ ⟪t, x⟫) '' unitBall d) := by
        refine ⟨‖x‖, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        rw [mem_unitBall_iff] at ht
        calc ⟪t, x⟫ ≤ ‖t‖ * ‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm t x)
          _ ≤ 1 * ‖x‖ := by gcongr
          _ = ‖x‖ := one_mul _
      refine le_csSup hbdd ⟨‖x‖⁻¹ • x, ?_, ?_⟩
      · rw [mem_unitBall_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
      · simp only [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
        field_simp [hxn.ne']

private lemma trace_eq_sum_inner_orthonormalBasis {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    M.trace = ∑ i : Fin d, ⟪b i, M.toEuclideanLin (b i)⟫ := by
  have htr : M.trace = LinearMap.trace ℝ _ M.toEuclideanLin := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
  rw [htr, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    b.repr_apply_apply, OrthonormalBasis.coe_toBasis]

/-- Trace projection inequality (`main.tex:919-924`, `\label{ineq:trace_Eperp}`): for any
positive semi-definite matrix `S`, subspace `E`, and `r`,
`Tr(P_{E^⊥} S P_{E^⊥}) ≤ r · ‖P_{E^⊥} S P_{E^⊥}‖_{2→2} + ∑_{i > r} λ_i(S)`. -/
theorem trace_proj_cov_le {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (r : ℕ) :
    (orthProjMatrix Eᗮ * S * orthProjMatrix Eᗮ).trace ≤
      (r : ℝ) * opNorm (orthProjMatrix Eᗮ * S * orthProjMatrix Eᗮ) +
        tailEigenSum S (r + 1) := by
  set P : Matrix (Fin d) (Fin d) ℝ := orthProjMatrix Eᗮ
  set R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
  set A : Matrix (Fin d) (Fin d) ℝ := R * P
  have hP_herm : P.IsHermitian := orthProjMatrix_isHermitian Eᗮ
  have hP_t : Pᵀ = P := transpose_eq_of_isHermitian hP_herm
  have hP_idem : P * P = P := orthProjMatrix_mul_self Eᗮ
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hR_t : Rᵀ = R := transpose_eq_of_isHermitian hR_psd.isHermitian
  have hRR : R * R = S := by
    have h := hS.sqrt_mul_transpose_sqrt
    simpa [R, hR_t] using h
  have hAtA : Aᵀ * A = P * S * P := by
    calc Aᵀ * A = Pᵀ * Rᵀ * (R * P) := by simp [A, Matrix.transpose_mul]
      _ = P * (R * R) * P := by rw [hP_t, hR_t]; simp [Matrix.mul_assoc]
      _ = P * S * P := by rw [hRR]
  have hAAt : A * Aᵀ = R * P * R := by
    calc A * Aᵀ = R * P * (Pᵀ * Rᵀ) := by simp [A, Matrix.transpose_mul]
      _ = R * (P * P) * R := by rw [hP_t, hR_t]; simp [Matrix.mul_assoc]
      _ = R * P * R := by rw [hP_idem]
  have htr : (P * S * P).trace = (R * P * R).trace := by
    rw [← hAtA, ← hAAt, Matrix.trace_mul_comm]
  have hop_eq : opNorm (R * P * R) = opNorm (P * S * P) := by
    rw [← hAAt, ← hAtA, opNorm_def, opNorm_def]
    set T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) A
    have hstar : Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ = star T := by
      have h := map_star (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)) A
      simpa [T, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * Aᵀ)‖ = ‖T‖ * ‖T‖ := by
      rw [map_mul, hstar]
      exact CStarRing.norm_self_mul_star
    have h2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)‖ = ‖T‖ * ‖T‖ := by
      rw [map_mul, hstar]
      exact CStarRing.norm_star_mul_self
    rw [h1, h2]
  have hHerm := hS.isHermitian
  let e : Fin d ≃ Fin d :=
    (finCongr (Fintype.card_fin d).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
  set b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    hHerm.eigenvectorBasis.reindex e.symm
  have hb_eig : ∀ i : Fin d, S.toEuclideanLin (b i) = orderedEigenvalue S (i.1 + 1) • b i := by
    intro i
    simp only [b, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    rw [hHerm.toEuclideanLin_eigenvectorBasis, orderedEigenvalue_of_mem hHerm (by omega) (by omega),
      eigenvalues₀_eq_eigenvalues_equiv hHerm]
    rfl
  rw [htr, trace_eq_sum_inner_orthonormalBasis (R * P * R) b, ← hop_eq]
  have hterm_top : ∀ i : Fin d,
      ⟪b i, (R * P * R).toEuclideanLin (b i)⟫ ≤ opNorm (R * P * R) := by
    intro i
    have h := abs_inner_toEuclideanLin_le_opNorm (R * P * R) (b i) (b i)
    rw [b.orthonormal.1 i, mul_one, mul_one] at h
    exact (le_abs_self _).trans h
  have hterm_tail : ∀ i : Fin d,
      ⟪b i, (R * P * R).toEuclideanLin (b i)⟫ ≤ orderedEigenvalue S (i.1 + 1) := by
    intro i
    set w : EuclideanSpace ℝ (Fin d) := R.toEuclideanLin (b i)
    have heq1 : ⟪b i, (R * P * R).toEuclideanLin (b i)⟫ = ⟪w, Eᗮ.starProjection w⟫ := by
      have h := Matrix.inner_toEuclideanLin_toEuclideanLin R P (b i)
      rw [← orthProjMatrix_toEuclideanLin]
      simpa [w, P, Matrix.conjTranspose_eq_transpose_of_trivial, hR_t, Matrix.mul_assoc] using
        h.symm
    have hproj_le : ⟪w, Eᗮ.starProjection w⟫ ≤ ‖w‖ ^ 2 := by
      have hle := abs_real_inner_le_norm w (Eᗮ.starProjection w)
      have hpn : ‖Eᗮ.starProjection w‖ ≤ ‖w‖ := by
        calc ‖Eᗮ.starProjection w‖ ≤ ‖Eᗮ.starProjection‖ * ‖w‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖w‖ := by gcongr; exact Eᗮ.starProjection_norm_le
          _ = ‖w‖ := one_mul _
      calc ⟪w, Eᗮ.starProjection w⟫ ≤ |⟪w, Eᗮ.starProjection w⟫| := le_abs_self _
        _ ≤ ‖w‖ * ‖Eᗮ.starProjection w‖ := hle
        _ ≤ ‖w‖ * ‖w‖ := by gcongr
        _ = ‖w‖ ^ 2 := (sq ‖w‖).symm
    have hnorm_sq : ‖w‖ ^ 2 = orderedEigenvalue S (i.1 + 1) := by
      have hin : ⟪w, w⟫ = ⟪b i, S.toEuclideanLin (b i)⟫ := by
        have h := Matrix.inner_toEuclideanLin_toEuclideanLin R (1 : Matrix (Fin d) (Fin d) ℝ) (b i)
        simpa [w, Matrix.conjTranspose_eq_transpose_of_trivial, hR_t, Matrix.mul_one, hRR] using h
      rw [← real_inner_self_eq_norm_sq, hin, hb_eig i, inner_smul_right,
        real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    rw [heq1, ← hnorm_sq]
    exact hproj_le
  set topSet : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ i.1 + 1 ≤ r)
  set tailSet : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ r + 1 ≤ i.1 + 1)
  have hunion : topSet ∪ tailSet = Finset.univ := by
    ext i
    simp only [topSet, tailSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have hdisj : Disjoint topSet tailSet := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [topSet, tailSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have htop_card : topSet.card ≤ r := by
    have hsub : topSet.image Fin.val ⊆ Finset.range r := by
      intro m hm
      rw [Finset.mem_image] at hm
      obtain ⟨i, hi, rfl⟩ := hm
      simp only [topSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range]
      omega
    calc topSet.card = (topSet.image Fin.val).card :=
          (Finset.card_image_of_injective topSet Fin.val_injective).symm
      _ ≤ (Finset.range r).card := Finset.card_le_card hsub
      _ = r := Finset.card_range r
  rw [← hunion, Finset.sum_union hdisj]
  refine add_le_add ?_ ?_
  · calc ∑ i ∈ topSet, ⟪b i, (R * P * R).toEuclideanLin (b i)⟫
        ≤ ∑ _i ∈ topSet, opNorm (R * P * R) := Finset.sum_le_sum (fun i _ ↦ hterm_top i)
      _ = (topSet.card : ℝ) * opNorm (R * P * R) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * opNorm (R * P * R) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast htop_card) (opNorm_nonneg _)
  · calc ∑ i ∈ tailSet, ⟪b i, (R * P * R).toEuclideanLin (b i)⟫
        ≤ ∑ i ∈ tailSet, orderedEigenvalue S (i.1 + 1) :=
          Finset.sum_le_sum (fun i _ ↦ hterm_tail i)
      _ = tailEigenSum S (r + 1) := by
          rw [tailEigenSum_def, ← Finset.sum_filter]

/-- Intended-domain witness: the standard Gaussian `N(0, I_d)` satisfies `SatisfiesBasicAssumption`
with `L₄–L₂` constant `3^(1/4)` (`main.tex:203-205`). -/
theorem satisfiesBasicAssumption_stdGaussian (d : ℕ) :
    SatisfiesBasicAssumption (stdGaussian (EuclideanSpace ℝ (Fin d))) ((3 : ℝ) ^ (1 / 4 : ℝ)) := by
  have hcov : TauCeti.covMatrix (stdGaussian (EuclideanSpace ℝ (Fin d))) = 1 := by
    rw [← multivariateGaussian_zero_one]
    exact TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one
  have hmean : ∫ x, x ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = 0 := integral_id_stdGaussian
  have hmem4 : MemLp id 4 (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin d))) 4 (by norm_num)
  have hL4L2 : SatisfiesL4L2Equiv (stdGaussian (EuclideanSpace ℝ (Fin d)))
      ((3 : ℝ) ^ (1 / 4 : ℝ)) := by
    refine ⟨inferInstance, hmem4, hmean, by positivity, fun u hu ↦ ?_⟩
    rw [mem_unitSphere_iff] at hu
    have hlaw : Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) = gaussianReal 0 1 := by
      have hL : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫) = (innerSL ℝ u : _ → ℝ) := by
        ext x
        exact real_inner_comm u x
      rw [hL]
      have hmap := IsGaussian.map_eq_gaussianReal
        (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) (innerSL ℝ u)
      have hvar : Var[innerSL ℝ u; stdGaussian (EuclideanSpace ℝ (Fin d))] = 1 := by
        rw [variance_dual_stdGaussian, innerSL_apply_norm, hu, one_pow]
      have hm : (stdGaussian (EuclideanSpace ℝ (Fin d)))[innerSL ℝ u] = 0 :=
        integral_strongDual_stdGaussian (innerSL ℝ u)
      rw [hmap, hm, hvar]
      simp
    have h4 : ∫ x, ⟪x, u⟫ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = 3 := by
      have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, u⟫) :=
        (continuous_id.inner continuous_const).measurable
      have hchg : ∫ x, ⟪x, u⟫ ^ 4 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
          ∫ t : ℝ, t ^ 4 ∂(gaussianReal 0 1) := by
        rw [← hlaw, integral_map hmeas.aemeasurable (by fun_prop)]
      rw [hchg]
      have hcm := TauCeti.Probability.integral_sub_pow_four_gaussianReal (m := 0) (v := 1)
      simpa using hcm
    have h2 : marginalVar (stdGaussian (EuclideanSpace ℝ (Fin d))) u = 1 := by
      rw [marginalVar_eq_quadForm_covMatrix (hmem4.mono_exponent (by norm_num)) hmean u, hcov,
        quadForm_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_one]
      simp [hu]
    rw [h4, marginalStd_def, h2, Real.sqrt_one, mul_one]
  have hsym : (stdGaussian (EuclideanSpace ℝ (Fin d))).map Neg.neg =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    let negIso : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toLinearEquiv := LinearEquiv.neg ℝ
        norm_map' := fun x ↦ norm_neg x }
    exact stdGaussian_map negIso
  have hac : stdGaussian (EuclideanSpace ℝ (Fin d)) ≪ volume := by
    have h1 : (Measure.pi fun _ : Fin d ↦ (gaussianReal 0 1 : Measure ℝ)) ≪
        Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) := by
      rw [TauCeti.Probability.pi_gaussianReal_eq_withDensity]
      exact withDensity_absolutelyContinuous _ _
    rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp (Fin d)).map_eq]
    exact h1.map (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  exact ⟨hL4L2, hsym, hac, by rw [hcov]; exact Matrix.PosDef.one⟩

end Papers.arxiv_2402_08288
