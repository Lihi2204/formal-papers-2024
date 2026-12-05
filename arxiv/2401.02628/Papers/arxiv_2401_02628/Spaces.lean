module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02628.AnalyticSobolev

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Galerkin Truncations, Pointwise Evaluation, Haar Integrals, and Strip-Loss Gain

This module develops finite-mode Galerkin truncations on `BeamZeroMeanSpace`, pointwise Fourier
series evaluation and Haar integral identities on `TwoPiTorus`, and analytic strip-loss Sobolev
gain estimates (`arXiv:2401.02628v3`, Section 2, Section 4.1, and Appendix A), while re-exporting
`Lattice` and `AnalyticSobolev` for downstream modules.

## Main declarations

- `IsGalerkinSupported`, `galerkinSubspace`, `galerkinProj`,
  `galerkinOrthProj`, `galerkinUpgrade`,
  `norm_galerkinUpgrade_le`, `norm_galerkinProj_smoothing_le`,
  `norm_inclusionZeroMean_galerkinOrthProj_le`
- `evalAngle`, `evalSpace`, `summable_norm_coeff_angle`,
  `summable_norm_coeff_space`, `continuous_evalAngle`,
  `continuous_evalSpace`, `integral_evalAngle`, `integral_evalSpace`,
  `integral_evalSpace_spatial`, `integral_evalSpace_zeroMean`,
  `HasSpacetimeZeroMean`, `integral_evalAngle_eq_zero_iff`,
  `integral_evalSpace_eq_zero_iff`
- `stripGainZeroMean`, `norm_stripGainZeroMean_le`,
  `stripGainAngle`, `norm_stripGainAngle_le`,
  `stripGainSpace`, `norm_stripGainSpace_le`,
  `norm_inclusionZeroMean_stripLoss_le`, `norm_galerkinUpgrade_stripLoss_le`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`):
- Section 2 (lines 198–231): pointwise Fourier evaluation (`evalAngle`, `evalSpace`), absolute
  summability, reality, Haar integral identities, and zero-mean characterizations
  (`HasSpacetimeZeroMean`, `integral_evalAngle_eq_zero_iff`,
  `integral_evalSpace_eq_zero_iff`).
- Section 4.1 (lines 725–739): Galerkin subspaces $H_n$ (`galerkinSubspace`), projectors
  $\mathcal{P}_n$ (`galerkinProj`) and $\mathcal{P}_n^\perp$ (`galerkinOrthProj`),
  smoothing inequalities (`norm_galerkinUpgrade_le`,
  `norm_galerkinProj_smoothing_le`), and high-frequency strip tail decay
  (`norm_inclusionZeroMean_galerkinOrthProj_le`).
- Appendix A (`\eqref{1}`, lines 1218–1236): Lemma A.3 strip-loss Sobolev gain estimates
  (`stripGainZeroMean`, `norm_stripGainZeroMean_le`, `stripGainAngle`,
  `norm_stripGainAngle_le`, `stripGainSpace`, `norm_stripGainSpace_le`,
  `norm_inclusionZeroMean_stripLoss_le`, `norm_galerkinUpgrade_stripLoss_le`).
-/

@[expose] public section

namespace Papers.arxiv_2401_02628

open Dynamics

open Filter MeasureTheory Set
open scoped ENNReal NNReal

/-! ### Part 4 — Galerkin truncations $H_n, H_n^\perp$, smoothing, and tail decay -/

section GalerkinTruncation

/-- Predicate stating that `v : BeamZeroMeanSpace ν d ρ s` is supported on modes
$\langle k, j \rangle \le N$. -/
def IsGalerkinSupported {ν d : ℕ} {ρ s : ℝ} (N : ℝ) (v : BeamZeroMeanSpace ν d ρ s) : Prop :=
  ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), N < spatiotemporalBracket k j → v.coeff (k, j) = 0

lemma isGalerkinSupported_def {ν d : ℕ} {ρ s : ℝ} (N : ℝ) (v : BeamZeroMeanSpace ν d ρ s) :
    IsGalerkinSupported N v =
      (∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), N < spatiotemporalBracket k j → v.coeff (k, j) = 0) :=
  rfl

@[simp, grind =]
lemma isGalerkinSupported_iff {ν d : ℕ} {ρ s N : ℝ} {v : BeamZeroMeanSpace ν d ρ s} :
    IsGalerkinSupported N v ↔
      ∀ (k : Fin ν → ℤ) (j : Fin d → ℤ), N < spatiotemporalBracket k j → v.coeff (k, j) = 0 :=
  Iff.rfl

/-- Zero is Galerkin-supported at every cutoff $N$. -/
lemma isGalerkinSupported_zero {ν d : ℕ} {ρ s : ℝ} (N : ℝ) :
    IsGalerkinSupported N (0 : BeamZeroMeanSpace ν d ρ s) :=
  fun _ _ _ ↦ BeamZeroMeanSpace.coeff_zero _

/-- Addition preserves `IsGalerkinSupported`. -/
lemma IsGalerkinSupported.add {ν d : ℕ} {ρ s N : ℝ} {u v : BeamZeroMeanSpace ν d ρ s}
    (hu : IsGalerkinSupported N u) (hv : IsGalerkinSupported N v) :
    IsGalerkinSupported N (u + v) :=
  fun k j hN ↦ by simp [hu k j hN, hv k j hN]

/-- Scalar multiplication preserves `IsGalerkinSupported`. -/
lemma IsGalerkinSupported.smul {ν d : ℕ} {ρ s N : ℝ} {v : BeamZeroMeanSpace ν d ρ s}
    (hv : IsGalerkinSupported N v) (c : ℝ) :
    IsGalerkinSupported N (c • v) :=
  fun k j hN ↦ by simp [hv k j hN]

/-- Monotonicity of `IsGalerkinSupported` in $N$. -/
lemma IsGalerkinSupported.mono {ν d : ℕ} {ρ s N₁ N₂ : ℝ} (hN : N₁ ≤ N₂)
    {v : BeamZeroMeanSpace ν d ρ s} (hv : IsGalerkinSupported N₁ v) :
    IsGalerkinSupported N₂ v :=
  fun k j h ↦ hv k j (hN.trans_lt h)

/-- Closed finite-mode Galerkin subspace $H_N \subset H^{\rho,s}_0$. -/
def galerkinSubspace (ν d : ℕ) (ρ s N : ℝ) : Submodule ℝ (BeamZeroMeanSpace ν d ρ s) where
  carrier := {v | IsGalerkinSupported N v}
  zero_mem' := isGalerkinSupported_zero N
  add_mem' hu hv := IsGalerkinSupported.add hu hv
  smul_mem' c _ hv := hv.smul c

@[simp, grind =]
lemma mem_galerkinSubspace_iff {ν d : ℕ} {ρ s N : ℝ} {v : BeamZeroMeanSpace ν d ρ s} :
    v ∈ galerkinSubspace ν d ρ s N ↔ IsGalerkinSupported N v :=
  Iff.rfl

/-- Every Galerkin subspace `galerkinSubspace ν d ρ s N` is closed. -/
theorem isClosed_galerkinSubspace (ν d : ℕ) (ρ s N : ℝ) :
    IsClosed (galerkinSubspace ν d ρ s N : Set (BeamZeroMeanSpace ν d ρ s)) := by
  have heq : (galerkinSubspace ν d ρ s N : Set (BeamZeroMeanSpace ν d ρ s)) =
      ⋂ (k : Fin ν → ℤ) (j : Fin d → ℤ) (_ : N < spatiotemporalBracket k j),
        {v : BeamZeroMeanSpace ν d ρ s | v.coeff (k, j) = 0} := by
    ext v; simp [IsGalerkinSupported]
  rw [heq]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
  have hcont : Continuous fun v : BeamZeroMeanSpace ν d ρ s ↦ v.coeff (k, j) := by
    refine (LipschitzWith.of_dist_le_mul (K := (Real.toNNReal (spaceWeight ρ s (k, j))⁻¹))
      fun u v ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, ← BeamZeroMeanSpace.coeff_sub]
    have hbd := BeamZeroMeanSpace.norm_coeff_le (u - v) (k, j)
    have hw : 0 < spaceWeight ρ s (k, j) := spaceWeight_pos ρ s (k, j)
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hw.le)]
    refine (le_inv_mul_iff₀ hw).mpr ?_
    simpa [spaceWeight_def, mul_comm, mul_left_comm, mul_assoc] using hbd
  exact isClosed_eq hcont continuous_const

/-- Completeness of `galerkinSubspace`. -/
instance instCompleteSpaceGalerkinSubspace (ν d : ℕ) (ρ s N : ℝ) :
    CompleteSpace (galerkinSubspace ν d ρ s N) :=
  (isClosed_galerkinSubspace ν d ρ s N).completeSpace_coe

/-- Continuous linear Galerkin projector $\mathcal{P}_N : H^{\rho,s}_0 \to H^{\rho,s}_0$. -/
noncomputable def galerkinProj (ν d : ℕ) (ρ s N : ℝ) :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦
        { coeff := fun p ↦
            @ite ℂ (spatiotemporalBracket p.1 p.2 ≤ N) (Classical.propDecidable _) (u.coeff p) 0
          conj_symm := fun k j ↦ by
            dsimp only; rw [spatiotemporalBracket_neg]; split_ifs
            · exact u.conj_symm k j
            · simp
          mem_weighted_l2 := u.mem_weighted_l2.mono' fun p ↦ by
            by_cases hp : spatiotemporalBracket p.1 p.2 ≤ N
            · rw [ite_eq_left hp]
            · rw [ite_eq_right hp, zero_mul, norm_zero]; exact norm_nonneg _
          zero_spatial_mean := fun k ↦ by dsimp only; split_ifs <;> simp }
       map_add' := fun u v ↦ by
         ext p
         change (@ite ℂ (spatiotemporalBracket p.1 p.2 ≤ N) (Classical.propDecidable _)
             ((u + v).coeff p) 0) =
           (@ite ℂ (spatiotemporalBracket p.1 p.2 ≤ N) (Classical.propDecidable _)
             (u.coeff p) 0) +
             (@ite ℂ (spatiotemporalBracket p.1 p.2 ≤ N) (Classical.propDecidable _)
               (v.coeff p) 0)
         by_cases hp : spatiotemporalBracket p.1 p.2 ≤ N <;> simp [hp]
       map_smul' := fun r u ↦ by
         ext p
         change (@ite ℂ (spatiotemporalBracket p.1 p.2 ≤ N) (Classical.propDecidable _)
             ((r • u).coeff p) 0) =
           (r : ℂ) * (@ite ℂ (spatiotemporalBracket p.1 p.2 ≤ N) (Classical.propDecidable _)
             (u.coeff p) 0)
         by_cases hp : spatiotemporalBracket p.1 p.2 ≤ N <;> simp [hp] } :
      BeamZeroMeanSpace ν d ρ s →ₗ[ℝ] BeamZeroMeanSpace ν d ρ s)
    1 fun u ↦ by
      rw [one_mul]
      refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun p ↦ ?_
      change ‖(@ite ℂ (spatiotemporalBracket p.1 p.2 ≤ N) (Classical.propDecidable _)
        (u.coeff p) 0) * (spaceWeight ρ s p : ℂ)‖ ≤ ‖u.coeff p * (spaceWeight ρ s p : ℂ)‖
      by_cases hp : spatiotemporalBracket p.1 p.2 ≤ N
      · rw [ite_eq_left hp]
      · rw [ite_eq_right hp, zero_mul, norm_zero]; exact norm_nonneg _

lemma coeff_galerkinProj {ν d : ℕ} {ρ s N : ℝ} (u : BeamZeroMeanSpace ν d ρ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (galerkinProj ν d ρ s N u).coeff p =
      @ite ℂ (spatiotemporalBracket p.1 p.2 ≤ N) (Classical.propDecidable _) (u.coeff p) 0 := rfl

/-- Complementary high-frequency projector $\mathcal{P}_N^\perp : H^{\rho,s}_0 \to H^{\rho,s}_0$. -/
noncomputable def galerkinOrthProj (ν d : ℕ) (ρ s N : ℝ) :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦
        { coeff := fun p ↦
            @ite ℂ (N < spatiotemporalBracket p.1 p.2) (Classical.propDecidable _) (u.coeff p) 0
          conj_symm := fun k j ↦ by
            dsimp only; rw [spatiotemporalBracket_neg]; split_ifs
            · exact u.conj_symm k j
            · simp
          mem_weighted_l2 := u.mem_weighted_l2.mono' fun p ↦ by
            by_cases hp : N < spatiotemporalBracket p.1 p.2
            · rw [ite_eq_left hp]
            · rw [ite_eq_right hp, zero_mul, norm_zero]; exact norm_nonneg _
          zero_spatial_mean := fun k ↦ by dsimp only; split_ifs <;> simp }
       map_add' := fun u v ↦ by
         ext p
         change (@ite ℂ (N < spatiotemporalBracket p.1 p.2) (Classical.propDecidable _)
             ((u + v).coeff p) 0) =
           (@ite ℂ (N < spatiotemporalBracket p.1 p.2) (Classical.propDecidable _)
             (u.coeff p) 0) +
             (@ite ℂ (N < spatiotemporalBracket p.1 p.2) (Classical.propDecidable _)
               (v.coeff p) 0)
         by_cases hp : N < spatiotemporalBracket p.1 p.2 <;> simp [hp]
       map_smul' := fun r u ↦ by
         ext p
         change (@ite ℂ (N < spatiotemporalBracket p.1 p.2) (Classical.propDecidable _)
             ((r • u).coeff p) 0) =
           (r : ℂ) * (@ite ℂ (N < spatiotemporalBracket p.1 p.2) (Classical.propDecidable _)
             (u.coeff p) 0)
         by_cases hp : N < spatiotemporalBracket p.1 p.2 <;> simp [hp] } :
      BeamZeroMeanSpace ν d ρ s →ₗ[ℝ] BeamZeroMeanSpace ν d ρ s)
    1 fun u ↦ by
      rw [one_mul]
      refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun p ↦ ?_
      change ‖(@ite ℂ (N < spatiotemporalBracket p.1 p.2) (Classical.propDecidable _)
        (u.coeff p) 0) * (spaceWeight ρ s p : ℂ)‖ ≤ ‖u.coeff p * (spaceWeight ρ s p : ℂ)‖
      by_cases hp : N < spatiotemporalBracket p.1 p.2
      · rw [ite_eq_left hp]
      · rw [ite_eq_right hp, zero_mul, norm_zero]; exact norm_nonneg _

lemma coeff_galerkinOrthProj {ν d : ℕ} {ρ s N : ℝ} (u : BeamZeroMeanSpace ν d ρ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (galerkinOrthProj ν d ρ s N u).coeff p =
      @ite ℂ (N < spatiotemporalBracket p.1 p.2) (Classical.propDecidable _) (u.coeff p) 0 := rfl

/-- Decomposition $\mathcal{P}_N u + \mathcal{P}_N^\perp u = u$. -/
theorem galerkinProj_add_galerkinOrthProj {ν d : ℕ} {ρ s N : ℝ}
    (u : BeamZeroMeanSpace ν d ρ s) :
    galerkinProj ν d ρ s N u + galerkinOrthProj ν d ρ s N u = u := by
  ext ⟨k, j⟩
  rw [BeamZeroMeanSpace.coeff_add, coeff_galerkinProj, coeff_galerkinOrthProj]
  by_cases h : spatiotemporalBracket k j ≤ N
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

/-- Image of `galerkinProj` lies in `galerkinSubspace`. -/
theorem isGalerkinSupported_galerkinProj {ν d : ℕ} {ρ s N : ℝ}
    (u : BeamZeroMeanSpace ν d ρ s) :
    IsGalerkinSupported N (galerkinProj ν d ρ s N u) := fun k j hlt ↦ by
  rw [coeff_galerkinProj]; simp [not_le.mpr hlt]

/-- `galerkinProj` fixes every element satisfying `IsGalerkinSupported N`. -/
theorem galerkinProj_eq_self_of_isGalerkinSupported {ν d : ℕ} {ρ s N : ℝ}
    {v : BeamZeroMeanSpace ν d ρ s} (hv : IsGalerkinSupported N v) :
    galerkinProj ν d ρ s N v = v := by
  ext ⟨k, j⟩; rw [coeff_galerkinProj]
  by_cases h : spatiotemporalBracket k j ≤ N
  · simp [h]
  · simp [h, hv k j (not_le.mp h)]

@[simp]
theorem galerkinProj_idem {ν d : ℕ} {ρ s N : ℝ} (u : BeamZeroMeanSpace ν d ρ s) :
    galerkinProj ν d ρ s N (galerkinProj ν d ρ s N u) = galerkinProj ν d ρ s N u :=
  galerkinProj_eq_self_of_isGalerkinSupported (isGalerkinSupported_galerkinProj u)

@[simp]
theorem galerkinOrthProj_idem {ν d : ℕ} {ρ s N : ℝ} (u : BeamZeroMeanSpace ν d ρ s) :
    galerkinOrthProj ν d ρ s N (galerkinOrthProj ν d ρ s N u) = galerkinOrthProj ν d ρ s N u := by
  ext p; rw [coeff_galerkinOrthProj, coeff_galerkinOrthProj]; split_ifs <;> rfl

@[simp]
theorem galerkinProj_galerkinOrthProj {ν d : ℕ} {ρ s N : ℝ} (u : BeamZeroMeanSpace ν d ρ s) :
    galerkinProj ν d ρ s N (galerkinOrthProj ν d ρ s N u) = 0 := by
  ext ⟨k, j⟩
  rw [coeff_galerkinProj, coeff_galerkinOrthProj, BeamZeroMeanSpace.coeff_zero]
  by_cases h : spatiotemporalBracket k j ≤ N
  · simp [h, not_lt.mpr h]
  · simp [h]

@[simp]
theorem galerkinOrthProj_galerkinProj {ν d : ℕ} {ρ s N : ℝ} (u : BeamZeroMeanSpace ν d ρ s) :
    galerkinOrthProj ν d ρ s N (galerkinProj ν d ρ s N u) = 0 := by
  ext ⟨k, j⟩
  rw [coeff_galerkinOrthProj, coeff_galerkinProj, BeamZeroMeanSpace.coeff_zero]
  by_cases h : N < spatiotemporalBracket k j
  · simp [h, not_le.mpr h]
  · simp [h]

/-- `galerkinProj` has operator norm at most $1$. -/
theorem norm_galerkinProj_le {ν d : ℕ} {ρ s N : ℝ} (u : BeamZeroMeanSpace ν d ρ s) :
    ‖galerkinProj ν d ρ s N u‖ ≤ ‖u‖ := by
  refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun p ↦ ?_
  change ‖(galerkinProj ν d ρ s N u).coeff p * (spaceWeight ρ s p : ℂ)‖ ≤
    ‖u.coeff p * (spaceWeight ρ s p : ℂ)‖
  rw [coeff_galerkinProj]
  by_cases hp : spatiotemporalBracket p.1 p.2 ≤ N
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp, zero_mul, norm_zero]; exact norm_nonneg _

/-- Operator norm bound $\|\mathcal{P}_N\| \le 1$. -/
theorem opNorm_galerkinProj_le (ν d : ℕ) (ρ s N : ℝ) : ‖galerkinProj ν d ρ s N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact norm_galerkinProj_le u

/-- `galerkinOrthProj` has operator norm at most $1$. -/
theorem norm_galerkinOrthProj_le {ν d : ℕ} {ρ s N : ℝ} (u : BeamZeroMeanSpace ν d ρ s) :
    ‖galerkinOrthProj ν d ρ s N u‖ ≤ ‖u‖ := by
  refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun p ↦ ?_
  change ‖(galerkinOrthProj ν d ρ s N u).coeff p * (spaceWeight ρ s p : ℂ)‖ ≤
    ‖u.coeff p * (spaceWeight ρ s p : ℂ)‖
  rw [coeff_galerkinOrthProj]
  by_cases hp : N < spatiotemporalBracket p.1 p.2
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp, zero_mul, norm_zero]; exact norm_nonneg _

/-- Operator norm bound $\|\mathcal{P}_N^\perp\| \le 1$. -/
theorem opNorm_galerkinOrthProj_le (ν d : ℕ) (ρ s N : ℝ) : ‖galerkinOrthProj ν d ρ s N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact norm_galerkinOrthProj_le u

private lemma finite_spatiotemporalBracket_le (ν d : ℕ) (N : ℝ) :
    Set.Finite {p : (Fin ν → ℤ) × (Fin d → ℤ) | spatiotemporalBracket p.1 p.2 ≤ N} := by
  set M : ℤ := (Nat.ceil (max 0 N) : ℤ)
  let boxK : Finset (Fin ν → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-M) M
  let boxJ : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-M) M
  refine (boxK ×ˢ boxJ).finite_toSet.subset fun ⟨k, j⟩ hN ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_product, boxK, boxJ, Fintype.mem_piFinset, Finset.mem_Icc]
  have hNM : N ≤ (M : ℝ) := (le_max_right 0 N).trans (Nat.le_ceil _)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi : |(k i : ℝ)| ≤ (M : ℝ) := by
      have h1 : |(k i : ℝ)| ≤ (intL1Norm k : ℝ) := by
        rw [cast_intL1Norm]
        exact Finset.single_le_sum (fun i' _ ↦ abs_nonneg (k i' : ℝ)) (Finset.mem_univ i)
      exact h1.trans ((intL1Norm_le_spatiotemporalBracket k j).trans (hN.trans hNM))
    have hiz : |k i| ≤ M := by exact_mod_cast hi
    exact abs_le.mp hiz
  · have hi : |(j i : ℝ)| ≤ (M : ℝ) :=
      (abs_coord_le_spatialFreqNorm j i).trans
        ((spatialFreqNorm_le_spatiotemporalBracket k j).trans (hN.trans hNM))
    have hiz : |j i| ≤ M := by exact_mod_cast hi
    exact abs_le.mp hiz

/-- Finite-mode cross-regularity upgrade sending Galerkin-supported $v \in H^{\rho,s}_0$ into
$H^{\rho',s'}_0$. -/
def galerkinUpgrade {ν d : ℕ} {ρ ρ' s s' N : ℝ}
    (v : BeamZeroMeanSpace ν d ρ s) (hv : IsGalerkinSupported N v) :
    BeamZeroMeanSpace ν d ρ' s' where
  coeff := v.coeff
  conj_symm := v.conj_symm
  mem_weighted_l2 := by
    refine (memℓp_zero ?_).of_exponent_ge zero_le
    refine (finite_spatiotemporalBracket_le ν d N).subset fun ⟨k, j⟩ hne ↦ ?_
    simp only [Set.mem_ofPred_eq] at hne ⊢
    by_contra hgt
    exact hne (by simp [hv k j (not_le.mp hgt)])
  zero_spatial_mean := v.zero_spatial_mean

@[simp, grind =]
lemma coeff_galerkinUpgrade {ν d : ℕ} {ρ ρ' s s' N : ℝ}
    (v : BeamZeroMeanSpace ν d ρ s) (hv : IsGalerkinSupported N v)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (galerkinUpgrade (ρ' := ρ') (s' := s') v hv).coeff p = v.coeff p := rfl

/-- Galerkin smoothing inequality: for $\tilde{\rho} \ge 0$, $\tilde{s} \ge 0$, $N \ge 1$, and
$v$ supported on $\langle k, j \rangle \le N$,
$\|v\|_{\rho + \tilde{\rho}, s + \tilde{s}} \le e^{2\tilde{\rho} N} N^{\tilde{s}}
\|v\|_{\rho,s}$. -/
theorem norm_galerkinUpgrade_le {ν d : ℕ} {ρ s ρ_add s_add N : ℝ}
    (hρ : 0 ≤ ρ_add) (hs : 0 ≤ s_add) (hN : 1 ≤ N)
    (v : BeamZeroMeanSpace ν d ρ s) (hv : IsGalerkinSupported N v) :
    ‖galerkinUpgrade (ρ' := ρ + ρ_add) (s' := s + s_add) v hv‖ ≤
      Real.exp (2 * ρ_add * N) * N ^ s_add * ‖v‖ := by
  set C : ℝ := Real.exp (2 * ρ_add * N) * N ^ s_add
  have hC : 0 ≤ C := mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hN) _)
  let w_up :=
    BeamSpace.toLpHom (galerkinUpgrade (ρ' := ρ + ρ_add) (s' := s + s_add) v hv).toBeamSpace
  let w_v := BeamSpace.toLpHom v.toBeamSpace
  change ‖w_up‖ ≤ C * ‖w_v‖
  rw [← Real.norm_of_nonneg hC, ← lp.norm_const_smul (by norm_num : (2 : ℝ≥0∞) ≠ 0) w_v]
  refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun ⟨k, j⟩ ↦ ?_
  change ‖(galerkinUpgrade (ρ' := ρ + ρ_add) (s' := s + s_add) v hv).coeff (k, j) *
      (spaceWeight (ρ + ρ_add) (s + s_add) (k, j) : ℂ)‖ ≤
    ‖(C : ℂ) * (v.coeff (k, j) * (spaceWeight ρ s (k, j) : ℂ))‖
  rw [coeff_galerkinUpgrade]
  by_cases hbr : spatiotemporalBracket k j ≤ N
  · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC,
      Real.norm_of_nonneg (spaceWeight_pos _ _ _).le]
    have hwt : spaceWeight (ρ + ρ_add) (s + s_add) (k, j) ≤ C * spaceWeight ρ s (k, j) :=
      spaceWeight_add_le_exp_mul_rpow hρ hs hbr
    calc ‖v.coeff (k, j)‖ * spaceWeight (ρ + ρ_add) (s + s_add) (k, j)
        ≤ ‖v.coeff (k, j)‖ * (C * spaceWeight ρ s (k, j)) :=
          mul_le_mul_of_nonneg_left hwt (norm_nonneg _)
      _ = C * (‖v.coeff (k, j)‖ * spaceWeight ρ s (k, j)) := by ring
  · simp [hv k j (not_le.mp hbr)]

/-- Galerkin projector smoothing estimate in upgraded norm:
$\|\mathcal{P}_N u\|_{\rho + \tilde{\rho}, s + \tilde{s}} \le e^{2\tilde{\rho} N} N^{\tilde{s}}
\|u\|_{\rho,s}$. -/
theorem norm_galerkinUpgrade_galerkinProj_le {ν d : ℕ} {ρ s ρ_add s_add N : ℝ}
    (hρ : 0 ≤ ρ_add) (hs : 0 ≤ s_add) (hN : 1 ≤ N)
    (u : BeamZeroMeanSpace ν d ρ s) :
    ‖galerkinUpgrade (ρ' := ρ + ρ_add) (s' := s + s_add) (galerkinProj ν d ρ s N u)
      (isGalerkinSupported_galerkinProj u)‖ ≤
      Real.exp (2 * ρ_add * N) * N ^ s_add * ‖u‖ :=
  (norm_galerkinUpgrade_le hρ hs hN _ (isGalerkinSupported_galerkinProj u)).trans
    (mul_le_mul_of_nonneg_left (norm_galerkinProj_le u)
      (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (zero_le_one.trans hN) _)))

/-- Direct Galerkin smoothing estimate on $H^{\rho + \tilde{\rho}, s + \tilde{s}}_0$. -/
theorem norm_galerkinProj_smoothing_le {ν d : ℕ} {ρ s ρ_add s_add N : ℝ}
    (hρ : 0 ≤ ρ_add) (hs : 0 ≤ s_add) (hN : 1 ≤ N)
    (u : BeamZeroMeanSpace ν d (ρ + ρ_add) (s + s_add)) :
    ‖galerkinProj ν d (ρ + ρ_add) (s + s_add) N u‖ ≤
      Real.exp (2 * ρ_add * N) * N ^ s_add *
        ‖inclusionZeroMean (le_add_of_nonneg_right hρ) (le_add_of_nonneg_right hs) u‖ := by
  set u_low := inclusionZeroMean (le_add_of_nonneg_right hρ) (le_add_of_nonneg_right hs) u
  have heq : galerkinProj ν d (ρ + ρ_add) (s + s_add) N u =
      galerkinUpgrade (ρ' := ρ + ρ_add) (s' := s + s_add)
        (galerkinProj ν d ρ s N u_low) (isGalerkinSupported_galerkinProj u_low) := by
    ext p
    rw [coeff_galerkinProj, coeff_galerkinUpgrade, coeff_galerkinProj, coeff_inclusionZeroMean]
  rw [heq]
  exact norm_galerkinUpgrade_galerkinProj_le hρ hs hN u_low

/-- Analytic strip tail decay estimate: for $\rho' \le \rho$,
$\|\mathcal{P}_N^\perp u\|_{\rho',s} \le e^{-(\rho - \rho') N} \|u\|_{\rho,s}$. -/
theorem norm_inclusionZeroMean_galerkinOrthProj_le {ν d : ℕ} {ρ ρ' s N : ℝ}
    (hρ : ρ' ≤ ρ) (u : BeamZeroMeanSpace ν d ρ s) :
    ‖inclusionZeroMean hρ (le_refl s) (galerkinOrthProj ν d ρ s N u)‖ ≤
      Real.exp (-(ρ - ρ') * N) * ‖u‖ := by
  set C : ℝ := Real.exp (-(ρ - ρ') * N)
  have hC : 0 ≤ C := Real.exp_nonneg _
  let w_tail :=
    BeamSpace.toLpHom (inclusionZeroMean hρ (le_refl s) (galerkinOrthProj ν d ρ s N u)).toBeamSpace
  let w_u := BeamSpace.toLpHom u.toBeamSpace
  change ‖w_tail‖ ≤ C * ‖w_u‖
  rw [← Real.norm_of_nonneg hC, ← lp.norm_const_smul (by norm_num : (2 : ℝ≥0∞) ≠ 0) w_u]
  refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun ⟨k, j⟩ ↦ ?_
  change ‖(inclusionZeroMean hρ (le_refl s) (galerkinOrthProj ν d ρ s N u)).coeff (k, j) *
      (spaceWeight ρ' s (k, j) : ℂ)‖ ≤
    ‖(C : ℂ) * (u.coeff (k, j) * (spaceWeight ρ s (k, j) : ℂ))‖
  rw [coeff_inclusionZeroMean, coeff_galerkinOrthProj]
  by_cases hj : j = 0
  · subst hj; simp
  · by_cases hlt : N < spatiotemporalBracket k j
    · simp only [hlt, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC,
        Real.norm_of_nonneg (spaceWeight_pos _ _ _).le]
      have hwt : spaceWeight ρ' s (k, j) ≤ C * spaceWeight ρ s (k, j) :=
        spaceWeight_tail_le_exp_mul hρ hj hlt
      calc ‖u.coeff (k, j)‖ * spaceWeight ρ' s (k, j)
          ≤ ‖u.coeff (k, j)‖ * (C * spaceWeight ρ s (k, j)) :=
            mul_le_mul_of_nonneg_left hwt (norm_nonneg _)
        _ = C * (‖u.coeff (k, j)‖ * spaceWeight ρ s (k, j)) := by ring
    · rw [ite_eq_right hlt, zero_mul, norm_zero]; exact norm_nonneg _

end GalerkinTruncation

/-! ### Part 5 — Pointwise evaluation on `TwoPiTorus` and Haar integral bridge -/

section TorusEvaluation

/-- Pointwise evaluation $u_0(\varphi) = \mathrm{Re} \sum_k u_{0,k} e^{\mathrm{i} k \cdot \varphi}$
of `u₀ : BeamAngleSpace ν ρ s` at `φ : TwoPiTorus ν`. -/
noncomputable def evalAngle {ν : ℕ} {ρ s : ℝ} (u₀ : BeamAngleSpace ν ρ s)
    (φ : TwoPiTorus ν) : ℝ :=
  (∑' k : Fin ν → ℤ, u₀.coeff k * torusFourier k φ).re

lemma evalAngle_def {ν : ℕ} {ρ s : ℝ} (u₀ : BeamAngleSpace ν ρ s) (φ : TwoPiTorus ν) :
    evalAngle u₀ φ = (∑' k : Fin ν → ℤ, u₀.coeff k * torusFourier k φ).re := rfl

lemma evalAngle_toTwoPiTorus {ν : ℕ} {ρ s : ℝ} (u₀ : BeamAngleSpace ν ρ s)
    (θ : EuclideanSpace ℝ (Fin ν)) :
    evalAngle u₀ (toTwoPiTorus θ) =
      (∑' k : Fin ν → ℤ, u₀.coeff k * Complex.exp (Complex.I * (freqPairing k θ.ofLp : ℂ))).re := by
  simp_rw [evalAngle_def, torusFourier_toTwoPiTorus]

/-- Pointwise evaluation
$u(\varphi, x) = \mathrm{Re} \sum_{k,j} u_{k,j} e^{\mathrm{i}(k \cdot \varphi + j \cdot x)}$ of
`u : BeamSpace ν d ρ s` at `(φ, x) : TwoPiTorus ν × TwoPiTorus d`. -/
noncomputable def evalSpace {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s)
    (p : TwoPiTorus ν × TwoPiTorus d) : ℝ :=
  (∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
    u.coeff q * (torusFourier q.1 p.1 * torusFourier q.2 p.2)).re

lemma evalSpace_def {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s)
    (p : TwoPiTorus ν × TwoPiTorus d) :
    evalSpace u p =
      (∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
        u.coeff q * (torusFourier q.1 p.1 * torusFourier q.2 p.2)).re := rfl

lemma evalSpace_toTwoPiTorus {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s)
    (θ : EuclideanSpace ℝ (Fin ν)) (x : EuclideanSpace ℝ (Fin d)) :
    evalSpace u (toTwoPiTorus θ, toTwoPiTorus x) =
      (∑' q : (Fin ν → ℤ) × (Fin d → ℤ), u.coeff q * Complex.exp
        (Complex.I * ((freqPairing q.1 θ.ofLp + freqPairing q.2 x.ofLp : ℝ) : ℂ))).re := by
  simp only [evalSpace_def, torusFourier_toTwoPiTorus]
  congr 2; ext q; congr 1; rw [← Complex.exp_add, Complex.ofReal_add, mul_add]

/-- Absolute Fourier summability $\sum_k \|u_{0,k}\| < \infty$ on `BeamAngleSpace`. -/
theorem summable_norm_coeff_angle {ν : ℕ} {ρ s : ℝ} (u₀ : BeamAngleSpace ν ρ s)
    (hreg : (0 ≤ ρ ∧ (ν : ℝ) / 2 < s) ∨ (0 < ρ ∧ 0 ≤ s)) :
    Summable fun k : Fin ν → ℤ ↦ ‖u₀.coeff k‖ := by
  have hsq : Summable fun k : Fin ν → ℤ ↦ ‖u₀.coeff k‖ ^ 2 * angleWeight ρ s k ^ 2 := by
    convert u₀.summable_norm_sq using 1; ext k
    rw [angleWeight_sq]
    ring
  refine summable_norm_mul_inv_of_summable_sq (angleWeight_pos ρ s) hsq ?_
  rcases hreg with ⟨hρ, hs⟩ | ⟨hρ, hs⟩
  · refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (angleWeight_pos ρ s k).le _)
      (fun k ↦ ?_) (summable_angleBracket_rpow_neg hs)
    have hrp := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (angleBracket_pos k) s)
      (angleBracket_rpow_le_angleWeight hρ s k) (by norm_num : (-2 : ℝ) ≤ 0)
    rwa [← Real.rpow_mul (angleBracket_pos k).le, show s * (-2 : ℝ) = -(2 * s) by ring] at hrp
  · refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (angleWeight_pos ρ s k).le _)
      (fun k ↦ ?_) (summable_exp_neg_intL1Norm (ν := ν) (by linarith : 0 < 2 * ρ))
    have hrp := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _)
      (exp_le_angleWeight ρ hs k) (by norm_num : (-2 : ℝ) ≤ 0)
    have hexp2 : Real.exp (ρ * (intL1Norm k : ℝ)) ^ (-2 : ℝ) =
        Real.exp (-(2 * ρ) * (intL1Norm k : ℝ)) := by
      rw [← Real.exp_mul]; congr 1; ring
    exact hrp.trans_eq hexp2

/-- Absolute Fourier summability $\sum_{k,j} \|u_{k,j}\| < \infty$ on `BeamSpace`. -/
theorem summable_norm_coeff_space {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s)
    (hreg : (0 ≤ ρ ∧ ((ν + d : ℝ) / 2) < s) ∨ (0 < ρ ∧ 0 ≤ s)) :
    Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ‖u.coeff p‖ := by
  have hsq : Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖u.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2 := by
    convert u.summable_norm_sq using 1; ext p
    rw [spaceWeight_sq]
    ring
  refine summable_norm_mul_inv_of_summable_sq (spaceWeight_pos ρ s) hsq ?_
  rcases hreg with ⟨hρ, hs⟩ | ⟨hρ, hs⟩
  · refine Summable.of_nonneg_of_le (fun p ↦ Real.rpow_nonneg (spaceWeight_pos ρ s p).le _)
      (fun p ↦ ?_) (summable_spatiotemporalBracket_rpow_neg hs)
    have hrp := Real.rpow_le_rpow_of_nonpos
      (Real.rpow_pos_of_pos (spatiotemporalBracket_pos p.1 p.2) s)
      (spatiotemporalBracket_rpow_le_spaceWeight hρ s p) (by norm_num : (-2 : ℝ) ≤ 0)
    rwa [← Real.rpow_mul (spatiotemporalBracket_pos p.1 p.2).le,
      show s * (-2 : ℝ) = -(2 * s) by ring] at hrp
  · refine Summable.of_nonneg_of_le (fun p ↦ Real.rpow_nonneg (spaceWeight_pos ρ s p).le _)
      (fun p ↦ ?_) (summable_exp_neg_spatiotemporal (ν := ν) (d := d) (by linarith : 0 < 2 * ρ))
    have hrp := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _)
      (exp_le_spaceWeight ρ hs p) (by norm_num : (-2 : ℝ) ≤ 0)
    have hexp2 : Real.exp (ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) ^ (-2 : ℝ) =
        Real.exp (-(2 * ρ) * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) := by
      rw [← Real.exp_mul]; congr 1; ring
    exact hrp.trans_eq hexp2

/-- Reality of the Fourier series of `u₀ : BeamAngleSpace ν ρ s` under absolute summability. -/
theorem evalAngle_series_im_eq_zero {ν : ℕ} {ρ s : ℝ} (u₀ : BeamAngleSpace ν ρ s)
    (hreg : (0 ≤ ρ ∧ (ν : ℝ) / 2 < s) ∨ (0 < ρ ∧ 0 ≤ s)) (φ : TwoPiTorus ν) :
    (∑' k : Fin ν → ℤ, u₀.coeff k * torusFourier k φ).im = 0 := by
  have hsum : Summable fun k : Fin ν → ℤ ↦ u₀.coeff k * torusFourier k φ :=
    .of_norm <| by simpa [norm_mul, norm_torusFourier] using summable_norm_coeff_angle u₀ hreg
  refine im_tsum_eq_zero_of_conj_symm (Equiv.neg (Fin ν → ℤ)) hsum fun k ↦ ?_
  change u₀.coeff (-k) * torusFourier (-k) φ = star (u₀.coeff k * torusFourier k φ)
  rw [u₀.conj_symm k, torusFourier_neg, star_mul', mul_comm]

/-- Reality of the Fourier series of `u : BeamSpace ν d ρ s` under absolute summability. -/
theorem evalSpace_series_im_eq_zero {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s)
    (hreg : (0 ≤ ρ ∧ ((ν + d : ℝ) / 2) < s) ∨ (0 < ρ ∧ 0 ≤ s))
    (p : TwoPiTorus ν × TwoPiTorus d) :
    (∑' q : (Fin ν → ℤ) × (Fin d → ℤ),
      u.coeff q * (torusFourier q.1 p.1 * torusFourier q.2 p.2)).im = 0 := by
  have hsum : Summable fun q : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      u.coeff q * (torusFourier q.1 p.1 * torusFourier q.2 p.2) :=
    .of_norm <| by
      simpa [norm_mul, norm_torusFourier] using summable_norm_coeff_space u hreg
  refine im_tsum_eq_zero_of_conj_symm (Equiv.neg ((Fin ν → ℤ) × (Fin d → ℤ))) hsum fun q ↦ ?_
  change u.coeff (-q.1, -q.2) * (torusFourier (-q.1) p.1 * torusFourier (-q.2) p.2) =
    star (u.coeff q * (torusFourier q.1 p.1 * torusFourier q.2 p.2))
  rcases q with ⟨k, j⟩
  rw [u.conj_symm k j, torusFourier_neg, torusFourier_neg, star_mul, star_mul]
  ring

/-- Continuity of `evalAngle u₀` on `TwoPiTorus ν`. -/
theorem continuous_evalAngle {ν : ℕ} {ρ s : ℝ} (u₀ : BeamAngleSpace ν ρ s)
    (hreg : (0 ≤ ρ ∧ (ν : ℝ) / 2 < s) ∨ (0 < ρ ∧ 0 ≤ s)) :
    Continuous (evalAngle u₀) := by
  refine Complex.continuous_re.comp <| continuous_tsum ?_ (summable_norm_coeff_angle u₀ hreg) ?_
  · intro k; exact continuous_const.mul (torusFourier k).continuous
  · intro k φ; rw [norm_mul, norm_torusFourier, mul_one]

/-- Continuity of `evalSpace u` on `TwoPiTorus ν × TwoPiTorus d`. -/
theorem continuous_evalSpace {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s)
    (hreg : (0 ≤ ρ ∧ ((ν + d : ℝ) / 2) < s) ∨ (0 < ρ ∧ 0 ≤ s)) :
    Continuous (evalSpace u) := by
  refine Complex.continuous_re.comp <| continuous_tsum ?_ (summable_norm_coeff_space u hreg) ?_
  · intro q
    exact continuous_const.mul
      (((torusFourier q.1).continuous.comp continuous_fst).mul
        ((torusFourier q.2).continuous.comp continuous_snd))
  · intro q p; rw [norm_mul, norm_mul, norm_torusFourier, norm_torusFourier, mul_one, mul_one]

/-- Exact Haar integral $\int_{\mathbb{T}^\nu} u_0(\varphi)\,\mathrm{d}\varphi = (2\pi)^\nu
\mathrm{Re}(u_{0,0})$. -/
theorem integral_evalAngle {ν : ℕ} {ρ s : ℝ} (u₀ : BeamAngleSpace ν ρ s)
    (hreg : (0 ≤ ρ ∧ (ν : ℝ) / 2 < s) ∨ (0 < ρ ∧ 0 ≤ s)) :
    (∫ φ : TwoPiTorus ν, evalAngle u₀ φ) = (2 * Real.pi) ^ ν * (u₀.coeff 0).re := by
  have hint_c :
      Integrable (fun φ : TwoPiTorus ν ↦ ∑' k : Fin ν → ℤ, u₀.coeff k * torusFourier k φ) :=
    (continuous_tsum (fun k ↦ continuous_const.mul (torusFourier k).continuous)
      (summable_norm_coeff_angle u₀ hreg) fun k φ ↦ by
        change ‖u₀.coeff k * torusFourier k φ‖ ≤ ‖u₀.coeff k‖
        rw [norm_mul, norm_torusFourier, mul_one]).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre_raw := (integral_re hint_c).symm
  have hre : (∫ φ : TwoPiTorus ν, evalAngle u₀ φ) =
      (∫ φ : TwoPiTorus ν, ∑' k : Fin ν → ℤ, u₀.coeff k * torusFourier k φ).re :=
    hre_raw.symm
  rw [hre]
  have htsum_int : (∫ φ : TwoPiTorus ν, ∑' k : Fin ν → ℤ, u₀.coeff k * torusFourier k φ) =
      ∑' k : Fin ν → ℤ, ∫ φ : TwoPiTorus ν, u₀.coeff k * torusFourier k φ := by
    refine integral_tsum
      (fun k ↦ (continuous_const.mul (torusFourier k).continuous).aestronglyMeasurable) ?_
    have hterm : ∀ k : Fin ν → ℤ,
        (∫⁻ φ : TwoPiTorus ν, ‖u₀.coeff k * torusFourier k φ‖ₑ) =
          ENNReal.ofReal ((2 * Real.pi) ^ ν * ‖u₀.coeff k‖) := fun k ↦ by
      have hconst : ∀ φ : TwoPiTorus ν, ‖u₀.coeff k * torusFourier k φ‖ₑ =
          ENNReal.ofReal ‖u₀.coeff k‖ := fun φ ↦ by
        rw [← ofReal_norm, norm_mul, norm_torusFourier, mul_one]
      simp_rw [hconst]
      rw [lintegral_const, volume_twoPiTorus_univ,
        ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      ((summable_norm_coeff_angle u₀ hreg).mul_left _)]
    exact ENNReal.ofReal_ne_top
  rw [htsum_int]
  have hsingle : ∀ k : Fin ν → ℤ,
      (∫ φ : TwoPiTorus ν, u₀.coeff k * torusFourier k φ) =
        if k = 0 then (((2 * Real.pi) ^ ν : ℝ) : ℂ) * u₀.coeff 0 else 0 := fun k ↦ by
    rw [integral_const_mul, integral_torusFourier]
    split_ifs with hk
    · subst hk; push_cast; ring
    · simp
  simp_rw [hsingle, tsum_ite_eq, Complex.re_ofReal_mul]

/-- Exact Haar integral $\int_{\mathbb{T}^{\nu+d}} u(\varphi, x)\,\mathrm{d}\varphi\,\mathrm{d}x =
(2\pi)^{\nu+d} \mathrm{Re}(u_{0,0})$. -/
theorem integral_evalSpace {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s)
    (hreg : (0 ≤ ρ ∧ ((ν + d : ℝ) / 2) < s) ∨ (0 < ρ ∧ 0 ≤ s)) :
    (∫ p : TwoPiTorus ν × TwoPiTorus d, evalSpace u p) =
      (2 * Real.pi) ^ (ν + d) * (u.coeff (0, 0)).re := by
  let term : (Fin ν → ℤ) × (Fin d → ℤ) → TwoPiTorus ν × TwoPiTorus d → ℂ :=
    fun q p ↦ u.coeff q * (torusFourier q.1 p.1 * torusFourier q.2 p.2)
  have hcont_term : ∀ q, Continuous (term q) := fun q ↦
    continuous_const.mul (((torusFourier q.1).continuous.comp continuous_fst).mul
      ((torusFourier q.2).continuous.comp continuous_snd))
  have hint_c : Integrable (fun p : TwoPiTorus ν × TwoPiTorus d ↦ ∑' q, term q p) :=
    (continuous_tsum hcont_term (summable_norm_coeff_space u hreg) fun q p ↦ by
      simp [term, norm_torusFourier]).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre_raw := (integral_re hint_c).symm
  have hre : (∫ p : TwoPiTorus ν × TwoPiTorus d, evalSpace u p) =
      (∫ p : TwoPiTorus ν × TwoPiTorus d, ∑' q, term q p).re :=
    hre_raw.symm
  rw [hre]
  have htsum_int : (∫ p : TwoPiTorus ν × TwoPiTorus d, ∑' q, term q p) =
      ∑' q, ∫ p : TwoPiTorus ν × TwoPiTorus d, term q p := by
    refine integral_tsum (fun q ↦ (hcont_term q).aestronglyMeasurable) ?_
    have hvol : (volume : Measure (TwoPiTorus ν × TwoPiTorus d)) Set.univ =
        ENNReal.ofReal ((2 * Real.pi) ^ (ν + d)) := by
      rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod, volume_twoPiTorus_univ,
        volume_twoPiTorus_univ, ← ENNReal.ofReal_mul (pow_nonneg Real.two_pi_pos.le ν), ← pow_add]
    have hterm : ∀ q, (∫⁻ p : TwoPiTorus ν × TwoPiTorus d, ‖term q p‖ₑ) =
        ENNReal.ofReal ((2 * Real.pi) ^ (ν + d) * ‖u.coeff q‖) := fun q ↦ by
      have hconst : ∀ p, ‖term q p‖ₑ = ENNReal.ofReal ‖u.coeff q‖ := fun p ↦ by
        rw [← ofReal_norm]
        simp [term, norm_torusFourier]
      simp_rw [hconst]
      rw [lintegral_const, hvol,
        ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun q ↦ by positivity)
      ((summable_norm_coeff_space u hreg).mul_left _)]
    exact ENNReal.ofReal_ne_top
  rw [htsum_int]
  have hsingle : ∀ q : (Fin ν → ℤ) × (Fin d → ℤ),
      (∫ p : TwoPiTorus ν × TwoPiTorus d, term q p) =
        if q = (0, 0) then (((2 * Real.pi) ^ (ν + d) : ℝ) : ℂ) * u.coeff (0, 0) else 0 :=
      fun ⟨k, j⟩ ↦ by
    simp only [term, integral_const_mul]
    rw [Measure.volume_eq_prod, integral_prod_mul, integral_torusFourier, integral_torusFourier]
    by_cases hk : k = 0 <;> by_cases hj : j = 0
    · subst hk hj; simp; ring
    · simp [hk, hj, Prod.mk.injEq]
    · simp [hk, hj, Prod.mk.injEq]
    · simp [hk, hj, Prod.mk.injEq]
  simp_rw [hsingle, tsum_ite_eq, Complex.re_ofReal_mul]

/-- Exact fiberwise spatial Haar integral $\int_{\mathbb{T}^d} u(\varphi, x)\,\mathrm{d}x =
(2\pi)^d (\Pi_0 u)(\varphi)$. -/
theorem integral_evalSpace_spatial {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s)
    (hreg : (0 ≤ ρ ∧ ((ν + d : ℝ) / 2) < s) ∨ (0 < ρ ∧ 0 ≤ s)) (φ : TwoPiTorus ν) :
    (∫ x : TwoPiTorus d, evalSpace u (φ, x)) =
      (2 * Real.pi) ^ d * evalAngle (spatialMeanProj u) φ := by
  let term : (Fin ν → ℤ) × (Fin d → ℤ) → TwoPiTorus d → ℂ :=
    fun q x ↦ u.coeff q * (torusFourier q.1 φ * torusFourier q.2 x)
  have hcont_term : ∀ q, Continuous (term q) := fun q ↦
    continuous_const.mul (continuous_const.mul (torusFourier q.2).continuous)
  have hint_c : Integrable (fun x : TwoPiTorus d ↦ ∑' q, term q x) :=
    (continuous_tsum hcont_term (summable_norm_coeff_space u hreg) fun q x ↦ by
      simp [term, norm_torusFourier]).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre_raw := (integral_re hint_c).symm
  have hre : (∫ x : TwoPiTorus d, evalSpace u (φ, x)) =
      (∫ x : TwoPiTorus d, ∑' q, term q x).re :=
    hre_raw.symm
  rw [hre]
  have htsum_int : (∫ x : TwoPiTorus d, ∑' q, term q x) =
      ∑' q, ∫ x : TwoPiTorus d, term q x := by
    refine integral_tsum (fun q ↦ (hcont_term q).aestronglyMeasurable) ?_
    have hterm : ∀ q, (∫⁻ x : TwoPiTorus d, ‖term q x‖ₑ) =
        ENNReal.ofReal ((2 * Real.pi) ^ d * ‖u.coeff q‖) := fun q ↦ by
      have hconst : ∀ x, ‖term q x‖ₑ = ENNReal.ofReal ‖u.coeff q‖ := fun x ↦ by
        rw [← ofReal_norm]
        simp [term, norm_torusFourier]
      simp_rw [hconst]
      rw [lintegral_const, volume_twoPiTorus_univ,
        ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun q ↦ by positivity)
      ((summable_norm_coeff_space u hreg).mul_left _)]
    exact ENNReal.ofReal_ne_top
  rw [htsum_int]
  have hsingle : ∀ q : (Fin ν → ℤ) × (Fin d → ℤ),
      (∫ x : TwoPiTorus d, term q x) =
        if q.2 = 0 then (((2 * Real.pi) ^ d : ℝ) : ℂ) * (u.coeff (q.1, 0) * torusFourier q.1 φ)
        else 0 := fun ⟨k, j⟩ ↦ by
    simp only [term]
    have hpull : (fun x : TwoPiTorus d ↦ u.coeff (k, j) * (torusFourier k φ * torusFourier j x)) =
        fun x : TwoPiTorus d ↦ (u.coeff (k, j) * torusFourier k φ) * torusFourier j x := by
      ext x; ring
    rw [hpull, integral_const_mul, integral_torusFourier]
    by_cases hj : j = 0
    · subst hj; simp; ring
    · simp [hj]
  simp_rw [hsingle]
  have hinj : Function.Injective (fun k : Fin ν → ℤ ↦ (k, (0 : Fin d → ℤ))) :=
    fun _ _ h ↦ (Prod.mk.inj h).1
  rw [← hinj.tsum_eq]
  · simp only [↓reduceIte]
    rw [tsum_mul_left, evalAngle_def, Complex.re_ofReal_mul]
    rfl
  · rintro ⟨k, j⟩ hkj
    simp only [Function.mem_support, ne_eq] at hkj
    refine Set.mem_range.mpr ⟨k, ?_⟩
    have hj : j = 0 := by
      by_contra hne
      exact hkj (by simp [hne])
    exact Prod.ext rfl hj.symm

/-- Every element of `BeamZeroMeanSpace` has identically vanishing spatial Haar integral
$\int_{\mathbb{T}^d} v(\varphi, x)\,\mathrm{d}x = 0$. -/
theorem integral_evalSpace_zeroMean {ν d : ℕ} {ρ s : ℝ} (v : BeamZeroMeanSpace ν d ρ s)
    (hreg : (0 ≤ ρ ∧ ((ν + d : ℝ) / 2) < s) ∨ (0 < ρ ∧ 0 ≤ s)) (φ : TwoPiTorus ν) :
    (∫ x : TwoPiTorus d, evalSpace v.toBeamSpace (φ, x)) = 0 := by
  rw [integral_evalSpace_spatial v.toBeamSpace hreg φ, spatialMeanProj_toBeamSpace]
  simp [evalAngle_def]

/-- Zero spacetime-average predicate $u_{0,0} = 0$ on `BeamSpace`. -/
def HasSpacetimeZeroMean {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s) : Prop :=
  u.coeff (0, 0) = 0

lemma hasSpacetimeZeroMean_def {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s) :
    HasSpacetimeZeroMean u = (u.coeff (0, 0) = 0) := rfl

@[simp, grind =]
lemma hasSpacetimeZeroMean_iff {ν d : ℕ} {ρ s : ℝ} {u : BeamSpace ν d ρ s} :
    HasSpacetimeZeroMean u ↔ u.coeff (0, 0) = 0 := Iff.rfl

/-- Equivalence between vanishing angle Haar integral
$\int_{\mathbb{T}^\nu} u_0(\varphi)\,\mathrm{d}\varphi = 0$ and vanishing zeroth Fourier mode
$u_{0,0} = 0$ on `BeamAngleSpace`. -/
theorem integral_evalAngle_eq_zero_iff {ν : ℕ} {ρ s : ℝ} (u₀ : BeamAngleSpace ν ρ s)
    (hreg : (0 ≤ ρ ∧ (ν : ℝ) / 2 < s) ∨ (0 < ρ ∧ 0 ≤ s)) :
    (∫ φ : TwoPiTorus ν, evalAngle u₀ φ) = 0 ↔ u₀.coeff 0 = 0 := by
  rw [integral_evalAngle u₀ hreg,
    mul_eq_zero_iff_left (pow_ne_zero ν Real.two_pi_pos.ne')]
  exact ⟨fun hre ↦ Complex.ext hre (BeamAngleSpace.coeff_zero_im u₀), fun h ↦ by simp [h]⟩

/-- Equivalence between vanishing spacetime Haar integral
$\int_{\mathbb{T}^{\nu+d}} u(\varphi, x)\,\mathrm{d}\varphi\,\mathrm{d}x = 0$ and vanishing
zeroth Fourier mode $u_{0,0} = 0$ on `BeamSpace`. -/
theorem integral_evalSpace_eq_zero_iff {ν d : ℕ} {ρ s : ℝ} (u : BeamSpace ν d ρ s)
    (hreg : (0 ≤ ρ ∧ ((ν + d : ℝ) / 2) < s) ∨ (0 < ρ ∧ 0 ≤ s)) :
    (∫ p : TwoPiTorus ν × TwoPiTorus d, evalSpace u p) = 0 ↔ u.coeff (0, 0) = 0 := by
  rw [integral_evalSpace u hreg,
    mul_eq_zero_iff_left (pow_ne_zero (ν + d) Real.two_pi_pos.ne')]
  exact ⟨fun hre ↦ Complex.ext hre (BeamSpace.coeff_zero_im u), fun h ↦ by simp [h]⟩

end TorusEvaluation

/-! ### Part 6 — Strip-loss Sobolev gain estimates (Lemma A.3, `\eqref{1}`) -/

section StripLossSobolevGain

private lemma stripGain_const_eq (δρ σ : ℝ) (hδρ : 0 < δρ) (hσ : 0 ≤ σ) :
    (σ / (Real.exp 1 * δρ)) ^ σ = (σ / Real.exp 1) ^ σ * δρ ^ (-σ) := by
  rw [show σ / (Real.exp 1 * δρ) = (σ / Real.exp 1) * δρ⁻¹ by ring,
    Real.mul_rpow (div_nonneg hσ (Real.exp_pos 1).le) (inv_nonneg.mpr hδρ.le),
    Real.inv_rpow hδρ.le, Real.rpow_neg hδρ.le]

private lemma angleWeight_stripGain_le {ν : ℕ} {ρ δρ s σ : ℝ} (hδρ : 0 < δρ) (hσ : 0 ≤ σ)
    {k : Fin ν → ℤ} (hk : k ≠ 0) :
    angleWeight (ρ - δρ) (s + σ) k ≤
      ((σ / Real.exp 1) ^ σ * δρ ^ (-σ)) * angleWeight ρ s k := by
  have hk_nat : 1 ≤ intL1Norm k := Nat.succ_le_of_lt (intL1Norm_pos_iff.mpr hk)
  have hk1 : (1 : ℝ) ≤ (intL1Norm k : ℝ) := by exact_mod_cast hk_nat
  have hk_pos : 0 < (intL1Norm k : ℝ) := zero_lt_one.trans_le hk1
  have hbr : angleBracket k = (intL1Norm k : ℝ) := max_eq_right hk1
  have hrus : (intL1Norm k : ℝ) ^ σ * Real.exp (-δρ * (intL1Norm k : ℝ)) ≤
      (σ / Real.exp 1) ^ σ * δρ ^ (-σ) :=
    (rpow_mul_exp_neg_le hσ hδρ hk_pos).trans_eq (stripGain_const_eq δρ σ hδρ hσ)
  calc angleWeight (ρ - δρ) (s + σ) k
      = (Real.exp (-δρ * (intL1Norm k : ℝ)) * Real.exp (ρ * (intL1Norm k : ℝ))) *
          (angleBracket k ^ σ * angleBracket k ^ s) := by
          rw [angleWeight_def, sub_mul, sub_eq_add_neg, add_comm (ρ * _), Real.exp_add,
            neg_mul, add_comm s σ, Real.rpow_add (angleBracket_pos k)]
    _ = ((intL1Norm k : ℝ) ^ σ * Real.exp (-δρ * (intL1Norm k : ℝ))) * angleWeight ρ s k := by
          rw [angleWeight_def, show angleBracket k ^ σ = (intL1Norm k : ℝ) ^ σ by rw [hbr]]
          ring
    _ ≤ ((σ / Real.exp 1) ^ σ * δρ ^ (-σ)) * angleWeight ρ s k :=
          mul_le_mul_of_nonneg_right hrus (angleWeight_pos ρ s k).le

private lemma spaceWeight_stripGain_le {ν d : ℕ} {ρ δρ s σ : ℝ} (hδρ : 0 < δρ) (hσ : 0 ≤ σ)
    {p : (Fin ν → ℤ) × (Fin d → ℤ)} (hp : p ≠ (0, 0)) :
    spaceWeight (ρ - δρ) (s + σ) p ≤
      ((σ / Real.exp 1) ^ σ * δρ ^ (-σ)) * spaceWeight ρ s p := by
  rcases p with ⟨k, j⟩
  set x : ℝ := (intL1Norm k : ℝ) + spatialFreqNorm j
  have hbr_le : spatiotemporalBracket k j ≤ x := by
    by_cases hj : j = 0
    · have hk : k ≠ 0 := fun hk0 ↦ hp (Prod.ext hk0 hj)
      have hk1 : (1 : ℝ) ≤ (intL1Norm k : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (intL1Norm_pos_iff.mpr hk)
      subst hj
      dsimp only [x]
      rw [spatialFreqNorm_zero, add_zero, spatiotemporalBracket_zero_right, angleBracket_def]
      exact max_le hk1 le_rfl
    · exact spatiotemporalBracket_le_add_of_ne_zero k hj
  have hx_pos : 0 < x := (spatiotemporalBracket_pos k j).trans_le hbr_le
  have hbr_pow : spatiotemporalBracket k j ^ σ ≤ x ^ σ :=
    Real.rpow_le_rpow (spatiotemporalBracket_pos k j).le hbr_le hσ
  have hrus : x ^ σ * Real.exp (-δρ * x) ≤ (σ / Real.exp 1) ^ σ * δρ ^ (-σ) :=
    (rpow_mul_exp_neg_le hσ hδρ hx_pos).trans_eq (stripGain_const_eq δρ σ hδρ hσ)
  have hfac : spatiotemporalBracket k j ^ σ * Real.exp (-δρ * x) ≤
      (σ / Real.exp 1) ^ σ * δρ ^ (-σ) :=
    (mul_le_mul_of_nonneg_right hbr_pow (Real.exp_pos _).le).trans hrus
  calc spaceWeight (ρ - δρ) (s + σ) (k, j)
      = (Real.exp (-δρ * x) * Real.exp (ρ * x)) *
          (spatiotemporalBracket k j ^ σ * spatiotemporalBracket k j ^ s) := by
          rw [spaceWeight_def]
          dsimp only
          rw [sub_mul, sub_eq_add_neg, add_comm (ρ * _), Real.exp_add, neg_mul,
            add_comm s σ, Real.rpow_add (spatiotemporalBracket_pos k j)]
    _ = (spatiotemporalBracket k j ^ σ * Real.exp (-δρ * x)) * spaceWeight ρ s (k, j) := by
          rw [spaceWeight_def]; dsimp only; ring
    _ ≤ ((σ / Real.exp 1) ^ σ * δρ ^ (-σ)) * spaceWeight ρ s (k, j) :=
          mul_le_mul_of_nonneg_right hfac (spaceWeight_pos ρ s (k, j)).le

private lemma memℓp_beamSpace_stripGain_aux {ν d : ℕ} {ρ δρ s σ : ℝ}
    (hδρ : 0 < δρ) (hσ : 0 ≤ σ) (u : BeamSpace ν d ρ s) (hu0 : u.coeff (0, 0) = 0) :
    Memℓp (fun p ↦ u.coeff p * (spaceWeight (ρ - δρ) (s + σ) p : ℂ)) 2 := by
  set C : ℝ := (σ / Real.exp 1) ^ σ * δρ ^ (-σ)
  have hC : 0 ≤ C := by positivity
  refine (u.mem_weighted_l2.const_smul C).mono' fun p ↦ ?_
  change ‖u.coeff p * (spaceWeight (ρ - δρ) (s + σ) p : ℂ)‖ ≤
    ‖C • (u.coeff p * (spaceWeight ρ s p : ℂ))‖
  by_cases hp : p = (0, 0)
  · subst hp; simp [hu0]
  · simp only [norm_mul, Complex.norm_real, Complex.real_smul,
      Real.norm_of_nonneg (spaceWeight_pos _ _ p).le, Real.norm_of_nonneg hC]
    calc ‖u.coeff p‖ * spaceWeight (ρ - δρ) (s + σ) p
        ≤ ‖u.coeff p‖ * (C * spaceWeight ρ s p) :=
          mul_le_mul_of_nonneg_left (spaceWeight_stripGain_le hδρ hσ hp) (norm_nonneg _)
      _ = C * (‖u.coeff p‖ * spaceWeight ρ s p) := by ring

private lemma norm_beamSpace_stripGain_aux {ν d : ℕ} {ρ δρ s σ : ℝ}
    (hδρ : 0 < δρ) (hσ : 0 ≤ σ)
    (u : BeamSpace ν d ρ s) (w : BeamSpace ν d (ρ - δρ) (s + σ))
    (hcoeff : ∀ p, w.coeff p = u.coeff p) (hu0 : u.coeff (0, 0) = 0) :
    ‖w‖ ≤ (σ / Real.exp 1) ^ σ * δρ ^ (-σ) * ‖u‖ := by
  set C : ℝ := (σ / Real.exp 1) ^ σ * δρ ^ (-σ)
  have hC : 0 ≤ C := by positivity
  let w_out := BeamSpace.toLpHom w
  let w_in := BeamSpace.toLpHom u
  change ‖w_out‖ ≤ C * ‖w_in‖
  rw [← Real.norm_of_nonneg hC, ← lp.norm_const_smul (by norm_num : (2 : ℝ≥0∞) ≠ 0) w_in]
  refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun p ↦ ?_
  change ‖w.coeff p * (spaceWeight (ρ - δρ) (s + σ) p : ℂ)‖ ≤
    ‖(C : ℂ) * (u.coeff p * (spaceWeight ρ s p : ℂ))‖
  rw [hcoeff p]
  by_cases hp : p = (0, 0)
  · subst hp; simp [hu0]
  · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC,
      Real.norm_of_nonneg (spaceWeight_pos _ _ p).le]
    calc ‖u.coeff p‖ * spaceWeight (ρ - δρ) (s + σ) p
        ≤ ‖u.coeff p‖ * (C * spaceWeight ρ s p) :=
          mul_le_mul_of_nonneg_left (spaceWeight_stripGain_le hδρ hσ hp) (norm_nonneg _)
      _ = C * (‖u.coeff p‖ * spaceWeight ρ s p) := by ring

private lemma norm_beamZeroMeanSpace_eq_of_eq {ν d : ℕ} {ρ₁ ρ₂ s₁ s₂ : ℝ}
    (hρ : ρ₁ = ρ₂) (hs : s₁ = s₂)
    {v₁ : BeamZeroMeanSpace ν d ρ₁ s₁} {v₂ : BeamZeroMeanSpace ν d ρ₂ s₂}
    (hcoeff : ∀ p, v₁.coeff p = v₂.coeff p) : ‖v₁‖ = ‖v₂‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [BeamZeroMeanSpace.norm_sq_eq_tsum, BeamZeroMeanSpace.norm_sq_eq_tsum]
  refine tsum_congr fun p ↦ ?_
  rw [hcoeff p, hρ, hs]

/-- Continuous linear strip-loss Sobolev-gain inclusion
$H^{\rho, s}_0 \hookrightarrow H^{\rho - \delta\rho, s + \sigma}_0$ for $\delta\rho > 0$ and
$\sigma \ge 0$. -/
noncomputable def stripGainZeroMean {ν d : ℕ} {ρ δρ s σ : ℝ} (hδρ : 0 < δρ) (hσ : 0 ≤ σ) :
    BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamZeroMeanSpace ν d (ρ - δρ) (s + σ) :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦
        { coeff := v.coeff
          conj_symm := v.conj_symm
          mem_weighted_l2 := by exact memℓp_beamSpace_stripGain_aux hδρ hσ v.toBeamSpace (by simp)
          zero_spatial_mean := v.zero_spatial_mean }
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      BeamZeroMeanSpace ν d ρ s →ₗ[ℝ] BeamZeroMeanSpace ν d (ρ - δρ) (s + σ))
    ((σ / Real.exp 1) ^ σ * δρ ^ (-σ)) fun v ↦ by
      exact norm_beamSpace_stripGain_aux hδρ hσ v.toBeamSpace
        ⟨v.coeff, v.conj_symm,
          by exact memℓp_beamSpace_stripGain_aux hδρ hσ v.toBeamSpace (by simp)⟩
        (fun _ ↦ rfl) (by simp)

@[simp, grind =]
lemma coeff_stripGainZeroMean {ν d : ℕ} {ρ δρ s σ : ℝ} (hδρ : 0 < δρ) (hσ : 0 ≤ σ)
    (v : BeamZeroMeanSpace ν d ρ s) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (stripGainZeroMean hδρ hσ v).coeff p = v.coeff p := rfl

/-- Strip-loss Sobolev-gain inequality on `BeamZeroMeanSpace`:
$\|v\|_{\rho - \delta\rho, s + \sigma} \le (\sigma / e)^\sigma \delta\rho^{-\sigma}
\|v\|_{\rho, s}$ for $\delta\rho > 0$ and $\sigma \ge 0$. -/
theorem norm_stripGainZeroMean_le {ν d : ℕ} {ρ δρ s σ : ℝ} (hδρ : 0 < δρ) (hσ : 0 ≤ σ)
    (v : BeamZeroMeanSpace ν d ρ s) :
    ‖stripGainZeroMean hδρ hσ v‖ ≤ (σ / Real.exp 1) ^ σ * δρ ^ (-σ) * ‖v‖ :=
  norm_beamSpace_stripGain_aux hδρ hσ v.toBeamSpace (stripGainZeroMean hδρ hσ v).toBeamSpace
    (fun _ ↦ rfl) (by simp)

/-- Operator norm bound for `stripGainZeroMean`. -/
theorem opNorm_stripGainZeroMean_le (ν d : ℕ) (ρ : ℝ) {δρ : ℝ} (s : ℝ) {σ : ℝ}
    (hδρ : 0 < δρ) (hσ : 0 ≤ σ) :
    ‖stripGainZeroMean (ν := ν) (d := d) (ρ := ρ) (s := s) hδρ hσ‖ ≤
      (σ / Real.exp 1) ^ σ * δρ ^ (-σ) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    norm_stripGainZeroMean_le hδρ hσ v

/-- Strip-loss Sobolev-gain inclusion $H^{\rho, s}_\varphi \to H^{\rho - \delta\rho, s +
\sigma}_\varphi$ for zero-mean angle functions ($u_0 = 0$) with $\delta\rho > 0$ and $\sigma \ge
0$. -/
def stripGainAngle {ν : ℕ} {ρ δρ s σ : ℝ} (hδρ : 0 < δρ) (hσ : 0 ≤ σ)
    (u : BeamAngleSpace ν ρ s) (hu0 : u.coeff 0 = 0) :
    BeamAngleSpace ν (ρ - δρ) (s + σ) where
  coeff := u.coeff
  conj_symm := u.conj_symm
  mem_weighted_l2 := by
    set C : ℝ := (σ / Real.exp 1) ^ σ * δρ ^ (-σ)
    have hC : 0 ≤ C := by positivity
    refine (u.mem_weighted_l2.const_smul C).mono' fun k ↦ ?_
    change ‖u.coeff k * (angleWeight (ρ - δρ) (s + σ) k : ℂ)‖ ≤
      ‖C • (u.coeff k * (angleWeight ρ s k : ℂ))‖
    by_cases hk : k = 0
    · subst hk; simp [hu0]
    · simp only [norm_mul, Complex.norm_real, Complex.real_smul,
        Real.norm_of_nonneg (angleWeight_pos _ _ k).le, Real.norm_of_nonneg hC]
      calc ‖u.coeff k‖ * angleWeight (ρ - δρ) (s + σ) k
          ≤ ‖u.coeff k‖ * (C * angleWeight ρ s k) :=
            mul_le_mul_of_nonneg_left (angleWeight_stripGain_le hδρ hσ hk) (norm_nonneg _)
        _ = C * (‖u.coeff k‖ * angleWeight ρ s k) := by ring

@[simp, grind =]
lemma coeff_stripGainAngle {ν : ℕ} {ρ δρ s σ : ℝ} (hδρ : 0 < δρ) (hσ : 0 ≤ σ)
    (u : BeamAngleSpace ν ρ s) (hu0 : u.coeff 0 = 0) (k : Fin ν → ℤ) :
    (stripGainAngle hδρ hσ u hu0).coeff k = u.coeff k := rfl

/-- Strip-loss Sobolev-gain inequality on `BeamAngleSpace`: for $u \in H^{\rho, s}_\varphi$ with
$u_0 = 0$, $\delta\rho > 0$, and $\sigma \ge 0$,
$\|u\|_{\varphi, \rho - \delta\rho, s + \sigma} \le (\sigma / e)^\sigma \delta\rho^{-\sigma}
\|u\|_{\varphi, \rho, s}$. -/
theorem norm_stripGainAngle_le {ν : ℕ} {ρ δρ s σ : ℝ} (hδρ : 0 < δρ) (hσ : 0 ≤ σ)
    (u : BeamAngleSpace ν ρ s) (hu0 : u.coeff 0 = 0) :
    ‖stripGainAngle hδρ hσ u hu0‖ ≤ (σ / Real.exp 1) ^ σ * δρ ^ (-σ) * ‖u‖ := by
  set C : ℝ := (σ / Real.exp 1) ^ σ * δρ ^ (-σ)
  have hC : 0 ≤ C := by positivity
  let w_out := BeamAngleSpace.toLpHom (stripGainAngle hδρ hσ u hu0)
  let w_in := BeamAngleSpace.toLpHom u
  change ‖w_out‖ ≤ C * ‖w_in‖
  rw [← Real.norm_of_nonneg hC, ← lp.norm_const_smul (by norm_num : (2 : ℝ≥0∞) ≠ 0) w_in]
  refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun k ↦ ?_
  change ‖(stripGainAngle hδρ hσ u hu0).coeff k * (angleWeight (ρ - δρ) (s + σ) k : ℂ)‖ ≤
    ‖(C : ℂ) * (u.coeff k * (angleWeight ρ s k : ℂ))‖
  rw [coeff_stripGainAngle]
  by_cases hk : k = 0
  · subst hk; simp [hu0]
  · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC,
      Real.norm_of_nonneg (angleWeight_pos _ _ k).le]
    calc ‖u.coeff k‖ * angleWeight (ρ - δρ) (s + σ) k
        ≤ ‖u.coeff k‖ * (C * angleWeight ρ s k) :=
          mul_le_mul_of_nonneg_left (angleWeight_stripGain_le hδρ hσ hk) (norm_nonneg _)
      _ = C * (‖u.coeff k‖ * angleWeight ρ s k) := by ring

/-- Strip-loss Sobolev-gain inclusion $H^{\rho, s} \to H^{\rho - \delta\rho, s + \sigma}$ for
spacetime zero-mean functions ($u_{0,0} = 0$) with $\delta\rho > 0$ and $\sigma \ge 0$. -/
def stripGainSpace {ν d : ℕ} {ρ δρ s σ : ℝ} (hδρ : 0 < δρ) (hσ : 0 ≤ σ)
    (u : BeamSpace ν d ρ s) (hu0 : u.coeff (0, 0) = 0) :
    BeamSpace ν d (ρ - δρ) (s + σ) where
  coeff := u.coeff
  conj_symm := u.conj_symm
  mem_weighted_l2 := by exact memℓp_beamSpace_stripGain_aux hδρ hσ u hu0

@[simp, grind =]
lemma coeff_stripGainSpace {ν d : ℕ} {ρ δρ s σ : ℝ} (hδρ : 0 < δρ) (hσ : 0 ≤ σ)
    (u : BeamSpace ν d ρ s) (hu0 : u.coeff (0, 0) = 0) (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (stripGainSpace hδρ hσ u hu0).coeff p = u.coeff p := rfl

/-- Strip-loss Sobolev-gain inequality on `BeamSpace`: for $u \in H^{\rho, s}$ with $u_{0,0} = 0$,
$\delta\rho > 0$, and $\sigma \ge 0$,
$\|u\|_{\rho - \delta\rho, s + \sigma} \le (\sigma / e)^\sigma \delta\rho^{-\sigma}
\|u\|_{\rho, s}$. -/
theorem norm_stripGainSpace_le {ν d : ℕ} {ρ δρ s σ : ℝ} (hδρ : 0 < δρ) (hσ : 0 ≤ σ)
    (u : BeamSpace ν d ρ s) (hu0 : u.coeff (0, 0) = 0) :
    ‖stripGainSpace hδρ hσ u hu0‖ ≤ (σ / Real.exp 1) ^ σ * δρ ^ (-σ) * ‖u‖ :=
  norm_beamSpace_stripGain_aux hδρ hσ u (stripGainSpace hδρ hσ u hu0) (fun _ ↦ rfl) hu0

/-- Strip-loss Sobolev-gain inequality expressed via `inclusionZeroMean`: for $\rho' < \rho$ and
$s \le s'$, $\|u\|_{\rho', s'} \le ((s' - s) / e)^{s' - s} (\rho - \rho')^{-(s' - s)}
\|u\|_{\rho, s}$. -/
theorem norm_inclusionZeroMean_stripLoss_le {ν d : ℕ} {ρ ρ' s s' : ℝ}
    (hρ : ρ' < ρ) (hs : s ≤ s') (u : BeamZeroMeanSpace ν d ρ s') :
    ‖inclusionZeroMean hρ.le le_rfl u‖ ≤
      ((s' - s) / Real.exp 1) ^ (s' - s) * (ρ - ρ') ^ (-(s' - s)) *
        ‖inclusionZeroMean le_rfl hs u‖ := by
  have heq : ‖inclusionZeroMean hρ.le le_rfl u‖ =
      ‖stripGainZeroMean (sub_pos.mpr hρ) (sub_nonneg.mpr hs)
        (inclusionZeroMean le_rfl hs u)‖ :=
    norm_beamZeroMeanSpace_eq_of_eq (sub_sub_cancel ρ ρ').symm (add_sub_cancel s s').symm
      fun p ↦ by simp
  rw [heq]
  exact norm_stripGainZeroMean_le (sub_pos.mpr hρ) (sub_nonneg.mpr hs)
    (inclusionZeroMean le_rfl hs u)

/-- Strip-loss Sobolev-gain inequality for `galerkinUpgrade`: for $\rho' < \rho$ and $s \le s'$,
$\|v\|_{\rho', s'} \le ((s' - s) / e)^{s' - s} (\rho - \rho')^{-(s' - s)} \|v\|_{\rho, s}$. -/
theorem norm_galerkinUpgrade_stripLoss_le {ν d : ℕ} {ρ ρ' s s' N : ℝ}
    (hρ : ρ' < ρ) (hs : s ≤ s') {v : BeamZeroMeanSpace ν d ρ s}
    (hv : IsGalerkinSupported N v) :
    ‖galerkinUpgrade (ρ' := ρ') (s' := s') v hv‖ ≤
      ((s' - s) / Real.exp 1) ^ (s' - s) * (ρ - ρ') ^ (-(s' - s)) * ‖v‖ := by
  have heq : ‖galerkinUpgrade (ρ' := ρ') (s' := s') v hv‖ =
      ‖stripGainZeroMean (sub_pos.mpr hρ) (sub_nonneg.mpr hs) v‖ :=
    norm_beamZeroMeanSpace_eq_of_eq (sub_sub_cancel ρ ρ').symm (add_sub_cancel s s').symm
      fun p ↦ by simp
  rw [heq]
  exact norm_stripGainZeroMean_le (sub_pos.mpr hρ) (sub_nonneg.mpr hs) v

end StripLossSobolevGain

end Papers.arxiv_2401_02628
