module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Druskin, S. Moskow, M. Zaslavsky, "ROM
   inversion of monostatic data lifted to full MIMO", arXiv:2407.00822,
   https://arxiv.org/abs/2407.00822v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PosSemidefProjection
public import PaperLib.NumericalAnalysis.ModelReduction.Quasimatrix
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2407_00822.WaveModel

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# MIMO Lippmann–Schwinger Data Completion, Block Mass Matrix, and Spectral Regularization

This module formalizes Step 2 (data completion, the lifted MIMO mass matrix, and spectral
regularization) from Section 4 and the schematic `\eqref{SARlifted}` of V. Druskin, S. Moskow,
and M. Zaslavsky, *ROM inversion of monostatic data lifted to full MIMO* (`arXiv:2407.00822v1`),
under standard Lean axioms.

## Main declarations

- **Step 2.1: Lippmann–Schwinger off-diagonal data lifting**:
  - `mimoLippmannSchwingerIntegral`, `mimoLippmannSchwingerIntegral_def`,
    `mimoLippmannSchwingerIntegral_zero_time`, `mimoLippmannSchwingerIntegral_zero_potential`,
    `mimoLippmannSchwingerIntegral_eq_inner_potentialMulOp`, `mimoLippmannSchwingerIntegral_neg`.
  - `liftedMimoTransfer`, `liftedMimoTransfer_def`, `liftedMimoTransfer_apply`,
    `liftedMimoTransfer_apply_diag`, `liftedMimoTransfer_apply_offDiag`, `liftedMimoTransfer_neg`.
  - Consistency and error bounds: `liftedMimoTransfer_eq_mimoTransfer_of_exact`,
    `liftedMimoTransfer_eq_mimoTransfer_of_exact_of_hasCompactSupport`,
    `liftedMimoTransfer_zero_potential`,
    `abs_mimoTransfer_sub_liftedMimoTransfer_offDiag_le`,
    `abs_mimoTransfer_sub_liftedMimoTransfer_offDiag_le_of_bounds`.
- **Step 2.2: MIMO snapshots and block mass matrix on `Lex (Fin (N + 1) × Fin K)`**:
  - `mimoSnapshots`, `mimoSnapshots_def`, `mimoSnapshots_apply`.
  - `mimoMassBlock`, `mimoMassBlock_def`, `mimoMassBlock_apply`, `mimoMassMatrixFromTransfer`,
    `mimoMassMatrixFromTransfer_def`, `mimoMassMatrixFromTransfer_apply`,
    `mimoMassMatrixFromSamples`, `mimoMassMatrixFromSamples_def`, `mimoMassMatrixFromSamples_apply`,
    `mimoMassMatrixFromTransfer_eq_mimoMassMatrixFromSamples`.
  - True MIMO Gram identity and obstructions:
    `quasimatrixInner_mimoSnapshots_eq_mimoMassMatrixFromTransfer`,
    `isSymm_mimoMassMatrixFromTransfer`, `isSymm_mimoMassMatrixFromTransfer_mimoTransfer`,
    `posSemidef_mimoMassMatrixFromTransfer`,
    `posDef_mimoMassMatrixFromTransfer_iff_linearIndependent`,
    `mimoMassMatrixFromTransfer_lifted_diag_block`,
    `exists_not_isSymm_mimoMassMatrixFromTransfer`,
    `exists_isSymm_not_posSemidef_mimoMassMatrixFromTransfer`,
    `exists_not_isSymm_mimoMassMatrixFromTransfer_lifted`.
- **Step 2.3: Symmetrization, eigenvalue thresholding, and double-precision threshold**:
  - `symmPart`, `symmPart_def`, `symmPart_apply`, `isSymm_symmPart`, `isHermitian_symmPart`,
    `symmPart_eq_self_of_isSymm`, `symmPart_eq_self_iff`, `symmPart_transpose`,
    `symmPart_idempotent`, `isHermitian_symmPart_sub_smul`.
  - `regularizeMassMatrix`, `regularizeMassMatrix_def`, `regularizeMassMatrix_eq_cfc`,
    `regularizeMassMatrix_eq_smul_one_add_posSemidefPart`, `isHermitian_regularizeMassMatrix`,
    `isSymm_regularizeMassMatrix`, `posSemidef_regularizeMassMatrix_sub_smul`,
    `posDef_regularizeMassMatrix`, `toEuclideanLin_regularizeMassMatrix_of_eigenvector`,
    `regularizeMassMatrix_eq_self_of_isSymm_posSemidef_sub`,
    `frobenius_norm_sub_regularizeMassMatrix_le`, `frobenius_norm_sub_regularizeMassMatrix_eq_iff`,
    `frobenius_norm_orig_sub_regularizeMassMatrix_le`.
  - Guarded positive spectrum and geometric-mean double-precision threshold:
    `posEigenvalueSet`, `posEigenvalueSet_def`, `finite_posEigenvalueSet`,
    `minPosEigenvalue`, `minPosEigenvalue_def`, `maxPosEigenvalue`, `maxPosEigenvalue_def`,
    `doublePrecisionThreshold`, `doublePrecisionThreshold_def`, `minPosEigenvalue_mem`,
    `maxPosEigenvalue_mem`, `minPosEigenvalue_pos`, `maxPosEigenvalue_pos`,
    `minPosEigenvalue_le_maxPosEigenvalue`, `doublePrecisionThreshold_pos`,
    `posDef_regularizeMassMatrix_doublePrecisionThreshold`, `doublePrecisionThreshold_eq_geom_mean`,
    `doublePrecisionThreshold_lt_minPosEigenvalue`,
    `regularizeMassMatrix_doublePrecisionThreshold_eq_self`,
    `exists_indefinite_regularizeMassMatrix_witness_fin_two`.

## Source correspondence

- Schematic `\eqref{SARlifted}` and equation `\eqref{liftingLip}`:
  `mimoLippmannSchwingerIntegral`, `liftedMimoTransfer`, `liftedMimoTransfer_apply_diag`,
  `liftedMimoTransfer_apply_offDiag`, `liftedMimoTransfer_eq_mimoTransfer_of_exact`,
  `abs_mimoTransfer_sub_liftedMimoTransfer_offDiag_le`.
- Section 4, item 2 and equation `\eqref{massfromdatablock}`:
  `mimoSnapshots`, `mimoMassBlock`, `mimoMassMatrixFromTransfer`, `mimoMassMatrixFromSamples`,
  `mimoMassMatrixFromTransfer_eq_mimoMassMatrixFromSamples`,
  `quasimatrixInner_mimoSnapshots_eq_mimoMassMatrixFromTransfer`.
- Section 4, item 3 (symmetrization, eigenvalue thresholding at $\epsilon_0 > 0$, and geometric-mean
  choice $\epsilon_0 = \sqrt{10^{-12}\lambda^+_{\max}\lambda^+_{\min}}$):
  `symmPart`, `regularizeMassMatrix`, `regularizeMassMatrix_eq_smul_one_add_posSemidefPart`,
  `posDef_regularizeMassMatrix`, `frobenius_norm_sub_regularizeMassMatrix_le`,
  `doublePrecisionThreshold`, `posDef_regularizeMassMatrix_doublePrecisionThreshold`,
  `doublePrecisionThreshold_eq_geom_mean`, `doublePrecisionThreshold_lt_minPosEigenvalue`,
  `regularizeMassMatrix_doublePrecisionThreshold_eq_self`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_00822

open Filter MeasureTheory PaperLib Set TopologicalSpace Topology
open scoped InnerProductSpace Interval Matrix Matrix.Norms.Frobenius

/-! ### 1. Step 2.1: Lippmann–Schwinger Off-Diagonal Data Lifting -/

section DataLifting

/-- Forward Lippmann–Schwinger time-space convolution integral for source-receiver pair `(i, j)`
evaluated using approximate internal field `u_approx` and approximate potential `q_approx`. -/
def mimoLippmannSchwingerIntegral {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (u_approx : Fin K → ℝ → L2Omega Ω)
    (q_approx : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin K) (s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
    waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t) x *
      u_approx i t x * q_approx x

/-- Definitional unfolding of `mimoLippmannSchwingerIntegral`. -/
theorem mimoLippmannSchwingerIntegral_def {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (u_approx : Fin K → ℝ → L2Omega Ω)
    (q_approx : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin K) (s : ℝ) :
    mimoLippmannSchwingerIntegral Ω g u_approx q_approx i j s =
      ∫ t in (0 : ℝ)..s, ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t) x *
          u_approx i t x * q_approx x := rfl

/-- At `s = 0`, the forward Lippmann–Schwinger convolution integral vanishes. -/
@[simp]
theorem mimoLippmannSchwingerIntegral_zero_time {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (u_approx : Fin K → ℝ → L2Omega Ω)
    (q_approx : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin K) :
    mimoLippmannSchwingerIntegral Ω g u_approx q_approx i j 0 = 0 := by
  simp [mimoLippmannSchwingerIntegral_def]

/-- For the zero approximate potential `q_approx = 0`, the Lippmann–Schwinger convolution integral
vanishes identically. -/
@[simp]
theorem mimoLippmannSchwingerIntegral_zero_potential {d K : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : Fin K → L2Omega Ω)
    (u_approx : Fin K → ℝ → L2Omega Ω) (i j : Fin K) (s : ℝ) :
    mimoLippmannSchwingerIntegral Ω g u_approx 0 i j s = 0 := by
  simp [mimoLippmannSchwingerIntegral_def]

/-- Inner-product expression for `mimoLippmannSchwingerIntegral` via `potentialMulOp` when
`q_approx ∈ L^∞(Ω)`. -/
theorem mimoLippmannSchwingerIntegral_eq_inner_potentialMulOp {d K : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (g : Fin K → L2Omega Ω)
    (u_approx : Fin K → ℝ → L2Omega Ω) {q_approx : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q_approx ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (i j : Fin K) (s : ℝ) :
    mimoLippmannSchwingerIntegral Ω g u_approx q_approx i j s =
      ∫ t in (0 : ℝ)..s,
        ⟪waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t),
          potentialMulOp Ω q_approx (u_approx i t)⟫_ℝ := by
  rw [mimoLippmannSchwingerIntegral_def]
  exact intervalIntegral.integral_congr fun t _ ↦
    (inner_potentialMulOp hq (waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t))
      (u_approx i t)).symm

/-- Time-evenness of `mimoLippmannSchwingerIntegral` when `u_approx i` is even in time. -/
theorem mimoLippmannSchwingerIntegral_neg {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (u_approx : Fin K → ℝ → L2Omega Ω)
    (q_approx : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin K)
    (hu : ∀ t, u_approx i (-t) = u_approx i t) (s : ℝ) :
    mimoLippmannSchwingerIntegral Ω g u_approx q_approx i j (-s) =
      mimoLippmannSchwingerIntegral Ω g u_approx q_approx i j s := by
  rw [mimoLippmannSchwingerIntegral_def, mimoLippmannSchwingerIntegral_def,
    intervalIntegral.integral_symm (-s) 0]
  have hcomp := intervalIntegral.integral_comp_neg
    (f := fun t ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (-s - t) x * u_approx i t x * q_approx x)
    (a := 0) (b := s)
  simp only [neg_zero] at hcomp
  rw [← hcomp]
  have hcongr : (fun t : ℝ ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (-s - -t) x *
          u_approx i (-t) x * q_approx x) =
      fun t : ℝ ↦ -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t) x *
          u_approx i t x * q_approx x) := by
    ext t
    have hneg_w : waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (-s - -t) =
        -waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t) := by
      have harg : -s - -t = -(s - t) := by ring
      rw [harg, waveAntiDeriv_neg]
    rw [hneg_w, hu t, ← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Lp.coeFn_neg
      (waveAntiDeriv (neumannLaplacianNeg Ω) (g j) (s - t))] with x hx
    rw [hx, Pi.neg_apply]
    ring
  rw [hcongr, intervalIntegral.integral_neg, neg_neg]

/-- Lifted $K \times K$ MIMO transfer matrix at time `s`, keeping the measured monostatic
diagonal data `F_siso i s` and populating off-diagonal entries `i ≠ j` via the forward
Lippmann–Schwinger integral from the homogeneous Neumann background. -/
def liftedMimoTransfer {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (F_siso : Fin K → ℝ → ℝ)
    (u_approx : Fin K → ℝ → L2Omega Ω) (q_approx : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦
    if i = j then F_siso i s
    else mimoTransfer (neumannLaplacianNeg Ω) g s i j -
      mimoLippmannSchwingerIntegral Ω g u_approx q_approx i j s

/-- Definitional unfolding of `liftedMimoTransfer`. -/
theorem liftedMimoTransfer_def {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (F_siso : Fin K → ℝ → ℝ)
    (u_approx : Fin K → ℝ → L2Omega Ω) (q_approx : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ) :
    liftedMimoTransfer Ω g F_siso u_approx q_approx s =
      Matrix.of fun i j ↦
        if i = j then F_siso i s
        else mimoTransfer (neumannLaplacianNeg Ω) g s i j -
          mimoLippmannSchwingerIntegral Ω g u_approx q_approx i j s := rfl

/-- Entrywise evaluation of `liftedMimoTransfer`. -/
theorem liftedMimoTransfer_apply {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (F_siso : Fin K → ℝ → ℝ)
    (u_approx : Fin K → ℝ → L2Omega Ω) (q_approx : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ) (i j : Fin K) :
    liftedMimoTransfer Ω g F_siso u_approx q_approx s i j =
      if i = j then F_siso i s
      else mimoTransfer (neumannLaplacianNeg Ω) g s i j -
        mimoLippmannSchwingerIntegral Ω g u_approx q_approx i j s := rfl

/-- On the diagonal `i = i`, `liftedMimoTransfer` preserves the true monostatic SISO data
`F_siso i s`. -/
@[simp, grind =]
theorem liftedMimoTransfer_apply_diag {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (F_siso : Fin K → ℝ → ℝ)
    (u_approx : Fin K → ℝ → L2Omega Ω) (q_approx : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ) (i : Fin K) :
    liftedMimoTransfer Ω g F_siso u_approx q_approx s i i = F_siso i s := by
  simp [liftedMimoTransfer_apply]

/-- Off the diagonal `i ≠ j`, `liftedMimoTransfer` equals the background MIMO transfer minus the
forward Lippmann–Schwinger integral. -/
theorem liftedMimoTransfer_apply_offDiag {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (F_siso : Fin K → ℝ → ℝ)
    (u_approx : Fin K → ℝ → L2Omega Ω) (q_approx : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ) {i j : Fin K} (hij : i ≠ j) :
    liftedMimoTransfer Ω g F_siso u_approx q_approx s i j =
      mimoTransfer (neumannLaplacianNeg Ω) g s i j -
        mimoLippmannSchwingerIntegral Ω g u_approx q_approx i j s := by
  simp [liftedMimoTransfer_apply, hij]

/-- Time-evenness of `liftedMimoTransfer` when `F_siso` and `u_approx` are even in time. -/
theorem liftedMimoTransfer_neg {d K : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → L2Omega Ω) (F_siso : Fin K → ℝ → ℝ)
    (u_approx : Fin K → ℝ → L2Omega Ω) (q_approx : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ∀ i t, F_siso i (-t) = F_siso i t)
    (hu : ∀ i t, u_approx i (-t) = u_approx i t) (s : ℝ) :
    liftedMimoTransfer Ω g F_siso u_approx q_approx (-s) =
      liftedMimoTransfer Ω g F_siso u_approx q_approx s := by
  ext i j
  rw [liftedMimoTransfer_apply, liftedMimoTransfer_apply]
  split_ifs with hij
  · exact hF i s
  · rw [mimoTransfer_neg, mimoLippmannSchwingerIntegral_neg Ω g u_approx q_approx i j (hu i) s]

/-- **Exact fixed-point consistency**: when supplied with the exact monostatic data `F_siso`,
exact internal wave fields `u_approx`, and exact nonnegative `L^∞` potential `q`, the lifted MIMO
transfer matrix equals the true MIMO transfer matrix `mimoTransfer (neumannScatteringOp Ω q) g s`.
-/
theorem liftedMimoTransfer_eq_mimoTransfer_of_exact {d K : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ q x)
    (g : Fin K → L2Omega Ω) (s : ℝ) :
    liftedMimoTransfer Ω g (sisoTransfer (neumannScatteringOp Ω q) g)
        (fun i t ↦ waveSol (neumannScatteringOp Ω q) (g i) t) q s =
      mimoTransfer (neumannScatteringOp Ω q) g s := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [liftedMimoTransfer_apply_offDiag _ _ _ _ _ _ hij, mimoLippmannSchwingerIntegral_def,
      ← lippmann_schwinger_time_domain Ω hq hq_nn g i j s]
    ring

/-- Exact fixed-point consistency specialized to continuous, compactly supported, nonnegative
potentials `q`. -/
theorem liftedMimoTransfer_eq_mimoTransfer_of_exact_of_hasCompactSupport {d K : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_cont : Continuous q) (hq_supp : HasCompactSupport q) (hq_nn : ∀ x, 0 ≤ q x)
    (g : Fin K → L2Omega Ω) (s : ℝ) :
    liftedMimoTransfer Ω g (sisoTransfer (neumannScatteringOp Ω q) g)
        (fun i t ↦ waveSol (neumannScatteringOp Ω q) (g i) t) q s =
      mimoTransfer (neumannScatteringOp Ω q) g s :=
  liftedMimoTransfer_eq_mimoTransfer_of_exact Ω
    (memLp_top_of_continuous_hasCompactSupport Ω hq_cont hq_supp) (fun x _ ↦ hq_nn x) g s

/-- **Zero-potential consistency**: when `q_approx = 0` and `F_siso` is the background SISO
transfer response, `liftedMimoTransfer` recovers the background MIMO transfer matrix for any
`u_approx`. -/
theorem liftedMimoTransfer_zero_potential {d K : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : Fin K → L2Omega Ω)
    (u_approx : Fin K → ℝ → L2Omega Ω) (s : ℝ) :
    liftedMimoTransfer Ω g (sisoTransfer (neumannLaplacianNeg Ω) g) u_approx 0 s =
      mimoTransfer (neumannLaplacianNeg Ω) g s := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [liftedMimoTransfer_apply_offDiag _ _ _ _ _ _ hij]

private lemma norm_potentialMulOp_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖potentialMulOp Ω q‖ ≤
      (eLpNorm q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal := by
  set μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f ↦ ?_
  have hnorm_eq : ‖potentialMulOp Ω q f‖ = (eLpNorm (potentialMulOp Ω q f) 2 μ).toReal :=
    Lp.norm_def _
  have hf_eq : ‖f‖ = (eLpNorm f 2 μ).toReal := Lp.norm_def _
  have htop : eLpNorm q ⊤ μ = eLpNormEssSup q μ :=
    eLpNorm_exponent_top hq.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ‖(potentialMulOp Ω q f) x‖ ≤ (eLpNorm q ⊤ μ).toReal * ‖f x‖ := by
    filter_upwards [coeFn_potentialMulOp hq f, eNorm_ae_le_eLpNormEssSup q μ] with x hqx hqess
    rw [hqx, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hle : |q x| ≤ (eLpNorm q ⊤ μ).toReal := by
      have hq_ne : eLpNorm q ⊤ μ ≠ ⊤ := hq.eLpNorm_ne_top
      rw [← ENNReal.ofReal_le_iff_le_toReal hq_ne, ← Real.eNorm_eq_ofReal_abs]
      exact htop ▸ hqess
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have help : eLpNorm (potentialMulOp Ω q f) 2 μ ≤
      ENNReal.ofReal ((eLpNorm q ⊤ μ).toReal) * eLpNorm f 2 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hbound 2
  have hf_ne : eLpNorm f 2 μ ≠ ⊤ := (Lp.memLp f).eLpNorm_ne_top
  rw [hnorm_eq, hf_eq]
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_ne) help
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at htoReal

private lemma potentialMulOp_sub {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {q₁ q₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq₁ : MemLp q₁ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq₂ : MemLp q₂ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    potentialMulOp Ω (q₁ - q₂) = potentialMulOp Ω q₁ - potentialMulOp Ω q₂ := by
  ext1 f; apply Lp.ext
  filter_upwards [coeFn_potentialMulOp (hq₁.sub hq₂) f, coeFn_potentialMulOp hq₁ f,
    coeFn_potentialMulOp hq₂ f,
    Lp.coeFn_sub (potentialMulOp Ω q₁ f) (potentialMulOp Ω q₂ f)] with x h12 h1 h2 hsub
  rw [sub_apply, hsub, h12, Pi.sub_apply, Pi.sub_apply, h1, h2]
  ring

private lemma intervalIntegrable_inner_waveAntiDeriv_potentialMulOp {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (g_j : L2Omega Ω)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (u : ℝ → L2Omega Ω) (s : ℝ)
    (hu : IntervalIntegrable u volume 0 s) :
    IntervalIntegrable
      (fun t ↦ ⟪waveAntiDeriv (neumannLaplacianNeg Ω) g_j (s - t),
        potentialMulOp Ω q (u t)⟫_ℝ) volume 0 s := by
  let B := potentialMulOp Ω q
  have hBu : IntervalIntegrable (fun t ↦ B (u t)) volume 0 s :=
    intervalIntegrable_iff.mpr (B.integrable_comp (intervalIntegrable_iff.mp hu))
  have hw_cont : Continuous (fun t : ℝ ↦ waveAntiDeriv (neumannLaplacianNeg Ω) g_j (s - t)) := by
    have hd : Differentiable ℝ (waveAntiDeriv (neumannLaplacianNeg Ω) g_j) :=
      fun r ↦ (hasDerivAt_waveAntiDeriv (neumannLaplacianNeg Ω) g_j r).differentiableAt
    exact hd.continuous.comp (continuous_const.sub continuous_id)
  have hmeas : AEStronglyMeasurable
      (fun t ↦ ⟪waveAntiDeriv (neumannLaplacianNeg Ω) g_j (s - t), B (u t)⟫_ℝ)
      (volume.restrict (Ι 0 s)) :=
    hw_cont.aestronglyMeasurable.inner (intervalIntegrable_iff.mp hBu).aestronglyMeasurable
  refine IntervalIntegrable.mono_fun' (hBu.norm.const_mul (|s| * ‖g_j‖)) hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
  have hmem := Set.uIoc_subset_uIcc ht
  have hst : |s - t| ≤ |s| := by
    rcases le_total 0 s with h0s | hs0
    · rw [Set.uIcc_of_le h0s] at hmem
      rw [abs_of_nonneg h0s, abs_of_nonneg (sub_nonneg.2 hmem.2)]; linarith [hmem.1]
    · rw [Set.uIcc_of_ge hs0] at hmem
      rw [abs_of_nonpos hs0, abs_of_nonpos (sub_nonpos.2 hmem.1)]; linarith [hmem.2]
  have hw_le : ‖waveAntiDeriv (neumannLaplacianNeg Ω) g_j (s - t)‖ ≤ |s| * ‖g_j‖ :=
    (norm_waveAntiDeriv_le (neumannLaplacianNeg Ω) g_j (s - t)).trans
      (mul_le_mul_of_nonneg_right hst (norm_nonneg _))
  calc ‖⟪waveAntiDeriv (neumannLaplacianNeg Ω) g_j (s - t), B (u t)⟫_ℝ‖
      ≤ ‖waveAntiDeriv (neumannLaplacianNeg Ω) g_j (s - t)‖ * ‖B (u t)‖ := norm_inner_le_norm _ _
    _ ≤ (|s| * ‖g_j‖) * ‖B (u t)‖ := mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)

/-- **Quantitative Lippmann–Schwinger lifting error bound** on off-diagonal entries `i ≠ j` in
terms of the $L^1$-in-time internal-field error `u - u_approx` and the $L^\infty(\Omega)$
potential error `q - q_approx`. -/
theorem abs_mimoTransfer_sub_liftedMimoTransfer_offDiag_le {d K : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {q q_approx : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ q x)
    (hq_approx : MemLp q_approx ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Fin K → L2Omega Ω) (F_siso : Fin K → ℝ → ℝ)
    (u_approx : Fin K → ℝ → L2Omega Ω) {i j : Fin K} (hij : i ≠ j) (s : ℝ)
    (hu_int : IntervalIntegrable (u_approx i) volume 0 s) :
    |mimoTransfer (neumannScatteringOp Ω q) g s i j -
        liftedMimoTransfer Ω g F_siso u_approx q_approx s i j| ≤
      |s| * ‖g j‖ *
        ((eLpNorm q_approx ⊤
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal *
          |∫ t in (0 : ℝ)..s,
            ‖waveSol (neumannScatteringOp Ω q) (g i) t - u_approx i t‖| +
        |s| * (eLpNorm (q - q_approx) ⊤
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal * ‖g i‖) := by
  set μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  set u := waveSol (neumannScatteringOp Ω q) (g i)
  set w := waveAntiDeriv (neumannLaplacianNeg Ω) (g j)
  have hu_true_int : IntervalIntegrable u volume 0 s :=
    (continuous_waveSol (neumannScatteringOp Ω q) (g i)).intervalIntegrable 0 s
  have h1_int := intervalIntegrable_inner_waveAntiDeriv_potentialMulOp
    (q := q_approx) (g j) (u_approx i) s hu_int
  have h2_int := intervalIntegrable_inner_waveAntiDeriv_potentialMulOp
    (q := q) (g j) u s hu_true_int
  have hdiff_eq :
      mimoTransfer (neumannScatteringOp Ω q) g s i j -
          liftedMimoTransfer Ω g F_siso u_approx q_approx s i j =
        ∫ t in (0 : ℝ)..s,
          ⟪w (s - t), potentialMulOp Ω q_approx (u_approx i t) -
            potentialMulOp Ω q (u t)⟫_ℝ := by
    rw [liftedMimoTransfer_apply_offDiag _ _ _ _ _ _ hij,
      mimoLippmannSchwingerIntegral_eq_inner_potentialMulOp g u_approx hq_approx i j s]
    have hls := lippmann_schwinger_time_domain Ω hq hq_nn g i j s
    have hls' : mimoTransfer (neumannLaplacianNeg Ω) g s i j -
          mimoTransfer (neumannScatteringOp Ω q) g s i j =
        ∫ t in (0 : ℝ)..s, ⟪w (s - t), potentialMulOp Ω q (u t)⟫_ℝ := by
      rw [hls]
      exact intervalIntegral.integral_congr fun t _ ↦
        (inner_potentialMulOp hq (w (s - t)) (u t)).symm
    have hsub : mimoTransfer (neumannScatteringOp Ω q) g s i j -
          (mimoTransfer (neumannLaplacianNeg Ω) g s i j -
            ∫ t in (0 : ℝ)..s, ⟪w (s - t), potentialMulOp Ω q_approx (u_approx i t)⟫_ℝ) =
        (∫ t in (0 : ℝ)..s, ⟪w (s - t), potentialMulOp Ω q_approx (u_approx i t)⟫_ℝ) -
          (∫ t in (0 : ℝ)..s, ⟪w (s - t), potentialMulOp Ω q (u t)⟫_ℝ) := by
      linarith [hls']
    rw [hsub, ← intervalIntegral.integral_sub h1_int h2_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact (inner_sub_right _ _ _).symm
  rw [hdiff_eq, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_abs_integral_norm).trans ?_
  have hnorm_u_err_int : IntervalIntegrable (fun t ↦ ‖u t - u_approx i t‖) volume 0 s :=
    (hu_true_int.sub hu_int).norm
  let C_q : ℝ := (eLpNorm q_approx ⊤ μ).toReal
  let C_dq : ℝ := (eLpNorm (q - q_approx) ⊤ μ).toReal
  have hC_q_nn : 0 ≤ C_q := ENNReal.toReal_nonneg
  have hC_dq_nn : 0 ≤ C_dq := ENNReal.toReal_nonneg
  let boundFun : ℝ → ℝ := fun t ↦
    (|s| * ‖g j‖) * (C_q * ‖u t - u_approx i t‖ + C_dq * ‖g i‖)
  have hbound_int : IntervalIntegrable boundFun volume 0 s :=
    ((hnorm_u_err_int.const_mul C_q).add intervalIntegrable_const).const_mul (|s| * ‖g j‖)
  have hpt : ∀ t ∈ Set.uIoc 0 s,
      ‖⟪w (s - t), potentialMulOp Ω q_approx (u_approx i t) -
        potentialMulOp Ω q (u t)⟫_ℝ‖ ≤ boundFun t := by
    intro t ht
    have hmem := Set.uIoc_subset_uIcc ht
    have hst : |s - t| ≤ |s| := by
      rcases le_total 0 s with h0s | hs0
      · rw [Set.uIcc_of_le h0s] at hmem
        rw [abs_of_nonneg h0s, abs_of_nonneg (sub_nonneg.2 hmem.2)]; linarith [hmem.1]
      · rw [Set.uIcc_of_ge hs0] at hmem
        rw [abs_of_nonpos hs0, abs_of_nonpos (sub_nonpos.2 hmem.1)]; linarith [hmem.2]
    have hw_le : ‖w (s - t)‖ ≤ |s| * ‖g j‖ :=
      (norm_waveAntiDeriv_le (neumannLaplacianNeg Ω) (g j) (s - t)).trans
        (mul_le_mul_of_nonneg_right hst (norm_nonneg _))
    have hsplit : potentialMulOp Ω q_approx (u_approx i t) - potentialMulOp Ω q (u t) =
        potentialMulOp Ω q_approx (u_approx i t - u t) -
          potentialMulOp Ω (q - q_approx) (u t) := by
      rw [potentialMulOp_sub hq hq_approx, sub_apply, map_sub]
      abel
    have hu_le : ‖u t‖ ≤ ‖g i‖ := by
      calc ‖u t‖ = ‖waveCosOp (neumannScatteringOp Ω q) t (g i)‖ :=
            congrArg norm (waveSol_def _ _ _)
        _ ≤ ‖waveCosOp (neumannScatteringOp Ω q) t‖ * ‖g i‖ :=
            (waveCosOp (neumannScatteringOp Ω q) t).le_opNorm _
        _ ≤ 1 * ‖g i‖ :=
            mul_le_mul_of_nonneg_right (norm_waveCosOp_le _ t) (norm_nonneg _)
        _ = ‖g i‖ := one_mul _
    have hop_le :
        ‖potentialMulOp Ω q_approx (u_approx i t) - potentialMulOp Ω q (u t)‖ ≤
          C_q * ‖u t - u_approx i t‖ + C_dq * ‖g i‖ := by
      rw [hsplit]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · calc ‖potentialMulOp Ω q_approx (u_approx i t - u t)‖
            ≤ ‖potentialMulOp Ω q_approx‖ * ‖u_approx i t - u t‖ :=
              (potentialMulOp Ω q_approx).le_opNorm _
          _ ≤ C_q * ‖u t - u_approx i t‖ := by
              rw [norm_sub_rev]
              exact mul_le_mul_of_nonneg_right (norm_potentialMulOp_le hq_approx) (norm_nonneg _)
      · calc ‖potentialMulOp Ω (q - q_approx) (u t)‖
            ≤ ‖potentialMulOp Ω (q - q_approx)‖ * ‖u t‖ :=
              (potentialMulOp Ω (q - q_approx)).le_opNorm _
          _ ≤ C_dq * ‖g i‖ :=
              mul_le_mul (norm_potentialMulOp_le (hq.sub hq_approx)) hu_le
                (norm_nonneg _) hC_dq_nn
    calc ‖⟪w (s - t), potentialMulOp Ω q_approx (u_approx i t) -
            potentialMulOp Ω q (u t)⟫_ℝ‖
        ≤ ‖w (s - t)‖ *
            ‖potentialMulOp Ω q_approx (u_approx i t) - potentialMulOp Ω q (u t)‖ :=
          norm_inner_le_norm _ _
      _ ≤ (|s| * ‖g j‖) * (C_q * ‖u t - u_approx i t‖ + C_dq * ‖g i‖) :=
          mul_le_mul hw_le hop_le (norm_nonneg _) (by positivity)
  have hLHS_int : IntervalIntegrable
      (fun t ↦ ‖⟪w (s - t), potentialMulOp Ω q_approx (u_approx i t) -
        potentialMulOp Ω q (u t)⟫_ℝ‖) volume 0 s :=
    (h1_int.sub h2_int).congr (fun t _ ↦ (inner_sub_right _ _ _).symm) |>.norm
  have habs_le : |∫ t in (0 : ℝ)..s,
        ‖⟪w (s - t), potentialMulOp Ω q_approx (u_approx i t) -
          potentialMulOp Ω q (u t)⟫_ℝ‖| ≤
      |∫ t in (0 : ℝ)..s, boundFun t| := by
    rcases le_total 0 s with h0s | hs0
    · have hi1 : 0 ≤ ∫ t in (0 : ℝ)..s,
          ‖⟪w (s - t), potentialMulOp Ω q_approx (u_approx i t) -
            potentialMulOp Ω q (u t)⟫_ℝ‖ :=
        intervalIntegral.integral_nonneg h0s fun _ _ ↦ norm_nonneg _
      have hi2 : 0 ≤ ∫ t in (0 : ℝ)..s, boundFun t :=
        intervalIntegral.integral_nonneg h0s fun _ _ ↦ by dsimp [boundFun]; positivity
      rw [abs_of_nonneg hi1, abs_of_nonneg hi2]
      exact intervalIntegral.integral_mono_on h0s hLHS_int hbound_int fun t ht ↦ by
        by_cases ht0 : t = 0
        · subst ht0
          have hw0 : ‖w (s - 0)‖ ≤ |s| * ‖g j‖ := by
            simpa using norm_waveAntiDeriv_le (neumannLaplacianNeg Ω) (g j) s
          have hsplit0 : potentialMulOp Ω q_approx (u_approx i 0) - potentialMulOp Ω q (u 0) =
              potentialMulOp Ω q_approx (u_approx i 0 - u 0) -
                potentialMulOp Ω (q - q_approx) (u 0) := by
            rw [potentialMulOp_sub hq hq_approx, sub_apply, map_sub]; abel
          have hu0 : ‖u 0‖ ≤ ‖g i‖ := by
            calc ‖u 0‖ = ‖waveCosOp (neumannScatteringOp Ω q) 0 (g i)‖ :=
                  congrArg norm (waveSol_def _ _ _)
              _ ≤ ‖waveCosOp (neumannScatteringOp Ω q) 0‖ * ‖g i‖ :=
                  (waveCosOp (neumannScatteringOp Ω q) 0).le_opNorm _
              _ ≤ 1 * ‖g i‖ :=
                  mul_le_mul_of_nonneg_right (norm_waveCosOp_le _ 0) (norm_nonneg _)
              _ = ‖g i‖ := one_mul _
          have hop0 :
              ‖potentialMulOp Ω q_approx (u_approx i 0) - potentialMulOp Ω q (u 0)‖ ≤
                C_q * ‖u 0 - u_approx i 0‖ + C_dq * ‖g i‖ := by
            rw [hsplit0]
            refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · calc ‖potentialMulOp Ω q_approx (u_approx i 0 - u 0)‖
                  ≤ ‖potentialMulOp Ω q_approx‖ * ‖u_approx i 0 - u 0‖ :=
                    (potentialMulOp Ω q_approx).le_opNorm _
                _ ≤ C_q * ‖u 0 - u_approx i 0‖ := by
                    rw [norm_sub_rev]
                    exact mul_le_mul_of_nonneg_right
                      (norm_potentialMulOp_le hq_approx) (norm_nonneg _)
            · calc ‖potentialMulOp Ω (q - q_approx) (u 0)‖
                  ≤ ‖potentialMulOp Ω (q - q_approx)‖ * ‖u 0‖ :=
                    (potentialMulOp Ω (q - q_approx)).le_opNorm _
                _ ≤ C_dq * ‖g i‖ :=
                    mul_le_mul (norm_potentialMulOp_le (hq.sub hq_approx)) hu0
                      (norm_nonneg _) hC_dq_nn
          exact (norm_inner_le_norm _ _).trans (mul_le_mul hw0 hop0 (norm_nonneg _) (by positivity))
        · exact hpt t (by rw [Set.uIoc_of_le h0s]; exact ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩)
    · rw [intervalIntegral.integral_symm s 0, intervalIntegral.integral_symm s 0,
        abs_neg, abs_neg]
      have hi1 : 0 ≤ ∫ t in s..0,
          ‖⟪w (s - t), potentialMulOp Ω q_approx (u_approx i t) -
            potentialMulOp Ω q (u t)⟫_ℝ‖ :=
        intervalIntegral.integral_nonneg hs0 fun _ _ ↦ norm_nonneg _
      have hi2 : 0 ≤ ∫ t in s..0, boundFun t :=
        intervalIntegral.integral_nonneg hs0 fun _ _ ↦ by dsimp [boundFun]; positivity
      rw [abs_of_nonneg hi1, abs_of_nonneg hi2]
      refine intervalIntegral.integral_mono_on hs0 hLHS_int.symm hbound_int.symm fun t ht ↦ ?_
      by_cases hts : t = s
      · subst hts
        calc ‖⟪w (t - t), potentialMulOp Ω q_approx (u_approx i t) -
                potentialMulOp Ω q (u t)⟫_ℝ‖
            = 0 := by simp [w]
          _ ≤ boundFun t := by dsimp [boundFun]; positivity
      · exact hpt t (by rw [Set.uIoc_of_ge hs0]; exact ⟨lt_of_le_of_ne ht.1 (Ne.symm hts), ht.2⟩)
  refine habs_le.trans_eq ?_
  have h_eval : (∫ t in (0 : ℝ)..s, boundFun t) =
      (|s| * ‖g j‖) *
        (C_q * (∫ t in (0 : ℝ)..s, ‖u t - u_approx i t‖) + C_dq * ‖g i‖ * s) := by
    dsimp [boundFun]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hnorm_u_err_int.const_mul C_q) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [h_eval, abs_mul, abs_of_nonneg (by positivity)]
  have hsame_sign :
      |C_q * (∫ t in (0 : ℝ)..s, ‖u t - u_approx i t‖) + C_dq * ‖g i‖ * s| =
        C_q * |∫ t in (0 : ℝ)..s, ‖u t - u_approx i t‖| + |s| * C_dq * ‖g i‖ := by
    rcases le_total 0 s with h0s | hs0
    · have h1 : 0 ≤ ∫ t in (0 : ℝ)..s, ‖u t - u_approx i t‖ :=
        intervalIntegral.integral_nonneg h0s fun _ _ ↦ norm_nonneg _
      rw [abs_of_nonneg (by positivity), abs_of_nonneg h1, abs_of_nonneg h0s]; ring
    · have h1 : ∫ t in (0 : ℝ)..s, ‖u t - u_approx i t‖ ≤ 0 := by
        rw [intervalIntegral.integral_symm s 0]
        exact neg_nonpos.2 (intervalIntegral.integral_nonneg hs0 fun _ _ ↦ norm_nonneg _)
      have hneg : C_q * (∫ t in (0 : ℝ)..s, ‖u t - u_approx i t‖) + C_dq * ‖g i‖ * s ≤ 0 := by
        nlinarith [mul_nonneg hC_dq_nn (norm_nonneg (g i))]
      rw [abs_of_nonpos hneg, abs_of_nonpos h1, abs_of_nonpos hs0]; ring
  rw [hsame_sign]

/-- Quantitative Lippmann–Schwinger lifting error bound under uniform pointwise bounds `ε_u` on
the internal field error over `[[0, s]]` and `ε_q` on the potential error over `Ω`. -/
theorem abs_mimoTransfer_sub_liftedMimoTransfer_offDiag_le_of_bounds {d K : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) {q q_approx : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : MemLp q ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hq_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ q x)
    (hq_approx : MemLp q_approx ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : Fin K → L2Omega Ω) (F_siso : Fin K → ℝ → ℝ)
    (u_approx : Fin K → ℝ → L2Omega Ω) {i j : Fin K} (hij : i ≠ j) (s : ℝ)
    (hu_int : IntervalIntegrable (u_approx i) volume 0 s)
    {ε_u ε_q : ℝ} (hε_q : 0 ≤ ε_q)
    (hu_err : ∀ t ∈ Set.uIcc 0 s,
      ‖waveSol (neumannScatteringOp Ω q) (g i) t - u_approx i t‖ ≤ ε_u)
    (hq_err : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |q x - q_approx x| ≤ ε_q) :
    |mimoTransfer (neumannScatteringOp Ω q) g s i j -
        liftedMimoTransfer Ω g F_siso u_approx q_approx s i j| ≤
      s ^ 2 * ‖g j‖ *
        ((eLpNorm q_approx ⊤
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal * ε_u +
          ε_q * ‖g i‖) := by
  have hmain := abs_mimoTransfer_sub_liftedMimoTransfer_offDiag_le
    Ω hq hq_nn hq_approx g F_siso u_approx hij s hu_int
  have hq_norm : (eLpNorm (q - q_approx) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤ ε_q := by
    have hae : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        ‖(q - q_approx) x‖ₑ ≤ ENNReal.ofReal ε_q := by
      filter_upwards [MeasureTheory.ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hq_err x hx)
    have hle : eLpNorm (q - q_approx) ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤ ENNReal.ofReal ε_q := by
      rw [eLpNorm_exponent_top (hq.sub hq_approx).aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_eNorm_bound hae
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hε_q)
  have hu_bound :
      |∫ t in (0 : ℝ)..s, ‖waveSol (neumannScatteringOp Ω q) (g i) t - u_approx i t‖| ≤
        |s| * ε_u := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := ε_u)
      (f := fun t ↦ ‖waveSol (neumannScatteringOp Ω q) (g i) t - u_approx i t‖) fun t ht ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hu_err t (Set.uIoc_subset_uIcc ht)
    simpa only [Real.norm_eq_abs, sub_zero, mul_comm ε_u |s|] using hb
  refine hmain.trans ?_
  have hinner :
      (eLpNorm q_approx ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal *
        |∫ t in (0 : ℝ)..s,
          ‖waveSol (neumannScatteringOp Ω q) (g i) t - u_approx i t‖| +
      |s| * (eLpNorm (q - q_approx) ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal * ‖g i‖ ≤
      |s| * ((eLpNorm q_approx ⊤
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal * ε_u +
        ε_q * ‖g i‖) := by
    have h1 := mul_le_mul_of_nonneg_left hu_bound
      (ENNReal.toReal_nonneg (a := eLpNorm q_approx ⊤
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq_norm (abs_nonneg s)) (norm_nonneg (g i))
    linarith
  calc |s| * ‖g j‖ * _
      ≤ |s| * ‖g j‖ * (|s| * ((eLpNorm q_approx ⊤
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal * ε_u +
          ε_q * ‖g i‖)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = s ^ 2 * ‖g j‖ * ((eLpNorm q_approx ⊤
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal * ε_u +
          ε_q * ‖g i‖) := by
        rw [← sq_abs s]; ring

end DataLifting

/-! ### 2. Step 2.2: MIMO Snapshots and Block Mass Matrix on `Lex (Fin (N + 1) × Fin K)` -/

section MimoMassMatrix

/-- MIMO wave snapshot family `u^{(i)}(k \tau)` indexed lexicographically by
`Lex (Fin (N + 1) × Fin K)` so the time-step `k` is the outer block index and the source `i`
is the inner index. -/
def mimoSnapshots {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →ₗ.[ℝ] H) (τ : ℝ) (N : ℕ) {K : ℕ} (g : Fin K → H) :
    Lex (Fin (N + 1) × Fin K) → H :=
  fun p ↦ waveSol A (g (ofLex p).2) (((ofLex p).1.1 : ℝ) * τ)

/-- Definitional unfolding of `mimoSnapshots`. -/
theorem mimoSnapshots_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : H →ₗ.[ℝ] H) (τ : ℝ) (N : ℕ) {K : ℕ} (g : Fin K → H) :
    mimoSnapshots A τ N g = fun p ↦ waveSol A (g (ofLex p).2) (((ofLex p).1.1 : ℝ) * τ) := rfl

/-- Entrywise evaluation of `mimoSnapshots`. -/
@[simp, grind =]
theorem mimoSnapshots_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : H →ₗ.[ℝ] H) (τ : ℝ) (N : ℕ) {K : ℕ} (g : Fin K → H)
    (p : Lex (Fin (N + 1) × Fin K)) :
    mimoSnapshots A τ N g p = waveSol A (g (ofLex p).2) (((ofLex p).1.1 : ℝ) * τ) := rfl

/-- The `(k, l)` $K \times K$ block of the MIMO mass matrix reconstructed from a time-dependent
matrix-valued transfer function `F`: $\mathbf{M}_{kl} = \frac{1}{2}(F((k-l)\tau) + F((k+l)\tau))$.
-/
def mimoMassBlock {K : ℕ} (F : ℝ → Matrix (Fin K) (Fin K) ℝ) (τ : ℝ) (k l : ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  (1 / 2 : ℝ) • (F (((k : ℝ) - (l : ℝ)) * τ) + F (((k : ℝ) + (l : ℝ)) * τ))

/-- Definitional unfolding of `mimoMassBlock`. -/
theorem mimoMassBlock_def {K : ℕ} (F : ℝ → Matrix (Fin K) (Fin K) ℝ) (τ : ℝ) (k l : ℕ) :
    mimoMassBlock F τ k l =
      (1 / 2 : ℝ) • (F (((k : ℝ) - (l : ℝ)) * τ) + F (((k : ℝ) + (l : ℝ)) * τ)) := rfl

/-- Entrywise formula for `mimoMassBlock`. -/
@[simp, grind =]
theorem mimoMassBlock_apply {K : ℕ} (F : ℝ → Matrix (Fin K) (Fin K) ℝ) (τ : ℝ) (k l : ℕ)
    (i j : Fin K) :
    mimoMassBlock F τ k l i j =
      (1 / 2 : ℝ) * (F (((k : ℝ) - (l : ℝ)) * τ) i j + F (((k : ℝ) + (l : ℝ)) * τ) i j) := by
  simp [mimoMassBlock_def]

/-- Full $(N + 1)K \times (N + 1)K$ block MIMO mass matrix built from a transfer function
`F : ℝ → Matrix (Fin K) (Fin K) ℝ` on `Lex (Fin (N + 1) × Fin K)`. -/
def mimoMassMatrixFromTransfer {K : ℕ} (F : ℝ → Matrix (Fin K) (Fin K) ℝ) (τ : ℝ) (N : ℕ) :
    Matrix (Lex (Fin (N + 1) × Fin K)) (Lex (Fin (N + 1) × Fin K)) ℝ :=
  Matrix.of fun p q ↦ mimoMassBlock F τ (ofLex p).1.1 (ofLex q).1.1 (ofLex p).2 (ofLex q).2

/-- Definitional unfolding of `mimoMassMatrixFromTransfer`. -/
theorem mimoMassMatrixFromTransfer_def {K : ℕ} (F : ℝ → Matrix (Fin K) (Fin K) ℝ) (τ : ℝ)
    (N : ℕ) :
    mimoMassMatrixFromTransfer F τ N =
      Matrix.of fun p q ↦
        mimoMassBlock F τ (ofLex p).1.1 (ofLex q).1.1 (ofLex p).2 (ofLex q).2 := rfl

/-- Entrywise formula for `mimoMassMatrixFromTransfer`. -/
@[simp, grind =]
theorem mimoMassMatrixFromTransfer_apply {K : ℕ} (F : ℝ → Matrix (Fin K) (Fin K) ℝ) (τ : ℝ)
    (N : ℕ) (p q : Lex (Fin (N + 1) × Fin K)) :
    mimoMassMatrixFromTransfer F τ N p q =
      mimoMassBlock F τ (ofLex p).1.1 (ofLex q).1.1 (ofLex p).2 (ofLex q).2 := rfl

/-- Halved-horizon discrete MIMO mass matrix constructed from `n ≥ 1` discrete time samples
`F_samples : Fin n → Matrix (Fin K) (Fin K) ℝ` at time indices `k, l = 0, ..., ⌊(n - 1) / 2⌋`. -/
def mimoMassMatrixFromSamples {n K : ℕ} (hn : 1 ≤ n)
    (F_samples : Fin n → Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Lex (Fin ((n - 1) / 2 + 1) × Fin K))
      (Lex (Fin ((n - 1) / 2 + 1) × Fin K)) ℝ :=
  Matrix.of fun p q ↦
    (1 / 2 : ℝ) *
      (F_samples ⟨Nat.dist (ofLex p).1.1 (ofLex q).1.1, by
        have hp := (ofLex p).1.isLt
        have hq := (ofLex q).1.isLt
        rw [Nat.dist_eq_max_sub_min]; omega⟩ (ofLex p).2 (ofLex q).2 +
       F_samples ⟨(ofLex p).1.1 + (ofLex q).1.1, by
        have hp := (ofLex p).1.isLt
        have hq := (ofLex q).1.isLt
        omega⟩ (ofLex p).2 (ofLex q).2)

/-- Definitional unfolding of `mimoMassMatrixFromSamples`. -/
theorem mimoMassMatrixFromSamples_def {n K : ℕ} (hn : 1 ≤ n)
    (F_samples : Fin n → Matrix (Fin K) (Fin K) ℝ) :
    mimoMassMatrixFromSamples hn F_samples =
      Matrix.of fun p q ↦
        (1 / 2 : ℝ) *
          (F_samples ⟨Nat.dist (ofLex p).1.1 (ofLex q).1.1, by
            have hp := (ofLex p).1.isLt
            have hq := (ofLex q).1.isLt
            rw [Nat.dist_eq_max_sub_min]; omega⟩ (ofLex p).2 (ofLex q).2 +
           F_samples ⟨(ofLex p).1.1 + (ofLex q).1.1, by
            have hp := (ofLex p).1.isLt
            have hq := (ofLex q).1.isLt
            omega⟩ (ofLex p).2 (ofLex q).2) := rfl

/-- Entrywise evaluation of `mimoMassMatrixFromSamples`. -/
@[simp, grind =]
theorem mimoMassMatrixFromSamples_apply {n K : ℕ} (hn : 1 ≤ n)
    (F_samples : Fin n → Matrix (Fin K) (Fin K) ℝ)
    (p q : Lex (Fin ((n - 1) / 2 + 1) × Fin K)) :
    mimoMassMatrixFromSamples hn F_samples p q =
      (1 / 2 : ℝ) *
        (F_samples ⟨Nat.dist (ofLex p).1.1 (ofLex q).1.1, by
          have hp := (ofLex p).1.isLt
          have hq := (ofLex q).1.isLt
          rw [Nat.dist_eq_max_sub_min]; omega⟩ (ofLex p).2 (ofLex q).2 +
         F_samples ⟨(ofLex p).1.1 + (ofLex q).1.1, by
          have hp := (ofLex p).1.isLt
          have hq := (ofLex q).1.isLt
          omega⟩ (ofLex p).2 (ofLex q).2) := rfl

/-- Compatibility between the continuous-time transfer mass matrix at halved horizon
`N = ⌊(n - 1) / 2⌋` and the sample-based mass matrix when `F` is even in time. -/
theorem mimoMassMatrixFromTransfer_eq_mimoMassMatrixFromSamples {n K : ℕ} (hn : 1 ≤ n)
    (F : ℝ → Matrix (Fin K) (Fin K) ℝ) (hEven : ∀ t, F (-t) = F t) (τ : ℝ) :
    mimoMassMatrixFromTransfer F τ ((n - 1) / 2) =
      mimoMassMatrixFromSamples hn (fun m ↦ F ((m.1 : ℝ) * τ)) := by
  ext p q
  simp only [mimoMassMatrixFromTransfer_apply, mimoMassBlock_apply,
    mimoMassMatrixFromSamples_apply]
  have hsum : (((ofLex p).1.1 : ℝ) + ((ofLex q).1.1 : ℝ)) * τ =
      (((ofLex p).1.1 + (ofLex q).1.1 : ℕ) : ℝ) * τ := by
    push_cast; rfl
  have hdiff : F ((((ofLex p).1.1 : ℝ) - ((ofLex q).1.1 : ℝ)) * τ) =
      F (((Nat.dist (ofLex p).1.1 (ofLex q).1.1 : ℕ) : ℝ) * τ) := by
    rcases le_total (ofLex q).1.1 (ofLex p).1.1 with hqp | hpq
    · rw [Nat.dist_eq_sub_of_le_right hqp, Nat.cast_sub hqp]
    · rw [Nat.dist_eq_sub_of_le hpq]
      have harg : (((ofLex p).1.1 : ℝ) - ((ofLex q).1.1 : ℝ)) * τ =
          -((((ofLex q).1.1 - (ofLex p).1.1 : ℕ) : ℝ) * τ) := by
        rw [Nat.cast_sub hpq]; ring
      rw [harg, hEven]
  rw [hsum, hdiff]

/-- **True MIMO Gram identity**: for any self-adjoint operator `A` on a real Hilbert space `H`,
the quasimatrix Gram matrix of `mimoSnapshots A τ N g` equals
`mimoMassMatrixFromTransfer (mimoTransfer A g) τ N`. -/
theorem quasimatrixInner_mimoSnapshots_eq_mimoMassMatrixFromTransfer {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) (τ : ℝ) (N : ℕ) {K : ℕ} (g : Fin K → H) :
    ReducedOrder.quasimatrixInner (mimoSnapshots A τ N g) (mimoSnapshots A τ N g) =
      mimoMassMatrixFromTransfer (mimoTransfer A g) τ N := by
  ext p q
  rw [ReducedOrder.quasimatrixInner_apply, mimoSnapshots_apply, mimoSnapshots_apply,
    mimoMassMatrixFromTransfer_apply, mimoMassBlock_apply]
  simp only [waveSol_def, mimoTransfer_apply]
  rw [inner_waveCosOp_waveCosOp hA]
  have hsub : ((ofLex p).1.1 : ℝ) * τ - ((ofLex q).1.1 : ℝ) * τ =
      (((ofLex p).1.1 : ℝ) - ((ofLex q).1.1 : ℝ)) * τ := by ring
  have hadd : ((ofLex p).1.1 : ℝ) * τ + ((ofLex q).1.1 : ℝ) * τ =
      (((ofLex p).1.1 : ℝ) + ((ofLex q).1.1 : ℝ)) * τ := by ring
  rw [hsub, hadd]

/-- Symmetry of `mimoMassMatrixFromTransfer` whenever the matrix-valued transfer function `F`
satisfies both spatial reciprocity `(F t).IsSymm` and time-evenness `F (-t) = F t`. -/
theorem isSymm_mimoMassMatrixFromTransfer {K : ℕ} (F : ℝ → Matrix (Fin K) (Fin K) ℝ)
    (hSymm : ∀ t, (F t).IsSymm) (hEven : ∀ t, F (-t) = F t) (τ : ℝ) (N : ℕ) :
    (mimoMassMatrixFromTransfer F τ N).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, mimoMassMatrixFromTransfer_apply, mimoMassBlock_apply]
  have h1 : F (((ofLex q).1.1 - (ofLex p).1.1 : ℝ) * τ) (ofLex q).2 (ofLex p).2 =
      F (((ofLex p).1.1 - (ofLex q).1.1 : ℝ) * τ) (ofLex p).2 (ofLex q).2 := by
    have hneg : (((ofLex q).1.1 : ℝ) - ((ofLex p).1.1 : ℝ)) * τ =
        -((((ofLex p).1.1 : ℝ) - ((ofLex q).1.1 : ℝ)) * τ) := by ring
    rw [hneg, hEven, (hSymm _).apply]
  have h2 : F (((ofLex q).1.1 + (ofLex p).1.1 : ℝ) * τ) (ofLex q).2 (ofLex p).2 =
      F (((ofLex p).1.1 + (ofLex q).1.1 : ℝ) * τ) (ofLex p).2 (ofLex q).2 := by
    rw [add_comm ((ofLex q).1.1 : ℝ), (hSymm _).apply]
  rw [h1, h2]

/-- Symmetry of the exact MIMO mass matrix `mimoMassMatrixFromTransfer (mimoTransfer A g) τ N`
for any self-adjoint `A`. -/
theorem isSymm_mimoMassMatrixFromTransfer_mimoTransfer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (τ : ℝ) (N : ℕ) {K : ℕ} (g : Fin K → H) :
    (mimoMassMatrixFromTransfer (mimoTransfer A g) τ N).IsSymm := by
  rw [← quasimatrixInner_mimoSnapshots_eq_mimoMassMatrixFromTransfer hA τ N g]
  exact ReducedOrder.isSymm_quasimatrixInner_self _

/-- Positive semidefiniteness of the exact MIMO mass matrix
`mimoMassMatrixFromTransfer (mimoTransfer A g) τ N` for any self-adjoint `A`. -/
theorem posSemidef_mimoMassMatrixFromTransfer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (τ : ℝ) (N : ℕ) {K : ℕ} (g : Fin K → H) :
    (mimoMassMatrixFromTransfer (mimoTransfer A g) τ N).PosSemidef := by
  rw [← quasimatrixInner_mimoSnapshots_eq_mimoMassMatrixFromTransfer hA τ N g]
  exact ReducedOrder.posSemidef_quasimatrixInner_self _

/-- Positive definiteness of the exact MIMO mass matrix is equivalent to linear independence of
the MIMO wave snapshots. -/
theorem posDef_mimoMassMatrixFromTransfer_iff_linearIndependent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    (τ : ℝ) (N : ℕ) {K : ℕ} (g : Fin K → H) :
    (mimoMassMatrixFromTransfer (mimoTransfer A g) τ N).PosDef ↔
      LinearIndependent ℝ (mimoSnapshots A τ N g) := by
  rw [← quasimatrixInner_mimoSnapshots_eq_mimoMassMatrixFromTransfer hA τ N g]
  exact (ReducedOrder.linearIndependent_iff_posDef_quasimatrixInner).symm

/-- **Diagonal block specialization**: for a fixed source `j : Fin K`, the `(toLex (k, j),
toLex (l, j))` entry of the lifted MIMO mass matrix depends solely on the monostatic data
`F_siso j`. -/
theorem mimoMassMatrixFromTransfer_lifted_diag_block {d K : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (g : Fin K → L2Omega Ω) (F_siso : Fin K → ℝ → ℝ)
    (u_approx : Fin K → ℝ → L2Omega Ω) (q_approx : EuclideanSpace ℝ (Fin d) → ℝ)
    (τ : ℝ) (N : ℕ) (k l : Fin (N + 1)) (j : Fin K) :
    mimoMassMatrixFromTransfer (liftedMimoTransfer Ω g F_siso u_approx q_approx) τ N
        (toLex (k, j)) (toLex (l, j)) =
      (1 / 2 : ℝ) *
        (F_siso j (((k.1 : ℝ) - (l.1 : ℝ)) * τ) +
         F_siso j (((k.1 : ℝ) + (l.1 : ℝ)) * τ)) := by
  simp [mimoMassMatrixFromTransfer_apply, mimoMassBlock_apply]

/-- Non-symmetry obstruction witness: when an approximate transfer matrix `F` fails reciprocity
`F t i j ≠ F t j i`, `mimoMassMatrixFromTransfer F τ N` need not be symmetric (or PSD). -/
theorem exists_not_isSymm_mimoMassMatrixFromTransfer :
    ∃ (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (τ : ℝ) (N : ℕ),
      ¬ (mimoMassMatrixFromTransfer F τ N).IsSymm ∧
      ¬ (mimoMassMatrixFromTransfer F τ N).PosSemidef := by
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![1, 1; 0, 1]
  refine ⟨F, 1, 0, ?_, ?_⟩
  · intro hsymm
    have h01 := congrFun (congrFun hsymm.eq (toLex (0, 0))) (toLex (0, 1))
    simp [Matrix.transpose_apply, F] at h01
  · intro hpsd
    have h01 := congrFun (congrFun hpsd.isHermitian.eq (toLex (0, 0))) (toLex (0, 1))
    simp [Matrix.conjTranspose_apply, F] at h01

/-- Symmetry-preserving non-PSD obstruction witness: even a symmetric time-even transfer matrix
can produce a symmetric mass matrix that fails positive semidefiniteness. -/
theorem exists_isSymm_not_posSemidef_mimoMassMatrixFromTransfer :
    ∃ (F : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (τ : ℝ) (N : ℕ),
      (mimoMassMatrixFromTransfer F τ N).IsSymm ∧
      ¬ (mimoMassMatrixFromTransfer F τ N).PosSemidef := by
  let F : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ !![-1]
  refine ⟨F, 1, 0, ?_, ?_⟩
  · exact isSymm_mimoMassMatrixFromTransfer F (fun _ ↦ by ext i j; fin_cases i; fin_cases j; rfl)
      (fun _ ↦ rfl) 1 0
  · intro hpsd
    have hd := hpsd.diag_nonneg (i := toLex (0, 0))
    simp [F] at hd
    linarith

/-- Concrete PDE lifted-MIMO obstruction witness on $L^2(\Omega)$: even with exact monostatic
diagonal data `F_siso` and time-even approximate internal fields `u_approx`, the lifted MIMO mass
matrix on `K = 2`, `N = 1` can fail symmetry (and positive semidefiniteness). -/
theorem exists_not_isSymm_mimoMassMatrixFromTransfer_lifted :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 1))) (g : Fin 2 → L2Omega Ω)
      (F_siso : Fin 2 → ℝ → ℝ) (u_approx : Fin 2 → ℝ → L2Omega Ω)
      (q_approx : EuclideanSpace ℝ (Fin 1) → ℝ) (τ : ℝ),
      0 < τ ∧ (∀ i t, u_approx i (-t) = u_approx i t) ∧
      ¬ (mimoMassMatrixFromTransfer
          (liftedMimoTransfer Ω g F_siso u_approx q_approx) τ 1).IsSymm := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hμ_ne : volume (Ω : Set (EuclideanSpace ℝ (Fin 1))) ≠ ⊤ :=
    (MeasureTheory.measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).ne
  have hμ_pos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    Metric.measure_ball_pos volume 0 one_pos
  have hμ_univ_ne : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) Set.univ ≠ ⊤ := by
    simpa [Measure.restrict_apply_univ] using hμ_ne
  let g₀ : L2Omega Ω :=
    MeasureTheory.indicatorConstLp 2 MeasurableSet.univ hμ_univ_ne (1 : ℝ)
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    have hae : (g₀ : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
      rw [h0]; exact MeasureTheory.Lp.coeFn_zero ℝ 2 _
    have hconst : (g₀ : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [MeasureTheory.indicatorConstLp_coeFn (E := ℝ)] with x hx
      rw [hx, Set.indicator_of_mem (Set.mem_univ x)]
    have h10 : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))), (1 : ℝ) = 0 := by
      filter_upwards [hconst, hae] with x h1 h2
      rw [h1, Pi.zero_apply] at h2
      exact h2
    rw [ae_iff] at h10
    have hfull : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) Set.univ = 0 := by
      convert h10 using 2; ext x; simp
    rw [Measure.restrict_apply_univ] at hfull
    exact hμ_pos.ne' hfull
  have hg₀_norm_pos : 0 < ⟪g₀, g₀⟫_ℝ := real_inner_self_pos.2 hg₀_ne
  let g : Fin 2 → L2Omega Ω := ![g₀, 0]
  let F_siso : Fin 2 → ℝ → ℝ := sisoTransfer (neumannLaplacianNeg Ω) g
  let u_approx : Fin 2 → ℝ → L2Omega Ω := fun _ _ ↦ g₀
  let q_approx : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  let φ : ℝ → ℝ := fun r ↦ ⟪waveAntiDeriv (neumannLaplacianNeg Ω) g₀ r, g₀⟫_ℝ
  have hφ_deriv : ∀ r : ℝ,
      HasDerivAt φ ⟪waveSol (neumannLaplacianNeg Ω) g₀ r, g₀⟫_ℝ r := fun r ↦ by
    simpa using HasDerivAt.inner (𝕜 := ℝ)
      (hasDerivAt_waveAntiDeriv (neumannLaplacianNeg Ω) g₀ r) (hasDerivAt_const r g₀)
  have hφ_deriv_cont : Continuous (fun r ↦ ⟪waveSol (neumannLaplacianNeg Ω) g₀ r, g₀⟫_ℝ) :=
    (continuous_waveSol (neumannLaplacianNeg Ω) g₀).inner continuous_const
  have hφ_deriv_0 : 0 < ⟪waveSol (neumannLaplacianNeg Ω) g₀ 0, g₀⟫_ℝ := by
    rw [waveSol_zero (isSelfAdjoint_neumannLaplacianNeg Ω)]
    exact hg₀_norm_pos
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.1
    (hφ_deriv_cont.continuousAt (x := 0)) (⟪g₀, g₀⟫_ℝ / 2) (by linarith)
  let τ : ℝ := δ / 2
  have hτ_pos : 0 < τ := half_pos hδ_pos
  have hφ'_ge : ∀ r ∈ Set.Icc 0 τ,
      ⟪g₀, g₀⟫_ℝ / 2 ≤ ⟪waveSol (neumannLaplacianNeg Ω) g₀ r, g₀⟫_ℝ := by
    intro r hr
    have hr_dist : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      linarith [hr.2, show τ = δ / 2 from rfl]
    have hball := hδ_ball hr_dist
    rw [Real.dist_eq, waveSol_zero (isSelfAdjoint_neumannLaplacianNeg Ω), abs_sub_lt_iff] at hball
    linarith [hball.2]
  have hφ_ge : ∀ r ∈ Set.Icc 0 τ, (⟪g₀, g₀⟫_ℝ / 2) * r ≤ φ r := by
    intro r hr
    have hftc : φ r - φ 0 = ∫ u in (0 : ℝ)..r, ⟪waveSol (neumannLaplacianNeg Ω) g₀ u, g₀⟫_ℝ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hφ_deriv u)
        (hφ_deriv_cont.intervalIntegrable 0 r)).symm
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0, sub_zero] at hftc
    have hconst_int : ∫ _ in (0 : ℝ)..r, (⟪g₀, g₀⟫_ℝ / 2) = (⟪g₀, g₀⟫_ℝ / 2) * r := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    rw [hftc, ← hconst_int]
    exact intervalIntegral.integral_mono_on hr.1 intervalIntegrable_const
      (hφ_deriv_cont.intervalIntegrable 0 r) fun u hu ↦
        hφ'_ge u ⟨hu.1, hu.2.trans hr.2⟩
  have hφ_cont : Continuous φ :=
    ((continuous_iff_continuousAt.2 fun r ↦ (hφ_deriv r).continuousAt)).comp continuous_id
  have hI_pos : 0 < ∫ t in (0 : ℝ)..τ, φ (τ - t) := by
    have hlin : (∫ t in (0 : ℝ)..τ, (⟪g₀, g₀⟫_ℝ / 2) * (τ - t)) =
        (⟪g₀, g₀⟫_ℝ / 2) * (τ ^ 2 / 2) := by
      have hd : ∀ t ∈ Set.uIcc 0 τ,
          HasDerivAt (fun s : ℝ ↦ -(τ - s) ^ 2 / 2) (τ - t) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ τ - s) (-1) t := by
          simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add τ
        simpa using ((h1.pow 2).neg.div_const 2)
      have hi : ∫ t in (0 : ℝ)..τ, (τ - t) = τ ^ 2 / 2 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.sub continuous_id).intervalIntegrable 0 τ)]
        ring
      rw [intervalIntegral.integral_const_mul, hi]
    have hpos_rhs : 0 < (⟪g₀, g₀⟫_ℝ / 2) * (τ ^ 2 / 2) := by positivity
    have hmono : (∫ t in (0 : ℝ)..τ, (⟪g₀, g₀⟫_ℝ / 2) * (τ - t)) ≤
        ∫ t in (0 : ℝ)..τ, φ (τ - t) :=
      intervalIntegral.integral_mono_on hτ_pos.le
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 τ)
        ((hφ_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 τ) fun t ht ↦
          hφ_ge (τ - t) ⟨sub_nonneg.2 ht.2, sub_le_self τ ht.1⟩
    linarith
  have hq_mem : MemLp q_approx ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
    memLp_top_const (1 : ℝ)
  have hmul1 : potentialMulOp Ω q_approx g₀ = g₀ := by
    apply MeasureTheory.Lp.ext
    filter_upwards [coeFn_potentialMulOp hq_mem g₀] with x hx
    rw [hx, one_mul]
  have hL01 : ∀ s : ℝ, liftedMimoTransfer Ω g F_siso u_approx q_approx s 0 1 = 0 := by
    intro s
    rw [liftedMimoTransfer_apply_offDiag _ _ _ _ _ _ (by decide)]
    have hm : mimoTransfer (neumannLaplacianNeg Ω) g s 0 1 = 0 := by
      simp [mimoTransfer_apply, g, waveSol_def]
    have hl : mimoLippmannSchwingerIntegral Ω g u_approx q_approx 0 1 s = 0 := by
      rw [mimoLippmannSchwingerIntegral_eq_inner_potentialMulOp g u_approx hq_mem 0 1 s]
      have hw0 : ∀ t : ℝ, waveAntiDeriv (neumannLaplacianNeg Ω) (g 1) (s - t) = 0 := fun t ↦ by
        simp [g, waveAntiDeriv_def, waveSol_def]
      simp [hw0]
    rw [hm, hl, sub_zero]
  have hL10_pos : liftedMimoTransfer Ω g F_siso u_approx q_approx τ 1 0 < 0 := by
    rw [liftedMimoTransfer_apply_offDiag _ _ _ _ _ _ (by decide)]
    have hm : mimoTransfer (neumannLaplacianNeg Ω) g τ 1 0 = 0 := by
      simp [mimoTransfer_apply, g]
    have hl : mimoLippmannSchwingerIntegral Ω g u_approx q_approx 1 0 τ =
        ∫ t in (0 : ℝ)..τ, φ (τ - t) := by
      rw [mimoLippmannSchwingerIntegral_eq_inner_potentialMulOp g u_approx hq_mem 1 0 τ]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      change ⟪waveAntiDeriv (neumannLaplacianNeg Ω) g₀ (τ - t), potentialMulOp Ω q_approx g₀⟫_ℝ =
        φ (τ - t)
      rw [hmul1]
    rw [hm, hl, zero_sub]
    linarith
  have hL10_neg : liftedMimoTransfer Ω g F_siso u_approx q_approx (-τ) 1 0 =
      liftedMimoTransfer Ω g F_siso u_approx q_approx τ 1 0 := by
    rw [liftedMimoTransfer_apply_offDiag _ _ _ _ _ _ (by decide),
      liftedMimoTransfer_apply_offDiag _ _ _ _ _ _ (by decide),
      mimoTransfer_neg,
      mimoLippmannSchwingerIntegral_neg Ω g u_approx q_approx 1 0 (fun _ ↦ rfl) τ]
  refine ⟨Ω, g, F_siso, u_approx, q_approx, τ, hτ_pos, fun _ _ ↦ rfl, fun hsymm ↦ ?_⟩
  have h_eq := congrFun (congrFun hsymm.eq (toLex ((0 : Fin 2), (0 : Fin 2))))
    (toLex ((1 : Fin 2), (1 : Fin 2)))
  simp only [Matrix.transpose_apply, mimoMassMatrixFromTransfer_apply, mimoMassBlock_apply,
    ofLex_toLex, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ, Nat.cast_zero, Nat.cast_one]
    at h_eq
  have harg1 : ((1 : ℝ) - (0 : ℝ)) * τ = τ := by ring
  have harg2 : ((1 : ℝ) + (0 : ℝ)) * τ = τ := by ring
  have harg3 : ((0 : ℝ) - (1 : ℝ)) * τ = -τ := by ring
  have harg4 : ((0 : ℝ) + (1 : ℝ)) * τ = τ := by ring
  rw [harg1, harg2, harg3, harg4, hL01 (-τ), hL01 τ] at h_eq
  linarith

end MimoMassMatrix

/-! ### 3. Step 2.3: Symmetrization, Eigenvalue Thresholding, and Geometric-Mean Threshold -/

section Regularization

section SymmPart

variable {ι : Type*}

/-- Symmetric part $\frac{1}{2}(M + M^{\mathsf{T}})$ of a square real matrix `M`. -/
def symmPart (M : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 / 2 : ℝ) • (M + Mᵀ)

/-- Definitional unfolding of `symmPart`. -/
theorem symmPart_def (M : Matrix ι ι ℝ) : symmPart M = (1 / 2 : ℝ) • (M + Mᵀ) := rfl

/-- Entrywise evaluation of `symmPart`. -/
@[simp, grind =]
theorem symmPart_apply (M : Matrix ι ι ℝ) (i j : ι) :
    symmPart M i j = (1 / 2 : ℝ) * (M i j + M j i) := by
  simp [symmPart_def]

/-- `symmPart M` is always symmetric. -/
theorem isSymm_symmPart (M : Matrix ι ι ℝ) : (symmPart M).IsSymm := by
  ext i j; simp [add_comm]

/-- `symmPart M` is always Hermitian over `ℝ`. -/
theorem isHermitian_symmPart (M : Matrix ι ι ℝ) : (symmPart M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_symmPart M

/-- A symmetric matrix equals its symmetric part. -/
@[simp]
theorem symmPart_eq_self_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm) : symmPart M = M := by
  ext i j; simp [hM.apply i j]; ring

/-- `symmPart M = M` if and only if `M` is symmetric. -/
theorem symmPart_eq_self_iff {M : Matrix ι ι ℝ} : symmPart M = M ↔ M.IsSymm :=
  ⟨fun h ↦ h ▸ isSymm_symmPart M, symmPart_eq_self_of_isSymm⟩

/-- Transposition leaves `symmPart M` invariant. -/
@[simp]
theorem symmPart_transpose (M : Matrix ι ι ℝ) : symmPart Mᵀ = symmPart M := by
  ext i j; simp [add_comm]

/-- Idempotence of `symmPart`. -/
@[simp]
theorem symmPart_idempotent (M : Matrix ι ι ℝ) : symmPart (symmPart M) = symmPart M :=
  symmPart_eq_self_of_isSymm (isSymm_symmPart M)

/-- Hermiticity of the shifted symmetric part `symmPart M - ε₀ • 1`. -/
theorem isHermitian_symmPart_sub_smul [DecidableEq ι] (M : Matrix ι ι ℝ) (ε₀ : ℝ) :
    (symmPart M - ε₀ • (1 : Matrix ι ι ℝ)).IsHermitian :=
  (isHermitian_symmPart M).sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all ε₀))

end SymmPart

section EigenvalueThresholding
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral regularization of `M` by symmetrization and eigenvalue thresholding at `ε₀`:
each eigenvalue $\lambda$ of `symmPart M` is replaced by $\max(\lambda, \varepsilon_0)$. -/
def regularizeMassMatrix (M : Matrix ι ι ℝ) (ε₀ : ℝ) : Matrix ι ι ℝ :=
  (isHermitian_symmPart M).cfc (fun lam : ℝ ↦ max lam ε₀)

/-- Definitional unfolding of `regularizeMassMatrix`. -/
theorem regularizeMassMatrix_def (M : Matrix ι ι ℝ) (ε₀ : ℝ) :
    regularizeMassMatrix M ε₀ = (isHermitian_symmPart M).cfc (fun lam : ℝ ↦ max lam ε₀) := rfl

/-- Characterization of `regularizeMassMatrix` via the generic continuous functional calculus
`cfc`. -/
theorem regularizeMassMatrix_eq_cfc (M : Matrix ι ι ℝ) (ε₀ : ℝ) :
    regularizeMassMatrix M ε₀ = cfc (fun lam : ℝ ↦ max lam ε₀) (symmPart M) :=
  ((isHermitian_symmPart M).cfc_eq (fun lam : ℝ ↦ max lam ε₀)).symm

/-- **Spectral bridge to Higham's PSD projection**: thresholding the eigenvalues of `symmPart M`
at `ε₀` coincides with shifting by `ε₀ • 1` plus `(symmPart M - ε₀ • 1)_+`. -/
theorem regularizeMassMatrix_eq_smul_one_add_posSemidefPart (M : Matrix ι ι ℝ) (ε₀ : ℝ) :
    regularizeMassMatrix M ε₀ =
      ε₀ • (1 : Matrix ι ι ℝ) + (isHermitian_symmPart_sub_smul M ε₀).posSemidefPart := by
  set hS := isHermitian_symmPart M
  set hSub := isHermitian_symmPart_sub_smul M ε₀
  let b := hS.eigenvectorBasis
  refine Matrix.toEuclideanLin.injective (b.toBasis.ext fun k ↦ ?_)
  have heigS : Matrix.toEuclideanLin (symmPart M) (b k) = hS.eigenvalues k • b k := by
    apply PiLp.ext; intro i
    have hmul := congrFun (hS.mulVec_eigenvectorBasis k) i
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hmul
  have hone : Matrix.toEuclideanLin (1 : Matrix ι ι ℝ) (b k) = b k := by
    apply PiLp.ext; intro i; simp [Matrix.toEuclideanLin]
  have heigSub : Matrix.toEuclideanLin (symmPart M - ε₀ • (1 : Matrix ι ι ℝ)) (b k) =
      (hS.eigenvalues k - ε₀) • b k := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, heigS, hone, sub_smul]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [regularizeMassMatrix_eq_cfc,
    hS.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun lam : ℝ ↦ max lam ε₀) heigS,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hone,
    hSub.toEuclideanLin_posSemidefPart_apply_of_apply_eq_smul heigSub, ← add_smul]
  congr 1
  change max (hS.eigenvalues k) ε₀ = ε₀ + max (hS.eigenvalues k - ε₀) 0
  rcases le_total (hS.eigenvalues k) ε₀ with hle | hge
  · rw [max_eq_right hle, max_eq_right (sub_nonpos.2 hle), add_zero]
  · rw [max_eq_left hge, max_eq_left (sub_nonneg.2 hge)]; ring

/-- `regularizeMassMatrix M ε₀` is Hermitian. -/
theorem isHermitian_regularizeMassMatrix (M : Matrix ι ι ℝ) (ε₀ : ℝ) :
    (regularizeMassMatrix M ε₀).IsHermitian := by
  rw [regularizeMassMatrix_eq_smul_one_add_posSemidefPart]
  exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all ε₀)).add
    (isHermitian_symmPart_sub_smul M ε₀).isHermitian_posSemidefPart

/-- `regularizeMassMatrix M ε₀` is symmetric. -/
theorem isSymm_regularizeMassMatrix (M : Matrix ι ι ℝ) (ε₀ : ℝ) :
    (regularizeMassMatrix M ε₀).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (isHermitian_regularizeMassMatrix M ε₀).eq

/-- `regularizeMassMatrix M ε₀ - ε₀ • 1` is positive semidefinite for every real matrix `M` and
threshold `ε₀`. -/
theorem posSemidef_regularizeMassMatrix_sub_smul (M : Matrix ι ι ℝ) (ε₀ : ℝ) :
    (regularizeMassMatrix M ε₀ - ε₀ • (1 : Matrix ι ι ℝ)).PosSemidef := by
  rw [regularizeMassMatrix_eq_smul_one_add_posSemidefPart, add_sub_cancel_left]
  exact (isHermitian_symmPart_sub_smul M ε₀).posSemidef_posSemidefPart

/-- For any positive threshold `ε₀ > 0`, `regularizeMassMatrix M ε₀` is strictly positive definite
for every real matrix `M`. -/
theorem posDef_regularizeMassMatrix (M : Matrix ι ι ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    (regularizeMassMatrix M ε₀).PosDef := by
  rw [regularizeMassMatrix_eq_smul_one_add_posSemidefPart]
  exact (Matrix.PosDef.one.smul hε₀).add_posSemidef
    (isHermitian_symmPart_sub_smul M ε₀).posSemidef_posSemidefPart

/-- Action of `regularizeMassMatrix M ε₀` on eigenvectors of `symmPart M`. -/
theorem toEuclideanLin_regularizeMassMatrix_of_eigenvector (M : Matrix ι ι ℝ) (ε₀ : ℝ) {μ : ℝ}
    {v : EuclideanSpace ℝ ι} (hv : Matrix.toEuclideanLin (symmPart M) v = μ • v) :
    Matrix.toEuclideanLin (regularizeMassMatrix M ε₀) v = max μ ε₀ • v := by
  rw [regularizeMassMatrix_eq_cfc]
  exact (isHermitian_symmPart M).toEuclideanLin_cfc_apply_of_apply_eq_smul
    (fun lam : ℝ ↦ max lam ε₀) hv

/-- Characterization of matrices fixed by `regularizeMassMatrix · ε₀`: `M` is fixed iff `M` is
symmetric and `M - ε₀ • 1` is positive semidefinite. -/
theorem regularizeMassMatrix_eq_self_of_isSymm_posSemidef_sub (M : Matrix ι ι ℝ) (ε₀ : ℝ) :
    M.IsSymm ∧ (M - ε₀ • (1 : Matrix ι ι ℝ)).PosSemidef ↔ regularizeMassMatrix M ε₀ = M := by
  refine ⟨fun ⟨hSymm, hPos⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · have hS : symmPart M = M := symmPart_eq_self_of_isSymm hSymm
    have hpsd : (isHermitian_symmPart_sub_smul M ε₀).posSemidefPart =
        symmPart M - ε₀ • (1 : Matrix ι ι ℝ) :=
      (isHermitian_symmPart_sub_smul M ε₀).posSemidefPart_eq_self_iff.2 (hS.symm ▸ hPos)
    rw [regularizeMassMatrix_eq_smul_one_add_posSemidefPart, hpsd, hS]
    abel
  · refine ⟨hEq ▸ isSymm_regularizeMassMatrix M ε₀, ?_⟩
    rw [← hEq]
    exact posSemidef_regularizeMassMatrix_sub_smul M ε₀

/-- **Frobenius nearest-`≥ ε₀ • 1` optimality**: among all matrices `X` satisfying
`(X - ε₀ • 1).PosSemidef`, `regularizeMassMatrix M ε₀` minimizes `‖symmPart M - X‖_F`. -/
theorem frobenius_norm_sub_regularizeMassMatrix_le (M : Matrix ι ι ℝ) (ε₀ : ℝ)
    {X : Matrix ι ι ℝ} (hX : (X - ε₀ • (1 : Matrix ι ι ℝ)).PosSemidef) :
    ‖symmPart M - regularizeMassMatrix M ε₀‖ ≤ ‖symmPart M - X‖ := by
  have h1 : symmPart M - regularizeMassMatrix M ε₀ =
      (symmPart M - ε₀ • (1 : Matrix ι ι ℝ)) -
        (isHermitian_symmPart_sub_smul M ε₀).posSemidefPart := by
    rw [regularizeMassMatrix_eq_smul_one_add_posSemidefPart]; abel
  have h2 : symmPart M - X =
      (symmPart M - ε₀ • (1 : Matrix ι ι ℝ)) - (X - ε₀ • (1 : Matrix ι ι ℝ)) := by abel
  rw [h1, h2]
  exact (isHermitian_symmPart_sub_smul M ε₀).frobenius_norm_sub_posSemidefPart_le hX

/-- **Uniqueness of Frobenius nearest-`≥ ε₀ • 1` projection**: equality holds in
`frobenius_norm_sub_regularizeMassMatrix_le` if and only if `X = regularizeMassMatrix M ε₀`. -/
theorem frobenius_norm_sub_regularizeMassMatrix_eq_iff (M : Matrix ι ι ℝ) (ε₀ : ℝ)
    {X : Matrix ι ι ℝ} (hX : (X - ε₀ • (1 : Matrix ι ι ℝ)).PosSemidef) :
    ‖symmPart M - X‖ = ‖symmPart M - regularizeMassMatrix M ε₀‖ ↔
      X = regularizeMassMatrix M ε₀ := by
  have h1 : symmPart M - regularizeMassMatrix M ε₀ =
      (symmPart M - ε₀ • (1 : Matrix ι ι ℝ)) -
        (isHermitian_symmPart_sub_smul M ε₀).posSemidefPart := by
    rw [regularizeMassMatrix_eq_smul_one_add_posSemidefPart]; abel
  have h2 : symmPart M - X =
      (symmPart M - ε₀ • (1 : Matrix ι ι ℝ)) - (X - ε₀ • (1 : Matrix ι ι ℝ)) := by abel
  rw [h1, h2, (isHermitian_symmPart_sub_smul M ε₀).frobenius_norm_sub_posSemidefPart_eq_iff hX,
    regularizeMassMatrix_eq_smul_one_add_posSemidefPart]
  exact sub_eq_iff_eq_add'

/-- Frobenius optimality relative to the possibly non-symmetric input matrix `M`: among all `X`
satisfying `(X - ε₀ • 1).PosSemidef`, `regularizeMassMatrix M ε₀` also minimizes `‖M - X‖_F`. -/
theorem frobenius_norm_orig_sub_regularizeMassMatrix_le (M : Matrix ι ι ℝ) (ε₀ : ℝ)
    {X : Matrix ι ι ℝ} (hX : (X - ε₀ • (1 : Matrix ι ι ℝ)).PosSemidef) :
    ‖M - regularizeMassMatrix M ε₀‖ ≤ ‖M - X‖ := by
  have h_orth : ∀ {Y : Matrix ι ι ℝ}, Y.IsSymm →
      ‖M - Y‖ ^ 2 = ‖M - symmPart M‖ ^ 2 + ‖symmPart M - Y‖ ^ 2 := by
    intro Y hY
    have hsplit : M - Y = (M - symmPart M) + (symmPart M - Y) := by abel
    have hinner : ⟪M - symmPart M, symmPart M - Y⟫_ℝ = 0 := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul]
      have hsym : (∑ i : ι, ∑ j : ι, (M - symmPart M) i j * (symmPart M - Y) i j) =
          -(∑ i : ι, ∑ j : ι, (M - symmPart M) i j * (symmPart M - Y) i j) := by
        calc (∑ i : ι, ∑ j : ι, (M - symmPart M) i j * (symmPart M - Y) i j)
            = ∑ j : ι, ∑ i : ι, (M - symmPart M) i j * (symmPart M - Y) i j := Finset.sum_comm
          _ = ∑ j : ι, ∑ i : ι, -((M - symmPart M) j i * (symmPart M - Y) j i) := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              have h1 : (M - symmPart M) i j = -(M - symmPart M) j i := by
                simp only [Matrix.sub_apply, symmPart_apply]; ring
              have h2 : (symmPart M - Y) i j = (symmPart M - Y) j i := by
                simp only [Matrix.sub_apply, (isSymm_symmPart M).apply i j, hY.apply i j]
              rw [h1, h2]; ring
          _ = -(∑ i : ι, ∑ j : ι, (M - symmPart M) i j * (symmPart M - Y) i j) := by
              simp [Finset.sum_neg_distrib]
      linarith
    rw [hsplit, norm_add_sq_real, hinner, mul_zero, add_zero]
  have hX_symm : X.IsSymm := by
    have hH : X.IsHermitian := by
      have hadd := hX.isHermitian.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all ε₀))
      simpa only [sub_add_cancel] using hadd
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hH.eq
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h_orth (isSymm_regularizeMassMatrix M ε₀), h_orth hX_symm]
  have hle := frobenius_norm_sub_regularizeMassMatrix_le M ε₀ hX
  have hsq : ‖symmPart M - regularizeMassMatrix M ε₀‖ ^ 2 ≤ ‖symmPart M - X‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (symmPart M - regularizeMassMatrix M ε₀)]) hle
  linarith

end EigenvalueThresholding

section DoublePrecisionThreshold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Set of strictly positive eigenvalues of `symmPart M`. -/
def posEigenvalueSet (M : Matrix ι ι ℝ) : Set ℝ :=
  {lam ∈ Set.range (isHermitian_symmPart M).eigenvalues | 0 < lam}

/-- Definitional unfolding of `posEigenvalueSet`. -/
theorem posEigenvalueSet_def (M : Matrix ι ι ℝ) :
    posEigenvalueSet M = {lam ∈ Set.range (isHermitian_symmPart M).eigenvalues | 0 < lam} := rfl

/-- `posEigenvalueSet M` is finite. -/
theorem finite_posEigenvalueSet (M : Matrix ι ι ℝ) : (posEigenvalueSet M).Finite :=
  (Set.finite_range _).subset (fun _ h ↦ h.1)

/-- Minimum positive eigenvalue $\lambda^+_{\min}$ of `symmPart M` (totalized to `0` if empty). -/
def minPosEigenvalue (M : Matrix ι ι ℝ) : ℝ := sInf (posEigenvalueSet M)

/-- Definitional unfolding of `minPosEigenvalue`. -/
theorem minPosEigenvalue_def (M : Matrix ι ι ℝ) :
    minPosEigenvalue M = sInf (posEigenvalueSet M) := rfl

/-- Maximum positive eigenvalue $\lambda^+_{\max}$ of `symmPart M` (totalized to `0` if empty). -/
def maxPosEigenvalue (M : Matrix ι ι ℝ) : ℝ := sSup (posEigenvalueSet M)

/-- Definitional unfolding of `maxPosEigenvalue`. -/
theorem maxPosEigenvalue_def (M : Matrix ι ι ℝ) :
    maxPosEigenvalue M = sSup (posEigenvalueSet M) := rfl

/-- Double-precision geometric-mean regularization threshold
$\varepsilon_0 = \sqrt{10^{-12} \lambda^+_{\max} \lambda^+_{\min}}$. -/
def doublePrecisionThreshold (M : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt ((10 : ℝ) ^ (-12 : ℤ) * maxPosEigenvalue M * minPosEigenvalue M)

/-- Definitional unfolding of `doublePrecisionThreshold`. -/
theorem doublePrecisionThreshold_def (M : Matrix ι ι ℝ) :
    doublePrecisionThreshold M =
      Real.sqrt ((10 : ℝ) ^ (-12 : ℤ) * maxPosEigenvalue M * minPosEigenvalue M) := rfl

/-- When `symmPart M` has at least one positive eigenvalue, `minPosEigenvalue M` belongs to
`posEigenvalueSet M`. -/
theorem minPosEigenvalue_mem {M : Matrix ι ι ℝ} (hpos : (posEigenvalueSet M).Nonempty) :
    minPosEigenvalue M ∈ posEigenvalueSet M :=
  hpos.csInf_mem (finite_posEigenvalueSet M)

/-- When `symmPart M` has at least one positive eigenvalue, `maxPosEigenvalue M` belongs to
`posEigenvalueSet M`. -/
theorem maxPosEigenvalue_mem {M : Matrix ι ι ℝ} (hpos : (posEigenvalueSet M).Nonempty) :
    maxPosEigenvalue M ∈ posEigenvalueSet M :=
  hpos.csSup_mem (finite_posEigenvalueSet M)

/-- Strict positivity of `minPosEigenvalue M` when `posEigenvalueSet M` is nonempty. -/
theorem minPosEigenvalue_pos {M : Matrix ι ι ℝ} (hpos : (posEigenvalueSet M).Nonempty) :
    0 < minPosEigenvalue M :=
  (minPosEigenvalue_mem hpos).2

/-- Strict positivity of `maxPosEigenvalue M` when `posEigenvalueSet M` is nonempty. -/
theorem maxPosEigenvalue_pos {M : Matrix ι ι ℝ} (hpos : (posEigenvalueSet M).Nonempty) :
    0 < maxPosEigenvalue M :=
  (maxPosEigenvalue_mem hpos).2

/-- Ordering `minPosEigenvalue M ≤ maxPosEigenvalue M` when `posEigenvalueSet M` is nonempty. -/
theorem minPosEigenvalue_le_maxPosEigenvalue {M : Matrix ι ι ℝ}
    (hpos : (posEigenvalueSet M).Nonempty) :
    minPosEigenvalue M ≤ maxPosEigenvalue M :=
  csInf_le (finite_posEigenvalueSet M).bddBelow (maxPosEigenvalue_mem hpos)

/-- Strict positivity of `doublePrecisionThreshold M` when `posEigenvalueSet M` is nonempty. -/
theorem doublePrecisionThreshold_pos {M : Matrix ι ι ℝ}
    (hpos : (posEigenvalueSet M).Nonempty) :
    0 < doublePrecisionThreshold M := by
  rw [doublePrecisionThreshold_def]
  have h1 : 0 < maxPosEigenvalue M := maxPosEigenvalue_pos hpos
  have h2 : 0 < minPosEigenvalue M := minPosEigenvalue_pos hpos
  exact Real.sqrt_pos.2 (by positivity)

/-- Regularizing with `doublePrecisionThreshold M` always yields a positive definite matrix
whenever `symmPart M` has at least one positive eigenvalue. -/
theorem posDef_regularizeMassMatrix_doublePrecisionThreshold {M : Matrix ι ι ℝ}
    (hpos : (posEigenvalueSet M).Nonempty) :
    (regularizeMassMatrix M (doublePrecisionThreshold M)).PosDef :=
  posDef_regularizeMassMatrix M (doublePrecisionThreshold_pos hpos)

/-- Geometric-mean identity expressing `doublePrecisionThreshold M` as the geometric mean of
`minPosEigenvalue M` and `10 ^ (-12) * maxPosEigenvalue M`. -/
theorem doublePrecisionThreshold_eq_geom_mean (M : Matrix ι ι ℝ) :
    doublePrecisionThreshold M =
      Real.sqrt (minPosEigenvalue M * ((10 : ℝ) ^ (-12 : ℤ) * maxPosEigenvalue M)) := by
  rw [doublePrecisionThreshold_def]; congr 1; ring

/-- When the condition-number threshold `10 ^ (-12) * maxPosEigenvalue M < minPosEigenvalue M`
holds, `doublePrecisionThreshold M` lies strictly below `minPosEigenvalue M`. -/
theorem doublePrecisionThreshold_lt_minPosEigenvalue {M : Matrix ι ι ℝ}
    (hpos : (posEigenvalueSet M).Nonempty)
    (hcond : (10 : ℝ) ^ (-12 : ℤ) * maxPosEigenvalue M < minPosEigenvalue M) :
    doublePrecisionThreshold M < minPosEigenvalue M := by
  have hmin : 0 < minPosEigenvalue M := minPosEigenvalue_pos hpos
  rw [doublePrecisionThreshold_eq_geom_mean, Real.sqrt_lt' hmin]
  exact (mul_lt_mul_of_pos_left hcond hmin).trans_eq (sq _).symm

/-- When `M` is already symmetric positive definite and well-conditioned enough that
`10 ^ (-12) * maxPosEigenvalue M ≤ minPosEigenvalue M`, regularization with
`doublePrecisionThreshold M` leaves `M` unchanged. -/
theorem regularizeMassMatrix_doublePrecisionThreshold_eq_self {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (hcond : (10 : ℝ) ^ (-12 : ℤ) * maxPosEigenvalue M ≤ minPosEigenvalue M) :
    regularizeMassMatrix M (doublePrecisionThreshold M) = M := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · exact Subsingleton.elim _ _
  · obtain ⟨i₀⟩ := hne
    have hSymm : M.IsSymm := by
      rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hM.isHermitian.eq
    have hS : symmPart M = M := symmPart_eq_self_of_isSymm hSymm
    have hS_pd : (symmPart M).PosDef := hS.symm ▸ hM
    have hpos : (posEigenvalueSet M).Nonempty :=
      ⟨(isHermitian_symmPart M).eigenvalues i₀, ⟨i₀, rfl⟩, hS_pd.eigenvalues_pos i₀⟩
    have hmin : 0 < minPosEigenvalue M := minPosEigenvalue_pos hpos
    have hthr_le : doublePrecisionThreshold M ≤ minPosEigenvalue M := by
      rw [doublePrecisionThreshold_eq_geom_mean, Real.sqrt_le_iff]
      exact ⟨hmin.le, (mul_le_mul_of_nonneg_left hcond hmin.le).trans_eq (sq _).symm⟩
    rw [regularizeMassMatrix_eq_cfc, hS]
    have hcongr : cfc (fun lam : ℝ ↦ max lam (doublePrecisionThreshold M)) M =
        cfc (fun lam : ℝ ↦ lam) M := by
      refine cfc_congr fun lam hlam ↦ ?_
      rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hlam
      obtain ⟨i, rfl⟩ := hlam
      have hi_mem : (isHermitian_symmPart M).eigenvalues i ∈ posEigenvalueSet M :=
        ⟨⟨i, rfl⟩, hS_pd.eigenvalues_pos i⟩
      have hi_eq : (isHermitian_symmPart M).eigenvalues i = hM.isHermitian.eigenvalues i := by
        simp [Matrix.IsHermitian.eigenvalues_eq, hS]
      have hge : doublePrecisionThreshold M ≤ hM.isHermitian.eigenvalues i :=
        hthr_le.trans (hi_eq ▸ csInf_le (finite_posEigenvalueSet M).bddBelow hi_mem)
      exact max_eq_left hge
    rw [hcongr, cfc_id' ℝ M hM.isHermitian.isSelfAdjoint]

/-- Concrete `Fin 2` non-vacuity witness for `symmPart`, `regularizeMassMatrix`, and
`doublePrecisionThreshold`: for `M = !![2, 1; -1, -1]`, its symmetric part is `diag(2, -1)`,
its positive eigenvalue set is `{2}`, `doublePrecisionThreshold M = 2 * 10 ^ (-6)`, and
`regularizeMassMatrix M ε₀ = diag(2, ε₀)` is strictly positive definite for any `0 < ε₀ ≤ 2`. -/
theorem exists_indefinite_regularizeMassMatrix_witness_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ M.IsSymm ∧
      symmPart M = Matrix.diagonal ![2, -1] ∧
      (posEigenvalueSet M).Nonempty ∧
      minPosEigenvalue M = 2 ∧
      maxPosEigenvalue M = 2 ∧
      doublePrecisionThreshold M = 2 * (10 : ℝ) ^ (-6 : ℤ) ∧
      (regularizeMassMatrix M (doublePrecisionThreshold M)).PosDef ∧
      regularizeMassMatrix M (doublePrecisionThreshold M) ≠ symmPart M := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; -1, -1]
  have hnot_symm : ¬ M.IsSymm := by
    intro h
    have h01 := congrFun (congrFun h.eq 0) 1
    simp [M] at h01
    norm_num at h01
  have hsymm : symmPart M = Matrix.diagonal ![2, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [symmPart_apply, M] <;> norm_num
  have hspec : Set.range (isHermitian_symmPart M).eigenvalues = {2, -1} := by
    rw [← (isHermitian_symmPart M).spectrum_real_eq_range_eigenvalues, hsymm, spectrum_diagonal]
    ext x; simp; tauto
  have hpos_set : posEigenvalueSet M = {2} := by
    rw [posEigenvalueSet_def, hspec]
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hx⟩
      · rfl
      · norm_num at hx
    · rintro rfl
      exact ⟨Or.inl rfl, by norm_num⟩
  have hpos : (posEigenvalueSet M).Nonempty := ⟨2, by rw [hpos_set]; rfl⟩
  have hmin : minPosEigenvalue M = 2 := by rw [minPosEigenvalue_def, hpos_set, csInf_singleton]
  have hmax : maxPosEigenvalue M = 2 := by rw [maxPosEigenvalue_def, hpos_set, csSup_singleton]
  have hthr : doublePrecisionThreshold M = 2 * (10 : ℝ) ^ (-6 : ℤ) := by
    rw [doublePrecisionThreshold_def, hmin, hmax]
    have h1 : (10 : ℝ) ^ (-12 : ℤ) * 2 * 2 = (2 * (10 : ℝ) ^ (-6 : ℤ)) ^ 2 := by
      have hz : ((10 : ℝ) ^ (-6 : ℤ)) ^ 2 = (10 : ℝ) ^ (-12 : ℤ) := by
        rw [← zpow_natCast, ← zpow_mul]; norm_num
      linarith
    rw [h1, Real.sqrt_sq (by positivity)]
  have hpd := posDef_regularizeMassMatrix_doublePrecisionThreshold hpos
  have hne : regularizeMassMatrix M (doublePrecisionThreshold M) ≠ symmPart M := by
    intro heq
    have hpd_symm : (symmPart M).PosDef := heq ▸ hpd
    have h11 := hpd_symm.diag_pos (i := (1 : Fin 2))
    rw [hsymm] at h11
    simp at h11
    norm_num at h11
  exact ⟨M, hnot_symm, hsymm, hpos, hmin, hmax, hthr, hpd, hne⟩

end DoublePrecisionThreshold

end Regularization

end Papers.arxiv_2407_00822
