module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Rocio Diaz Martin, Le Gong,
   Javad Mashreghi, Ivan Medri, "Characterization of frames for source recovery from dynamical
   samples", arXiv:2401.15450, https://arxiv.org/abs/2401.15450. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15450.InfiniteTimeRecovery
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Analysis.Normed.Lp.Diagonal.Spectrum

/-!
# Diagonal Operator Example and Sharpness of Finite-Time Subspace Recovery

Infinite-dimensional diagonal operator example on $\ell^2(\mathbb{N}, \mathbb{C})$ showing that a
source restricted to a proper closed one-dimensional subspace $W = \mathbb{C} w \subsetneq
\ell^2(\mathbb{N}, \mathbb{C})$ cannot be recovered from any finite number $N$ of time samples even
when $\rho(A) < 1$ (`1 ∉ σ(A)`), $\{P_W (I - A^*)^{-1} g_j\}$ is a tight Hilbert frame for $W$, and
infinite-time stable recovery holds. This establishes the sharpness of
`isHilbertFrame_projectedResolvent_of_isStablyRecoverableFinite` (refuting its converse already for
$\dim W = 1$), contrasts finite-time and infinite-time subspace recovery, and resolves the source
erratum on $0 < \lambda_i < 1$ versus $\sup_i \lambda_i < 1$.

## Main declarations

- Real unit-interval diagonal operators (`Papers.arxiv_2401_15450`): `memℓp_unitIntervalDiagSeq`,
  `unitIntervalDiagSeq`, `realDiagCLM`, `isSelfAdjoint_realDiagCLM`, `isPositive_realDiagCLM`,
  `adjoint_realDiagCLM`, `norm_realDiagCLM_le_one`, `spectrum_realDiagCLM`,
  `mem_spectrum_realDiagCLM`.
- Spectrum counterexample and repaired resolvent (`Papers.arxiv_2401_15450`):
  `accumulatingEigenSeq`, `accumulatingEigenSeq_mem_Ioo`, `strictMono_accumulatingEigenSeq`,
  `injective_accumulatingEigenSeq`, `tendsto_accumulatingEigenSeq_one`,
  `one_mem_spectrum_realDiagCLM_accumulating`, `not_isUnit_one_sub_realDiagCLM_accumulating`,
  `not_isUnit_one_sub_adjoint_realDiagCLM_accumulating`,
  `exists_unitInterval_injective_one_mem_spectrum`, `norm_realDiagCLM_le_of_le`,
  `spectralRadius_realDiagCLM_lt_one`, `one_notMem_spectrum_realDiagCLM`,
  `inverse_one_sub_realDiagCLM_one_sub_apply`, `inverse_one_sub_adjoint_realDiagCLM_one_sub_apply`.
- Geometric source vector, one-dimensional subspace, and projected resolvent frame
  (`Papers.arxiv_2401_15450`): `memℓp_geomSourceSeq`, `geomSourceVec`, `norm_geomSourceVec_sq`,
  `geomSourceVec_ne_zero`, `geomSourceSubspace`, `instFiniteDimensionalGeomSourceSubspace`,
  `instCompleteSpaceGeomSourceSubspace`, `rank_geomSourceSubspace`, `geomSourceSubspace_ne_bot`,
  `bot_lt_geomSourceSubspace`, `geomSourceSubspace_ne_top`, `geomSourceSubspace_lt_top`,
  `diagSampleVec`, `diagSampleVec_apply_ne_zero`, `conj_diagSampleVec_apply`, `singleSensorSeq`,
  `hasSum_inner_singleSensorSeq_sq`, `isBesselFamily_singleSensorSeq`,
  `isTightFrame_singleSensorSeq_geomSourceSubspace`,
  `projectedResolvent_singleSensorSeq_diagSampleVec`,
  `isHilbertFrame_projectedResolvent_diagSampleVec`.
- Scaled Vandermonde matrix and impossibility of finite-time recovery (`Papers.arxiv_2401_15450`):
  `finSupportVec`, `finSupportVec_injective`, `diagVandermondeMatrix`,
  `inner_diagSampleVec_affineOrbit`, `inner_diagSampleVec_affineOrbit_finSupportVec`,
  `det_diagVandermondeMatrix`, `det_diagVandermondeMatrix_ne_zero`, `isUnit_diagVandermondeMatrix`,
  `existsUnique_coeff_zero_measurements`,
  `existsUnique_finSupport_initialState_finiteDataCLM_eq_zero`,
  `exists_initialState_finiteDataCLM_eq_zero`, `not_exists_recovery_map_diagonal`,
  `not_isStablyRecoverableFinite_diagonal`.
- Concrete harmonic eigenvalue sharpness witness (`Papers.arxiv_2401_15450`): `harmonicEigenSeq`,
  `harmonicEigenSeq_le_half`, `harmonicEigenSeq_mem_Ioo`, `strictAnti_harmonicEigenSeq`,
  `injective_harmonicEigenSeq`, `spectralRadius_realDiagCLM_harmonicEigenSeq_lt_one`,
  `one_notMem_spectrum_realDiagCLM_harmonicEigenSeq`,
  `isHilbertFrame_projectedResolvent_harmonicEigenSeq`,
  `isStablyRecoverableInfinite_harmonicEigenSeq`, `not_exists_recovery_map_harmonicEigenSeq`,
  `not_isStablyRecoverableFinite_harmonicEigenSeq`,
  `not_forall_isStablyRecoverableFinite_of_isHilbertFrame_projectedResolvent`,
  `exists_counterexample_converse_thm2`.

## Source correspondence

From `main.tex`:
- Lines 353–361 and 375–377 (`\label{thm2}` sharpness vs `\label{thmforsubspace}`):
  `exists_counterexample_converse_thm2`,
  `not_forall_isStablyRecoverableFinite_of_isHilbertFrame_projectedResolvent`,
  `not_isStablyRecoverableFinite_harmonicEigenSeq`,
  `isStablyRecoverableInfinite_harmonicEigenSeq`,
  `isHilbertFrame_projectedResolvent_harmonicEigenSeq`.
- Lines 1045–1066 (`\label{S:Example}`, `\eqref{E:def-w-in-l2}`, `\eqref{E:def-g-in-l2}`):
  `geomSourceVec`, `geomSourceSubspace`, `unitIntervalDiagSeq`, `realDiagCLM`, `diagSampleVec`,
  `singleSensorSeq`, `isHilbertFrame_projectedResolvent_diagSampleVec`.
- Lines 1067–1144 (`\eqref{E:sustem-1dim}`, `\eqref{E:def-x-inH}`): `finSupportVec`,
  `diagVandermondeMatrix`, `inner_diagSampleVec_affineOrbit_finSupportVec`,
  `det_diagVandermondeMatrix_ne_zero`, `existsUnique_coeff_zero_measurements`,
  `exists_initialState_finiteDataCLM_eq_zero`, `not_exists_recovery_map_diagonal`,
  `not_isStablyRecoverableFinite_diagonal`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap Matrix InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2401_15450

/-! ### 1. Real unit-interval diagonal operators on `ℓ²(ℕ, ℂ)` -/

section RealDiagonalOperator

/-- Every real sequence `lam : ℕ → ℝ` in `(0, 1)` defines an `ℓ^∞(ℕ, ℂ)` sequence. -/
theorem memℓp_unitIntervalDiagSeq {lam : ℕ → ℝ} (hlam : ∀ i, 0 < lam i ∧ lam i < 1) :
    Memℓp (fun i : ℕ ↦ (lam i : ℂ)) ⊤ := by
  refine memℓp_infty ⟨1, ?_⟩; rintro _ ⟨i, rfl⟩; dsimp only
  rw [Complex.norm_real, Real.norm_of_nonneg (hlam i).1.le]; exact (hlam i).2.le

/-- Bounded `ℓ^∞(ℕ, ℂ)` multiplier sequence `i ↦ (lam i : ℂ)` for `lam : ℕ → ℝ` in `(0, 1)`. -/
def unitIntervalDiagSeq (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) :
    lp (fun _ : ℕ ↦ ℂ) ⊤ := ⟨fun i ↦ (lam i : ℂ), memℓp_unitIntervalDiagSeq hlam⟩

theorem unitIntervalDiagSeq_def (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) :
    unitIntervalDiagSeq lam hlam = ⟨fun i ↦ (lam i : ℂ), memℓp_unitIntervalDiagSeq hlam⟩ := by rfl
@[simp, grind =] theorem unitIntervalDiagSeq_apply (lam : ℕ → ℝ)
    (hlam : ∀ i, 0 < lam i ∧ lam i < 1) (i : ℕ) :
    unitIntervalDiagSeq lam hlam i = (lam i : ℂ) := by rfl

/-- Bounded diagonal operator `x ↦ (i ↦ (lam i : ℂ) * x i)` on `ℓ²(ℕ, ℂ)` for `0 < lam i < 1`. -/
def realDiagCLM (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) (unitIntervalDiagSeq lam hlam)

theorem realDiagCLM_def (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) :
    realDiagCLM lam hlam = lp.diagonalCLM (p := 2) (unitIntervalDiagSeq lam hlam) := by rfl
@[simp, grind =] theorem realDiagCLM_apply (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    realDiagCLM lam hlam x i = (lam i : ℂ) * x i := by
  rw [realDiagCLM_def, lp.diagonalCLM_apply, unitIntervalDiagSeq_apply]

/-- Action of `realDiagCLM lam hlam` on a coordinate basis vector `lp.single 2 i a`. -/
@[simp] theorem realDiagCLM_single (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) (i : ℕ)
    (a : ℂ) :
    realDiagCLM lam hlam (lp.single 2 i a) = lp.single 2 i ((lam i : ℂ) * a) := by
  rw [realDiagCLM_def, lp.diagonalCLM_single, unitIntervalDiagSeq_apply]

/-- Coordinatewise action of the `n`-th operator power `realDiagCLM lam hlam ^ n`. -/
theorem realDiagCLM_pow_apply (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) (n : ℕ)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (i : ℕ) :
    ((realDiagCLM lam hlam ^ n) x) i = (lam i : ℂ) ^ n * x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (realDiagCLM lam hlam ^ (n + 1)) x =
        realDiagCLM lam hlam ((realDiagCLM lam hlam ^ n) x) := by rw [pow_succ']; rfl
    rw [hstep, realDiagCLM_apply, ih, pow_succ', mul_assoc]

/-- Action of `realDiagCLM lam hlam ^ n` on a coordinate vector `lp.single 2 i a`. -/
@[simp] theorem realDiagCLM_pow_single (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) (n i : ℕ)
    (a : ℂ) :
    (realDiagCLM lam hlam ^ n) (lp.single 2 i a) = lp.single 2 i ((lam i : ℂ) ^ n * a) := by
  ext j; rw [realDiagCLM_pow_apply]
  by_cases hji : j = i
  · subst hji; simp [lp.single_apply]
  · simp [lp.single_apply, Pi.single_eq_of_ne hji]

/-- Every real diagonal operator `realDiagCLM lam hlam` on `ℓ²(ℕ, ℂ)` is self-adjoint. -/
theorem isSelfAdjoint_realDiagCLM (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) :
    IsSelfAdjoint (realDiagCLM lam hlam) := by
  rw [realDiagCLM_def, lp.isSelfAdjoint_diagonalCLM_iff]; intro i; simp

/-- Every real diagonal operator `realDiagCLM lam hlam` with `0 < lam i < 1` is positive. -/
theorem isPositive_realDiagCLM (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) :
    (realDiagCLM lam hlam).IsPositive := by
  rw [realDiagCLM_def, lp.isPositive_diagonalCLM_iff]
  intro i; rw [unitIntervalDiagSeq_apply, Complex.zero_le_real]; exact (hlam i).1.le

/-- Hilbert-space self-adjointness `(realDiagCLM lam hlam).adjoint = realDiagCLM lam hlam`. -/
@[simp] theorem adjoint_realDiagCLM (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) :
    (realDiagCLM lam hlam).adjoint = realDiagCLM lam hlam := by
  rw [← ContinuousLinearMap.star_eq_adjoint]; exact (isSelfAdjoint_realDiagCLM lam hlam).star_eq

/-- Contraction bound `‖realDiagCLM lam hlam‖ ≤ 1` for every sequence `lam` in `(0, 1)`. -/
theorem norm_realDiagCLM_le_one (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) :
    ‖realDiagCLM lam hlam‖ ≤ 1 := by
  rw [realDiagCLM_def, lp.norm_diagonalCLM]
  refine lp.norm_le_of_forall_le zero_le_one fun i ↦ ?_
  rw [unitIntervalDiagSeq_apply, Complex.norm_real, Real.norm_of_nonneg (hlam i).1.le]
  exact (hlam i).2.le

/-- The spectrum of `realDiagCLM lam hlam` is the closure in `ℂ` of `Set.range (i ↦ (lam i : ℂ))`.
-/
theorem spectrum_realDiagCLM (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) :
    spectrum ℂ (realDiagCLM lam hlam) = closure (Set.range fun i : ℕ ↦ (lam i : ℂ)) := by
  rw [realDiagCLM_def, lp.spectrum_diagonalCLM]; rfl

/-- Every diagonal entry `(lam i : ℂ)` belongs to the spectrum of `realDiagCLM lam hlam`. -/
theorem mem_spectrum_realDiagCLM (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) (i : ℕ) :
    (lam i : ℂ) ∈ spectrum ℂ (realDiagCLM lam hlam) := by
  rw [spectrum_realDiagCLM]; exact subset_closure ⟨i, rfl⟩

end RealDiagonalOperator

/-! ### 2. Erratum disproof (`1 ∈ σ(A)` when `λ_i → 1`) and repaired resolvent (`λ_i ≤ r < 1`) -/

section SpectrumErratum

/-- Strictly increasing eigenvalue sequence `i ↦ 1 - 1 / (i + 2)` in `(0, 1)` accumulating at `1`.
-/
def accumulatingEigenSeq (i : ℕ) : ℝ := 1 - 1 / ((i : ℝ) + 2)

theorem accumulatingEigenSeq_def (i : ℕ) :
    accumulatingEigenSeq i = 1 - 1 / ((i : ℝ) + 2) := by rfl
@[simp, grind =] theorem accumulatingEigenSeq_apply (i : ℕ) :
    accumulatingEigenSeq i = 1 - 1 / ((i : ℝ) + 2) := by rfl

/-- Every term of `accumulatingEigenSeq` lies strictly inside `(0, 1)`. -/
theorem accumulatingEigenSeq_mem_Ioo (i : ℕ) :
    0 < accumulatingEigenSeq i ∧ accumulatingEigenSeq i < 1 := by
  rw [accumulatingEigenSeq_def]
  have hden : (2 : ℝ) ≤ (i : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hpos : 0 < 1 / ((i : ℝ) + 2) := by positivity
  have hle : 1 / ((i : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hden
  exact ⟨by linarith, by linarith⟩

/-- `accumulatingEigenSeq` is strictly increasing on `ℕ`. -/
theorem strictMono_accumulatingEigenSeq : StrictMono accumulatingEigenSeq := by
  intro i j hij; rw [accumulatingEigenSeq_def, accumulatingEigenSeq_def]
  have hdiv : 1 / ((j : ℝ) + 2) < 1 / ((i : ℝ) + 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith [(Nat.cast_lt (α := ℝ)).mpr hij])
  linarith

/-- Pairwise distinctness (`Function.Injective`) of `accumulatingEigenSeq`. -/
theorem injective_accumulatingEigenSeq : Function.Injective accumulatingEigenSeq :=
  strictMono_accumulatingEigenSeq.injective

/-- Convergence `accumulatingEigenSeq i → 1` as `i → ∞`. -/
theorem tendsto_accumulatingEigenSeq_one : Tendsto accumulatingEigenSeq atTop (𝓝 1) := by
  have hshift : Tendsto (fun i : ℕ ↦ 1 / (((i + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hdiv : Tendsto (fun i : ℕ ↦ 1 / ((i : ℝ) + 2)) atTop (𝓝 0) :=
    hshift.congr fun i ↦ by push_cast; ring_nf
  have hsub : Tendsto (fun i : ℕ ↦ (1 : ℝ) - 1 / ((i : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hdiv
  rw [sub_zero] at hsub
  exact hsub.congr fun i ↦ (accumulatingEigenSeq_def i).symm

/-- Although `0 < accumulatingEigenSeq i < 1` and `accumulatingEigenSeq` is injective, `(1 : ℂ)`
belongs to `spectrum ℂ (realDiagCLM accumulatingEigenSeq accumulatingEigenSeq_mem_Ioo)`. -/
theorem one_mem_spectrum_realDiagCLM_accumulating :
    (1 : ℂ) ∈ spectrum ℂ (realDiagCLM accumulatingEigenSeq accumulatingEigenSeq_mem_Ioo) := by
  have htend : Tendsto (fun i : ℕ ↦ (accumulatingEigenSeq i : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    rw [← Complex.ofReal_one]
    exact (Complex.continuous_ofReal.tendsto 1).comp tendsto_accumulatingEigenSeq_one
  exact (spectrum.isClosed _).mem_of_tendsto htend
    (Eventually.of_forall (mem_spectrum_realDiagCLM accumulatingEigenSeq
      accumulatingEigenSeq_mem_Ioo))

/-- Non-invertibility of `1 - realDiagCLM accumulatingEigenSeq accumulatingEigenSeq_mem_Ioo`. -/
theorem not_isUnit_one_sub_realDiagCLM_accumulating :
    ¬ IsUnit (1 - realDiagCLM accumulatingEigenSeq accumulatingEigenSeq_mem_Ioo) := by
  have hmem := one_mem_spectrum_realDiagCLM_accumulating
  rwa [spectrum.mem_iff, map_one] at hmem

/-- Non-invertibility of `1 - A.adjoint` for `accumulatingEigenSeq`, refuting the unguarded
resolvent expression `(I - A^*)^{-1}` under `0 < λ_i < 1` alone. -/
theorem not_isUnit_one_sub_adjoint_realDiagCLM_accumulating :
    ¬ IsUnit (1 - (realDiagCLM accumulatingEigenSeq accumulatingEigenSeq_mem_Ioo).adjoint) := by
  rw [adjoint_realDiagCLM]; exact not_isUnit_one_sub_realDiagCLM_accumulating

/-- Compiling counterexample for the source erratum: there exists an injective sequence
`lam : ℕ → ℝ` with `∀ i, 0 < lam i ∧ lam i < 1` whose diagonal operator `A = realDiagCLM lam hlam`
satisfies `(1 : ℂ) ∈ spectrum ℂ A` and `¬ IsUnit (1 - A.adjoint)`. -/
theorem exists_unitInterval_injective_one_mem_spectrum :
    ∃ (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1),
      Function.Injective lam ∧ (1 : ℂ) ∈ spectrum ℂ (realDiagCLM lam hlam) ∧
        ¬ IsUnit (1 - (realDiagCLM lam hlam).adjoint) :=
  ⟨accumulatingEigenSeq, accumulatingEigenSeq_mem_Ioo, injective_accumulatingEigenSeq,
    one_mem_spectrum_realDiagCLM_accumulating,
    not_isUnit_one_sub_adjoint_realDiagCLM_accumulating⟩

/-- Sharp operator norm bound `‖realDiagCLM lam hlam‖ ≤ r` whenever `∀ i, lam i ≤ r`. -/
theorem norm_realDiagCLM_le_of_le {lam : ℕ → ℝ} (hlam : ∀ i, 0 < lam i ∧ lam i < 1) {r : ℝ}
    (hlam_le : ∀ i, lam i ≤ r) : ‖realDiagCLM lam hlam‖ ≤ r := by
  have hr_nn : 0 ≤ r := (hlam 0).1.le.trans (hlam_le 0)
  rw [realDiagCLM_def, lp.norm_diagonalCLM]
  refine lp.norm_le_of_forall_le hr_nn fun i ↦ ?_
  rw [unitIntervalDiagSeq_apply, Complex.norm_real, Real.norm_of_nonneg (hlam i).1.le]
  exact hlam_le i

/-- Repaired spectral radius bound: if `∀ i, lam i ≤ r` with `r < 1`, then
`spectralRadius ℂ (realDiagCLM lam hlam) < 1`. -/
theorem spectralRadius_realDiagCLM_lt_one {lam : ℕ → ℝ} (hlam : ∀ i, 0 < lam i ∧ lam i < 1)
    {r : ℝ} (hr_lt : r < 1) (hlam_le : ∀ i, lam i ≤ r) :
    spectralRadius ℂ (realDiagCLM lam hlam) < 1 := by
  rw [spectralRadius_eq_of_unital]
  have hr_nn : 0 ≤ r := (hlam 0).1.le.trans (hlam_le 0)
  let r_nn : ℝ≥0 := ⟨r, hr_nn⟩
  have hsub : spectrum ℂ (realDiagCLM lam hlam) ⊆ Metric.closedBall (0 : ℂ) r := by
    rw [spectrum_realDiagCLM]; refine closure_minimal ?_ Metric.isClosed_closedBall
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (hlam i).1.le]
    exact hlam_le i
  have hle : (⨆ k ∈ spectrum ℂ (realDiagCLM lam hlam), (‖k‖₊ : ℝ≥0∞)) ≤ r_nn :=
    iSup₂_le fun k hk ↦ by
      have hk_le : ‖k‖ ≤ r := by simpa [Metric.mem_closedBall] using hsub hk
      exact ENNReal.coe_le_coe.mpr (show ‖k‖₊ ≤ r_nn from hk_le)
  exact hle.trans_lt (by exact_mod_cast hr_lt)

/-- Repaired resolvent condition: if `∀ i, lam i ≤ r` with `r < 1`, then
`(1 : ℂ) ∉ spectrum ℂ (realDiagCLM lam hlam)`. -/
theorem one_notMem_spectrum_realDiagCLM {lam : ℕ → ℝ} (hlam : ∀ i, 0 < lam i ∧ lam i < 1)
    {r : ℝ} (hr_lt : r < 1) (hlam_le : ∀ i, lam i ≤ r) :
    (1 : ℂ) ∉ spectrum ℂ (realDiagCLM lam hlam) := by
  have hlt : spectralRadius ℂ (realDiagCLM lam hlam) < (‖(1 : ℂ)‖₊ : ℝ≥0∞) := by
    simpa using spectralRadius_realDiagCLM_lt_one hlam hr_lt hlam_le
  rw [spectrum.notMem_iff, ← spectrum.mem_resolventSet_iff]
  exact spectrum.mem_resolventSet_of_spectralRadius_lt hlt

/-- Left-inverse identity `Ring.inverse (1 - realDiagCLM lam hlam) ((1 - realDiagCLM lam hlam) x) =
x` when `∀ i, lam i ≤ r` with `r < 1`. -/
theorem inverse_one_sub_realDiagCLM_one_sub_apply {lam : ℕ → ℝ}
    (hlam : ∀ i, 0 < lam i ∧ lam i < 1) {r : ℝ} (hr_lt : r < 1) (hlam_le : ∀ i, lam i ≤ r)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Ring.inverse (1 - realDiagCLM lam hlam) ((1 - realDiagCLM lam hlam) x) = x := by
  have hu :=
    isUnit_one_sub_of_one_notMem_spectrum (one_notMem_spectrum_realDiagCLM hlam hr_lt hlam_le)
  have hmul : (Ring.inverse (1 - realDiagCLM lam hlam) * (1 - realDiagCLM lam hlam)) x = x := by
    rw [Ring.inverse_mul_cancel _ hu, one_apply_eq_self]
  simpa [mul_apply_eq_comp] using hmul

/-- Adjoint resolvent cancellation
`Ring.inverse (1 - (realDiagCLM lam hlam).adjoint) ((1 - realDiagCLM lam hlam) x) = x` when
`∀ i, lam i ≤ r` with `r < 1`. -/
theorem inverse_one_sub_adjoint_realDiagCLM_one_sub_apply {lam : ℕ → ℝ}
    (hlam : ∀ i, 0 < lam i ∧ lam i < 1) {r : ℝ} (hr_lt : r < 1) (hlam_le : ∀ i, lam i ≤ r)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Ring.inverse (1 - (realDiagCLM lam hlam).adjoint) ((1 - realDiagCLM lam hlam) x) = x := by
  rw [adjoint_realDiagCLM]; exact inverse_one_sub_realDiagCLM_one_sub_apply hlam hr_lt hlam_le x

end SpectrumErratum

/-! ### 3. Geometric source vector, single-sensor Bessel sequence, and projected resolvent frame -/

section GeometricSourceAndSensor

/-- The geometric sequence `i ↦ (1 / 2 : ℂ) ^ (i + 1)` belongs to `ℓ²(ℕ, ℂ)`. -/
theorem memℓp_geomSourceSeq : Memℓp (fun i : ℕ ↦ (1 / 2 : ℂ) ^ (i + 1)) 2 := by
  refine Memℓp.of_norm_le_geometric (C := 1 / 2) (r := 1 / 2) (by positivity) (by norm_num)
    (fun i ↦ ?_) (by norm_num)
  rw [norm_pow, pow_succ']; norm_num

/-- Geometric source vector `w = (1/2, 1/4, 1/8, …)` in `ℓ²(ℕ, ℂ)`. -/
def geomSourceVec : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun i ↦ (1 / 2 : ℂ) ^ (i + 1), memℓp_geomSourceSeq⟩

theorem geomSourceVec_def :
    geomSourceVec = ⟨fun i ↦ (1 / 2 : ℂ) ^ (i + 1), memℓp_geomSourceSeq⟩ := by rfl
@[simp, grind =] theorem geomSourceVec_apply (i : ℕ) :
    geomSourceVec i = (1 / 2 : ℂ) ^ (i + 1) := by rfl

/-- Exact squared `ℓ²` norm `‖geomSourceVec‖ ^ 2 = 1 / 3`. -/
theorem norm_geomSourceVec_sq : ‖geomSourceVec‖ ^ 2 = 1 / 3 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have htsum := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) geomSourceVec
  rw [h2, Real.rpow_two] at htsum; rw [htsum]
  have hterm : (fun i : ℕ ↦ ‖geomSourceVec i‖ ^ (2 : ℝ)) =
      fun i : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ i := by
    ext i; rw [Real.rpow_two, geomSourceVec_apply, norm_pow]
    have hnorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hnorm, ← pow_mul, mul_comm (i + 1) 2, pow_mul]; norm_num [pow_succ']
  rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num

/-- `geomSourceVec` is nonzero in `ℓ²(ℕ, ℂ)`. -/
theorem geomSourceVec_ne_zero : geomSourceVec ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h0; simp at h

/-- One-dimensional source subspace `W = ℂ ∙ geomSourceVec` in `ℓ²(ℕ, ℂ)`. -/
def geomSourceSubspace : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := ℂ ∙ geomSourceVec

theorem geomSourceSubspace_def : geomSourceSubspace = (ℂ ∙ geomSourceVec) := by rfl
@[simp, grind =] theorem mem_geomSourceSubspace_iff {x : lp (fun _ : ℕ ↦ ℂ) 2} :
    x ∈ geomSourceSubspace ↔ ∃ c : ℂ, c • geomSourceVec = x := Submodule.mem_span_singleton

/-- `geomSourceVec` belongs to `geomSourceSubspace`. -/
theorem geomSourceVec_mem_geomSourceSubspace : geomSourceVec ∈ geomSourceSubspace :=
  Submodule.mem_span_singleton_self geomSourceVec

/-- `geomSourceSubspace` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalGeomSourceSubspace : FiniteDimensional ℂ geomSourceSubspace := by
  rw [geomSourceSubspace_def]; infer_instance

/-- `geomSourceSubspace` is a complete Hilbert subspace of `ℓ²(ℕ, ℂ)`. -/
instance instCompleteSpaceGeomSourceSubspace : CompleteSpace geomSourceSubspace :=
  FiniteDimensional.completeSpace ℂ geomSourceSubspace

/-- `geomSourceSubspace` has `ℂ`-rank equal to `1`. -/
theorem rank_geomSourceSubspace : Module.rank ℂ geomSourceSubspace = 1 :=
  (rank_submodule_eq_one_iff geomSourceSubspace).mpr
    ⟨geomSourceVec, geomSourceVec_mem_geomSourceSubspace, geomSourceVec_ne_zero,
      by rw [geomSourceSubspace_def]⟩

/-- `geomSourceSubspace` is nontrivial (`geomSourceSubspace ≠ ⊥`). -/
theorem geomSourceSubspace_ne_bot : geomSourceSubspace ≠ ⊥ := fun hbot ↦ by
  have hmem := geomSourceVec_mem_geomSourceSubspace
  rw [hbot, Submodule.mem_bot] at hmem; exact geomSourceVec_ne_zero hmem

/-- Strict positivity `⊥ < geomSourceSubspace` in the submodule lattice. -/
theorem bot_lt_geomSourceSubspace : ⊥ < geomSourceSubspace :=
  bot_lt_iff_ne_bot.mpr geomSourceSubspace_ne_bot

/-- `geomSourceSubspace` is a proper subspace of `ℓ²(ℕ, ℂ)` (`geomSourceSubspace ≠ ⊤`). -/
theorem geomSourceSubspace_ne_top : geomSourceSubspace ≠ ⊤ := fun htop ↦ by
  have hmem : (lp.single 2 0 (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) ∈ geomSourceSubspace :=
    htop ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := mem_geomSourceSubspace_iff.mp hmem
  have h0 := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) hc
  have h1 := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 1) hc
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, geomSourceVec_apply,
    lp.single_apply] at h0 h1
  norm_num at h0 h1; rw [h1] at h0; norm_num at h0

/-- Strict properness `geomSourceSubspace < ⊤` in the submodule lattice. -/
theorem geomSourceSubspace_lt_top : geomSourceSubspace < ⊤ :=
  lt_top_iff_ne_top.mpr geomSourceSubspace_ne_top

/-- Diagonal sampling vector `g = (1 - realDiagCLM lam hlam) geomSourceVec` in `ℓ²(ℕ, ℂ)`. -/
def diagSampleVec (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) :
    lp (fun _ : ℕ ↦ ℂ) 2 := (1 - realDiagCLM lam hlam) geomSourceVec

theorem diagSampleVec_def (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) :
    diagSampleVec lam hlam = (1 - realDiagCLM lam hlam) geomSourceVec := by rfl
@[simp, grind =] theorem diagSampleVec_apply (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1)
    (i : ℕ) : diagSampleVec lam hlam i = (1 - (lam i : ℂ)) * (1 / 2 : ℂ) ^ (i + 1) := by
  rw [diagSampleVec_def, sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply,
    realDiagCLM_apply, geomSourceVec_apply]; ring

/-- Every coordinate `diagSampleVec lam hlam i` is nonzero whenever `0 < lam i < 1`. -/
theorem diagSampleVec_apply_ne_zero (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) (i : ℕ) :
    diagSampleVec lam hlam i ≠ 0 := by
  rw [diagSampleVec_apply]
  refine mul_ne_zero (fun hsub ↦ ?_) (pow_ne_zero _ (by norm_num))
  have hreal : ((1 - lam i : ℝ) : ℂ) = 0 := by push_cast; exact hsub
  linarith [Complex.ofReal_eq_zero.mp hreal, (hlam i).2]

/-- Every coordinate of `diagSampleVec lam hlam` is fixed by complex conjugation. -/
theorem conj_diagSampleVec_apply (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1)
    (i : ℕ) : conj (diagSampleVec lam hlam i) = diagSampleVec lam hlam i := by
  have hreal : diagSampleVec lam hlam i = (((1 - lam i) * (1 / 2 : ℝ) ^ (i + 1) : ℝ) : ℂ) := by
    rw [diagSampleVec_apply]; push_cast; rfl
  rw [hreal, Complex.conj_ofReal]

/-- Single-sensor `ℕ`-indexed sequence placing `v` at index `0` and `0` at all positive indices. -/
def singleSensorSeq {H : Type*} [Zero H] (v : H) : ℕ → H := fun j ↦ if j = 0 then v else 0

theorem singleSensorSeq_def {H : Type*} [Zero H] (v : H) :
    singleSensorSeq v = fun j ↦ if j = 0 then v else 0 := by rfl
@[simp, grind =] theorem singleSensorSeq_zero {H : Type*} [Zero H] (v : H) :
    singleSensorSeq v 0 = v := by rfl
@[simp, grind =] theorem singleSensorSeq_succ {H : Type*} [Zero H] (v : H) (j : ℕ) :
    singleSensorSeq v (j + 1) = 0 := by simp [singleSensorSeq_def]

/-- Vanishing of `singleSensorSeq v j` at every nonzero index `j ≠ 0`. -/
theorem singleSensorSeq_of_ne_zero {H : Type*} [Zero H] (v : H) {j : ℕ} (hj : j ≠ 0) :
    singleSensorSeq v j = 0 := by simp [singleSensorSeq_def, hj]

/-- Unconditional `HasSum` identity `∑' j, ‖⟪singleSensorSeq v j, x⟫_ℂ‖ ^ 2 = ‖⟪v, x⟫_ℂ‖ ^ 2`. -/
theorem hasSum_inner_singleSensorSeq_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v x : H) : HasSum (fun j : ℕ ↦ ‖⟪singleSensorSeq v j, x⟫_ℂ‖ ^ 2) (‖⟪v, x⟫_ℂ‖ ^ 2) := by
  have hfun : (fun j : ℕ ↦ ‖⟪singleSensorSeq v j, x⟫_ℂ‖ ^ 2) =
      fun j : ℕ ↦ if j = 0 then ‖⟪v, x⟫_ℂ‖ ^ 2 else 0 := by
    ext j; by_cases hj : j = 0 <;> simp [hj, singleSensorSeq_def]
  rw [hfun]; exact hasSum_ite_eq 0 (‖⟪v, x⟫_ℂ‖ ^ 2)

/-- For any vector `v : H`, `singleSensorSeq v` is a `(‖v‖ ^ 2)`-Bessel sequence in `H`. -/
theorem isBesselFamily_singleSensorSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) : IsBesselFamily ℂ (singleSensorSeq v) (‖v‖ ^ 2) := by
  refine isBesselFamily_iff.mpr ⟨sq_nonneg ‖v‖, fun x ↦ ?_⟩
  have hs := hasSum_inner_singleSensorSeq_sq v x
  refine ⟨hs.summable, ?_⟩; rw [hs.tsum_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm v x) 2

/-- The single-element sequence generated by `geomSourceVec` inside `geomSourceSubspace` is a
`(‖geomSourceVec‖ ^ 2)`-tight Hilbert frame (with frame bound `1 / 3`). -/
theorem isTightFrame_singleSensorSeq_geomSourceSubspace :
    IsTightFrame ℂ
      (singleSensorSeq (⟨geomSourceVec, geomSourceVec_mem_geomSourceSubspace⟩ : geomSourceSubspace))
      (‖geomSourceVec‖ ^ 2) := by
  rw [isTightFrame_iff, isHilbertFrame_iff]
  have hnorm_pos : 0 < ‖geomSourceVec‖ ^ 2 := by rw [norm_geomSourceVec_sq]; positivity
  refine ⟨hnorm_pos, le_rfl, fun u ↦ ?_⟩
  let w₀ : geomSourceSubspace := ⟨geomSourceVec, geomSourceVec_mem_geomSourceSubspace⟩
  have hs := hasSum_inner_singleSensorSeq_sq w₀ u
  obtain ⟨c, hc⟩ := mem_geomSourceSubspace_iff.mp u.2
  have hval : ‖⟪w₀, u⟫_ℂ‖ ^ 2 = ‖geomSourceVec‖ ^ 2 * ‖u‖ ^ 2 := by
    have hinner : ⟪w₀, u⟫_ℂ = c * ((‖geomSourceVec‖ : ℂ) ^ 2) := by
      rw [Submodule.coe_inner, show (w₀ : lp (fun _ : ℕ ↦ ℂ) 2) = geomSourceVec from rfl,
        ← hc, inner_smul_right, inner_self_eq_norm_sq_to_K]; rfl
    have hnorm_u : ‖u‖ = ‖c‖ * ‖geomSourceVec‖ := by
      rw [← Submodule.norm_coe, ← hc, norm_smul]
    have hsq_norm : ‖((‖geomSourceVec‖ : ℂ) ^ 2)‖ = ‖geomSourceVec‖ ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [hinner, norm_mul, hsq_norm, hnorm_u]; ring
  exact ⟨hs.summable, by rw [hs.tsum_eq, hval], by rw [hs.tsum_eq, hval]⟩

/-- When `∀ i, lam i ≤ r` with `r < 1`, applying `Ring.inverse (1 - (realDiagCLM lam hlam).adjoint)`
and orthogonal projection onto `geomSourceSubspace` to `singleSensorSeq (diagSampleVec lam hlam)`
recovers `singleSensorSeq ⟨geomSourceVec, geomSourceVec_mem_geomSourceSubspace⟩`. -/
theorem projectedResolvent_singleSensorSeq_diagSampleVec {lam : ℕ → ℝ}
    (hlam : ∀ i, 0 < lam i ∧ lam i < 1) {r : ℝ} (hr_lt : r < 1) (hlam_le : ∀ i, lam i ≤ r) :
    (fun j : ℕ ↦ geomSourceSubspace.orthogonalProjectionOnto
      (Ring.inverse (1 - (realDiagCLM lam hlam).adjoint)
        (singleSensorSeq (diagSampleVec lam hlam) j))) =
      singleSensorSeq ⟨geomSourceVec, geomSourceVec_mem_geomSourceSubspace⟩ := by
  ext j : 1; by_cases hj : j = 0
  · subst hj
    rw [singleSensorSeq_zero, singleSensorSeq_zero, diagSampleVec_def,
      inverse_one_sub_adjoint_realDiagCLM_one_sub_apply hlam hr_lt hlam_le]
    exact Subtype.ext
      (Submodule.starProjection_eq_self_iff.mpr geomSourceVec_mem_geomSourceSubspace)
  · simp [singleSensorSeq_of_ne_zero _ hj]

/-- When `∀ i, lam i ≤ r` with `r < 1`, the projected-resolvent sequence of
`singleSensorSeq (diagSampleVec lam hlam)` is a Hilbert frame for `geomSourceSubspace` with tight
bounds `c = C = 1 / 3`. -/
theorem isHilbertFrame_projectedResolvent_diagSampleVec {lam : ℕ → ℝ}
    (hlam : ∀ i, 0 < lam i ∧ lam i < 1) {r : ℝ} (hr_lt : r < 1) (hlam_le : ∀ i, lam i ≤ r) :
    IsHilbertFrame ℂ
      (fun j : ℕ ↦ geomSourceSubspace.orthogonalProjectionOnto
        (Ring.inverse (1 - (realDiagCLM lam hlam).adjoint)
          (singleSensorSeq (diagSampleVec lam hlam) j)))
      (1 / 3) (1 / 3) := by
  rw [projectedResolvent_singleSensorSeq_diagSampleVec hlam hr_lt hlam_le, ← norm_geomSourceVec_sq]
  exact isTightFrame_iff.mp isTightFrame_singleSensorSeq_geomSourceSubspace

end GeometricSourceAndSensor

/-! ### 4. Scaled Vandermonde system and impossibility of finite-time recovery -/

section VandermondeImpossibility

/-- Embedding of `a : Fin N → ℂ` into `ℓ²(ℕ, ℂ)` on the first `N` coordinates. -/
def finSupportVec {N : ℕ} (a : Fin N → ℂ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ∑ k : Fin N, a k • lp.single 2 (k : ℕ) 1

theorem finSupportVec_def {N : ℕ} (a : Fin N → ℂ) :
    finSupportVec a = ∑ k : Fin N, a k • lp.single 2 (k : ℕ) 1 := by rfl
@[simp, grind =] theorem finSupportVec_apply_coe {N : ℕ} (a : Fin N → ℂ) (k : Fin N) :
    finSupportVec a (k : ℕ) = a k := by
  rw [finSupportVec_def, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · simp [lp.single_apply]
  · intro j _ hjk
    have hne : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hjk (Fin.ext h.symm)
    simp [lp.single_apply, Pi.single_eq_of_ne hne]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- `finSupportVec a` vanishes at all coordinates `i ≥ N`. -/
theorem finSupportVec_apply_of_ge {N : ℕ} (a : Fin N → ℂ) {i : ℕ} (hi : N ≤ i) :
    finSupportVec a i = 0 := by
  rw [finSupportVec_def, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp [lp.single_apply, Pi.single_eq_of_ne (k.isLt.trans_le hi).ne']

@[simp] theorem finSupportVec_zero {N : ℕ} : finSupportVec (0 : Fin N → ℂ) = 0 := by
  simp [finSupportVec_def]

/-- Injectivity of the `N`-coordinate embedding `finSupportVec : (Fin N → ℂ) → ℓ²(ℕ, ℂ)`. -/
theorem finSupportVec_injective {N : ℕ} : Function.Injective (finSupportVec (N := N)) := by
  intro a b hab; ext k
  simpa using congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x (k : ℕ)) hab

/-- Scaled `N × N` Vandermonde matrix with `(n, k)` entry `(lam k : ℂ) ^ n * diagSampleVec … k`. -/
def diagVandermondeMatrix (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (n k : Fin N) ↦ (lam k : ℂ) ^ (n : ℕ) * diagSampleVec lam hlam k

theorem diagVandermondeMatrix_def (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) (N : ℕ) :
    diagVandermondeMatrix lam hlam N =
      Matrix.of fun (n k : Fin N) ↦ (lam k : ℂ) ^ (n : ℕ) * diagSampleVec lam hlam k := by rfl
@[simp, grind =] theorem diagVandermondeMatrix_apply (lam : ℕ → ℝ)
    (hlam : ∀ i, 0 < lam i ∧ lam i < 1) (N : ℕ) (n k : Fin N) :
    diagVandermondeMatrix lam hlam N n k =
      (lam k : ℂ) ^ (n : ℕ) * diagSampleVec lam hlam k := by rfl

/-- Closed-form measurement decomposition
`⟪g, x_n⟫_ℂ = ⟪g, (A ^ n) x₀⟫_ℂ + c * ⟪g, (∑ m ∈ range n, A ^ m) w⟫_ℂ` for `w = geomSourceVec`. -/
theorem inner_diagSampleVec_affineOrbit (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1)
    (x₀ : lp (fun _ : ℕ ↦ ℂ) 2) (c : ℂ) (n : ℕ) :
    ⟪diagSampleVec lam hlam,
      affineOrbit (realDiagCLM lam hlam) x₀ (c • geomSourceVec) n⟫_ℂ =
      ⟪diagSampleVec lam hlam, (realDiagCLM lam hlam ^ n) x₀⟫_ℂ +
        c * ⟪diagSampleVec lam hlam,
          (∑ m ∈ Finset.range n, realDiagCLM lam hlam ^ m) geomSourceVec⟫_ℂ := by
  rw [affineOrbit_eq_pow_add_geom_sum, inner_add_right, sum_apply]
  have hsum : (∑ m ∈ Finset.range n, (realDiagCLM lam hlam ^ m) (c • geomSourceVec)) =
      c • ∑ m ∈ Finset.range n, (realDiagCLM lam hlam ^ m) geomSourceVec := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun m _ ↦ map_smul _ _ _
  rw [hsum, inner_smul_right]

/-- Matrix representation of the first `N` scalar measurements when `x₀ = finSupportVec a`. -/
theorem inner_diagSampleVec_affineOrbit_finSupportVec (lam : ℕ → ℝ)
    (hlam : ∀ i, 0 < lam i ∧ lam i < 1) {N : ℕ} (a : Fin N → ℂ) (c : ℂ) (n : Fin N) :
    ⟪diagSampleVec lam hlam,
      affineOrbit (realDiagCLM lam hlam) (finSupportVec a) (c • geomSourceVec) n⟫_ℂ =
      (diagVandermondeMatrix lam hlam N *ᵥ a) n +
        c * ⟪diagSampleVec lam hlam,
          (∑ m ∈ Finset.range (n : ℕ), realDiagCLM lam hlam ^ m) geomSourceVec⟫_ℂ := by
  rw [inner_diagSampleVec_affineOrbit]; congr 1
  rw [finSupportVec_def, map_sum, inner_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, realDiagCLM_pow_single, inner_smul_right, lp.inner_single_right, RCLike.inner_apply,
    conj_diagSampleVec_apply, diagVandermondeMatrix_apply]; ring

private lemma diagVandermondeMatrix_eq_vandermonde_transpose_mul_diagonal (lam : ℕ → ℝ)
    (hlam : ∀ i, 0 < lam i ∧ lam i < 1) (N : ℕ) :
    diagVandermondeMatrix lam hlam N =
      (Matrix.vandermonde (fun k : Fin N ↦ (lam k : ℂ)))ᵀ *
        Matrix.diagonal (fun k : Fin N ↦ diagSampleVec lam hlam k) := by
  ext n k; rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply,
    diagVandermondeMatrix_apply]

/-- Explicit determinant formula for `diagVandermondeMatrix lam hlam N`. -/
theorem det_diagVandermondeMatrix (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i ∧ lam i < 1) (N : ℕ) :
    (diagVandermondeMatrix lam hlam N).det =
      (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((lam j : ℂ) - (lam i : ℂ))) *
        ∏ k : Fin N, diagSampleVec lam hlam k := by
  rw [diagVandermondeMatrix_eq_vandermonde_transpose_mul_diagonal, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_vandermonde, Matrix.det_diagonal]

/-- Nonsingularity `(diagVandermondeMatrix lam hlam N).det ≠ 0` for every `N : ℕ` when `lam` is
injective (`λ_i ≠ λ_j` for `i ≠ j`) and `0 < lam i < 1`. -/
theorem det_diagVandermondeMatrix_ne_zero {lam : ℕ → ℝ} (hlam : ∀ i, 0 < lam i ∧ lam i < 1)
    (hinj : Function.Injective lam) (N : ℕ) :
    (diagVandermondeMatrix lam hlam N).det ≠ 0 := by
  rw [diagVandermondeMatrix_eq_vandermonde_transpose_mul_diagonal, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal]
  exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr fun i j hij ↦
      Fin.ext (hinj (Complex.ofReal_injective hij)))
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ diagSampleVec_apply_ne_zero lam hlam k)

/-- `diagVandermondeMatrix lam hlam N` is a unit in `Matrix (Fin N) (Fin N) ℂ` when `lam` is
injective. -/
theorem isUnit_diagVandermondeMatrix {lam : ℕ → ℝ} (hlam : ∀ i, 0 < lam i ∧ lam i < 1)
    (hinj : Function.Injective lam) (N : ℕ) : IsUnit (diagVandermondeMatrix lam hlam N) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_diagVandermondeMatrix_ne_zero hlam hinj N))

/-- **Vandermonde zero-measurement theorem**: for every `N : ℕ` and `c : ℂ`, there exists a unique
`a : Fin N → ℂ` making the first `N` scalar measurements on `(finSupportVec a, c • geomSourceVec)`
all equal to `0`. -/
theorem existsUnique_coeff_zero_measurements {lam : ℕ → ℝ} (hlam : ∀ i, 0 < lam i ∧ lam i < 1)
    (hinj : Function.Injective lam) (N : ℕ) (c : ℂ) :
    ∃! a : Fin N → ℂ, ∀ n : Fin N,
      ⟪diagSampleVec lam hlam,
        affineOrbit (realDiagCLM lam hlam) (finSupportVec a) (c • geomSourceVec) n⟫_ℂ = 0 := by
  let M := diagVandermondeMatrix lam hlam N
  let b : Fin N → ℂ := fun n ↦ c * ⟪diagSampleVec lam hlam,
    (∑ m ∈ Finset.range (n : ℕ), realDiagCLM lam hlam ^ m) geomSourceVec⟫_ℂ
  have hdet : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (det_diagVandermondeMatrix_ne_zero hlam hinj N)
  let a₀ : Fin N → ℂ := M⁻¹ *ᵥ (-b)
  have hMa₀ : M *ᵥ a₀ = -b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  refine ⟨a₀, fun n ↦ ?_, fun a ha ↦ ?_⟩
  · rw [inner_diagSampleVec_affineOrbit_finSupportVec]
    change (M *ᵥ a₀) n + b n = 0; rw [hMa₀, Pi.neg_apply, neg_add_cancel]
  · have hMa : M *ᵥ a = -b := funext fun n ↦ by
      have hn := ha n; rw [inner_diagSampleVec_affineOrbit_finSupportVec] at hn
      exact eq_neg_of_add_eq_zero_left hn
    calc a = 1 *ᵥ a := (Matrix.one_mulVec a).symm
      _ = (M⁻¹ * M) *ᵥ a := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = M⁻¹ *ᵥ (M *ᵥ a) := (Matrix.mulVec_mulVec a M⁻¹ M).symm
      _ = a₀ := by rw [hMa]

/-- Existence and uniqueness among `N`-coordinate tuples `a : Fin N → ℂ` producing identically zero
`N`-step measurement operator `finiteDataCLM ... N (finSupportVec a, w) = 0` for `w ∈
geomSourceSubspace`. -/
theorem existsUnique_finSupport_initialState_finiteDataCLM_eq_zero {lam : ℕ → ℝ}
    (hlam : ∀ i, 0 < lam i ∧ lam i < 1) (hinj : Function.Injective lam) (N : ℕ)
    {w : lp (fun _ : ℕ ↦ ℂ) 2} (hw : w ∈ geomSourceSubspace) :
    ∃! a : Fin N → ℂ,
      finiteDataCLM (realDiagCLM lam hlam)
        (isBesselFamily_singleSensorSeq (diagSampleVec lam hlam)) N (finSupportVec a, w) = 0 := by
  obtain ⟨c, rfl⟩ := mem_geomSourceSubspace_iff.mp hw
  obtain ⟨a₀, ha₀, huniq⟩ := existsUnique_coeff_zero_measurements hlam hinj N c
  refine ⟨a₀, eq_of_finiteMatrixEntry_eq fun n j ↦ ?_, fun a ha ↦ huniq a fun n ↦ ?_⟩
  · rw [finiteMatrixEntry_finiteDataCLM_apply]
    by_cases hj : j = 0
    · subst hj; simpa using ha₀ n
    · simp [singleSensorSeq_of_ne_zero _ hj]
  · simpa [finiteMatrixEntry_finiteDataCLM_apply] using
      congrArg (fun D ↦ finiteMatrixEntry D n 0) ha

/-- For every `N : ℕ` and `w ∈ geomSourceSubspace`, there exists `x₀ : ℓ²(ℕ, ℂ)` with
`finiteDataCLM ... N (x₀, w) = 0`. -/
theorem exists_initialState_finiteDataCLM_eq_zero {lam : ℕ → ℝ}
    (hlam : ∀ i, 0 < lam i ∧ lam i < 1) (hinj : Function.Injective lam) (N : ℕ)
    {w : lp (fun _ : ℕ ↦ ℂ) 2} (hw : w ∈ geomSourceSubspace) :
    ∃ x₀ : lp (fun _ : ℕ ↦ ℂ) 2,
      finiteDataCLM (realDiagCLM lam hlam)
        (isBesselFamily_singleSensorSeq (diagSampleVec lam hlam)) N (x₀, w) = 0 := by
  obtain ⟨a, ha, _⟩ := existsUnique_finSupport_initialState_finiteDataCLM_eq_zero hlam hinj N hw
  exact ⟨finSupportVec a, ha⟩

/-- **Complete impossibility of finite-time source recovery**: for every horizon `N : ℕ`, no
function `R` whatsoever (not even nonlinear or discontinuous) can recover every
`w ∈ geomSourceSubspace` from `finiteDataCLM (realDiagCLM lam hlam) ... N (x₀, w)`. -/
theorem not_exists_recovery_map_diagonal {lam : ℕ → ℝ} (hlam : ∀ i, 0 < lam i ∧ lam i < 1)
    (hinj : Function.Injective lam) (N : ℕ) :
    ¬ ∃ R : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) → lp (fun _ : ℕ ↦ ℂ) 2,
      ∀ x₀ : lp (fun _ : ℕ ↦ ℂ) 2, ∀ w ∈ geomSourceSubspace,
        R (finiteDataCLM (realDiagCLM lam hlam)
          (isBesselFamily_singleSensorSeq (diagSampleVec lam hlam)) N (x₀, w)) = w := by
  rintro ⟨R, hR⟩
  have hR0 : R 0 = 0 := by
    have h0 := hR 0 0 geomSourceSubspace.zero_mem
    have hD0 : finiteDataCLM (realDiagCLM lam hlam)
        (isBesselFamily_singleSensorSeq (diagSampleVec lam hlam)) N (0, 0) = 0 :=
      (finiteDataCLM (realDiagCLM lam hlam)
        (isBesselFamily_singleSensorSeq (diagSampleVec lam hlam)) N).map_zero
    rwa [hD0] at h0
  obtain ⟨x₀, hx₀⟩ :=
    exists_initialState_finiteDataCLM_eq_zero hlam hinj N geomSourceVec_mem_geomSourceSubspace
  have hw := hR x₀ geomSourceVec geomSourceVec_mem_geomSourceSubspace
  rw [hx₀, hR0] at hw; exact geomSourceVec_ne_zero hw.symm

/-- Finite-time stable source recovery on `geomSourceSubspace` fails for every horizon `N : ℕ`
whenever `lam : ℕ → ℝ` is injective with `0 < lam i < 1`. -/
theorem not_isStablyRecoverableFinite_diagonal {lam : ℕ → ℝ} (hlam : ∀ i, 0 < lam i ∧ lam i < 1)
    (hinj : Function.Injective lam) (N : ℕ) :
    ¬ IsStablyRecoverableFinite (realDiagCLM lam hlam)
      (isBesselFamily_singleSensorSeq (diagSampleVec lam hlam)) geomSourceSubspace N := by
  intro hrec; obtain ⟨R, hR⟩ := isStablyRecoverableFinite_iff.mp hrec
  exact not_exists_recovery_map_diagonal hlam hinj N ⟨R, hR⟩

end VandermondeImpossibility

/-! ### 5. Concrete harmonic eigenvalue witness refuting the converse of subspace necessity -/

section HarmonicSharpnessWitness

/-- Strictly decreasing harmonic eigenvalue sequence `i ↦ 1 / (i + 2)` (`(1/2, 1/3, 1/4, …)`). -/
def harmonicEigenSeq (i : ℕ) : ℝ := 1 / ((i : ℝ) + 2)

theorem harmonicEigenSeq_def (i : ℕ) : harmonicEigenSeq i = 1 / ((i : ℝ) + 2) := by rfl
@[simp, grind =] theorem harmonicEigenSeq_apply (i : ℕ) :
    harmonicEigenSeq i = 1 / ((i : ℝ) + 2) := by rfl

/-- Uniform upper bound `harmonicEigenSeq i ≤ 1 / 2` for every `i : ℕ`. -/
theorem harmonicEigenSeq_le_half (i : ℕ) : harmonicEigenSeq i ≤ 1 / 2 := by
  rw [harmonicEigenSeq_def]
  exact one_div_le_one_div_of_le zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) i])

/-- Every term of `harmonicEigenSeq` lies strictly inside `(0, 1)`. -/
theorem harmonicEigenSeq_mem_Ioo (i : ℕ) :
    0 < harmonicEigenSeq i ∧ harmonicEigenSeq i < 1 := by
  refine ⟨?_, (harmonicEigenSeq_le_half i).trans_lt (by norm_num)⟩
  rw [harmonicEigenSeq_def]; positivity

/-- `harmonicEigenSeq` is strictly decreasing on `ℕ`. -/
theorem strictAnti_harmonicEigenSeq : StrictAnti harmonicEigenSeq := fun i j hij ↦ by
  rw [harmonicEigenSeq_def, harmonicEigenSeq_def]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith [(Nat.cast_lt (α := ℝ)).mpr hij])

/-- Pairwise distinctness (`Function.Injective`) of `harmonicEigenSeq`. -/
theorem injective_harmonicEigenSeq : Function.Injective harmonicEigenSeq :=
  strictAnti_harmonicEigenSeq.injective

/-- Strict spectral radius bound `spectralRadius ℂ (realDiagCLM harmonicEigenSeq ...) < 1`. -/
theorem spectralRadius_realDiagCLM_harmonicEigenSeq_lt_one :
    spectralRadius ℂ (realDiagCLM harmonicEigenSeq harmonicEigenSeq_mem_Ioo) < 1 :=
  spectralRadius_realDiagCLM_lt_one harmonicEigenSeq_mem_Ioo (by norm_num : (1 / 2 : ℝ) < 1)
    harmonicEigenSeq_le_half

/-- `(1 : ℂ)` does not lie in the spectrum of `realDiagCLM harmonicEigenSeq ...`. -/
theorem one_notMem_spectrum_realDiagCLM_harmonicEigenSeq :
    (1 : ℂ) ∉ spectrum ℂ (realDiagCLM harmonicEigenSeq harmonicEigenSeq_mem_Ioo) :=
  one_notMem_spectrum_realDiagCLM harmonicEigenSeq_mem_Ioo (by norm_num : (1 / 2 : ℝ) < 1)
    harmonicEigenSeq_le_half

/-- Projected-resolvent `(1 / 3, 1 / 3)`-frame property for the harmonic diagonal operator on
`geomSourceSubspace`. -/
theorem isHilbertFrame_projectedResolvent_harmonicEigenSeq :
    IsHilbertFrame ℂ
      (fun j : ℕ ↦ geomSourceSubspace.orthogonalProjectionOnto
        (Ring.inverse (1 - (realDiagCLM harmonicEigenSeq harmonicEigenSeq_mem_Ioo).adjoint)
          (singleSensorSeq (diagSampleVec harmonicEigenSeq harmonicEigenSeq_mem_Ioo) j)))
      (1 / 3) (1 / 3) :=
  isHilbertFrame_projectedResolvent_diagSampleVec harmonicEigenSeq_mem_Ioo
    (by norm_num : (1 / 2 : ℝ) < 1) harmonicEigenSeq_le_half

/-- Infinite-time stable source recovery succeeds on `geomSourceSubspace` for the harmonic diagonal
operator, contrasting with finite-time impossibility for every `N : ℕ`. -/
theorem isStablyRecoverableInfinite_harmonicEigenSeq :
    IsStablyRecoverableInfinite (realDiagCLM harmonicEigenSeq harmonicEigenSeq_mem_Ioo)
      spectralRadius_realDiagCLM_harmonicEigenSeq_lt_one
      (isBesselFamily_singleSensorSeq (diagSampleVec harmonicEigenSeq harmonicEigenSeq_mem_Ioo))
      geomSourceSubspace :=
  (isStablyRecoverableInfinite_iff_isHilbertFrame_projectedResolvent
    (realDiagCLM harmonicEigenSeq harmonicEigenSeq_mem_Ioo)
    spectralRadius_realDiagCLM_harmonicEigenSeq_lt_one geomSourceSubspace
    (isBesselFamily_singleSensorSeq
      (diagSampleVec harmonicEigenSeq harmonicEigenSeq_mem_Ioo))).mpr
    ⟨1 / 3, 1 / 3, isHilbertFrame_projectedResolvent_harmonicEigenSeq⟩

/-- Complete impossibility of `N`-step source recovery (even by arbitrary nonlinear maps) for the
harmonic diagonal operator on `geomSourceSubspace`. -/
theorem not_exists_recovery_map_harmonicEigenSeq (N : ℕ) :
    ¬ ∃ R : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) → lp (fun _ : ℕ ↦ ℂ) 2,
      ∀ x₀ : lp (fun _ : ℕ ↦ ℂ) 2, ∀ w ∈ geomSourceSubspace,
        R (finiteDataCLM (realDiagCLM harmonicEigenSeq harmonicEigenSeq_mem_Ioo)
          (isBesselFamily_singleSensorSeq
            (diagSampleVec harmonicEigenSeq harmonicEigenSeq_mem_Ioo)) N (x₀, w)) = w :=
  not_exists_recovery_map_diagonal harmonicEigenSeq_mem_Ioo injective_harmonicEigenSeq N

/-- Finite-time stable source recovery fails for every `N : ℕ` on the harmonic diagonal operator. -/
theorem not_isStablyRecoverableFinite_harmonicEigenSeq (N : ℕ) :
    ¬ IsStablyRecoverableFinite (realDiagCLM harmonicEigenSeq harmonicEigenSeq_mem_Ioo)
      (isBesselFamily_singleSensorSeq (diagSampleVec harmonicEigenSeq harmonicEigenSeq_mem_Ioo))
      geomSourceSubspace N :=
  not_isStablyRecoverableFinite_diagonal harmonicEigenSeq_mem_Ioo injective_harmonicEigenSeq N

/-- Negation of the converse of `isHilbertFrame_projectedResolvent_of_isStablyRecoverableFinite` on
`ℓ²(ℕ, ℂ)`: not every `(A, W, g)` with `spectralRadius ℂ A < 1`, `(1 : ℂ) ∉ spectrum ℂ A`, and a
projected-resolvent Hilbert frame on `W` admits finite-time stable recovery. -/
theorem not_forall_isStablyRecoverableFinite_of_isHilbertFrame_projectedResolvent :
    ¬ ∀ (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        (W : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) [CompleteSpace W]
        {g : ℕ → lp (fun _ : ℕ ↦ ℂ) 2} {B : ℝ} (hg : IsBesselFamily ℂ g B),
        spectralRadius ℂ A < 1 → (1 : ℂ) ∉ spectrum ℂ A →
        (∃ c C : ℝ, IsHilbertFrame ℂ
          (fun j : ℕ ↦ W.orthogonalProjectionOnto (Ring.inverse (1 - A.adjoint) (g j))) c C) →
        ∃ N ≥ 1, IsStablyRecoverableFinite A hg W N := by
  intro hall
  obtain ⟨N, _, hrec⟩ := hall
    (realDiagCLM harmonicEigenSeq harmonicEigenSeq_mem_Ioo) geomSourceSubspace
    (isBesselFamily_singleSensorSeq (diagSampleVec harmonicEigenSeq harmonicEigenSeq_mem_Ioo))
    spectralRadius_realDiagCLM_harmonicEigenSeq_lt_one
    one_notMem_spectrum_realDiagCLM_harmonicEigenSeq
    ⟨1 / 3, 1 / 3, isHilbertFrame_projectedResolvent_harmonicEigenSeq⟩
  exact not_isStablyRecoverableFinite_harmonicEigenSeq N hrec

/-- **Sharpness / non-converse theorem for finite-time vs infinite-time subspace recovery**: on the
separable infinite-dimensional Hilbert space `H = ℓ²(ℕ, ℂ)`, there exist a bounded linear operator
`A` with `hρ : spectralRadius ℂ A < 1`, a nonzero vector `w` generating a closed proper
one-dimensional subspace `W = ℂ ∙ w`, and a Bessel sequence `g` such that `(1 : ℂ) ∉ spectrum ℂ A`,
`j ↦ (ℂ ∙ w).orthogonalProjectionOnto (Ring.inverse (1 - A.adjoint) (g j))` is a Hilbert frame for
`ℂ ∙ w`, and `IsStablyRecoverableInfinite A hρ hg (ℂ ∙ w)` holds, yet
`¬ IsStablyRecoverableFinite A hg (ℂ ∙ w) N` (and in fact no map `R` at all recovers sources in
`ℂ ∙ w` in `N` steps) for every `N : ℕ`. -/
theorem exists_counterexample_converse_thm2 :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ∃ (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        (hρ : spectralRadius ℂ A < 1)
        (w : lp (fun _ : ℕ ↦ ℂ) 2) (B : ℝ) (g : ℕ → lp (fun _ : ℕ ↦ ℂ) 2)
        (hg : IsBesselFamily ℂ g B),
        w ≠ 0 ∧ CompleteSpace (ℂ ∙ w) ∧ ⊥ < (ℂ ∙ w) ∧ (ℂ ∙ w) < ⊤ ∧
        Module.rank ℂ (ℂ ∙ w) = 1 ∧ (1 : ℂ) ∉ spectrum ℂ A ∧
        (∃ c C : ℝ, IsHilbertFrame ℂ
          (fun j : ℕ ↦ (ℂ ∙ w).orthogonalProjectionOnto
            (Ring.inverse (1 - A.adjoint) (g j))) c C) ∧
        IsStablyRecoverableInfinite A hρ hg (ℂ ∙ w) ∧
        (∀ N : ℕ, ¬ IsStablyRecoverableFinite A hg (ℂ ∙ w) N) ∧
        (∀ N : ℕ,
          ¬ ∃ R : (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin N)) → lp (fun _ : ℕ ↦ ℂ) 2,
            ∀ x₀ : lp (fun _ : ℕ ↦ ℂ) 2, ∀ u ∈ (ℂ ∙ w),
              R (finiteDataCLM A hg N (x₀, u)) = u) := by
  refine ⟨lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), not_finiteDimensional_lp_nat_two,
    realDiagCLM harmonicEigenSeq harmonicEigenSeq_mem_Ioo,
    spectralRadius_realDiagCLM_harmonicEigenSeq_lt_one, geomSourceVec,
    ‖diagSampleVec harmonicEigenSeq harmonicEigenSeq_mem_Ioo‖ ^ 2,
    singleSensorSeq (diagSampleVec harmonicEigenSeq harmonicEigenSeq_mem_Ioo),
    isBesselFamily_singleSensorSeq (diagSampleVec harmonicEigenSeq harmonicEigenSeq_mem_Ioo),
    geomSourceVec_ne_zero, inferInstance, bot_lt_geomSourceSubspace, geomSourceSubspace_lt_top,
    rank_geomSourceSubspace, one_notMem_spectrum_realDiagCLM_harmonicEigenSeq,
    ⟨1 / 3, 1 / 3, isHilbertFrame_projectedResolvent_harmonicEigenSeq⟩,
    isStablyRecoverableInfinite_harmonicEigenSeq,
    not_isStablyRecoverableFinite_harmonicEigenSeq,
    not_exists_recovery_map_harmonicEigenSeq⟩

end HarmonicSharpnessWitness

end Papers.arxiv_2401_15450
end
