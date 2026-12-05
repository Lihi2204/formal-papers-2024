module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianghao Cao, Thomas O'Leary-Roseberry,
   Omar Ghattas, "Derivative-informed neural operator acceleration of geometric MCMC for
   infinite-dimensional Bayesian inverse problems", arXiv:2403.08220v2,
   https://arxiv.org/abs/2403.08220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08220.ApproximationError
public import Papers.arxiv_2403_08220.SurrogateMCMC

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Compiled-Source Discrepancy Counterexamples and Non-Vacuity Witnesses

Compiling counterexamples on genuine infinite-dimensional Hilbert-space and Gaussian-prior
carriers (`ℓ²(ℕ, ℝ)` with `l2DiagCov` and `priorMeasure l2DiagCov`, `EuclideanSpace ℝ (Fin 1)`
with `C_n_inv = 1`) for the compiled-source discrepancies identified in `arXiv:2403.08220v2`,
together with
joint-satisfiability non-vacuity witnesses for the headline theorems in `GaussianSobolev`,
`ApproximationError`, `ProposalSplitting`, `SurrogateRadonNikodym`, and `SurrogateMCMC`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProduct NNReal Real RealInnerProductSpace Topology lp

namespace Papers.arxiv_2403_08220

local notation:max "Eucl " r:max => EuclideanSpace ℝ (Fin r)
local notation "I1" => (1 : Eucl 1 →L[ℝ] Eucl 1)

/-! ### Private Canonical Helpers on `ℓ²(ℕ, ℝ)` -/

section Helpers

private abbrev lamL2 (n : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ (n + 1)

private lemma lamL2_pos (n : ℕ) : 0 < lamL2 n := by positivity

private lemma l2DiagCov_apply_basis (n : ℕ) :
    l2DiagCov (l2StdBasis n) = lamL2 n • l2StdBasis n :=
  ProbabilityTheory.hilbertBasisDiagCLM_apply_basis l2StdBasis l2DiagCov_memℓp n

private lemma tsum_lamL2 : (∑' n : ℕ, lamL2 n) = 1 := by
  have hgeom : HasSum (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) (1 - (2 : ℝ)⁻¹)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmul : HasSum (fun n : ℕ ↦ lamL2 n) ((2 : ℝ)⁻¹ * (1 - (2 : ℝ)⁻¹)⁻¹) :=
    (hgeom.mul_left (2 : ℝ)⁻¹).congr_fun fun n ↦ by dsimp only [lamL2]; ring
  rw [hmul.tsum_eq]; norm_num

private lemma tsum_lamL2_sq : (∑' n : ℕ, (lamL2 n) ^ 2) = 1 / 3 := by
  have hgeom : HasSum (fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ n) (1 - (4 : ℝ)⁻¹)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hmul : HasSum (fun n : ℕ ↦ (lamL2 n) ^ 2) ((4 : ℝ)⁻¹ * (1 - (4 : ℝ)⁻¹)⁻¹) :=
    (hgeom.mul_left (4 : ℝ)⁻¹).congr_fun fun n ↦ by
      dsimp only [lamL2]
      rw [← pow_mul, mul_comm (n + 1) 2, pow_mul, pow_succ']; norm_num
  rw [hmul.tsum_eq]; norm_num

private lemma operatorTrace_l2DiagCov : l2DiagCov.operatorTrace = 1 := by
  have hsum : Summable (fun n : ℕ ↦ |lamL2 n|) :=
    ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left
      (2 : ℝ)⁻¹).congr fun n ↦ by rw [abs_of_pos (lamL2_pos n)]; dsimp only [lamL2]; ring
  exact (ProbabilityTheory.operatorTrace_hilbertBasisDiagCLM l2StdBasis hsum).trans tsum_lamL2

private lemma isObsONB_single_one :
    IsObsONB (1 : Eucl 1 →L[ℝ] Eucl 1) (fun _ : Fin 1 ↦ EuclideanSpace.single 0 (1 : ℝ)) := by
  rw [isObsONB_iff]; intro i j; fin_cases i; fin_cases j; simp [obsWeightedInner_apply]

private def kleL2Basis : HilbertBasis ℕ ℝ (CMParamSpace l2DiagCov) := by
  have hC : 0 ≤ l2DiagCov := ContinuousLinearMap.nonneg_iff_isPositive.mpr l2DiagCov_isPositive
  let ψ : ℕ → CMParamSpace l2DiagCov := fun j ↦
    (√(lamL2 j))⁻¹ • l2DiagCov.energyEmbedding (l2StdBasis j)
  have horth : Orthonormal ℝ ψ := by
    rw [orthonormal_iff_ite]; intro i j; dsimp only [ψ]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      l2DiagCov.inner_energyEmbedding hC, l2DiagCov_apply_basis j, inner_smul_right]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl),
        real_inner_self_eq_norm_sq, l2StdBasis.orthonormal.1 i, one_pow, mul_one]
      have hs : √(lamL2 i) ≠ 0 := (Real.sqrt_pos.mpr (lamL2_pos i)).ne'
      field_simp [hs]; exact (Real.sq_sqrt (lamL2_pos i).le).symm
    · rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (hij heq), l2StdBasis.orthonormal.2 hij]; ring
  have hspan : ⊤ ≤ (Submodule.span ℝ (Set.range ψ)).topologicalClosure := by
    rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro h hh
    have hη (j : ℕ) : ⟪l2StdBasis j, cmEmbedding l2DiagCov h⟫_ℝ = 0 := by
      have h0 : ⟪ψ j, h⟫_ℝ = 0 :=
        hh (ψ j) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩))
      rw [inner_smul_left, RCLike.conj_to_real] at h0
      have h1 := (mul_eq_zero.mp h0).resolve_left
        (inv_ne_zero (Real.sqrt_pos.mpr (lamL2_pos j)).ne')
      rw [real_inner_comm, inner_cmEmbedding_energyEmbedding l2DiagCov h (l2StdBasis j),
        real_inner_comm]
      exact h1
    have hcm0 : cmEmbedding l2DiagCov h = 0 := by
      apply l2StdBasis.repr.injective; ext j; simp [l2StdBasis.repr_apply_apply, hη j]
    exact cmEmbedding_injective l2DiagCov (hcm0.trans (map_zero _).symm)
  exact HilbertBasis.mk horth hspan

private lemma kleL2Basis_apply (j : ℕ) :
    kleL2Basis j = (√(lamL2 j))⁻¹ • l2DiagCov.energyEmbedding (l2StdBasis j) := by
  simp [kleL2Basis]

private lemma cmEmbedding_kleL2Basis (j : ℕ) :
    cmEmbedding l2DiagCov (kleL2Basis j) = √(lamL2 j) • l2StdBasis j := by
  have hC : 0 ≤ l2DiagCov := ContinuousLinearMap.nonneg_iff_isPositive.mpr l2DiagCov_isPositive
  rw [kleL2Basis_apply, map_smul, cmEmbedding_energyEmbedding hC, l2DiagCov_apply_basis j,
    smul_smul]
  congr 1
  have hs : √(lamL2 j) ≠ 0 := (Real.sqrt_pos.mpr (lamL2_pos j)).ne'
  field_simp [hs]; exact (Real.sq_sqrt (lamL2_pos j).le).symm

private def coord0Map : ℓ^2(ℕ, ℝ) →L[ℝ] Eucl 1 :=
  (innerSL ℝ (l2StdBasis 0)).smulRight (EuclideanSpace.single 0 (1 : ℝ))

private lemma coord0Map_apply (m : ℓ^2(ℕ, ℝ)) :
    coord0Map m = EuclideanSpace.single 0 (m 0) := by
  ext i; fin_cases i; simp [coord0Map, l2StdBasis_inner, EuclideanSpace.single]

private def coord0Deriv : ℓ^2(ℕ, ℝ) → CMParamSpace l2DiagCov →L[ℝ] Eucl 1 :=
  fun _ ↦ coord0Map ∘L cmEmbedding l2DiagCov

private lemma norm_single_fin1 (a : ℝ) : ‖EuclideanSpace.single (0 : Fin 1) a‖ = |a| := by
  rw [PiLp.norm_eq_of_L2]; simp [EuclideanSpace.single, Real.sqrt_sq_eq_abs]

private lemma coord0Map_lipschitz (m₁ m₂ : ℓ^2(ℕ, ℝ)) :
    obsWeightedNorm (1 : Eucl 1 →L[ℝ] Eucl 1)
        (EuclideanSpace.single 0 (m₁ 0) - EuclideanSpace.single 0 (m₂ 0)) ≤
      (1 : ℝ) * ‖m₁ - m₂‖ := by
  rw [← coord0Map_apply m₁, ← coord0Map_apply m₂, obsWeightedNorm_def, obsWeightedNormSq_apply,
    one_apply_eq_self, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), ← map_sub,
    coord0Map_apply, norm_single_fin1, ← l2StdBasis_inner, one_mul]
  calc |⟪l2StdBasis 0, m₁ - m₂⟫_ℝ|
      ≤ ‖l2StdBasis 0‖ * ‖m₁ - m₂‖ := abs_real_inner_le_norm _ _
    _ = ‖m₁ - m₂‖ := by rw [l2StdBasis.orthonormal.1 0, one_mul]

private lemma memGaussianH1_coord0 :
    let mL2 : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have hBorel : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have hSep : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    MemGaussianH1 l2DiagCov (1 : Eucl 1 →L[ℝ] Eucl 1)
      (fun m ↦ EuclideanSpace.single 0 (m 0))
      (fun _ ↦ ((innerSL ℝ (l2StdBasis 0)).smulRight (EuclideanSpace.single 0 (1 : ℝ))) ∘L
        cmEmbedding l2DiagCov) := by
  intro mL2 hBorel hSep
  have hfun : (fun m : ℓ^2(ℕ, ℝ) ↦ EuclideanSpace.single (0 : Fin 1) (m 0)) = coord0Map :=
    funext fun m ↦ (coord0Map_apply m).symm
  rw [hfun]
  refine ⟨fun δm ↦ ae_of_all _ fun m ↦ ?_, fun v ↦ ?_⟩
  · have hpt : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        obsWeightedNorm (1 : Eucl 1 →L[ℝ] Eucl 1)
          (t⁻¹ • (coord0Map (m + t • cmEmbedding l2DiagCov δm) - coord0Map m) -
            coord0Deriv m δm) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [map_add, map_smul, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]
      simp [coord0Deriv, obsWeightedNorm_def, obsWeightedNormSq_apply]
    exact tendsto_const_nhds.congr' (hpt.mono fun _ h ↦ h.symm)
  · have hval : (fun m : ℓ^2(ℕ, ℝ) ↦
        obsWeightedInner (1 : Eucl 1 →L[ℝ] Eucl 1) v (coord0Map m)) =
        fun m ↦ ⟪v.ofLp 0 • l2StdBasis 0, m⟫_ℝ := funext fun m ↦ by
      rw [obsWeightedInner_apply, one_apply_eq_self, coord0Map_apply,
        EuclideanSpace.inner_single_right, conj_trivial, real_inner_smul_left, l2StdBasis_inner]
      ring
    have hgrad : (fun m : ℓ^2(ℕ, ℝ) ↦
        stochasticAdjoint l2DiagCov (1 : Eucl 1 →L[ℝ] Eucl 1) (coord0Deriv m) v) =
        fun _ ↦ l2DiagCov.energyEmbedding (v.ofLp 0 • l2StdBasis 0) := funext fun m ↦ by
      refine ext_inner_right ℝ fun h ↦ ?_
      rw [inner_stochasticAdjoint l2DiagCov ContinuousLinearMap.isPositive_one.isSelfAdjoint,
        obsWeightedInner_apply, one_apply_eq_self, coord0Deriv,
        ContinuousLinearMap.comp_apply, coord0Map_apply, EuclideanSpace.inner_single_left,
        conj_trivial, ← l2StdBasis_inner, real_inner_comm (cmEmbedding l2DiagCov h) (l2StdBasis 0),
        inner_cmEmbedding_energyEmbedding l2DiagCov h (l2StdBasis 0), map_smul,
        real_inner_smul_left, real_inner_comm h]
      ring
    change MemGaussianH1Scalar l2DiagCov
      (fun m ↦ obsWeightedInner (1 : Eucl 1 →L[ℝ] Eucl 1) v (coord0Map m))
      (fun m ↦ stochasticAdjoint l2DiagCov (1 : Eucl 1 →L[ℝ] Eucl 1) (coord0Deriv m) v)
    rw [hval, hgrad]
    exact memGaussianH1Scalar_inner l2DiagCov (v.ofLp 0 • l2StdBasis 0)

private lemma expectedPPGNH_coord0_eig (j : ℕ) :
    let mL2 : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have hBorel : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have hSep : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    expectedPPGNH (priorMeasure l2DiagCov) l2DiagCov (1 : Eucl 1 →L[ℝ] Eucl 1)
        (fun _ ↦ ((innerSL ℝ (l2StdBasis 0)).smulRight (EuclideanSpace.single 0 (1 : ℝ))) ∘L
          cmEmbedding l2DiagCov)
        (kleL2Basis j) =
      (if j = 0 then (1 / 2 : ℝ) else 0) • kleL2Basis j := by
  intro mL2 hBorel hSep
  have hG := memGaussianH1_coord0
  have hCn : (1 : Eucl 1 →L[ℝ] Eucl 1).IsPositive := ContinuousLinearMap.isPositive_one
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_expectedPPGNH_eq_integral (priorMeasure l2DiagCov) l2DiagCov hCn
      (hG.integrable_obsHSNormSq hCn isUnit_one)
      (hG.integrable_obsWeightedInner_deriv hCn isUnit_one)]
  have hconst (m : ℓ^2(ℕ, ℝ)) :
      obsWeightedInner (1 : Eucl 1 →L[ℝ] Eucl 1) (coord0Deriv m (kleL2Basis j))
          (coord0Deriv m v) =
        ⟪(if j = 0 then (1 / 2 : ℝ) else 0) • kleL2Basis j, v⟫_ℝ := by
    rw [obsWeightedInner_apply, one_apply_eq_self, coord0Deriv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, coord0Map_apply,
      coord0Map_apply, EuclideanSpace.inner_single_left, conj_trivial,
      show (EuclideanSpace.single (0 : Fin 1) (cmEmbedding l2DiagCov v 0)).ofLp 0 =
        cmEmbedding l2DiagCov v 0 by simp [EuclideanSpace.single],
      ← l2StdBasis_inner, ← l2StdBasis_inner, cmEmbedding_kleL2Basis j, real_inner_smul_right]
    by_cases hj : j = 0
    · subst hj
      rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl),
        real_inner_self_eq_norm_sq, l2StdBasis.orthonormal.1 0, one_pow, mul_one,
        real_inner_comm (cmEmbedding l2DiagCov v) (l2StdBasis 0),
        inner_cmEmbedding_energyEmbedding,
        real_inner_smul_left, kleL2Basis_apply 0, real_inner_smul_left, real_inner_comm v]
      have hlam : lamL2 0 = 1 / 2 := by norm_num [lamL2]
      have hs : √(lamL2 0) ≠ 0 := (Real.sqrt_pos.mpr (lamL2_pos 0)).ne'
      rw [hlam] at hs ⊢; field_simp [hs]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
    · rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (hj heq),
        l2StdBasis.orthonormal.2 (Ne.symm hj)]
      simp
  change (∫ m, obsWeightedInner (1 : Eucl 1 →L[ℝ] Eucl 1) (coord0Deriv m (kleL2Basis j))
      (coord0Deriv m v) ∂(priorMeasure l2DiagCov)) =
    ⟪(if j = 0 then (1 / 2 : ℝ) else 0) • kleL2Basis j, v⟫_ℝ
  simp_rw [hconst]; simp [integral_const]

private lemma integral_coord0_sq :
    let mL2 : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have hBorel : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have hSep : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    ∫ m : ℓ^2(ℕ, ℝ), (m 0) ^ 2 ∂(priorMeasure l2DiagCov) = 1 / 2 := by
  intro mL2 hBorel hSep
  have hcov : ProbabilityTheory.centeredCovarianceOperator (priorMeasure l2DiagCov) = l2DiagCov :=
    ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian 0
      l2DiagCov_isPositive l2DiagCov_mem_traceClass
  have hmean : (priorMeasure l2DiagCov)[id] = 0 :=
    ProbabilityTheory.integral_id_hilbertGaussian 0 l2DiagCov
  have hinner := ProbabilityTheory.inner_centeredCovarianceOperator_eq_integral
    (IsGaussian.memLp_two_id (μ := priorMeasure l2DiagCov)) (l2StdBasis 0) (l2StdBasis 0)
  rw [hcov, l2DiagCov_apply_basis 0, real_inner_smul_left, real_inner_self_eq_norm_sq,
    l2StdBasis.orthonormal.1 0, one_pow, mul_one, hmean] at hinner
  have hsq : (fun m : ℓ^2(ℕ, ℝ) ↦ ⟪m - 0, l2StdBasis 0⟫_ℝ * ⟪m - 0, l2StdBasis 0⟫_ℝ) =
      fun m ↦ (m 0) ^ 2 := funext fun m ↦ by
    rw [sub_zero, real_inner_comm, l2StdBasis_inner, sq]
  rw [hsq] at hinner; rw [← hinner]; norm_num [lamL2]

private lemma kleRank1_orthonormal :
    Orthonormal ℝ (kleCMBasis l2DiagCov (fun _ : Fin 1 ↦ (2 : ℝ)⁻¹)
      (fun _ : Fin 1 ↦ l2StdBasis 0)) := by
  have hC : 0 ≤ l2DiagCov := ContinuousLinearMap.nonneg_iff_isPositive.mpr l2DiagCov_isPositive
  refine orthonormal_kleCMBasis hC ?_ (fun _ ↦ by norm_num) (fun j ↦ ?_)
  · rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j
    simp [l2StdBasis.orthonormal.1 0]
  · fin_cases j; simpa [lamL2] using l2DiagCov_apply_basis 0

private lemma kleRank1_paramDecoderM_encoderM_basis0 :
    let ψ := kleCMBasis l2DiagCov (fun _ : Fin 1 ↦ (2 : ℝ)⁻¹) (fun _ : Fin 1 ↦ l2StdBasis 0)
    let E_r := kleEncoderM (fun _ : Fin 1 ↦ (2 : ℝ)⁻¹) (fun _ : Fin 1 ↦ l2StdBasis 0)
    paramDecoderM l2DiagCov ψ (E_r (l2StdBasis 0)) = l2StdBasis 0 := by
  intro ψ E_r
  have hC : 0 ≤ l2DiagCov := ContinuousLinearMap.nonneg_iff_isPositive.mpr l2DiagCov_isPositive
  have hψ0 : cmEmbedding l2DiagCov (ψ 0) = √((2 : ℝ)⁻¹) • l2StdBasis 0 :=
    cmEmbedding_kleCMBasis hC (fun _ ↦ by norm_num)
      (fun _ ↦ by simpa [lamL2] using l2DiagCov_apply_basis 0) 0
  rw [paramDecoderM_apply, paramDecoder_apply, Fin.sum_univ_one, map_smul, hψ0,
    kleEncoderM_apply, WithLp.ofLp_toLp, real_inner_self_eq_norm_sq, l2StdBasis.orthonormal.1 0,
    one_pow, mul_one, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', one_smul]

end Helpers

/-! ### Part 1: Compiled-Source Discrepancy Counterexamples -/

/-- **Erratum 1 counterexample (`sec_02.tex:33`, `ass:gauss_noise`)**: the printed partition
formula `z(y) = ∫ Φ^y(m) dμ(m)` omits `\exp(-\cdot)`. For `G = 0`, `y = 0`, `C_n_inv = 1`, and
`C_pr = l2DiagCov` on `ℓ²(ℕ, ℝ)`, the printed integral evaluates to `0`, whereas the true
posterior normalizing constant `posteriorPartition` equals `1`. -/
theorem erratum_partition_formula_counterexample :
    let mL2 : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have hBorel : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have hSep : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    let Φ := dataMisfit (1 : Eucl 1 →L[ℝ] Eucl 1) (fun _ : ℓ^2(ℕ, ℝ) ↦ (0 : Eucl 1)) 0
    (∫ m, Φ m ∂(priorMeasure l2DiagCov)) = 0 ∧
      posteriorPartition (priorMeasure l2DiagCov) Φ = 1 ∧
      (∫ m, Φ m ∂(priorMeasure l2DiagCov)) ≠ posteriorPartition (priorMeasure l2DiagCov) Φ := by
  intro mL2 hBorel hSep Φ
  have hΦ : ∀ m, Φ m = 0 := fun m ↦ by simp [Φ, dataMisfit_apply, obsWeightedNormSq_apply]
  have hint : (∫ m, Φ m ∂(priorMeasure l2DiagCov)) = 0 := by simp [hΦ]
  have hZ : posteriorPartition (priorMeasure l2DiagCov) Φ = 1 := by
    rw [posteriorPartition_def]; simp [hΦ, integral_const]
  exact ⟨hint, hZ, by rw [hint, hZ]; norm_num⟩

/-- **Erratum 2 counterexample (`sec_02.tex:127`, `eq:pCN_proposal`)**: the printed one-sided
condition `s ≤ 1` allows `s = -2`, for which `1 - s ^ 2 = -3 < 0` and `(1 - s ^ 2) • l2DiagCov`
fails positivity on `ℓ²(ℕ, ℝ)`, so it cannot define a Gaussian covariance operator. -/
theorem erratum_pcn_step_size_counterexample :
    (-2 : ℝ) ≤ 1 ∧ 1 - (-2 : ℝ) ^ 2 < 0 ∧ ¬ ((1 - (-2 : ℝ) ^ 2) • l2DiagCov).IsPositive := by
  refine ⟨by norm_num, by norm_num, fun hpos ↦ ?_⟩
  have hnn := hpos.inner_nonneg_left (l2StdBasis 0)
  rw [smul_apply, real_inner_smul_left, l2DiagCov_apply_basis 0, real_inner_smul_left,
    real_inner_self_eq_norm_sq, l2StdBasis.orthonormal.1 0] at hnn
  norm_num [lamL2] at hnn

/-- **Erratum 3 counterexample (`sec_03.tex:39`, `thm:log-sobolev`)**: the printed log-Sobolev
inequality contains an extraneous inner `\ln` inside `\ln(E[\ln(S^2)])`. For the strictly positive
constant function `S(m) = exp(1)` on `(ℓ²(ℕ, ℝ), priorMeasure l2DiagCov)`, `S ∈ H¹_μ` with
`DS = 0`, the LHS is `exp(2)`, while the printed RHS is `(1/2) exp(2) log(2) < exp(2)`. -/
theorem erratum_logSobolev_extra_log_counterexample :
    let mL2 : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have hBorel : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have hSep : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    let μ := priorMeasure l2DiagCov
    let S : ℓ^2(ℕ, ℝ) → ℝ := fun _ ↦ Real.exp 1
    let DS : ℓ^2(ℕ, ℝ) → CMParamSpace l2DiagCov := fun _ ↦ 0
    MemGaussianH1Scalar l2DiagCov S DS ∧
      (∀ m, 0 < S m) ∧
      (∫ m, S m ^ 2 * Real.log |S m| ∂μ) = Real.exp 2 ∧
      (∫ m, ‖DS m‖ ^ 2 ∂μ) = 0 ∧
      (1 / 2 : ℝ) * (∫ m, S m ^ 2 ∂μ) * Real.log (∫ m, Real.log (S m ^ 2) ∂μ) =
        (1 / 2 : ℝ) * Real.exp 2 * Real.log 2 ∧
      (∫ m, ‖DS m‖ ^ 2 ∂μ) +
        (1 / 2 : ℝ) * (∫ m, S m ^ 2 ∂μ) * Real.log (∫ m, Real.log (S m ^ 2) ∂μ) <
        ∫ m, S m ^ 2 * Real.log |S m| ∂μ := by
  intro mL2 hBorel hSep μ S DS
  have hsq : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hlhs : (∫ m, S m ^ 2 * Real.log |S m| ∂μ) = Real.exp 2 := by
    simp [S, abs_of_pos (Real.exp_pos 1), hsq, integral_const]
  have hgrad : (∫ m, ‖DS m‖ ^ 2 ∂μ) = 0 := by simp [DS]
  have hterm : (1 / 2 : ℝ) * (∫ m, S m ^ 2 ∂μ) * Real.log (∫ m, Real.log (S m ^ 2) ∂μ) =
      (1 / 2 : ℝ) * Real.exp 2 * Real.log 2 := by simp [S, hsq, integral_const]
  have hlog2 : Real.log 2 < 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨memGaussianH1Scalar_const l2DiagCov (Real.exp 1), fun _ ↦ Real.exp_pos 1,
    hlhs, hgrad, hterm, ?_⟩
  rw [hlhs, hgrad, hterm, zero_add]; nlinarith [Real.exp_pos 2, hlog2]

/-- **Erratum 4 counterexample (`appendix.tex:50-54`, `eq:error_misfit`)**: the
printed constant `‖exp(-Φ̃)‖_{L^∞_μ} ‖(G + G̃)/2 - y‖_{L²_μ}` omits `z(y)⁻¹` and evaluates the
likelihood factor at `Φ̃` rather than `Φ`. For constant maps `G ≡ 2` and `G̃ ≡ 4` on
`(ℓ²(ℕ, ℝ), priorMeasure l2DiagCov)` with `y = 0` and `C_n_inv = 1`, the posterior `L¹` misfit
error is `6`, while the printed upper bound evaluates to `6 exp(-8) < 6`. -/
theorem erratum_misfit_error_constant_counterexample :
    let mL2 : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have hBorel : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have hSep : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    let G : ℓ^2(ℕ, ℝ) → Eucl 1 := fun _ ↦ EuclideanSpace.single 0 (2 : ℝ)
    let G_tilde : ℓ^2(ℕ, ℝ) → Eucl 1 := fun _ ↦ EuclideanSpace.single 0 (4 : ℝ)
    let μ := priorMeasure l2DiagCov
    let Φ := dataMisfit (1 : Eucl 1 →L[ℝ] Eucl 1) G 0
    let Φ_tilde := dataMisfit (1 : Eucl 1 →L[ℝ] Eucl 1) G_tilde 0
    (∫ m, |misfitError (1 : Eucl 1 →L[ℝ] Eucl 1) G G_tilde 0 m| ∂(posteriorMeasure μ Φ)) = 6 ∧
      eLpNorm (fun m ↦ Real.exp (-Φ_tilde m)) ∞ μ = ENNReal.ofReal (Real.exp (-8)) ∧
      l2PriorNorm μ (1 : Eucl 1 →L[ℝ] Eucl 1) (fun m ↦ (1 / 2 : ℝ) • (G m + G_tilde m) - 0) = 3 ∧
      l2PriorNorm μ (1 : Eucl 1 →L[ℝ] Eucl 1) (fun m ↦ G m - G_tilde m) = 2 ∧
      (eLpNorm (fun m ↦ Real.exp (-Φ_tilde m)) ∞ μ).toReal *
          l2PriorNorm μ (1 : Eucl 1 →L[ℝ] Eucl 1) (fun m ↦ (1 / 2 : ℝ) • (G m + G_tilde m) - 0) *
          l2PriorNorm μ (1 : Eucl 1 →L[ℝ] Eucl 1) (fun m ↦ G m - G_tilde m) <
        ∫ m, |misfitError (1 : Eucl 1 →L[ℝ] Eucl 1) G G_tilde 0 m| ∂(posteriorMeasure μ Φ) := by
  intro mL2 hBorel hSep G G_tilde μ Φ Φ_tilde
  have hsingle_sq (a : ℝ) : obsWeightedNormSq I1 (EuclideanSpace.single (0 : Fin 1) a) = a ^ 2 := by
    simp [obsWeightedNormSq_apply, sq]
  have hΦ (m : ℓ^2(ℕ, ℝ)) : Φ m = 2 := by
    have hsub : (0 : Eucl 1) - G m = EuclideanSpace.single 0 (-2 : ℝ) := by
      ext i; fin_cases i; simp [G, EuclideanSpace.single]
    dsimp only [Φ]; rw [dataMisfit_apply, hsub, hsingle_sq]; norm_num
  have hΦt (m : ℓ^2(ℕ, ℝ)) : Φ_tilde m = 8 := by
    have hsub : (0 : Eucl 1) - G_tilde m = EuclideanSpace.single 0 (-4 : ℝ) := by
      ext i; fin_cases i; simp [G_tilde, EuclideanSpace.single]
    dsimp only [Φ_tilde]; rw [dataMisfit_apply, hsub, hsingle_sq]; norm_num
  have hprob : IsProbabilityMeasure (posteriorMeasure μ Φ) :=
    isProbabilityMeasure_posteriorMeasure μ
      (by rw [show Φ = fun _ ↦ (2 : ℝ) from funext hΦ]; exact measurable_const)
      (fun m ↦ by rw [hΦ]; norm_num)
  have hlhs : (∫ m, |misfitError I1 G G_tilde 0 m| ∂(posteriorMeasure μ Φ)) = 6 := by
    have hpt (m : ℓ^2(ℕ, ℝ)) : |misfitError I1 G G_tilde 0 m| = 6 := by
      rw [misfitError_apply]; change |Φ m - Φ_tilde m| = 6; rw [hΦ, hΦt]; norm_num
    simp_rw [hpt]; simp [integral_const]
  have hlinf : eLpNorm (fun m ↦ Real.exp (-Φ_tilde m)) ∞ μ = ENNReal.ofReal (Real.exp (-8)) := by
    rw [show (fun m : ℓ^2(ℕ, ℝ) ↦ Real.exp (-Φ_tilde m)) = fun _ ↦ Real.exp (-8) from
        funext fun m ↦ by rw [hΦt],
      eLpNorm_const (Real.exp (-8)) ENNReal.top_ne_zero (IsProbabilityMeasure.ne_zero μ)]
    simp [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos (-8))]
  have havg : l2PriorNorm μ I1 (fun m ↦ (1 / 2 : ℝ) • (G m + G_tilde m) - 0) = 3 := by
    have hpt (m : ℓ^2(ℕ, ℝ)) :
        (1 / 2 : ℝ) • (G m + G_tilde m) - 0 = EuclideanSpace.single 0 (3 : ℝ) := by
      ext i; fin_cases i; simp [G, G_tilde, EuclideanSpace.single]; norm_num
    rw [l2PriorNorm_def, l2PriorNormSq_def]; simp_rw [hpt, hsingle_sq]; simp [integral_const]
  have hdiff : l2PriorNorm μ I1 (fun m ↦ G m - G_tilde m) = 2 := by
    have hpt (m : ℓ^2(ℕ, ℝ)) : G m - G_tilde m = EuclideanSpace.single 0 (-2 : ℝ) := by
      ext i; fin_cases i; simp [G, G_tilde, EuclideanSpace.single]; norm_num
    rw [l2PriorNorm_def, l2PriorNormSq_def]; simp_rw [hpt, hsingle_sq]; simp [integral_const]
  refine ⟨hlhs, hlinf, havg, hdiff, ?_⟩
  rw [hlhs, hlinf, havg, hdiff, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-8 : ℝ) < 0)]

/-- **Erratum 5 counterexample (`sec_04.tex:254, 258` and `appendix.tex:116, 128`,
`prop:kle_error`)**: the printed KLE bounds square the prior covariance eigenvalues `λ_j^{KLE}`.
On `(ℓ²(ℕ, ℝ), l2DiagCov)` with `lam_KLE n = 2 ^ (-(n + 1))`, `C_n_inv = 1`, `r = 0`, and the
`1`-Lipschitz linear map `G(m) = single 0 (m 0)`:
1. `∫ ‖m‖² dμ = ∑' n, lam_KLE n = 1 > 1 / 3 = ∑' n, (lam_KLE n)²` (disproving `appendix.tex:116`);
2. `‖G - G_0‖_{L²_μ} = √(1 / 2) > √(1 / 3) = 1 * √(∑' j, (lam_KLE j)²)` (disproving
   `sec_04.tex:254`);
3. `∑' j, lam_DIS j = 1 / 2 > 1 / 3 = 1² * ∑' j, (lam_KLE j)²` (disproving `sec_04.tex:258`). -/
theorem erratum_kle_eigenvalue_sq_counterexample :
    let mL2 : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have hBorel : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have hSep : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    let lam_KLE : ℕ → ℝ := fun n ↦ ((2 : ℝ)⁻¹) ^ (n + 1)
    let G : ℓ^2(ℕ, ℝ) → Eucl 1 := fun m ↦ EuclideanSpace.single 0 (m 0)
    let DG : ℓ^2(ℕ, ℝ) → CMParamSpace l2DiagCov →L[ℝ] Eucl 1 :=
      fun _ ↦ ((innerSL ℝ (l2StdBasis 0)).smulRight (EuclideanSpace.single 0 (1 : ℝ))) ∘L
        cmEmbedding l2DiagCov
    let lam_DIS : ℕ → ℝ := fun j ↦ if j = 0 then (1 / 2 : ℝ) else 0
    let μ := priorMeasure l2DiagCov
    (∀ m₁ m₂, obsWeightedNorm I1 (G m₁ - G m₂) ≤ (1 : ℝ) * ‖m₁ - m₂‖) ∧
      MemGaussianH1 l2DiagCov I1 G DG ∧
      (∃ b_DIS : HilbertBasis ℕ ℝ (CMParamSpace l2DiagCov),
        ∀ j, expectedPPGNH μ l2DiagCov I1 DG (b_DIS j) = lam_DIS j • b_DIS j) ∧
      (∫ m, ‖m‖ ^ 2 ∂μ) = 1 ∧
      (∑' j : ℕ, (lam_KLE j) ^ 2) = 1 / 3 ∧
      (∑' j : ℕ, (lam_KLE j) ^ 2) < ∫ m, ‖m‖ ^ 2 ∂μ ∧
      (1 : ℝ) * Real.sqrt (∑' j : ℕ, (lam_KLE (0 + j)) ^ 2) <
        l2PriorNorm μ I1 (fun m ↦ G m - optimalReducedMap μ 0 G m) ∧
      (1 : ℝ) ^ 2 * (∑' j : ℕ, (lam_KLE (0 + j)) ^ 2) < ∑' j : ℕ, lam_DIS (0 + j) := by
  intro mL2 hBorel hSep lam_KLE G DG lam_DIS μ
  have hmean : μ[id] = 0 := ProbabilityTheory.integral_id_hilbertGaussian 0 l2DiagCov
  have hnorm_sq : (∫ m, ‖m‖ ^ 2 ∂μ) = 1 := by
    have htr := ProbabilityTheory.operatorTrace_centeredCovarianceOperator
      (IsGaussian.memLp_two_id (μ := μ))
    have hcov : ProbabilityTheory.centeredCovarianceOperator μ = l2DiagCov :=
      ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian 0
        l2DiagCov_isPositive l2DiagCov_mem_traceClass
    rw [hcov, hmean] at htr; simp only [sub_zero] at htr
    rw [← htr, operatorTrace_l2DiagCov]
  have hopt0 (m : ℓ^2(ℕ, ℝ)) : optimalReducedMap μ 0 G m = 0 := by
    rw [optimalReducedMap_apply]
    simp only [zero_apply, sub_zero, one_apply_eq_self, zero_add]
    have hcomm := coord0Map.integral_comp_comm ((IsGaussian.memLp_two_id (μ := μ)).integrable
      one_le_two)
    simp_rw [show ∀ x : ℓ^2(ℕ, ℝ), G x = coord0Map (id x) from fun x ↦ (coord0Map_apply x).symm]
    rw [hcomm, hmean, map_zero]
  have hl2 : l2PriorNorm μ I1 (fun m ↦ G m - optimalReducedMap μ 0 G m) = √(1 / 2) := by
    rw [l2PriorNorm_def, l2PriorNormSq_def]; congr 1
    have hpt (m : ℓ^2(ℕ, ℝ)) :
        obsWeightedNormSq I1 (G m - optimalReducedMap μ 0 G m) = (m 0) ^ 2 := by
      rw [hopt0 m, sub_zero, obsWeightedNormSq_apply, one_apply_eq_self]
      dsimp only [G]; simp [EuclideanSpace.single, sq]
    simp_rw [hpt]; exact integral_coord0_sq
  have hDIS_sum : (∑' j : ℕ, lam_DIS (0 + j)) = 1 / 2 := by
    simp_rw [zero_add]
    rw [tsum_eq_single 0 (fun j hj ↦ by simp [lam_DIS, hj])]; simp [lam_DIS]
  have hsq_sum : (∑' j : ℕ, (lam_KLE j) ^ 2) = 1 / 3 := tsum_lamL2_sq
  refine ⟨coord0Map_lipschitz, memGaussianH1_coord0, ⟨kleL2Basis, expectedPPGNH_coord0_eig⟩,
    hnorm_sq, hsq_sum, by rw [hnorm_sq, hsq_sum]; norm_num, ?_, ?_⟩
  · simp_rw [zero_add]; rw [hl2, hsq_sum, one_mul]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [hDIS_sum]; simp_rw [zero_add]; rw [hsq_sum]; norm_num

/-- **Erratum 6 counterexample (`sec_05.tex:16`, `eq:surrogate_rppg`)**: the printed reduced
gradient formula `J_{f_{NN}}(m_r)† (V^* y - f_{NN}(m_r))` has the opposite residual sign from
`eq:ppg` and `sec_05.tex:15`. For `r = d_y = 1`, `C_pr = l2DiagCov`, `C_n_inv = 1`, `fNN = id`,
`JfNN = 1`, `y = 0`, and `m = l2StdBasis 0`, the decoded printed vector is the nonzero negative
of the true surrogate `ppg`. -/
theorem erratum_surrogate_rppg_sign_counterexample :
    let v : Fin 1 → Eucl 1 := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let ψ := kleCMBasis l2DiagCov (fun _ : Fin 1 ↦ (2 : ℝ)⁻¹) (fun _ : Fin 1 ↦ l2StdBasis 0)
    let E_r := kleEncoderM (fun _ : Fin 1 ↦ (2 : ℝ)⁻¹) (fun _ : Fin 1 ↦ l2StdBasis 0)
    let JfNN : Eucl 1 → Eucl 1 →L[ℝ] Eucl 1 := fun _ ↦ 1
    let m : ℓ^2(ℕ, ℝ) := l2StdBasis 0
    let printed_rppg : Eucl 1 := ((JfNN (E_r m))†) (obsBasisAdjoint I1 v 0 - id (E_r m))
    let true_ppg := ppg l2DiagCov I1 (rbDINO v id E_r) (rbDINOStochDeriv v JfNN ψ E_r) 0 m
    paramDecoder ψ printed_rppg = -true_ppg ∧
      true_ppg ≠ 0 ∧
      paramDecoder ψ printed_rppg ≠ true_ppg := by
  intro v ψ E_r JfNN m printed_rppg true_ppg
  have htrue : true_ppg = paramDecoder ψ (E_r m) := by
    dsimp only [true_ppg]
    rw [ppg_rbDINO_eq_paramDecoder_surrogateReducedPPG l2DiagCov isObsONB_single_one]
    simp [surrogateReducedPPG_apply, JfNN, ContinuousLinearMap.adjoint_one]
  have hpr : paramDecoder ψ printed_rppg = -paramDecoder ψ (E_r m) := by
    have hpr_eq : printed_rppg = -E_r m := by
      simp [printed_rppg, JfNN, ContinuousLinearMap.adjoint_one]
    rw [hpr_eq, map_neg]
  have hne : paramDecoder ψ (E_r m) ≠ 0 := by
    intro h0
    have hnorm := norm_paramDecoder kleRank1_orthonormal (E_r m)
    rw [h0, norm_zero] at hnorm
    have hcoord := congrArg (fun z : Eucl 1 ↦ z.ofLp 0) (norm_eq_zero.mp hnorm.symm)
    simp only [E_r, m, kleEncoderM_apply, WithLp.ofLp_toLp, real_inner_self_eq_norm_sq,
      l2StdBasis.orthonormal.1 0, one_pow, mul_one, WithLp.ofLp_zero, Pi.zero_apply] at hcoord
    exact inv_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)).ne' hcoord
  have hneg_ne : -true_ppg ≠ true_ppg := fun heq ↦ by
    have h2 : (2 : ℝ) • true_ppg = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp heq.symm
    exact (htrue ▸ hne) ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  exact ⟨by rw [hpr, htrue], htrue ▸ hne, by rw [hpr, ← htrue]; exact hneg_ne⟩

/-- **Erratum 7 counterexample (`appendix.tex:170, 178`, proof of `prop:splitting`)**: the printed
covariance factor `T_printed` uses exponent `+1/2` (`√(d_j + 1) - 1`) instead of `-1/2`
(`(d_j + 1)^{-1/2} - 1`). For `r = 1`, `C_pr = l2DiagCov`, `P_r = 1`, and `d = 3`,
`T_printed ∘L C_pr ∘L T_printed†` scales `C_pr (l2StdBasis 0)` by `4`, whereas
`surrogateLocalPostCov` scales it by `1/4`. -/
theorem erratum_cov_factor_exponent_counterexample :
    let ψ := kleCMBasis l2DiagCov (fun _ : Fin 1 ↦ (2 : ℝ)⁻¹) (fun _ : Fin 1 ↦ l2StdBasis 0)
    let E_r := kleEncoderM (fun _ : Fin 1 ↦ (2 : ℝ)⁻¹) (fun _ : Fin 1 ↦ l2StdBasis 0)
    let d : Fin 1 → ℝ := fun _ ↦ 3
    let T_printed : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
      1 + posDecoderM l2DiagCov ψ 1 ∘L diagOp (fun j ↦ √(d j + 1) - 1) ∘L posEncoderM E_r 1
    (T_printed ∘L l2DiagCov ∘L T_printed†) (l2StdBasis 0) =
        (4 : ℝ) • l2DiagCov (l2StdBasis 0) ∧
      surrogateLocalPostCov l2DiagCov ψ 1 d E_r (l2StdBasis 0) =
        (1 / 4 : ℝ) • l2DiagCov (l2StdBasis 0) ∧
      T_printed ∘L l2DiagCov ∘L T_printed† ≠ surrogateLocalPostCov l2DiagCov ψ 1 d E_r := by
  intro ψ E_r d T_printed
  have hC : 0 ≤ l2DiagCov := ContinuousLinearMap.nonneg_iff_isPositive.mpr l2DiagCov_isPositive
  have hExt : E_r ∘L cmEmbedding l2DiagCov = paramEncoderCM ψ := kleEncoderM_comp_cmEmbedding _ _ _
  have hD : diagOp (fun j : Fin 1 ↦ √(d j + 1) - 1) = 1 := by
    have hfun : (fun j : Fin 1 ↦ √(d j + 1) - 1) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by
      dsimp only [d]; rw [show (3 : ℝ) + 1 = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
      norm_num
    rw [hfun, diagOp_one]
  have hT_eq : T_printed = 1 + posDecoderM l2DiagCov ψ 1 ∘L posEncoderM E_r 1 := by
    dsimp only [T_printed]
    rw [hD, show (1 : Eucl 1 →L[ℝ] Eucl 1) ∘L posEncoderM E_r 1 = posEncoderM E_r 1 by
      rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]]
  have hAB0 : posDecoderM l2DiagCov ψ 1 (posEncoderM E_r 1 (l2StdBasis 0)) = l2StdBasis 0 := by
    simp only [posDecoderM_apply, posEncoderM_apply, ContinuousLinearMap.adjoint_one,
      one_apply_eq_self]
    exact kleRank1_paramDecoderM_encoderM_basis0
  have hT_basis0 : T_printed (l2StdBasis 0) = (2 : ℝ) • l2StdBasis 0 := by
    rw [hT_eq, add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, hAB0, two_smul]
  have hCTadj :
      l2DiagCov ∘L T_printed† =
        l2DiagCov + posDecoderM l2DiagCov ψ 1 ∘L posEncoderM E_r 1 ∘L l2DiagCov := by
    have hcomp1 : l2DiagCov ∘L (1 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) = l2DiagCov := by
      rw [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    rw [hT_eq, map_add, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_add, hcomp1, ← ContinuousLinearMap.comp_assoc l2DiagCov,
      cov_comp_adjoint_posEncoderM hC hExt, adjoint_posDecoderM hC hExt]
  have harg : (l2DiagCov ∘L T_printed†) (l2StdBasis 0) = (2 : ℝ) • l2DiagCov (l2StdBasis 0) := by
    rw [hCTadj, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      l2DiagCov_apply_basis 0, map_smul, map_smul, hAB0, ← two_smul ℝ]
  have hlhs : (T_printed ∘L l2DiagCov ∘L T_printed†) (l2StdBasis 0) =
      (4 : ℝ) • l2DiagCov (l2StdBasis 0) := by
    rw [ContinuousLinearMap.comp_apply T_printed, harg, map_smul, l2DiagCov_apply_basis 0,
      map_smul, hT_basis0, smul_smul, smul_smul, smul_smul]
    congr 1; norm_num
  have hrhs : surrogateLocalPostCov l2DiagCov ψ 1 d E_r (l2StdBasis 0) =
      (1 / 4 : ℝ) • l2DiagCov (l2StdBasis 0) := by
    rw [surrogateLocalPostCov_apply]; simp_rw [l2DiagCov_apply_basis 0]
    rw [map_smul, map_smul, map_smul]
    have hdiag : diagOp (fun j : Fin 1 ↦ d j / (d j + 1)) (posEncoderM E_r 1 (l2StdBasis 0)) =
        (3 / 4 : ℝ) • posEncoderM E_r 1 (l2StdBasis 0) := by
      ext i; fin_cases i; simp [d]; norm_num
    rw [hdiag, map_smul, hAB0, smul_smul, smul_smul, ← sub_smul]; congr 1; ring
  refine ⟨hlhs, hrhs, fun heq ↦ ?_⟩
  have hval := congrArg (fun Op : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) ↦ ⟪Op (l2StdBasis 0), l2StdBasis 0⟫_ℝ)
    heq
  rw [hlhs, hrhs, real_inner_smul_left, real_inner_smul_left, l2DiagCov_apply_basis 0,
    real_inner_smul_left, real_inner_self_eq_norm_sq, l2StdBasis.orthonormal.1 0] at hval
  norm_num [lamL2] at hval

/-- **Erratum 8 counterexample (`sec_05.tex:96`, `\widetilde{\rho_{0,r}}`)**: the printed
Radon–Nikodym derivative writes `+ ∏_j √(d_j + 1)` instead of `* ∏_j √(d_j + 1)`. For `r = 1`,
`dt = 4` (so `s = 0`), `P_r = 1`, `d = 0`, `g_r = 0`, and `m₁ = 0`, the printed formula is
identically `2`, so its integral against the pCN proposal is `2 ≠ 1` and it cannot be a
Radon–Nikodym density between probability measures. -/
theorem erratum_surrogate_rn_add_det_counterexample :
    let mL2 : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have hBorel : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have hSep : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    let dt : ℝ := 4
    let P_r : Eucl 1 →L[ℝ] Eucl 1 := 1
    let d : Fin 1 → ℝ := fun _ ↦ 0
    let g_r : Eucl 1 := 0
    let E_r := kleEncoderM (fun _ : Fin 1 ↦ (2 : ℝ)⁻¹) (fun _ : Fin 1 ↦ l2StdBasis 0)
    let s := pcnStepSize dt
    let printedRN : ℓ^2(ℕ, ℝ) → ℝ := fun m₂ ↦
      let mHat := (√(1 - s ^ 2))⁻¹ • (E_r m₂ - s • E_r 0)
      let H_r := P_r ∘L diagOp d ∘L P_r†
      Real.exp
          (-(dt / 8) *
              ∑ j : Fin 1,
                (d j + 1)⁻¹ * (d j * ((P_r†) (E_r 0)).ofLp j - ((P_r†) g_r).ofLp j) ^ 2 +
            (√dt / 2) * ⟪mHat, H_r (E_r 0) - g_r⟫_ℝ - (1 / 2 : ℝ) * ⟪mHat, H_r mHat⟫_ℝ) +
        ∏ j : Fin 1, √(d j + 1)
    s = 0 ∧
      (∀ m₂, printedRN m₂ = 2) ∧
      (∫ m₂, printedRN m₂ ∂(pcnProposalKernel l2DiagCov s 0)) = 2 ∧
      (∫⁻ m₂, ENNReal.ofReal (printedRN m₂) ∂(pcnProposalKernel l2DiagCov s 0)) ≠ 1 := by
  intro mL2 hBorel hSep dt P_r d g_r E_r s printedRN
  have hs : s = 0 := by norm_num [s, dt, pcnStepSize_def]
  have hpt (m₂ : ℓ^2(ℕ, ℝ)) : printedRN m₂ = 2 := by
    have hD : diagOp d = 0 := diagOp_zero
    simp only [printedRN, d, g_r, hD, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
      zero_apply, sub_zero, inner_zero_right, mul_zero, zero_mul, sub_self,
      add_zero, zero_add, Real.sqrt_one, Finset.prod_const_one]
    norm_num
  refine ⟨hs, hpt, by simp_rw [hpt]; simp [integral_const], ?_⟩
  simp_rw [hpt]; rw [lintegral_const, measure_univ, mul_one]; norm_num

/-! ### Part 2: Non-Vacuity / Intended-Domain Joint Satisfiability Witnesses -/

/-- **Non-vacuity witness 1 (`GaussianSobolev`)**: on `(ℓ²(ℕ, ℝ), priorMeasure l2DiagCov)`, the
non-constant scalar linear map `S(m) = m 0` and vector map `T(m) = single 0 (m 0)` satisfy
`MemGaussianH1Scalar` and `MemGaussianH1`, jointly witnessing `gaussian_logSobolev` and
`gaussian_poincare`. -/
theorem nonvacuity_gaussian_sobolev_witness :
    let mL2 : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have hBorel : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have hSep : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    let S : ℓ^2(ℕ, ℝ) → ℝ := fun m ↦ ⟪l2StdBasis 0, m⟫_ℝ
    let DS : ℓ^2(ℕ, ℝ) → CMParamSpace l2DiagCov := fun _ ↦ l2DiagCov.energyEmbedding (l2StdBasis 0)
    let T : ℓ^2(ℕ, ℝ) → Eucl 1 := fun m ↦ EuclideanSpace.single 0 (m 0)
    let DT : ℓ^2(ℕ, ℝ) → CMParamSpace l2DiagCov →L[ℝ] Eucl 1 :=
      fun _ ↦ ((innerSL ℝ (l2StdBasis 0)).smulRight (EuclideanSpace.single 0 (1 : ℝ))) ∘L
        cmEmbedding l2DiagCov
    let μ := priorMeasure l2DiagCov
    MemGaussianH1Scalar l2DiagCov S DS ∧
      MemGaussianH1 l2DiagCov (1 : Eucl 1 →L[ℝ] Eucl 1) T DT ∧
      (Integrable (fun m ↦ S m ^ 2 * Real.log |S m|) μ ∧
        ∫ m, S m ^ 2 * Real.log |S m| ∂μ ≤
          ∫ m, ‖DS m‖ ^ 2 ∂μ +
            (1 / 2 : ℝ) * (∫ m, S m ^ 2 ∂μ) * Real.log (∫ m, S m ^ 2 ∂μ)) ∧
      l2PriorNormSq μ (1 : Eucl 1 →L[ℝ] Eucl 1) (fun m ↦ T m - ∫ x, T x ∂μ) ≤
        h1DerivNormSq μ l2DiagCov (1 : Eucl 1 →L[ℝ] Eucl 1) DT := by
  intro mL2 hBorel hSep S DS T DT μ
  have hS : MemGaussianH1Scalar l2DiagCov S DS := memGaussianH1Scalar_inner l2DiagCov (l2StdBasis 0)
  have hT : MemGaussianH1 l2DiagCov (1 : Eucl 1 →L[ℝ] Eucl 1) T DT := memGaussianH1_coord0
  exact ⟨hS, hT, gaussian_logSobolev l2DiagCov_isPositive l2DiagCov_mem_traceClass hS,
    gaussian_poincare l2DiagCov_isPositive l2DiagCov_mem_traceClass
      ContinuousLinearMap.isPositive_one isUnit_one hT⟩

/-- **Non-vacuity witness 2 (`ApproximationError`)**: on `(ℓ²(ℕ, ℝ), priorMeasure l2DiagCov)` with
`C_n_inv = 1`, `r = 1`, `G(m) = single 0 (m 0)`, explicit KLE basis `l2StdBasis`, explicit DIS
eigenbasis `kleL2Basis`, and `fNN(z) = √(1/2) • z`, ALL hypotheses of `dis_l2_approximation_error`,
`kle_l2_approximation_error`, and `dis_tail_le_kle_tail` are jointly satisfied. -/
theorem nonvacuity_dis_kle_error_witness :
    let mL2 : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have hBorel : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have hSep : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    let v : Fin 1 → Eucl 1 := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let G : ℓ^2(ℕ, ℝ) → Eucl 1 := fun m ↦ EuclideanSpace.single 0 (m 0)
    let DG : ℓ^2(ℕ, ℝ) → CMParamSpace l2DiagCov →L[ℝ] Eucl 1 :=
      fun _ ↦ ((innerSL ℝ (l2StdBasis 0)).smulRight (EuclideanSpace.single 0 (1 : ℝ))) ∘L
        cmEmbedding l2DiagCov
    let lam_KLE : ℕ → ℝ := fun n ↦ ((2 : ℝ)⁻¹) ^ (n + 1)
    let lam_DIS : ℕ → ℝ := fun j ↦ if j = 0 then (1 / 2 : ℝ) else 0
    let μ := priorMeasure l2DiagCov
    let H_hat := expectedPPGNH μ l2DiagCov (1 : Eucl 1 →L[ℝ] Eucl 1) DG
    let ψ_hat := kleCMBasis l2DiagCov (fun j : Fin 1 ↦ lam_KLE j) (fun j : Fin 1 ↦ l2StdBasis j)
    let E_hat := kleEncoderM (fun j : Fin 1 ↦ lam_KLE j) (fun j : Fin 1 ↦ l2StdBasis j)
    let fNN : Eucl 1 → Eucl 1 := fun z ↦ √((2 : ℝ)⁻¹) • z
    let G_r := optimalReducedMap μ (reducedProj l2DiagCov ψ_hat E_hat) G
    l2PriorNorm μ (1 : Eucl 1 →L[ℝ] Eucl 1) (fun m ↦ G m - rbDINO v fNN E_hat m) ≤
        Real.sqrt (∫ z, ‖fNN z - obsBasisAdjoint (1 : Eucl 1 →L[ℝ] Eucl 1) v
            (G_r (paramDecoderM l2DiagCov ψ_hat z))‖ ^ 2
          ∂(ProbabilityTheory.stdGaussian (Eucl 1))) +
        Real.sqrt ((∑' j : ℕ, lam_DIS (1 + j)) +
          2 * (1 : ℝ) * ‖expectedPPGNH μ l2DiagCov (1 : Eucl 1 →L[ℝ] Eucl 1) DG - H_hat‖) ∧
      l2PriorNorm μ (1 : Eucl 1 →L[ℝ] Eucl 1) (fun m ↦ G m - rbDINO v fNN E_hat m) ≤
        Real.sqrt (∫ z, ‖fNN z - obsBasisAdjoint (1 : Eucl 1 →L[ℝ] Eucl 1) v
            (G_r (paramDecoderM l2DiagCov ψ_hat z))‖ ^ 2
          ∂(ProbabilityTheory.stdGaussian (Eucl 1))) +
        (1 : ℝ) * Real.sqrt (∑' j : ℕ, lam_KLE (1 + j)) ∧
      (∑' j : ℕ, lam_DIS (1 + j)) ≤ (1 : ℝ) ^ 2 * ∑' j : ℕ, lam_KLE (1 + j) := by
  intro mL2 hBorel hSep v G DG lam_KLE lam_DIS μ H_hat ψ_hat E_hat fNN G_r
  have hCn : (1 : Eucl 1 →L[ℝ] Eucl 1).IsPositive := ContinuousLinearMap.isPositive_one
  have hG : MemGaussianH1 l2DiagCov (1 : Eucl 1 →L[ℝ] Eucl 1) G DG := memGaussianH1_coord0
  have hDIS_anti : Antitone lam_DIS := by
    intro a b hab; dsimp only [lam_DIS]
    split_ifs with hb ha ha
    · exact le_rfl
    · exact False.elim (ha (Nat.eq_zero_of_le_zero (hb ▸ hab)))
    · norm_num
    · exact le_rfl
  have hψ_eq : (fun j : Fin 1 ↦ kleL2Basis j) = ψ_hat := funext fun j ↦ by
    dsimp only [ψ_hat]; rw [kleL2Basis_apply, kleCMBasis_def]
  have hExt : E_hat ∘L cmEmbedding l2DiagCov = paramEncoderCM (fun j : Fin 1 ↦ kleL2Basis j) := by
    rw [hψ_eq]; exact kleEncoderM_comp_cmEmbedding _ _ _
  have hfNN : MemLp (fNN ∘ E_hat) 2 μ := by
    let L : ℓ^2(ℕ, ℝ) →L[ℝ] Eucl 1 := √((2 : ℝ)⁻¹) • E_hat
    rw [show fNN ∘ E_hat = L from funext fun _ ↦ rfl]
    exact L.comp_memLp' (IsGaussian.memLp_two_id (μ := μ))
  have hdis := dis_l2_approximation_error l2DiagCov_isPositive l2DiagCov_mem_traceClass hCn
    isUnit_one isObsONB_single_one hG H_hat kleL2Basis expectedPPGNH_coord0_eig kleL2Basis hDIS_anti
    expectedPPGNH_coord0_eig hExt hfNN
  have hkle := kle_l2_approximation_error l2DiagCov_isPositive l2DiagCov_mem_traceClass hCn
    isUnit_one isObsONB_single_one hG (by norm_num) coord0Map_lipschitz l2StdBasis lamL2_pos
    l2DiagCov_apply_basis hfNN
  have htail := dis_tail_le_kle_tail l2DiagCov_isPositive l2DiagCov_mem_traceClass hCn isUnit_one hG
    coord0Map_lipschitz l2StdBasis lamL2_pos l2DiagCov_apply_basis kleL2Basis hDIS_anti
    expectedPPGNH_coord0_eig 1
  rw [hψ_eq] at hdis
  exact ⟨by simpa only [Nat.cast_one] using hdis, hkle, htail⟩

/-- **Non-vacuity witness 3 (`ProposalSplitting`, `SurrogateRadonNikodym`, `SurrogateMCMC`)**: on
`(ℓ²(ℕ, ℝ), priorMeasure l2DiagCov)` with `r = 1`, `C_n_inv = 1`, nonlinear surrogate
`fNN(z) = single 0 (sin (z 0))`, nontrivial curvature `d(z) = cos²(z 0)`, nontrivial gradient
`g_r(z) = single 0 (cos (z 0) * (sin (z 0) - 1))`, `P_r = 1`, nonlinear true misfit `Φ`, and
`dt = 1`, ALL hypotheses of `surrogate_mmala_proposal_splitting`,
`surrogateReducedRN_is_density_wrt_pcn`, and `isReversible_daDinoMmalaKernel` are jointly
satisfied. -/
theorem nonvacuity_surrogate_mcmc_witness (m : ℓ^2(ℕ, ℝ)) :
    let mL2 : MeasurableSpace ℓ^2(ℕ, ℝ) := borel ℓ^2(ℕ, ℝ)
    have hBorel : BorelSpace ℓ^2(ℕ, ℝ) := ⟨rfl⟩
    have hSep : TopologicalSpace.SeparableSpace ℓ^2(ℕ, ℝ) := lp.separableSpace (by norm_num)
    let v : Fin 1 → Eucl 1 := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let ψ := kleCMBasis l2DiagCov (fun _ : Fin 1 ↦ (2 : ℝ)⁻¹) (fun _ : Fin 1 ↦ l2StdBasis 0)
    let E_r := kleEncoderM (fun _ : Fin 1 ↦ (2 : ℝ)⁻¹) (fun _ : Fin 1 ↦ l2StdBasis 0)
    let fNN : Eucl 1 → Eucl 1 := fun z ↦ EuclideanSpace.single 0 (Real.sin (z.ofLp 0))
    let d : Eucl 1 → Fin 1 → ℝ := fun z _ ↦ (Real.cos (z.ofLp 0)) ^ 2
    let g_r : Eucl 1 → Eucl 1 := fun z ↦
      EuclideanSpace.single 0 (Real.cos (z.ofLp 0) * (Real.sin (z.ofLp 0) - 1))
    let P_r : Eucl 1 → Eucl 1 →L[ℝ] Eucl 1 := fun _ ↦ 1
    let y : Eucl 1 := EuclideanSpace.single 0 (1 : ℝ)
    let Φ : ℓ^2(ℕ, ℝ) → ℝ :=
      dataMisfit (1 : Eucl 1 →L[ℝ] Eucl 1) (fun x ↦ EuclideanSpace.single 0 (Real.sin (x 0))) y
    ((priorMeasure l2DiagCov).prod (ProbabilityTheory.stdGaussian (Eucl 1))).map
          (fun p : ℓ^2(ℕ, ℝ) × Eucl 1 ↦
            complProj l2DiagCov ψ E_r
                (pcnStepSize 1 • m + √(1 - pcnStepSize 1 ^ 2) • p.1) +
              paramDecoderM l2DiagCov ψ
                (surrogateReducedProposalMap (P_r (E_r m)) (d (E_r m)) (g_r (E_r m))
                  (pcnStepSize 1) (E_r m) p.2)) =
        ProbabilityTheory.hilbertGaussian
          (pcnStepSize 1 • m +
            (1 - pcnStepSize 1) •
              surrogateMmalaDrift l2DiagCov ψ (P_r (E_r m)) (d (E_r m)) (g_r (E_r m)) E_r m)
          ((1 - pcnStepSize 1 ^ 2) •
            surrogateLocalPostCov l2DiagCov ψ (P_r (E_r m)) (d (E_r m)) E_r) ∧
      (pcnProposalKernel l2DiagCov (pcnStepSize 1) m).withDensity
          (fun m₂ ↦ ENNReal.ofReal
            (surrogateReducedRN 1 (P_r (E_r m)) (d (E_r m)) (g_r (E_r m)) (E_r m) (E_r m₂))) =
        ProbabilityTheory.hilbertGaussian
          (pcnStepSize 1 • m +
            (1 - pcnStepSize 1) •
              surrogateMmalaDrift l2DiagCov ψ (P_r (E_r m)) (d (E_r m)) (g_r (E_r m)) E_r m)
          ((1 - pcnStepSize 1 ^ 2) •
            surrogateLocalPostCov l2DiagCov ψ (P_r (E_r m)) (d (E_r m)) E_r) ∧
      (daDinoMmalaKernel l2DiagCov 1 Φ I1 v fNN y P_r d g_r E_r).IsReversible
        (posteriorMeasure (priorMeasure l2DiagCov) Φ) := by
  intro mL2 hBorel hSep v ψ E_r fNN d g_r P_r y Φ
  have hExt : E_r ∘L cmEmbedding l2DiagCov = paramEncoderCM ψ := kleEncoderM_comp_cmEmbedding _ _ _
  have hP_orth : ∀ z : Eucl 1, (P_r z)† ∘L P_r z = 1 := fun _ ↦ by
    simp only [P_r, ContinuousLinearMap.adjoint_one]
    rw [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  have hP_meas : ∀ w : Eucl 1, Measurable (fun z : Eucl 1 ↦ P_r z w) := fun _ ↦ measurable_const
  have hd_nn : ∀ z j, 0 ≤ d z j := fun _ _ ↦ sq_nonneg _
  have hd_meas : ∀ j : Fin 1, Measurable (fun z : Eucl 1 ↦ d z j) := fun _ ↦
    ((Real.continuous_cos.comp (EuclideanSpace.proj (0 : Fin 1)).continuous).pow 2).measurable
  have hsingle_cont : Continuous (fun a : ℝ ↦ EuclideanSpace.single (0 : Fin 1) a) :=
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) |>
      fun e ↦ (continuous_id.smul continuous_const : Continuous fun a : ℝ ↦ a • e)).congr
      fun a ↦ by ext i; fin_cases i; simp [EuclideanSpace.single]
  have hfNN : Measurable fNN :=
    (hsingle_cont.comp (Real.continuous_sin.comp
      (EuclideanSpace.proj (0 : Fin 1)).continuous)).measurable
  have hg_meas : Measurable g_r :=
    (hsingle_cont.comp
      ((Real.continuous_cos.comp (EuclideanSpace.proj (0 : Fin 1)).continuous).mul
        ((Real.continuous_sin.comp (EuclideanSpace.proj (0 : Fin 1)).continuous).sub
          continuous_const))).measurable
  have hG_cont :
      Continuous (fun x : ℓ^2(ℕ, ℝ) ↦ EuclideanSpace.single (0 : Fin 1) (Real.sin (x 0))) :=
    hsingle_cont.comp (Real.continuous_sin.comp
      ((innerSL ℝ (l2StdBasis 0)).continuous.congr fun x ↦ l2StdBasis_inner x 0))
  have hΦ : Measurable Φ := by
    have hcont : Continuous Φ := by
      change Continuous (fun x ↦ (1 / 2 : ℝ) * ⟪y - _, I1 (y - _)⟫_ℝ)
      exact continuous_const.mul ((continuous_const.sub hG_cont).inner
        ((ContinuousLinearMap.continuous I1).comp (continuous_const.sub hG_cont)))
    exact hcont.measurable
  refine ⟨surrogate_mmala_proposal_splitting l2DiagCov_isPositive l2DiagCov_mem_traceClass
      kleRank1_orthonormal hExt (hP_orth (E_r m)) (hd_nn (E_r m)) (g_r (E_r m)) zero_lt_one m,
    surrogateReducedRN_is_density_wrt_pcn l2DiagCov_isPositive l2DiagCov_mem_traceClass
      kleRank1_orthonormal hExt (hP_orth (E_r m)) (hd_nn (E_r m)) (g_r (E_r m)) zero_lt_one m,
    isReversible_daDinoMmalaKernel l2DiagCov_isPositive l2DiagCov_mem_traceClass
      kleRank1_orthonormal hExt hΦ I1 v hfNN y hP_orth hP_meas hd_nn hd_meas hg_meas
      zero_lt_one⟩

end Papers.arxiv_2403_08220

end
