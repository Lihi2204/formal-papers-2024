module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Papers.arxiv_2412_12413.ParsevalAsymptotics
public import Papers.arxiv_2412_12413.Reduction

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Positivity

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Senen-Cerda, "The suboptimality
   ratio of projective measurements restricted to low-rank subspaces", arXiv:2412.12413 (v1),
   https://arxiv.org/abs/2412.12413v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Trace-Cycle Moment Expansion for Frame Equipartition Variance Operators

Formalization in Lean with standard axioms of the uniform phase measure, the spectral
operator-norm trace inequality, and the $k$-th moment trace-cycle expansion with quantitative
remainder bounds from Section 4.2, Appendix A.1, and Appendix A.5 of Albert Senen-Cerda,
*"The suboptimality ratio of projective measurements restricted to low-rank subspaces"*,
`arXiv:2412.12413v1` (continued in `Papers/arxiv_2412_12413/VarianceBound.lean`).

## Main declarations

- `Papers.arxiv_2412_12413.uniformPhaseCoordMeasure`,
  `Papers.arxiv_2412_12413.uniformPhaseMeasure`,
  `Papers.arxiv_2412_12413.momentExpectedTrace`: normalized uniform phase measure on
  $(0, 2\pi]^m$ and expected $k$-th trace moment
  $F(k) = \mathbb{E}_{\pi, \Theta}[\mathrm{Re}\,\mathrm{Tr}(\mathcal{L}^\pi(\Theta)^k)]$.
- `Papers.arxiv_2412_12413.opNorm_pow_le_re_trace_pow_of_isPositive`,
  `Papers.arxiv_2412_12413.expectation_opNorm_pow_equipartitionVarianceOp_le_momentExpectedTrace`:
  spectral operator-norm trace inequality $\|A\|_{\mathrm{op}}^k \le \mathrm{Re}\,\mathrm{Tr}(A^k)$
  and moment comparison $\mathbb{E}[\|\mathcal{L}^\pi(\Theta)\|_{\mathrm{op}}^k] \le F(k)$.
- `Papers.arxiv_2412_12413.momentExpectedTrace_eq_re_sum_expIndex`: exact trace-cycle expansion
  of $F(k)$ over block-index tuples $\ell \in \mathfrak{L}(k)$ and appearing cycle factors
  $V \in B(\ell)$, weighted by `posMult` (`ParsevalCounting.lean`).

## Source correspondence

- Source LaTeX (`arXiv:2412.12413v1`),
  `Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex`:
  - Section 4.2 (`\label{sec:partitions_frames}`,
    Eq. `\eqref{eqn:upper_bound_expectation_operator_norm}`):
    `opNorm_pow_le_re_trace_pow_of_isPositive`,
    `expectation_opNorm_pow_equipartitionVarianceOp_le_momentExpectedTrace`.
  - Appendix A.1 (`\label{secappendix:preliminaries}`, Eqs. `\eqref{eqn:def_F_k}`,
    `\eqref{eqn:def_F_k_pi}`, `\eqref{eqn:expansion_F_k}`):
    `uniformPhaseMeasure`, `momentExpectedTrace`, `momentExpectedTrace_eq_re_sum_expIndex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Module ProbabilityTheory QuantumInformation
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal InnerProductSpace Nat

namespace Papers.arxiv_2412_12413

/-! ### Uniform Phase Measure and Expected Trace Moments -/

section PhaseMeasureAndMoments

/-- Normalized Lebesgue probability measure on $(0, 2\pi]$. -/
def uniformPhaseCoordMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

instance instIsProbabilityMeasureUniformPhaseCoordMeasure :
    IsProbabilityMeasure uniformPhaseCoordMeasure := by
  refine ⟨?_⟩
  rw [uniformPhaseCoordMeasure, smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, smul_eq_mul, ENNReal.inv_mul_cancel]
  · exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  · exact ENNReal.ofReal_ne_top

/-- Product probability measure $\mathrm{Unif}((0, 2\pi]^m)$ for random phase modifiers
$\Theta \in \mathbb{R}^m$. -/
def uniformPhaseMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ uniformPhaseCoordMeasure

instance instIsProbabilityMeasureUniformPhaseMeasure (m : ℕ) :
    IsProbabilityMeasure (uniformPhaseMeasure m) := by
  rw [uniformPhaseMeasure]
  infer_instance

/-- Expected $k$-th trace moment $F(k) = \frac{1}{(T r)!} \sum_{\pi \in S_{T r}}
\int \mathrm{Re}\,\mathrm{Tr}(\mathcal{L}^\pi(\Theta)^k)\,\mathrm{d}\Theta$ of the frame
equipartition variance operator. -/
def momentExpectedTrace {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {T r : ℕ} (e : OrthonormalBasis (Fin r) ℂ S)
    (v : Fin (T * r) → S) (k : ℕ) : ℝ :=
  (1 / (((T * r)!) : ℝ)) *
    ∑ π : Equiv.Perm (Fin (T * r)),
      ∫ Θ : Fin (T * r) → ℝ,
        (LinearMap.trace ℂ S (equipartitionVarianceOp e v π Θ ^ k)).re
        ∂uniformPhaseMeasure (T * r)

theorem momentExpectedTrace_def {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {T r : ℕ} (e : OrthonormalBasis (Fin r) ℂ S)
    (v : Fin (T * r) → S) (k : ℕ) :
    momentExpectedTrace e v k =
      (1 / (((T * r)!) : ℝ)) *
        ∑ π : Equiv.Perm (Fin (T * r)),
          ∫ Θ : Fin (T * r) → ℝ,
            (LinearMap.trace ℂ S (equipartitionVarianceOp e v π Θ ^ k)).re
            ∂uniformPhaseMeasure (T * r) := by
  rfl

theorem integral_exp_I_mul_uniformPhaseCoordMeasure (n : ℤ) :
    ∫ θ : ℝ, Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) ∂uniformPhaseCoordMeasure =
      if n = 0 then 1 else 0 := by
  rw [uniformPhaseCoordMeasure, integral_smul_measure]
  have hvol : ∫ θ : ℝ in Set.Ioc 0 (2 * Real.pi),
      Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
      ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((Complex.I * (n : ℂ)) * (θ : ℂ)) :=
    (intervalIntegral.integral_of_le Real.two_pi_pos.le).symm
  rw [hvol]
  split_ifs with hn
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal Real.two_pi_pos.le]
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc]
    norm_cast
    rw [inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
  · have hc : Complex.I * (n : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    rw [integral_exp_mul_complex hc]
    have hexp1 : Complex.exp (Complex.I * (n : ℂ) * (2 * Real.pi : ℝ)) = 1 := by
      have harg : Complex.I * (n : ℂ) * (2 * Real.pi : ℝ) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hexp0 : Complex.exp (Complex.I * (n : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [hexp1, hexp0, sub_self, zero_div, smul_zero]

theorem integral_prod_exp_I_mul_uniformPhaseMeasure {m : ℕ} (c : Fin m → ℤ) :
    ∫ Θ : Fin m → ℝ, (∏ i : Fin m, Complex.exp (Complex.I * (c i : ℂ) * (Θ i : ℂ)))
      ∂uniformPhaseMeasure m =
      if ∀ i : Fin m, c i = 0 then 1 else 0 := by
  rw [uniformPhaseMeasure,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun i (θ : ℝ) ↦ Complex.exp (Complex.I * (c i : ℂ) * (θ : ℂ)))]
  simp_rw [integral_exp_I_mul_uniformPhaseCoordMeasure]
  by_cases hall : ∀ i : Fin m, c i = 0
  · rw [ite_eq_left hall]
    exact Finset.prod_eq_one fun i _ ↦ ite_eq_left (hall i)
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

end PhaseMeasureAndMoments

/-! ### Spectral Operator-Norm Trace Bound -/

section SpectralOpNormTrace

private lemma apply_pow_eigenvectorBasis {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {A : S →ₗ[ℂ] S} (hA : A.IsSymmetric) (k : ℕ)
    (i : Fin (Module.finrank ℂ S)) :
    (A ^ k) (hA.eigenvectorBasis rfl i) =
      ((hA.eigenvalues rfl i ^ k : ℝ) : ℂ) • hA.eigenvectorBasis rfl i := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hA.apply_eigenvectorBasis rfl i, smul_smul]
    exact congrArg (fun c : ℂ ↦ c • hA.eigenvectorBasis rfl i) (by
      change ((hA.eigenvalues rfl i ^ m : ℝ) : ℂ) * ((hA.eigenvalues rfl i : ℝ) : ℂ) =
        ((hA.eigenvalues rfl i ^ (m + 1) : ℝ) : ℂ)
      rw [pow_succ, Complex.ofReal_mul])

private lemma eigenvalue_nonneg_of_isPositive_end {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {A : S →ₗ[ℂ] S} (hA : A.IsPositive)
    (i : Fin (Module.finrank ℂ S)) :
    0 ≤ hA.isSymmetric.eigenvalues rfl i := by
  set b := hA.isSymmetric.eigenvectorBasis rfl
  have hre : 0 ≤ (⟪b i, A (b i)⟫_ℂ).re := hA.re_inner_nonneg_right (b i)
  have heig : (⟪b i, A (b i)⟫_ℂ).re = hA.isSymmetric.eigenvalues rfl i := by
    rw [hA.isSymmetric.apply_eigenvectorBasis rfl i, inner_smul_right,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    norm_num
  rwa [heig] at hre

private lemma opNorm_eq_sup_eigenvalues_of_isPositive {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {A : S →ₗ[ℂ] S} (hA : A.IsPositive)
    {j : Fin (Module.finrank ℂ S)}
    (hmax : ∀ i : Fin (Module.finrank ℂ S),
      hA.isSymmetric.eigenvalues rfl i ≤ hA.isSymmetric.eigenvalues rfl j) :
    ‖A.toContinuousLinearMap‖ = hA.isSymmetric.eigenvalues rfl j := by
  let b := hA.isSymmetric.eigenvectorBasis rfl
  let lam := hA.isSymmetric.eigenvalues rfl
  have hlam_nn : ∀ i, 0 ≤ lam i := eigenvalue_nonneg_of_isPositive_end hA
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (hlam_nn j) fun x ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hlam_nn j) (norm_nonneg _)), mul_pow]
    have hx_norm : ‖x‖ ^ 2 = ∑ i, ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
      rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [b.repr_apply_apply]
    have hAx_norm : ‖A x‖ ^ 2 = ∑ i, lam i ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
      rw [← b.repr.norm_map (A x), EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : ⟪b i, A x⟫_ℂ = (lam i : ℂ) * ⟪b i, x⟫_ℂ := by
        rw [← hA.isSymmetric (b i) x]
        change ⟪A (hA.isSymmetric.eigenvectorBasis rfl i), x⟫_ℂ = _
        rw [hA.isSymmetric.apply_eigenvectorBasis rfl i, inner_smul_left, RCLike.conj_ofReal]
        rfl
      rw [b.repr_apply_apply, hinner, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (hlam_nn i)]
    change ‖A x‖ ^ 2 ≤ lam j ^ 2 * ‖x‖ ^ 2
    rw [hAx_norm, hx_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hlam_nn i) (hmax i) 2) (sq_nonneg _)
  · have hnorm_bj : ‖A (b j)‖ = lam j := by
      change ‖A (hA.isSymmetric.eigenvectorBasis rfl j)‖ = lam j
      rw [hA.isSymmetric.apply_eigenvectorBasis rfl j, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (hlam_nn j), b.orthonormal.1 j, mul_one]
    change lam j ≤ ‖A.toContinuousLinearMap‖
    rw [← hnorm_bj]
    simpa [b.orthonormal.1 j] using A.toContinuousLinearMap.le_opNorm (b j)

/-- For any positive-semidefinite operator $A$ on a finite-dimensional complex inner product space
$S$ and any integer $k \ge 1$, $\|A\|_{\mathrm{op}}^k \le \mathrm{Re}\,\mathrm{Tr}(A^k)$. -/
theorem opNorm_pow_le_re_trace_pow_of_isPositive {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {A : S →ₗ[ℂ] S} (hA : A.IsPositive)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖A.toContinuousLinearMap‖ ^ k ≤ (LinearMap.trace ℂ S (A ^ k)).re := by
  let b := hA.isSymmetric.eigenvectorBasis rfl
  let lam := hA.isSymmetric.eigenvalues rfl
  have hlam_nn : ∀ i, 0 ≤ lam i := eigenvalue_nonneg_of_isPositive_end hA
  have htr : LinearMap.trace ℂ S (A ^ k) = ∑ i, ((lam i ^ k : ℝ) : ℂ) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmat : LinearMap.toMatrix b.toBasis b.toBasis (A ^ k) i i = ⟪b i, (A ^ k) (b i)⟫_ℂ := by
      rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.coe_toBasis,
        OrthonormalBasis.repr_apply_apply]
    rw [Matrix.diag_apply, hmat]
    change ⟪hA.isSymmetric.eigenvectorBasis rfl i,
      (A ^ k) (hA.isSymmetric.eigenvectorBasis rfl i)⟫_ℂ = ((lam i ^ k : ℝ) : ℂ)
    rw [apply_pow_eigenvectorBasis hA.isSymmetric k i,
      inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp [lam]
  have hre : (LinearMap.trace ℂ S (A ^ k)).re = ∑ i, lam i ^ k := by
    rw [htr, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _
  rw [hre]
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ S) with hdim0 | hdim_pos
  · have hsub : Subsingleton S := Module.finrank_zero_iff.mp hdim0
    have hA0 : A.toContinuousLinearMap = 0 := Subsingleton.elim _ _
    rw [hA0, norm_zero, zero_pow (by omega)]
    exact Finset.sum_nonneg fun i _ ↦ pow_nonneg (hlam_nn i) k
  · have hne : (Finset.univ : Finset (Fin (Module.finrank ℂ S))).Nonempty :=
      ⟨⟨0, hdim_pos⟩, Finset.mem_univ _⟩
    obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ lam hne
    rw [opNorm_eq_sup_eigenvalues_of_isPositive hA (fun i ↦ hj_max i (Finset.mem_univ i))]
    exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (hlam_nn i) k) (Finset.mem_univ j)

private lemma continuous_equipartitionWeightOp {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (t : Fin T) :
    Continuous fun Θ : Fin (T * r) → ℝ ↦
      (equipartitionWeightOp e v π Θ t).toContinuousLinearMap := by
  have hfn : (fun Θ : Fin (T * r) → ℝ ↦
      (equipartitionWeightOp e v π Θ t).toContinuousLinearMap) =
      fun Θ ↦ ∑ l : Fin r,
        Complex.exp (Complex.I * (Θ (π (blockIndexEquiv T r (t, l))) : ℂ)) •
          (InnerProductSpace.rankOne ℂ (v (π (blockIndexEquiv T r (t, l)))) (e l) :
            S →L[ℂ] S) := by
    ext Θ x
    change equipartitionWeightOp e v π Θ t x = _
    rw [equipartitionWeightOp_apply, sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [phaseFrameVec_apply, smul_apply, InnerProductSpace.rankOne_apply, smul_comm]
  rw [hfn]
  refine continuous_finsetSum Finset.univ fun l _ ↦ ?_
  exact (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_apply _)))).smul continuous_const

private lemma continuous_equipartitionGramBlock {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (t : Fin T) :
    Continuous fun Θ : Fin (T * r) → ℝ ↦
      (equipartitionGramBlock e v π Θ t).toContinuousLinearMap := by
  let _ : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  have hfn : (fun Θ : Fin (T * r) → ℝ ↦
      (equipartitionGramBlock e v π Θ t).toContinuousLinearMap) =
      fun Θ ↦ ContinuousLinearMap.adjoint
        ((equipartitionWeightOp e v π Θ t).toContinuousLinearMap) *
        (equipartitionWeightOp e v π Θ t).toContinuousLinearMap := by
    ext Θ x
    rfl
  rw [hfn]
  have hcont := continuous_equipartitionWeightOp e v π t
  exact (ContinuousLinearMap.adjoint.continuous.comp hcont).mul hcont

private lemma continuous_equipartitionVarianceOp {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) :
    Continuous fun Θ : Fin (T * r) → ℝ ↦
      (equipartitionVarianceOp e v π Θ).toContinuousLinearMap := by
  have hfn : (fun Θ : Fin (T * r) → ℝ ↦
      (equipartitionVarianceOp e v π Θ).toContinuousLinearMap) =
      fun Θ ↦ ∑ t : Fin T, (equipartitionGramBlock e v π Θ t).toContinuousLinearMap := by
    ext Θ x
    simp [equipartitionVarianceOp_apply]
  rw [hfn]
  exact continuous_finsetSum Finset.univ fun t _ ↦ continuous_equipartitionGramBlock e v π t

private lemma opNorm_equipartitionGramBlock_le {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) (t : Fin T) :
    ‖(equipartitionGramBlock e v π Θ t).toContinuousLinearMap‖ ≤
      (∑ l : Fin r, ‖v (π (blockIndexEquiv T r (t, l)))‖) ^ 2 := by
  let _ : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  have hL_le : ‖(equipartitionWeightOp e v π Θ t).toContinuousLinearMap‖ ≤
      ∑ l : Fin r, ‖v (π (blockIndexEquiv T r (t, l)))‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun x ↦ ?_
    change ‖equipartitionWeightOp e v π Θ t x‖ ≤ _
    rw [equipartitionWeightOp_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [phaseFrameVec_apply, norm_smul, norm_smul]
    have hexp : ‖Complex.exp (Complex.I * (Θ (π (blockIndexEquiv T r (t, l))) : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hinner : ‖⟪e l, x⟫_ℂ‖ ≤ ‖x‖ := by
      simpa [e.orthonormal.1 l] using norm_inner_le_norm (e l) x
    rw [hexp, one_mul, mul_comm ‖v _‖ ‖x‖]
    exact mul_le_mul_of_nonneg_right hinner (norm_nonneg _)
  have hgram : (equipartitionGramBlock e v π Θ t).toContinuousLinearMap =
      ContinuousLinearMap.adjoint ((equipartitionWeightOp e v π Θ t).toContinuousLinearMap) *
        (equipartitionWeightOp e v π Θ t).toContinuousLinearMap := by
    ext x; rfl
  rw [hgram, sq]
  calc ‖ContinuousLinearMap.adjoint ((equipartitionWeightOp e v π Θ t).toContinuousLinearMap) *
        (equipartitionWeightOp e v π Θ t).toContinuousLinearMap‖
      ≤ ‖ContinuousLinearMap.adjoint ((equipartitionWeightOp e v π Θ t).toContinuousLinearMap)‖ *
          ‖(equipartitionWeightOp e v π Θ t).toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖(equipartitionWeightOp e v π Θ t).toContinuousLinearMap‖ *
          ‖(equipartitionWeightOp e v π Θ t).toContinuousLinearMap‖ := by
        rw [LinearIsometryEquiv.norm_map]
    _ ≤ (∑ l : Fin r, ‖v (π (blockIndexEquiv T r (t, l)))‖) *
          (∑ l : Fin r, ‖v (π (blockIndexEquiv T r (t, l)))‖) :=
        mul_le_mul hL_le hL_le (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

private lemma opNorm_equipartitionVarianceOp_le {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) :
    ‖(equipartitionVarianceOp e v π Θ).toContinuousLinearMap‖ ≤
      ∑ t : Fin T, (∑ l : Fin r, ‖v (π (blockIndexEquiv T r (t, l)))‖) ^ 2 := by
  have hfn : (equipartitionVarianceOp e v π Θ).toContinuousLinearMap =
      ∑ t : Fin T, (equipartitionGramBlock e v π Θ t).toContinuousLinearMap := by
    ext x; simp [equipartitionVarianceOp_apply]
  rw [hfn]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦
    opNorm_equipartitionGramBlock_le e v π Θ t)

theorem integrable_opNorm_pow_equipartitionVarianceOp {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (k : ℕ) :
    Integrable (fun Θ : Fin (T * r) → ℝ ↦
      ‖(equipartitionVarianceOp e v π Θ).toContinuousLinearMap‖ ^ k)
      (uniformPhaseMeasure (T * r)) := by
  let M : ℝ := (∑ t : Fin T, (∑ l : Fin r, ‖v (π (blockIndexEquiv T r (t, l)))‖) ^ 2) ^ k
  have hcont : Continuous (fun Θ : Fin (T * r) → ℝ ↦
      ‖(equipartitionVarianceOp e v π Θ).toContinuousLinearMap‖ ^ k) :=
    ((continuous_equipartitionVarianceOp e v π).norm).pow k
  refine Integrable.of_bound hcont.aestronglyMeasurable M (ae_of_all _ fun Θ ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)]
  exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_equipartitionVarianceOp_le e v π Θ) k

theorem integrable_re_trace_pow_equipartitionVarianceOp {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (k : ℕ) :
    Integrable (fun Θ : Fin (T * r) → ℝ ↦
      (LinearMap.trace ℂ S (equipartitionVarianceOp e v π Θ ^ k)).re)
      (uniformPhaseMeasure (T * r)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero]
    exact integrable_const _
  · let _ : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
    have hfinR : FiniteDimensional ℝ (S →L[ℂ] S) :=
      Module.Finite.trans (R := ℝ) (A := ℂ) (M := S →L[ℂ] S)
    let trCLM : (S →L[ℂ] S) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ S).comp (ContinuousLinearMap.coeLM ℂ))
    have hpow_clm : ∀ (A : S →ₗ[ℂ] S) (m : ℕ),
        (A ^ m).toContinuousLinearMap = A.toContinuousLinearMap ^ m := fun A m ↦ by
      induction m with
      | zero => ext x; rfl
      | succ m ih =>
        ext x
        change (A ^ m) (A x) = ((A.toContinuousLinearMap ^ m) * A.toContinuousLinearMap) x
        rw [← ih]
        rfl
    have hfn : (fun Θ : Fin (T * r) → ℝ ↦
        (LinearMap.trace ℂ S (equipartitionVarianceOp e v π Θ ^ k)).re) =
        fun Θ ↦ (trCLM ((equipartitionVarianceOp e v π Θ).toContinuousLinearMap ^ k)).re := by
      ext Θ
      rw [← hpow_clm]
      rfl
    rw [hfn]
    have hcont : Continuous (fun Θ : Fin (T * r) → ℝ ↦
        (trCLM ((equipartitionVarianceOp e v π Θ).toContinuousLinearMap ^ k)).re) :=
      Complex.continuous_re.comp (trCLM.continuous.comp
        ((continuous_equipartitionVarianceOp e v π).pow k))
    let B : ℝ := ‖trCLM‖ *
      (∑ t : Fin T, (∑ l : Fin r, ‖v (π (blockIndexEquiv T r (t, l)))‖) ^ 2) ^ k
    refine Integrable.of_bound hcont.aestronglyMeasurable B (ae_of_all _ fun Θ ↦ ?_)
    set Lclm := (equipartitionVarianceOp e v π Θ).toContinuousLinearMap
    rw [Real.norm_eq_abs]
    calc |(trCLM (Lclm ^ k)).re|
        ≤ ‖trCLM (Lclm ^ k)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖trCLM‖ * ‖Lclm ^ k‖ := trCLM.le_opNorm _
      _ ≤ ‖trCLM‖ * ‖Lclm‖ ^ k :=
          mul_le_mul_of_nonneg_left (norm_pow_le' Lclm hk) (norm_nonneg trCLM)
      _ ≤ ‖trCLM‖ *
            (∑ t : Fin T, (∑ l : Fin r, ‖v (π (blockIndexEquiv T r (t, l)))‖) ^ 2) ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (opNorm_equipartitionVarianceOp_le e v π Θ) k)
            (norm_nonneg trCLM)

/-- Expected $k$-th operator-norm moment bound
$\mathbb{E}_{\pi, \Theta}[\|\mathcal{L}^\pi(\Theta)\|_{\mathrm{op}}^k] \le F(k)$ for $k \ge 1$. -/
theorem expectation_opNorm_pow_equipartitionVarianceOp_le_momentExpectedTrace
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    {T r : ℕ} (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S) {k : ℕ} (hk : 1 ≤ k) :
    (1 / (((T * r)!) : ℝ)) *
        ∑ π : Equiv.Perm (Fin (T * r)),
          ∫ Θ : Fin (T * r) → ℝ,
            ‖(equipartitionVarianceOp e v π Θ).toContinuousLinearMap‖ ^ k
            ∂uniformPhaseMeasure (T * r) ≤
      momentExpectedTrace e v k := by
  rw [momentExpectedTrace_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ ↦ ?_) (by positivity)
  exact integral_mono (integrable_opNorm_pow_equipartitionVarianceOp e v π k)
    (integrable_re_trace_pow_equipartitionVarianceOp e v π k) fun Θ ↦
    opNorm_pow_le_re_trace_pow_of_isPositive (isPositive_equipartitionVarianceOp e v π Θ) hk

theorem momentExpectedTrace_nonneg {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {T r : ℕ} (e : OrthonormalBasis (Fin r) ℂ S)
    (v : Fin (T * r) → S) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ momentExpectedTrace e v k := by
  refine (le_trans ?_ (expectation_opNorm_pow_equipartitionVarianceOp_le_momentExpectedTrace
    e v hk))
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun π _ ↦ ?_)
  exact integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) k

end SpectralOpNormTrace

/-! ### Trace-Cycle Moment Expansion and Multiplicity Bounds -/

section TraceCycleExpansion

private lemma blockIndexEquiv_eq_cycleBlockEquiv (T r : ℕ) :
    blockIndexEquiv T r = cycleBlockEquiv T r := by
  ext p
  rw [blockIndexEquiv_apply, cycleBlockEquiv_apply]

private lemma pi_blockIndexEquiv_eq_permVertex {T r : ℕ}
    (π : Equiv.Perm (Fin (T * r))) (t : Fin T) (q : Fin r) :
    π (blockIndexEquiv T r (t, q)) = permVertex π t q := by
  rw [blockIndexEquiv_eq_cycleBlockEquiv]
  rfl

private lemma inner_basis_listProd_eq_sum {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] {r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) :
    ∀ (L : List (S →ₗ[ℂ] S)) (qStart qEnd : Fin r),
      ⟪e qStart, L.prod (e qEnd)⟫_ℂ =
        match L with
        | [] => if qStart = qEnd then 1 else 0
        | [A] => ⟪e qStart, A (e qEnd)⟫_ℂ
        | A :: B :: rest =>
            ∑ qMid : Fin r, ⟪e qStart, A (e qMid)⟫_ℂ * ⟪e qMid, (B :: rest).prod (e qEnd)⟫_ℂ
  | [], qStart, qEnd => by
      simp only [List.prod_nil, Module.End.one_eq_id, LinearMap.id_apply,
        orthonormal_iff_ite.mp e.orthonormal]
  | [A], qStart, qEnd => by
      simp only [List.prod_cons, List.prod_nil, mul_one]
  | A :: B :: rest, qStart, qEnd => by
      rw [List.prod_cons, mul_apply_eq_comp]
      set y := (B :: rest).prod (e qEnd)
      have hy : y = ∑ qMid : Fin r, ⟪e qMid, y⟫_ℂ • e qMid := (e.sum_repr' y).symm
      conv_lhs => rw [hy]
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun qMid _ ↦ ?_
      rw [map_smul, inner_smul_right, mul_comm]

private lemma inner_basis_ofFn_prod_succ {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] {r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) (m : ℕ) :
    ∀ (f : Fin (m + 1) → (S →ₗ[ℂ] S)) (q₀ qEnd : Fin r),
      ⟪e q₀, (List.ofFn f).prod (e qEnd)⟫_ℂ =
        ∑ p : Fin m → Fin r,
          (∏ j : Fin m,
            ⟪e (Fin.cons (α := fun _ ↦ Fin r) q₀ p (Fin.castSucc j)),
              f (Fin.castSucc j) (e (p j))⟫_ℂ) *
            ⟪e (Fin.cons (α := fun _ ↦ Fin r) q₀ p (Fin.last m)),
              f (Fin.last m) (e qEnd)⟫_ℂ := by
  induction m with
  | zero =>
    intro f q₀ qEnd
    have hof : List.ofFn f = [f 0] := by simp
    rw [hof, inner_basis_listProd_eq_sum e, Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fin.last_zero, Fin.cons_zero]
  | succ m ih =>
    intro f q₀ qEnd
    have hof : List.ofFn f = f 0 :: f (Fin.succ 0) :: List.ofFn (fun i : Fin m ↦ f i.succ.succ) :=
      by rw [List.ofFn_succ, List.ofFn_succ]
    have htail : f (Fin.succ 0) :: List.ofFn (fun i : Fin m ↦ f i.succ.succ) =
        List.ofFn (fun i : Fin (m + 1) ↦ f i.succ) := by
      rw [List.ofFn_succ]
    conv_lhs =>
      rw [hof, inner_basis_listProd_eq_sum e]
      dsimp only
      rw [htail, Finset.sum_congr rfl fun qMid _ ↦ by
        rw [ih (fun i : Fin (m + 1) ↦ f i.succ) qMid qEnd, Finset.mul_sum]]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ ↦ Fin r) _ _ fun ⟨q₁, p'⟩ ↦ ?_
    simp only [Fin.consEquiv_apply]
    rw [Fin.prod_univ_succ]
    have h0 : Fin.cons (α := fun _ ↦ Fin r) q₀ (Fin.cons (α := fun _ ↦ Fin r) q₁ p')
        (Fin.castSucc 0) = q₀ := rfl
    have h1 : Fin.cons (α := fun _ ↦ Fin r) q₁ p' 0 = q₁ := rfl
    have hs : ∀ j : Fin m,
        Fin.cons (α := fun _ ↦ Fin r) q₀ (Fin.cons (α := fun _ ↦ Fin r) q₁ p')
          (Fin.castSucc j.succ) =
          Fin.cons (α := fun _ ↦ Fin r) q₁ p' (Fin.castSucc j) := fun j ↦ by
      rw [Fin.castSucc_succ, Fin.cons_succ]
    have hlast : Fin.cons (α := fun _ ↦ Fin r) q₀ (Fin.cons (α := fun _ ↦ Fin r) q₁ p')
        (Fin.last (m + 1)) =
        Fin.cons (α := fun _ ↦ Fin r) q₁ p' (Fin.last m) := by
      rw [← Fin.succ_last, Fin.cons_succ]
    rw [h0, h1, hlast]
    have hprod_eq :
        ∏ j : Fin m,
            ⟪e (Fin.cons (α := fun _ ↦ Fin r) q₀ (Fin.cons (α := fun _ ↦ Fin r) q₁ p')
                (Fin.castSucc j.succ)),
              f (Fin.castSucc j.succ) (e (Fin.cons (α := fun _ ↦ Fin r) q₁ p' j.succ))⟫_ℂ =
          ∏ j : Fin m,
            ⟪e (Fin.cons (α := fun _ ↦ Fin r) q₁ p' (Fin.castSucc j)),
              f (Fin.castSucc j).succ (e (p' j))⟫_ℂ :=
      Finset.prod_congr rfl fun j _ ↦ by rw [hs j, Fin.cons_succ, Fin.castSucc_succ]
    rw [hprod_eq, Fin.castSucc_zero, Fin.succ_last]
    ring

private lemma trace_ofFn_prod_eq_sum_cyclic {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] {r k : ℕ} (hk : 1 ≤ k)
    (e : OrthonormalBasis (Fin r) ℂ S) (f : Fin k → (S →ₗ[ℂ] S)) :
    LinearMap.trace ℂ S (List.ofFn f).prod =
      ∑ pos : Fin k → Fin r,
        ∏ j : Fin k, ⟪e (pos j), f j (e (pos (finNext j)))⟫_ℂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [LinearMap.trace_eq_matrix_trace ℂ e.toBasis, Matrix.trace]
  have hdiag : ∀ q₀ : Fin r,
      Matrix.diag (LinearMap.toMatrix e.toBasis e.toBasis (List.ofFn f).prod) q₀ =
        ⟪e q₀, (List.ofFn f).prod (e q₀)⟫_ℂ := fun q₀ ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, e.coe_toBasis_repr_apply, e.coe_toBasis,
      OrthonormalBasis.repr_apply_apply]
  simp_rw [hdiag, inner_basis_ofFn_prod_succ e m f]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv fun _ ↦ Fin r) _ _ fun ⟨q₀, p⟩ ↦ ?_
  simp only [Fin.consEquiv_apply]
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hfn : finNext (Fin.castSucc j) = j.succ := by
      ext
      rw [finNext_apply, Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt (Nat.succ_lt_succ j.2)]
    rw [hfn, Fin.cons_succ]
  · have hfn_last : finNext (Fin.last m) = 0 := by
      ext
      rw [finNext_apply, Fin.val_last, Nat.mod_self, Fin.val_zero]
    rw [hfn_last, Fin.cons_zero]

private lemma list_prod_ofFn_pow {R : Type*} [Semiring R] {ι : Type*} [Fintype ι]
    (a : ι → R) (k : ℕ) :
    (∑ t : ι, a t) ^ k = ∑ ℓ : Fin k → ι, (List.ofFn fun j ↦ a (ℓ j)).prod := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ ↦ ι) _ _ fun ⟨t₀, ℓ'⟩ ↦ ?_
    simp only [Fin.consEquiv_apply, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]

private lemma phase_diff_prod_eq {m k : ℕ} (u w : Fin k → Fin m) (Θ : Fin m → ℝ) :
    (∏ j : Fin k, Complex.exp (Complex.I * ((Θ (w j) : ℂ) - (Θ (u j) : ℂ)))) =
      ∏ i : Fin m,
        Complex.exp (Complex.I *
          ((((Finset.univ.filter fun j ↦ w j = i).card : ℤ) -
              ((Finset.univ.filter fun j ↦ u j = i).card : ℤ) : ℤ) : ℂ) *
          (Θ i : ℂ)) := by
  have hsplit : ∀ j : Fin k,
      Complex.exp (Complex.I * ((Θ (w j) : ℂ) - (Θ (u j) : ℂ))) =
        Complex.exp (Complex.I * (Θ (w j) : ℂ)) *
          Complex.exp (-Complex.I * (Θ (u j) : ℂ)) := fun j ↦ by
    rw [← Complex.exp_add]
    congr 1
    ring
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have hprod_fiber : ∀ (f : Fin k → Fin m) (c : ℂ),
      (∏ j : Fin k, Complex.exp (c * (Θ (f j) : ℂ))) =
        ∏ i : Fin m,
          Complex.exp ((((Finset.univ.filter fun j ↦ f j = i).card : ℕ) : ℂ) *
            (c * (Θ i : ℂ))) := fun f c ↦ by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hconst : ∏ x ∈ Finset.univ.filter (fun j ↦ f j = i), Complex.exp (c * (Θ (f x) : ℂ)) =
        ∏ _x ∈ Finset.univ.filter (fun j ↦ f j = i), Complex.exp (c * (Θ i : ℂ)) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    rw [hconst, Finset.prod_const, ← Complex.exp_nat_mul]
  rw [hprod_fiber w Complex.I, hprod_fiber u (-Complex.I), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma integral_trace_prod_equipartitionGramBlock {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r k : ℕ} (hk : 1 ≤ k)
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (ℓ : ExpIndex T k) :
    ∫ Θ : Fin (T * r) → ℝ,
        LinearMap.trace ℂ S (List.ofFn fun j ↦ equipartitionGramBlock e v π Θ (ℓ j)).prod
        ∂uniformPhaseMeasure (T * r) =
      ∑ V ∈ appearingFactors T r k ℓ π, (posMult ℓ π V : ℂ) * V.eval v := by
  classical
  have hpt : ∀ Θ : Fin (T * r) → ℝ,
      LinearMap.trace ℂ S (List.ofFn fun j ↦ equipartitionGramBlock e v π Θ (ℓ j)).prod =
        ∑ pos : Fin k → Fin r,
          (∏ j : Fin k,
            Complex.exp (Complex.I *
              ((Θ (permVertex π (ℓ j) (pos (finNext j))) : ℂ) -
                (Θ (permVertex π (ℓ j) (pos j)) : ℂ)))) *
          (∏ j : Fin k,
            ⟪v (permVertex π (ℓ j) (pos j)),
              v (permVertex π (ℓ j) (pos (finNext j)))⟫_ℂ) := fun Θ ↦ by
    rw [trace_ofFn_prod_eq_sum_cyclic hk e]
    refine Finset.sum_congr rfl fun pos _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [equipartitionGramBlock_inner_basis,
      pi_blockIndexEquiv_eq_permVertex, pi_blockIndexEquiv_eq_permVertex]
  simp_rw [hpt]
  have hint_term : ∀ pos : Fin k → Fin r,
      Integrable (fun Θ : Fin (T * r) → ℝ ↦
        (∏ j : Fin k,
          Complex.exp (Complex.I *
            ((Θ (permVertex π (ℓ j) (pos (finNext j))) : ℂ) -
              (Θ (permVertex π (ℓ j) (pos j)) : ℂ)))) *
        (∏ j : Fin k,
          ⟪v (permVertex π (ℓ j) (pos j)),
            v (permVertex π (ℓ j) (pos (finNext j)))⟫_ℂ))
        (uniformPhaseMeasure (T * r)) := fun pos ↦ by
    let cConst : ℂ := ∏ j : Fin k,
      ⟪v (permVertex π (ℓ j) (pos j)), v (permVertex π (ℓ j) (pos (finNext j)))⟫_ℂ
    have hcont : Continuous (fun Θ : Fin (T * r) → ℝ ↦
        ∏ j : Fin k,
          Complex.exp (Complex.I *
            ((Θ (permVertex π (ℓ j) (pos (finNext j))) : ℂ) -
              (Θ (permVertex π (ℓ j) (pos j)) : ℂ)))) := by
      refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
      exact Complex.continuous_exp.comp (continuous_const.mul
        ((Complex.continuous_ofReal.comp (continuous_apply _)).sub
          (Complex.continuous_ofReal.comp (continuous_apply _))))
    refine (Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun Θ ↦ ?_)).mul_const
      cConst
    rw [norm_prod]
    refine le_of_eq (Finset.prod_eq_one fun j _ ↦ ?_)
    have hexp : Complex.I * ((Θ (permVertex π (ℓ j) (pos (finNext j))) : ℂ) -
        (Θ (permVertex π (ℓ j) (pos j)) : ℂ)) =
        (((Θ (permVertex π (ℓ j) (pos (finNext j))) -
          Θ (permVertex π (ℓ j) (pos j)) : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  rw [integral_finsetSum Finset.univ fun pos _ ↦ hint_term pos]
  have heval_pos : ∀ pos : Fin k → Fin r,
      ∫ Θ : Fin (T * r) → ℝ,
          (∏ j : Fin k,
            Complex.exp (Complex.I *
              ((Θ (permVertex π (ℓ j) (pos (finNext j))) : ℂ) -
                (Θ (permVertex π (ℓ j) (pos j)) : ℂ)))) *
          (∏ j : Fin k,
            ⟪v (permVertex π (ℓ j) (pos j)),
              v (permVertex π (ℓ j) (pos (finNext j)))⟫_ℂ)
          ∂uniformPhaseMeasure (T * r) =
        if hbal : isBalancedPos ℓ π pos then
          (cycleFactorOfBalancedPos ℓ π pos hbal).eval v
        else 0 := fun pos ↦ by
    rw [integral_mul_const]
    simp_rw [phase_diff_prod_eq
      (fun j ↦ permVertex π (ℓ j) (pos j))
      (fun j ↦ permVertex π (ℓ j) (pos (finNext j)))]
    rw [integral_prod_exp_I_mul_uniformPhaseMeasure]
    have hbal_iff :
        (∀ x : Fin (T * r),
          (((Finset.univ.filter fun j ↦ permVertex π (ℓ j) (pos (finNext j)) = x).card : ℤ) -
            ((Finset.univ.filter fun j ↦ permVertex π (ℓ j) (pos j) = x).card : ℤ)) = 0) ↔
        isBalancedPos ℓ π pos := by
      refine forall_congr' fun x ↦ ?_
      rw [sub_eq_zero, Int.ofNat_inj, eq_comm]
      simp only [Multiset.filter_map, Multiset.card_map]
      rfl
    split_ifs with h1 h2 h2
    · rw [one_mul, cycleFactorOfBalancedPos_eval]
    · exact absurd (hbal_iff.mp h1) h2
    · exact absurd (hbal_iff.mpr h2) h1
    · rw [zero_mul]
  simp_rw [heval_pos]
  have hterm_sum : ∀ pos : Fin k → Fin r,
      (if hbal : isBalancedPos ℓ π pos then
        (cycleFactorOfBalancedPos ℓ π pos hbal).eval v
      else 0) =
      ∑ V ∈ appearingFactors T r k ℓ π,
        if (Finset.univ.val.map fun j : Fin k ↦
            (permVertex π (ℓ j) (pos j), permVertex π (ℓ j) (pos (finNext j)))) = V.edges then
          V.eval v
        else 0 := fun pos ↦ by
    by_cases hbal : isBalancedPos ℓ π pos
    · rw [dite_eq_left hbal]
      symm
      refine Finset.sum_eq_single (cycleFactorOfBalancedPos ℓ π pos hbal)
        (fun V _ hne ↦ ite_eq_right fun heq ↦ hne (CycleFactor.ext heq.symm))
        (fun hnot ↦ False.elim (hnot (cycleFactorOfBalancedPos_mem ℓ π pos hbal)))
      |> fun h ↦ h.trans (ite_eq_left rfl)
    · rw [dite_eq_right hbal]
      symm
      refine Finset.sum_eq_zero fun V _ ↦ ite_eq_right fun heq ↦ hbal fun x ↦ ?_
      rw [heq]
      exact V.balanced x
  simp_rw [hterm_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, posMult_def]

private lemma integrable_trace_prod_equipartitionGramBlock {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r k : ℕ} (hk : 1 ≤ k)
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (ℓ : ExpIndex T k) :
    Integrable (fun Θ : Fin (T * r) → ℝ ↦
      LinearMap.trace ℂ S (List.ofFn fun j ↦ equipartitionGramBlock e v π Θ (ℓ j)).prod)
      (uniformPhaseMeasure (T * r)) := by
  have hpt : (fun Θ : Fin (T * r) → ℝ ↦
      LinearMap.trace ℂ S (List.ofFn fun j ↦ equipartitionGramBlock e v π Θ (ℓ j)).prod) =
      fun Θ ↦ ∑ pos : Fin k → Fin r,
        (∏ j : Fin k,
          Complex.exp (Complex.I *
            ((Θ (permVertex π (ℓ j) (pos (finNext j))) : ℂ) -
              (Θ (permVertex π (ℓ j) (pos j)) : ℂ)))) *
        (∏ j : Fin k,
          ⟪v (permVertex π (ℓ j) (pos j)),
            v (permVertex π (ℓ j) (pos (finNext j)))⟫_ℂ) := by
    ext Θ
    rw [trace_ofFn_prod_eq_sum_cyclic hk e]
    refine Finset.sum_congr rfl fun pos _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [equipartitionGramBlock_inner_basis,
      pi_blockIndexEquiv_eq_permVertex, pi_blockIndexEquiv_eq_permVertex]
  rw [hpt]
  refine integrable_finsetSum Finset.univ fun pos _ ↦ ?_
  let cConst : ℂ := ∏ j : Fin k,
    ⟪v (permVertex π (ℓ j) (pos j)), v (permVertex π (ℓ j) (pos (finNext j)))⟫_ℂ
  have hcont : Continuous (fun Θ : Fin (T * r) → ℝ ↦
      ∏ j : Fin k,
        Complex.exp (Complex.I *
          ((Θ (permVertex π (ℓ j) (pos (finNext j))) : ℂ) -
            (Θ (permVertex π (ℓ j) (pos j)) : ℂ)))) := by
    refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
    exact Complex.continuous_exp.comp (continuous_const.mul
      ((Complex.continuous_ofReal.comp (continuous_apply _)).sub
        (Complex.continuous_ofReal.comp (continuous_apply _))))
  refine (Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun Θ ↦ ?_)).mul_const
    cConst
  rw [norm_prod]
  refine le_of_eq (Finset.prod_eq_one fun j _ ↦ ?_)
  have hexp : Complex.I * ((Θ (permVertex π (ℓ j) (pos (finNext j))) : ℂ) -
      (Θ (permVertex π (ℓ j) (pos j)) : ℂ)) =
      (((Θ (permVertex π (ℓ j) (pos (finNext j))) -
        Θ (permVertex π (ℓ j) (pos j)) : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

/-- Exact trace-cycle expansion of $F(k)$ over block-index tuples $\ell \in \mathfrak{L}(k)$ and
appearing cycle factors $V \in B(\ell)$. -/
theorem momentExpectedTrace_eq_re_sum_expIndex {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r k : ℕ} (hk : 1 ≤ k)
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S) :
    momentExpectedTrace e v k =
      (∑ ℓ : ExpIndex T k,
        ∑ V ∈ allAppearingFactors T r k ℓ,
          (((1 / (((T * r)!) : ℝ)) *
            ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
              V ∈ appearingFactors T r k ℓ π),
              (posMult ℓ π V : ℝ) : ℝ) : ℂ) * V.eval v).re := by
  classical
  rw [momentExpectedTrace_def]
  have hvar_pow : ∀ (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ),
      LinearMap.trace ℂ S (equipartitionVarianceOp e v π Θ ^ k) =
        ∑ ℓ : ExpIndex T k,
          LinearMap.trace ℂ S (List.ofFn fun j ↦ equipartitionGramBlock e v π Θ (ℓ j)).prod :=
    fun π Θ ↦ by
      rw [equipartitionVarianceOp_def, list_prod_ofFn_pow, map_sum]
  have hint_π : ∀ π : Equiv.Perm (Fin (T * r)),
      ∫ Θ : Fin (T * r) → ℝ,
          (LinearMap.trace ℂ S (equipartitionVarianceOp e v π Θ ^ k)).re
          ∂uniformPhaseMeasure (T * r) =
        (∑ ℓ : ExpIndex T k,
          ∑ V ∈ appearingFactors T r k ℓ π, (posMult ℓ π V : ℂ) * V.eval v).re := fun π ↦ by
    have hintC : Integrable (fun Θ : Fin (T * r) → ℝ ↦
        LinearMap.trace ℂ S (equipartitionVarianceOp e v π Θ ^ k))
        (uniformPhaseMeasure (T * r)) := by
      simp_rw [hvar_pow π]
      exact integrable_finsetSum Finset.univ fun ℓ _ ↦
        integrable_trace_prod_equipartitionGramBlock hk e v π ℓ
    have hre_int : ∫ Θ : Fin (T * r) → ℝ,
          (LinearMap.trace ℂ S (equipartitionVarianceOp e v π Θ ^ k)).re
          ∂uniformPhaseMeasure (T * r) =
        (∫ Θ : Fin (T * r) → ℝ,
          LinearMap.trace ℂ S (equipartitionVarianceOp e v π Θ ^ k)
          ∂uniformPhaseMeasure (T * r)).re :=
      Complex.reCLM.integral_comp_comm hintC
    rw [hre_int]
    congr 1
    simp_rw [hvar_pow π]
    rw [integral_finsetSum Finset.univ fun ℓ _ ↦
      integrable_trace_prod_equipartitionGramBlock hk e v π ℓ]
    exact Finset.sum_congr rfl fun ℓ _ ↦ integral_trace_prod_equipartitionGramBlock hk e v π ℓ
  simp_rw [hint_π]
  rw [← Complex.re_sum, ← Complex.re_ofReal_mul]
  congr 1
  rw [Finset.mul_sum]
  conv_lhs => arg 2; ext π; rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hexpand : ∀ π : Equiv.Perm (Fin (T * r)),
      ((1 / (((T * r)!) : ℝ) : ℝ) : ℂ) *
          ∑ V ∈ appearingFactors T r k ℓ π, (posMult ℓ π V : ℂ) * V.eval v =
        ∑ V ∈ allAppearingFactors T r k ℓ,
          if V ∈ appearingFactors T r k ℓ π then
            ((1 / (((T * r)!) : ℝ) : ℝ) : ℂ) * ((posMult ℓ π V : ℂ) * V.eval v)
          else 0 :=
    fun π ↦ by
      rw [Finset.mul_sum]
      have hsub : ∑ V ∈ appearingFactors T r k ℓ π,
          (if V ∈ appearingFactors T r k ℓ π then
            ((1 / (((T * r)!) : ℝ) : ℝ) : ℂ) * ((posMult ℓ π V : ℂ) * V.eval v)
          else 0) =
          ∑ V ∈ allAppearingFactors T r k ℓ,
            if V ∈ appearingFactors T r k ℓ π then
              ((1 / (((T * r)!) : ℝ) : ℝ) : ℂ) * ((posMult ℓ π V : ℂ) * V.eval v)
            else 0 :=
        Finset.sum_subset (fun V hV ↦ (mem_allAppearingFactors_iff ℓ V).mpr ⟨π, hV⟩)
          fun V _ hnot ↦ ite_eq_right hnot
      rw [← hsub]
      exact Finset.sum_congr rfl fun V hV ↦ (ite_eq_left hV).symm
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [← Finset.sum_filter]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  push_cast
  rfl

end TraceCycleExpansion

end Papers.arxiv_2412_12413

