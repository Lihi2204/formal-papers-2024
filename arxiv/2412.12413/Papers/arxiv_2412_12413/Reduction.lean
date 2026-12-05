module

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2412_12413.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.Trace.Free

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
# Reduction of Ambient Projective Measurements to Equipartition-Weighted Measurements

Formalization in Lean with standard axioms of the Parseval frame reduction and equipartition
weight operators from Albert Senen-Cerda, *"The suboptimality ratio of projective measurements
restricted to low-rank subspaces"*, `arXiv:2412.12413v1` (Sections 4.1 and 4.2).

## Main declarations

- `Papers.arxiv_2412_12413.finiteFrame_isParseval_iff_sum_inner_smul`,
  `Papers.arxiv_2412_12413.finiteFrame_isParseval_iff_sum_rankOne_eq_one`,
  `Papers.arxiv_2412_12413.norm_le_one_of_finiteFrame_isParseval`,
  `Papers.arxiv_2412_12413.sum_normSq_eq_finrank_of_finiteFrame_isParseval`: rank-one sum
  characterizations, unit norm bound, and trace identity for `FiniteFrame.IsParseval ℂ`.
- `Papers.arxiv_2412_12413.projectedPMFrame`,
  `Papers.arxiv_2412_12413.projectedPMFrame_def`,
  `Papers.arxiv_2412_12413.projectedPMFrame_apply`,
  `Papers.arxiv_2412_12413.finiteFrame_isParseval_projectedPMFrame`,
  `Papers.arxiv_2412_12413.sum_re_trace_projectedPMFrame`,
  `Papers.arxiv_2412_12413.sum_re_trace_projectedPMFrame_density`,
  `Papers.arxiv_2412_12413.le_ceilDiv_mul`,
  `Papers.arxiv_2412_12413.ceilDiv_eq_natCeil_div`,
  `Papers.arxiv_2412_12413.paddedParsevalFrame`,
  `Papers.arxiv_2412_12413.paddedParsevalFrame_def`,
  `Papers.arxiv_2412_12413.paddedParsevalFrame_apply`,
  `Papers.arxiv_2412_12413.paddedParsevalFrame_castLE`,
  `Papers.arxiv_2412_12413.finiteFrame_isParseval_paddedParsevalFrame`,
  `Papers.arxiv_2412_12413.sum_re_trace_paddedParsevalFrame`: subspace projection and
  zero-padding of rank-one projective measurement frames.
- `Papers.arxiv_2412_12413.blockIndexEquiv`,
  `Papers.arxiv_2412_12413.blockIndexEquiv_apply`,
  `Papers.arxiv_2412_12413.blockIndexEquiv_symm_apply`,
  `Papers.arxiv_2412_12413.phaseFrameVec`,
  `Papers.arxiv_2412_12413.phaseFrameVec_def`,
  `Papers.arxiv_2412_12413.phaseFrameVec_apply`,
  `Papers.arxiv_2412_12413.equipartitionWeightOp`,
  `Papers.arxiv_2412_12413.equipartitionWeightOp_def`,
  `Papers.arxiv_2412_12413.equipartitionWeightOp_apply`,
  `Papers.arxiv_2412_12413.equipartitionWeightOp_apply_basis`,
  `Papers.arxiv_2412_12413.equipartitionWeightOp_sandwich_basisProj`,
  `Papers.arxiv_2412_12413.sum_equipartitionWeightOp_mul_adjoint`,
  `Papers.arxiv_2412_12413.equipartitionGramBlock`,
  `Papers.arxiv_2412_12413.equipartitionGramBlock_def`,
  `Papers.arxiv_2412_12413.equipartitionGramBlock_apply`,
  `Papers.arxiv_2412_12413.equipartitionVarianceOp`,
  `Papers.arxiv_2412_12413.equipartitionVarianceOp_def`,
  `Papers.arxiv_2412_12413.equipartitionVarianceOp_apply`,
  `Papers.arxiv_2412_12413.isPositive_equipartitionGramBlock`,
  `Papers.arxiv_2412_12413.isPositive_equipartitionVarianceOp`,
  `Papers.arxiv_2412_12413.equipartitionGramBlock_inner_basis`,
  `Papers.arxiv_2412_12413.equipartitionVarianceOp_inner_basis`: equipartition weight
  operators $L_t^\pi(\Theta)$ and frame variance operator $\mathcal{L}^\pi(\Theta)$.
- `Papers.arxiv_2412_12413.reduction_to_weightedPM_frame`,
  `Papers.arxiv_2412_12413.reduction_to_weightedPM`,
  `Papers.arxiv_2412_12413.exists_reduction_to_weightedPM_witness`: decomposition of an ambient
  projective measurement channel restricted to a subspace into a sum of weighted projective
  measurements, together with a $\mathbb{C}^3$ non-vacuity witness.

## Source correspondence

- `arXiv:2412.12413` +
  `Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex`:
  - Section 4.1 (`\label{sec:reduction_weighted}`, Lemma `\ref{lem:reduction_sum_PMs}`,
    Eqs. `\eqref{eqn:reduction_parition_of_unity}`, `\eqref{eqn:proof_lemma_reduction_1}`,
    `\eqref{eqn:proof_variance_example_normalization}`): `FiniteFrame.IsParseval`,
    `norm_le_one_of_finiteFrame_isParseval`, `sum_normSq_eq_finrank_of_finiteFrame_isParseval`,
    `projectedPMFrame`, `finiteFrame_isParseval_projectedPMFrame`, `paddedParsevalFrame`,
    `finiteFrame_isParseval_paddedParsevalFrame`, `reduction_to_weightedPM_frame`,
    `reduction_to_weightedPM`.
  - Section 4.2 (`\label{sec:partitions_frames}`, Eqs. `\eqref{eqn:def_L}`,
    `\eqref{eqn:definition_L}`, `\eqref{eqn:def_L_pi_theta}`): `blockIndexEquiv`,
    `phaseFrameVec`, `equipartitionWeightOp`, `equipartitionWeightOp_sandwich_basisProj`,
    `sum_equipartitionWeightOp_mul_adjoint`, `equipartitionGramBlock`,
    `equipartitionVarianceOp`, `equipartitionGramBlock_inner_basis`,
    `equipartitionVarianceOp_inner_basis`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Module QuantumInformation
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

namespace Papers.arxiv_2412_12413

/-! ### Parseval Frames on Complex Inner Product Spaces -/

section ParsevalFrames

variable {S ι : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [Fintype ι]

private lemma linearMap_eq_zero_of_inner_self_eq_zero {A : S →ₗ[ℂ] S}
    (h : ∀ z : S, ⟪z, A z⟫_ℂ = 0) : A = 0 := by
  refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  have h1 : ⟪x + y, A (x + y)⟫_ℂ = 0 := h (x + y)
  have h2 : ⟪x + Complex.I • y, A (x + Complex.I • y)⟫_ℂ = 0 := h (x + Complex.I • y)
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    h x, h y, Complex.conj_I] at h1 h2
  have hplus : ⟪x, A y⟫_ℂ + ⟪y, A x⟫_ℂ = 0 := by linear_combination h1
  have hminus : Complex.I * (⟪x, A y⟫_ℂ - ⟪y, A x⟫_ℂ) = 0 := by linear_combination h2
  have hsub : ⟪x, A y⟫_ℂ - ⟪y, A x⟫_ℂ = 0 :=
    (mul_eq_zero.mp hminus).resolve_left Complex.I_ne_zero
  have htwo : (2 : ℂ) * ⟪x, A y⟫_ℂ = 0 := by linear_combination hplus + hsub
  simpa using (mul_eq_zero.mp htwo).resolve_left (by norm_num)

private lemma sum_rankOne_eq_one_iff_sum_inner_smul (v : ι → S) :
    ∑ i, (InnerProductSpace.rankOne ℂ (v i) (v i) : S →ₗ[ℂ] S) = 1 ↔
      ∀ x : S, ∑ i, ⟪v i, x⟫_ℂ • v i = x := by
  rw [LinearMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    Module.End.one_eq_id, LinearMap.id_apply]

/-- Equivalence between `FiniteFrame.IsParseval ℂ` and the rank-one frame operator identity
$\sum_{i \in \iota} |v_i\rangle\langle v_i| = \mathrm{id}_S$. -/
theorem finiteFrame_isParseval_iff_sum_rankOne_eq_one (v : ι → S) :
    FiniteFrame.IsParseval ℂ v ↔
      ∑ i, (InnerProductSpace.rankOne ℂ (v i) (v i) : S →ₗ[ℂ] S) = 1 := by
  rw [FiniteFrame.isParseval_iff, sum_rankOne_eq_one_iff_sum_inner_smul]
  refine ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · let T : S →ₗ[ℂ] S := ∑ i, (InnerProductSpace.rankOne ℂ (v i) (v i) : S →ₗ[ℂ] S)
    have hT : T - 1 = 0 := by
      refine linearMap_eq_zero_of_inner_self_eq_zero fun z ↦ ?_
      simp only [LinearMap.sub_apply, inner_sub_right, sub_eq_zero, T, LinearMap.sum_apply,
        ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, Module.End.one_eq_id,
        LinearMap.id_apply, inner_sum, inner_smul_right]
      have hsum : ∑ i, ⟪v i, z⟫_ℂ * ⟪z, v i⟫_ℂ = ∑ i, ((‖⟪v i, z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← inner_conj_symm (v i) z, Complex.conj_mul', Complex.norm_conj]
        norm_cast
      rw [hsum, ← Complex.ofReal_sum, h z, inner_self_eq_norm_sq_to_K]
      norm_cast
    intro x
    have hx := LinearMap.congr_fun (sub_eq_zero.mp hT) x
    simpa [T] using hx
  · have hinner : RCLike.re ⟪x, x⟫_ℂ = RCLike.re ⟪x, ∑ i, ⟪v i, x⟫_ℂ • v i⟫_ℂ := by rw [h x]
    rw [inner_self_eq_norm_sq, inner_sum, map_sum] at hinner
    rw [hinner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm (v i) x, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.norm_conj]
    change ‖⟪x, v i⟫_ℂ‖ ^ 2 = ((‖⟪x, v i⟫_ℂ‖ ^ 2 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]

theorem finiteFrame_isParseval_iff_sum_inner_smul (v : ι → S) :
    FiniteFrame.IsParseval ℂ v ↔ ∀ x : S, ∑ i, ⟪v i, x⟫_ℂ • v i = x :=
  (finiteFrame_isParseval_iff_sum_rankOne_eq_one v).trans
    (sum_rankOne_eq_one_iff_sum_inner_smul v)

/-- Every vector in a Parseval frame has norm at most $1$. -/
theorem norm_le_one_of_finiteFrame_isParseval {v : ι → S} (hv : FiniteFrame.IsParseval ℂ v)
    (i : ι) : ‖v i‖ ≤ 1 := by
  have hsum := (FiniteFrame.isParseval_iff (𝕜 := ℂ)).mp hv (v i)
  have hnorm : ‖⟪v i, v i⟫_ℂ‖ = ‖v i‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
    simp
  have hsingle : ‖⟪v i, v i⟫_ℂ‖ ^ 2 ≤ ‖v i‖ ^ 2 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖⟪v j, v i⟫_ℂ‖) (Finset.mem_univ i)
  rw [hnorm] at hsingle
  have hpow : ‖v i‖ ^ 4 ≤ ‖v i‖ ^ 2 := by linarith [show (‖v i‖ ^ 2) ^ 2 = ‖v i‖ ^ 4 by ring]
  by_contra! hlt
  have h1 : 1 < ‖v i‖ ^ 2 := by nlinarith
  have h2 : ‖v i‖ ^ 2 < ‖v i‖ ^ 4 := by nlinarith
  linarith

/-- The sum of squared norms of a Parseval frame equals the dimension of the space. -/
theorem sum_normSq_eq_finrank_of_finiteFrame_isParseval [FiniteDimensional ℂ S] {v : ι → S}
    (hv : FiniteFrame.IsParseval ℂ v) :
    ∑ i, ‖v i‖ ^ 2 = (Module.finrank ℂ S : ℝ) := by
  have hrank := (finiteFrame_isParseval_iff_sum_rankOne_eq_one v).mp hv
  have htr : LinearMap.trace ℂ S (∑ i, (InnerProductSpace.rankOne ℂ (v i) (v i) : S →ₗ[ℂ] S)) =
      LinearMap.trace ℂ S (1 : S →ₗ[ℂ] S) := congrArg (LinearMap.trace ℂ S) hrank
  rw [map_sum, Module.End.one_eq_id, LinearMap.trace_id] at htr
  have hre := congrArg Complex.re htr
  rw [Complex.re_sum, Complex.natCast_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [trace_rankOne_self_eq_norm_sq]
  norm_cast

end ParsevalFrames

/-! ### Subspace Projection and Zero-Padding of Measurement Frames -/

section ProjectedAndPaddedFrames

/-- Frame in a subspace $S \le H$ obtained by orthogonally projecting unit eigenvectors of a
rank-one projective measurement family on $H$ onto $S$. -/
def projectedPMFrame {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype ι] (S : Submodule ℂ H)
    {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) (i : ι) : S :=
  S.orthogonalProjectionOnto
    (exists_unit_eq_rankOne_of_isStarProjection_finrank_one
      (hP.isStarProjection i) (hP.finrank_range_eq_one i)).choose

theorem projectedPMFrame_def {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype ι] (S : Submodule ℂ H)
    {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) :
    projectedPMFrame S hP = fun i ↦ S.orthogonalProjectionOnto
      (exists_unit_eq_rankOne_of_isStarProjection_finrank_one
        (hP.isStarProjection i) (hP.finrank_range_eq_one i)).choose := rfl

@[simp, grind =]
theorem projectedPMFrame_apply {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype ι] (S : Submodule ℂ H)
    {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) (i : ι) :
    projectedPMFrame S hP i = S.orthogonalProjectionOnto
      (exists_unit_eq_rankOne_of_isStarProjection_finrank_one
        (hP.isStarProjection i) (hP.finrank_range_eq_one i)).choose := rfl

private lemma rankOne_projectedPMFrame {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι] (S : Submodule ℂ H)
    {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) (i : ι) :
    (InnerProductSpace.rankOne ℂ (projectedPMFrame S hP i) (projectedPMFrame S hP i) :
      S →ₗ[ℂ] S) = restrictSubmodule S (P i) := by
  let u : H := (exists_unit_eq_rankOne_of_isStarProjection_finrank_one
    (hP.isStarProjection i) (hP.finrank_range_eq_one i)).choose
  have hPi : P i = (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H) :=
    (exists_unit_eq_rankOne_of_isStarProjection_finrank_one
      (hP.isStarProjection i) (hP.finrank_range_eq_one i)).choose_spec.2
  refine LinearMap.ext fun x ↦ ?_
  rw [restrictSubmodule_apply, hPi]
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, map_smul,
    projectedPMFrame_apply]
  change ⟪S.orthogonalProjectionOnto u, x⟫_ℂ • S.orthogonalProjectionOnto u =
    ⟪u, (x : H)⟫_ℂ • S.orthogonalProjectionOnto u
  rw [← inner_conj_symm (𝕜 := ℂ) (S.orthogonalProjectionOnto u) x,
    S.inner_orthogonalProjectionOnto_eq_of_mem_left x u, inner_conj_symm]

/-- Orthogonally projecting unit eigenvectors of a rank-one projective measurement on $H$ onto a
subspace $S \le H$ produces a Parseval frame on $S$. -/
theorem finiteFrame_isParseval_projectedPMFrame {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι] (S : Submodule ℂ H)
    {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) :
    FiniteFrame.IsParseval ℂ (projectedPMFrame S hP) := by
  rw [finiteFrame_isParseval_iff_sum_rankOne_eq_one]
  simp_rw [rankOne_projectedPMFrame]
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.sum_apply, restrictSubmodule_apply, Module.End.one_eq_id,
    LinearMap.id_apply]
  rw [← map_sum, ← LinearMap.sum_apply, hP.sum_eq_one, Module.End.one_eq_id, LinearMap.id_apply]
  exact Subtype.ext (S.starProjection_eq_self_iff.mpr x.2)

/-- Trace expansion of an ambient projective measurement channel against two symmetric operators
supported on $S$ in terms of the projected Parseval frame. -/
theorem sum_re_trace_projectedPMFrame {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι] (S : Submodule ℂ H)
    {ρ τ : H →ₗ[ℂ] H} (hρ : ρ.IsSymmetric) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : τ.IsSymmetric) (hτ_supp : IsSupportedOnSubspace S τ)
    {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) :
    (LinearMap.trace ℂ H (ρ * pmChannel P τ)).re =
      ∑ i, (LinearMap.trace ℂ S
        (restrictSubmodule S ρ *
          (InnerProductSpace.rankOne ℂ (projectedPMFrame S hP i)
            (projectedPMFrame S hP i) : S →ₗ[ℂ] S) *
          restrictSubmodule S τ *
          (InnerProductSpace.rankOne ℂ (projectedPMFrame S hP i)
            (projectedPMFrame S hP i) : S →ₗ[ℂ] S))).re := by
  let σ := restrictSubmodule S ρ
  let η := restrictSubmodule S τ
  have hρ_lift : ρ = liftSubmodule S σ := (liftSubmodule_restrictSubmodule S hρ hρ_supp).symm
  have hτ_lift : τ = liftSubmodule S η := (liftSubmodule_restrictSubmodule S hτ hτ_supp).symm
  rw [pmChannel_def, Finset.mul_sum, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rankOne_projectedPMFrame]
  have htr : LinearMap.trace ℂ H (ρ * (P i * τ * P i)) =
      LinearMap.trace ℂ S (σ * restrictSubmodule S (P i) * η * restrictSubmodule S (P i)) := by
    rw [hρ_lift, hτ_lift]
    have hL : liftSubmodule S σ * (P i * liftSubmodule S η * P i) =
        S.subtype ∘ₗ (σ ∘ₗ (S.orthogonalProjectionOnto.toLinearMap ∘ₗ P i ∘ₗ S.subtype) ∘ₗ
          η ∘ₗ (S.orthogonalProjectionOnto.toLinearMap ∘ₗ P i)) :=
      LinearMap.ext fun _ ↦ rfl
    have hR : σ * restrictSubmodule S (P i) * η * restrictSubmodule S (P i) =
        (σ ∘ₗ (S.orthogonalProjectionOnto.toLinearMap ∘ₗ P i ∘ₗ S.subtype) ∘ₗ
          η ∘ₗ (S.orthogonalProjectionOnto.toLinearMap ∘ₗ P i)) ∘ₗ S.subtype :=
      LinearMap.ext fun _ ↦ rfl
    rw [hL, hR, LinearMap.trace_comp_comm']
  exact congrArg Complex.re htr

/-- Density-operator specialization of `sum_re_trace_projectedPMFrame`. -/
theorem sum_re_trace_projectedPMFrame_density {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι] (S : Submodule ℂ H)
    {ρ τ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : IsDensityOperator τ) (hτ_supp : IsSupportedOnSubspace S τ)
    {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) :
    (LinearMap.trace ℂ H (ρ * pmChannel P τ)).re =
      ∑ i, (LinearMap.trace ℂ S
        (restrictSubmodule S ρ *
          (InnerProductSpace.rankOne ℂ (projectedPMFrame S hP i)
            (projectedPMFrame S hP i) : S →ₗ[ℂ] S) *
          restrictSubmodule S τ *
          (InnerProductSpace.rankOne ℂ (projectedPMFrame S hP i)
            (projectedPMFrame S hP i) : S →ₗ[ℂ] S))).re :=
  sum_re_trace_projectedPMFrame S hρ.isPositive.isSymmetric hρ_supp
    hτ.isPositive.isSymmetric hτ_supp hP

/-- Ceiling division upper bound $n \le \lceil n / r \rceil \cdot r$ for $1 \le r$. -/
theorem le_ceilDiv_mul (n r : ℕ) (hr : 1 ≤ r) : n ≤ ((n + r - 1) / r) * r := by
  let p : ℕ := ((n + r - 1) / r) * r
  have hdiv : p + (n + r - 1) % r = n + r - 1 := by
    dsimp [p]
    rw [mul_comm]
    exact Nat.div_add_mod (n + r - 1) r
  have hmod : (n + r - 1) % r ≤ r - 1 := Nat.lt_succ_iff.mp (by
    rw [← Nat.add_one, Nat.sub_add_cancel hr]
    exact Nat.mod_lt (n + r - 1) hr)
  change n ≤ p
  omega

/-- Equality between integer ceiling division `(n + r - 1) / r` and `Nat.ceil (n / r)`. -/
theorem ceilDiv_eq_natCeil_div (n r : ℕ) (hr : 1 ≤ r) :
    (n + r - 1) / r = Nat.ceil ((n : ℝ) / (r : ℝ)) := by
  set q : ℕ := (n + r - 1) / r
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne q 0 with hq0 | hq_ne
    · rw [hq0]; exact Nat.zero_le _
    · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq_ne
      have hmul_le : q * r ≤ n + r - 1 := Nat.div_mul_le_self (n + r - 1) r
      have hmul_sub : (q - 1) * r + r = q * r := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq1]
      have hn_pos : 1 ≤ n := by
        by_contra! hn0
        have hn_zero : n = 0 := by omega
        have hq_zero : q = 0 := by
          dsimp [q]
          rw [hn_zero, zero_add]
          exact Nat.div_eq_of_lt (Nat.sub_lt hr zero_lt_one)
        exact hq_ne hq_zero
      have hlt_nat : (q - 1) * r < n := by omega
      have hlt_real : ((q - 1 : ℕ) : ℝ) < (n : ℝ) / (r : ℝ) := by
        rw [lt_div_iff₀ hr_pos]
        exact_mod_cast hlt_nat
      have hlt_ceil : q - 1 < Nat.ceil ((n : ℝ) / (r : ℝ)) := Nat.lt_ceil.mpr hlt_real
      omega
  · refine Nat.ceil_le.mpr ?_
    rw [div_le_iff₀ hr_pos]
    exact_mod_cast le_ceilDiv_mul n r hr

/-- Zero-padding of a finite family $v : \mathrm{Fin}\,n \to S$ to $\mathrm{Fin}\,(T \cdot r) \to S$
whenever $n \le T \cdot r$. -/
def paddedParsevalFrame {S : Type*} [Zero S] {T r n : ℕ}
    (v : Fin n → S) (_hle : n ≤ T * r) (k : Fin (T * r)) : S :=
  if hk : k.1 < n then v ⟨k.1, hk⟩ else 0

theorem paddedParsevalFrame_def {S : Type*} [Zero S] {T r n : ℕ}
    (v : Fin n → S) (hle : n ≤ T * r) :
    paddedParsevalFrame v hle = fun k ↦ if hk : k.1 < n then v ⟨k.1, hk⟩ else 0 := rfl

@[simp, grind =]
theorem paddedParsevalFrame_apply {S : Type*} [Zero S] {T r n : ℕ}
    (v : Fin n → S) (hle : n ≤ T * r) (k : Fin (T * r)) :
    paddedParsevalFrame v hle k = if hk : k.1 < n then v ⟨k.1, hk⟩ else 0 := rfl

theorem paddedParsevalFrame_castLE {S : Type*} [Zero S] {T r n : ℕ}
    (v : Fin n → S) (hle : n ≤ T * r) (i : Fin n) :
    paddedParsevalFrame v hle (Fin.castLE hle i) = v i := by
  rw [paddedParsevalFrame_apply]
  split_ifs with h
  · rfl
  · exact False.elim (h i.isLt)

private lemma rankOne_zero_self (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℂ S] :
    (InnerProductSpace.rankOne ℂ (0 : S) (0 : S) : S →ₗ[ℂ] S) = 0 :=
  LinearMap.ext fun _ ↦ by simp

/-- Zero-padding preserves the Parseval frame property. -/
theorem finiteFrame_isParseval_paddedParsevalFrame {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] {T r n : ℕ} {v : Fin n → S} (hv : FiniteFrame.IsParseval ℂ v)
    (hle : n ≤ T * r) :
    FiniteFrame.IsParseval ℂ (paddedParsevalFrame v hle) := by
  rw [finiteFrame_isParseval_iff_sum_rankOne_eq_one] at hv ⊢
  let f : Fin (T * r) → (S →ₗ[ℂ] S) := fun k ↦
    (InnerProductSpace.rankOne ℂ (paddedParsevalFrame v hle k)
      (paddedParsevalFrame v hle k) : S →ₗ[ℂ] S)
  change ∑ k : Fin (T * r), f k = 1
  have hsub : ∑ k ∈ (Finset.univ : Finset (Fin n)).map (Fin.castLEEmb hle), f k =
      ∑ k : Fin (T * r), f k := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hn_le : ¬ k.1 < n := fun hk_lt ↦ hk (Finset.mem_map.mpr
      ⟨⟨k.1, hk_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    dsimp only [f]
    rw [paddedParsevalFrame_apply]
    split_ifs
    rw [rankOne_zero_self]
  rw [← hsub, Finset.sum_map]
  have hcongr : ∑ i : Fin n, f (Fin.castLEEmb hle i) =
      ∑ i : Fin n, (InnerProductSpace.rankOne ℂ (v i) (v i) : S →ₗ[ℂ] S) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f]
    rw [Fin.castLEEmb_apply, paddedParsevalFrame_castLE]
  rw [hcongr, hv]

/-- Trace sum invariance under zero-padding of a frame. -/
theorem sum_re_trace_paddedParsevalFrame {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] {T r n : ℕ}
    (v : Fin n → S) (hle : n ≤ T * r) (σ η : S →ₗ[ℂ] S) :
    ∑ k : Fin (T * r),
      (LinearMap.trace ℂ S
        (σ * (InnerProductSpace.rankOne ℂ (paddedParsevalFrame v hle k)
            (paddedParsevalFrame v hle k) : S →ₗ[ℂ] S) *
          η * (InnerProductSpace.rankOne ℂ (paddedParsevalFrame v hle k)
            (paddedParsevalFrame v hle k) : S →ₗ[ℂ] S))).re =
    ∑ i : Fin n,
      (LinearMap.trace ℂ S
        (σ * (InnerProductSpace.rankOne ℂ (v i) (v i) : S →ₗ[ℂ] S) *
          η * (InnerProductSpace.rankOne ℂ (v i) (v i) : S →ₗ[ℂ] S))).re := by
  let g : Fin (T * r) → ℝ := fun k ↦
    (LinearMap.trace ℂ S
      (σ * (InnerProductSpace.rankOne ℂ (paddedParsevalFrame v hle k)
          (paddedParsevalFrame v hle k) : S →ₗ[ℂ] S) *
        η * (InnerProductSpace.rankOne ℂ (paddedParsevalFrame v hle k)
          (paddedParsevalFrame v hle k) : S →ₗ[ℂ] S))).re
  change ∑ k : Fin (T * r), g k = _
  have hsub : ∑ k ∈ (Finset.univ : Finset (Fin n)).map (Fin.castLEEmb hle), g k =
      ∑ k : Fin (T * r), g k := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    have hn_le : ¬ k.1 < n := fun hk_lt ↦ hk (Finset.mem_map.mpr
      ⟨⟨k.1, hk_lt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    dsimp only [g]
    rw [paddedParsevalFrame_apply]
    split_ifs
    rw [rankOne_zero_self]
    simp
  rw [← hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [g]
  rw [Fin.castLEEmb_apply, paddedParsevalFrame_castLE]

end ProjectedAndPaddedFrames

/-! ### Equipartition Weight Operators and Frame Variance Operator -/

section EquipartitionOperators

/-- Row-major equivalence $\mathrm{Fin}\,T \times \mathrm{Fin}\,r \simeq \mathrm{Fin}\,(T \cdot r)$
indexing $T$ blocks of size $r$. -/
def blockIndexEquiv (T r : ℕ) : Fin T × Fin r ≃ Fin (T * r) where
  toFun p := ⟨p.1.1 * r + p.2.1, by
    have h1 : p.1.1 + 1 ≤ T := p.1.isLt
    have h2 : p.2.1 < r := p.2.isLt
    calc p.1.1 * r + p.2.1 < p.1.1 * r + r := Nat.add_lt_add_left h2 _
      _ = (p.1.1 + 1) * r := (Nat.succ_mul p.1.1 r).symm
      _ ≤ T * r := Nat.mul_le_mul_right r h1⟩
  invFun k :=
    (⟨k.1 / r, Nat.div_lt_of_lt_mul (mul_comm T r ▸ k.isLt)⟩,
     ⟨k.1 % r, Nat.mod_lt k.1
       (Nat.pos_of_ne_zero fun hr ↦ Fin.elim0 (cast (congrArg Fin (by simp [hr])) k))⟩)
  left_inv p := by
    have hr0 : 0 < r := Nat.pos_of_ne_zero fun hr ↦ by have := p.2.isLt; omega
    ext <;> dsimp only
    · rw [Nat.add_comm, Nat.mul_comm p.1.1 r, Nat.add_mul_div_left _ _ hr0,
        Nat.div_eq_of_lt p.2.isLt, zero_add]
    · rw [Nat.mul_comm p.1.1 r, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    ext
    simp [Nat.div_add_mod']

@[simp, grind =]
theorem blockIndexEquiv_apply (T r : ℕ) (t : Fin T) (l : Fin r) :
    (blockIndexEquiv T r (t, l) : ℕ) = t.1 * r + l.1 := rfl

theorem blockIndexEquiv_symm_apply (T r : ℕ) (k : Fin (T * r)) :
    (blockIndexEquiv T r).symm k =
      (⟨k.1 / r, Nat.div_lt_of_lt_mul (mul_comm T r ▸ k.isLt)⟩,
       ⟨k.1 % r, Nat.mod_lt k.1
         (Nat.pos_of_ne_zero fun hr ↦ Fin.elim0 (cast (congrArg Fin (by simp [hr])) k))⟩) :=
  rfl

/-- Phase-modulated frame vector $e^{\mathrm{i} \theta_i} v_i$. -/
def phaseFrameVec {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {m : ℕ}
    (v : Fin m → S) (Θ : Fin m → ℝ) (i : Fin m) : S :=
  Complex.exp (Complex.I * Θ i) • v i

theorem phaseFrameVec_def {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {m : ℕ}
    (v : Fin m → S) (Θ : Fin m → ℝ) :
    phaseFrameVec v Θ = fun i ↦ Complex.exp (Complex.I * Θ i) • v i := rfl

@[simp, grind =]
theorem phaseFrameVec_apply {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {m : ℕ}
    (v : Fin m → S) (Θ : Fin m → ℝ) (i : Fin m) :
    phaseFrameVec v Θ i = Complex.exp (Complex.I * Θ i) • v i := rfl

/-- Equipartition weight operator
$L_t^\pi(\Theta) = \sum_{l=1}^r e^{\mathrm{i}\theta_{\pi(t, l)}} |v_{\pi(t, l)}\rangle\langle e_l|$
for block $t \in \mathrm{Fin}\,T$, permutation $\pi$, and phase vector $\Theta$. -/
def equipartitionWeightOp {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {T r : ℕ} (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) (t : Fin T) : S →ₗ[ℂ] S :=
  ∑ l : Fin r, (InnerProductSpace.rankOne ℂ
    (phaseFrameVec v Θ (π (blockIndexEquiv T r (t, l)))) (e l) : S →ₗ[ℂ] S)

theorem equipartitionWeightOp_def {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {T r : ℕ} (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) (t : Fin T) :
    equipartitionWeightOp e v π Θ t =
      ∑ l : Fin r, (InnerProductSpace.rankOne ℂ
        (phaseFrameVec v Θ (π (blockIndexEquiv T r (t, l)))) (e l) : S →ₗ[ℂ] S) := rfl

@[simp, grind =]
theorem equipartitionWeightOp_apply {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {T r : ℕ} (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) (t : Fin T) (x : S) :
    equipartitionWeightOp e v π Θ t x =
      ∑ l : Fin r, ⟪e l, x⟫_ℂ • phaseFrameVec v Θ (π (blockIndexEquiv T r (t, l))) := by
  simp only [equipartitionWeightOp_def, LinearMap.sum_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply]

/-- Action of $L_t^\pi(\Theta)$ on basis vector $e_j$ produces the phase-modulated frame vector
$e^{\mathrm{i}\theta_{\pi(t, j)}} v_{\pi(t, j)}$. -/
theorem equipartitionWeightOp_apply_basis {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] {T r : ℕ} (e : OrthonormalBasis (Fin r) ℂ S)
    (v : Fin (T * r) → S) (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ)
    (t : Fin T) (j : Fin r) :
    equipartitionWeightOp e v π Θ t (e j) =
      phaseFrameVec v Θ (π (blockIndexEquiv T r (t, j))) := by
  rw [equipartitionWeightOp_apply, Finset.sum_eq_single j]
  · rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]
    simp
  · intro l _ hlj
    rw [e.orthonormal.2 hlj, zero_smul]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma adjoint_rankOne_eq {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (x y : S) :
    LinearMap.adjoint (InnerProductSpace.rankOne ℂ x y : S →ₗ[ℂ] S) =
      (InnerProductSpace.rankOne ℂ y x : S →ₗ[ℂ] S) := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro a b
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_left,
    inner_smul_right, inner_conj_symm]
  ring

private lemma adjoint_equipartitionWeightOp {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) (t : Fin T) :
    LinearMap.adjoint (equipartitionWeightOp e v π Θ t) =
      ∑ l : Fin r, (InnerProductSpace.rankOne ℂ
        (e l) (phaseFrameVec v Θ (π (blockIndexEquiv T r (t, l)))) : S →ₗ[ℂ] S) := by
  rw [equipartitionWeightOp_def, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ adjoint_rankOne_eq _ _

private lemma rankOne_phase_cancel {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (θ : ℝ) (u : S) :
    (InnerProductSpace.rankOne ℂ (Complex.exp (Complex.I * θ) • u)
      (Complex.exp (Complex.I * θ) • u) : S →ₗ[ℂ] S) =
      (InnerProductSpace.rankOne ℂ u u : S →ₗ[ℂ] S) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_left,
    smul_smul]
  have hunit : starRingEnd ℂ (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have hzero : -Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  rw [mul_assoc, mul_left_comm (starRingEnd ℂ (Complex.exp (Complex.I * θ))), hunit, mul_one]

/-- Sandwich identity
$L_t^\pi(\Theta)\, |e_l\rangle\langle e_l|\, L_t^\pi(\Theta)^\dagger =
  |v_{\pi(t, l)}\rangle\langle v_{\pi(t, l)}|$
showing cancellation of phase modifiers under measurement conjugation. -/
theorem equipartitionWeightOp_sandwich_basisProj {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) (t : Fin T) (l : Fin r) :
    equipartitionWeightOp e v π Θ t *
        (InnerProductSpace.rankOne ℂ (e l) (e l) : S →ₗ[ℂ] S) *
        LinearMap.adjoint (equipartitionWeightOp e v π Θ t) =
      (InnerProductSpace.rankOne ℂ
        (v (π (blockIndexEquiv T r (t, l))))
        (v (π (blockIndexEquiv T r (t, l)))) : S →ₗ[ℂ] S) := by
  let w : Fin r → S := fun j ↦ phaseFrameVec v Θ (π (blockIndexEquiv T r (t, j)))
  refine LinearMap.ext fun x ↦ ?_
  rw [mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp, adjoint_equipartitionWeightOp]
  simp only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    inner_sum, inner_smul_right]
  have hsum : ∑ j : Fin r, ⟪w j, x⟫_ℂ * ⟪e l, e j⟫_ℂ = ⟪w l, x⟫_ℂ := by
    rw [Finset.sum_eq_single l]
    · rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 l]
      simp
    · intro j _ hjl
      rw [e.orthonormal.2 hjl.symm, mul_zero]
    · intro hl
      exact False.elim (hl (Finset.mem_univ l))
  change equipartitionWeightOp e v π Θ t
    ((∑ j : Fin r, ⟪w j, x⟫_ℂ * ⟪e l, e j⟫_ℂ) • e l) = _
  rw [hsum, map_smul, equipartitionWeightOp_apply_basis]
  change (InnerProductSpace.rankOne ℂ (w l) (w l) : S →ₗ[ℂ] S) x = _
  dsimp only [w]
  rw [phaseFrameVec_apply, rankOne_phase_cancel]
  simp

/-- Resolution of the identity
$\sum_{t=1}^T L_t^\pi(\Theta)\, L_t^\pi(\Theta)^\dagger = \mathrm{id}_S$
for any Parseval frame $v$, permutation $\pi$, and phase vector $\Theta$. -/
theorem sum_equipartitionWeightOp_mul_adjoint {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) {v : Fin (T * r) → S} (hv : FiniteFrame.IsParseval ℂ v)
    (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) :
    ∑ t : Fin T, equipartitionWeightOp e v π Θ t *
      LinearMap.adjoint (equipartitionWeightOp e v π Θ t) = 1 := by
  have hQ1 : ∑ l : Fin r, (InnerProductSpace.rankOne ℂ (e l) (e l) : S →ₗ[ℂ] S) = 1 := by
    simpa [ofOrthonormalBasis_apply] using (isRankOnePMFamily_ofOrthonormalBasis e).sum_eq_one
  have hterm : ∀ t : Fin T,
      equipartitionWeightOp e v π Θ t * LinearMap.adjoint (equipartitionWeightOp e v π Θ t) =
        ∑ l : Fin r, (InnerProductSpace.rankOne ℂ
          (v (π (blockIndexEquiv T r (t, l))))
          (v (π (blockIndexEquiv T r (t, l)))) : S →ₗ[ℂ] S) := fun t ↦ by
    calc
      equipartitionWeightOp e v π Θ t * LinearMap.adjoint (equipartitionWeightOp e v π Θ t)
          = equipartitionWeightOp e v π Θ t *
              (∑ l : Fin r, (InnerProductSpace.rankOne ℂ (e l) (e l) : S →ₗ[ℂ] S)) *
              LinearMap.adjoint (equipartitionWeightOp e v π Θ t) := by
            rw [hQ1, mul_one]
      _ = ∑ l : Fin r, equipartitionWeightOp e v π Θ t *
            (InnerProductSpace.rankOne ℂ (e l) (e l) : S →ₗ[ℂ] S) *
            LinearMap.adjoint (equipartitionWeightOp e v π Θ t) := by
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ l : Fin r, (InnerProductSpace.rankOne ℂ
            (v (π (blockIndexEquiv T r (t, l))))
            (v (π (blockIndexEquiv T r (t, l)))) : S →ₗ[ℂ] S) :=
            Finset.sum_congr rfl fun l _ ↦ equipartitionWeightOp_sandwich_basisProj e v π Θ t l
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t,
    ← Fintype.sum_prod_type (fun p : Fin T × Fin r ↦
      (InnerProductSpace.rankOne ℂ
        (v (π (blockIndexEquiv T r p))) (v (π (blockIndexEquiv T r p))) : S →ₗ[ℂ] S)),
    Fintype.sum_equiv (blockIndexEquiv T r)
      (fun p ↦ (InnerProductSpace.rankOne ℂ
        (v (π (blockIndexEquiv T r p))) (v (π (blockIndexEquiv T r p))) : S →ₗ[ℂ] S))
      (fun k ↦ (InnerProductSpace.rankOne ℂ (v (π k)) (v (π k)) : S →ₗ[ℂ] S))
      (fun _ ↦ rfl),
    Equiv.sum_comp π (fun k ↦ (InnerProductSpace.rankOne ℂ (v k) (v k) : S →ₗ[ℂ] S))]
  exact (finiteFrame_isParseval_iff_sum_rankOne_eq_one v).mp hv

/-- Block Gram operator $L_t^\pi(\Theta)^\dagger L_t^\pi(\Theta)$ associated with block $t$. -/
def equipartitionGramBlock {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {T r : ℕ} (e : OrthonormalBasis (Fin r) ℂ S)
    (v : Fin (T * r) → S) (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ)
    (t : Fin T) : S →ₗ[ℂ] S :=
  LinearMap.adjoint (equipartitionWeightOp e v π Θ t) * equipartitionWeightOp e v π Θ t

theorem equipartitionGramBlock_def {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {T r : ℕ} (e : OrthonormalBasis (Fin r) ℂ S)
    (v : Fin (T * r) → S) (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ)
    (t : Fin T) :
    equipartitionGramBlock e v π Θ t =
      LinearMap.adjoint (equipartitionWeightOp e v π Θ t) *
        equipartitionWeightOp e v π Θ t := rfl

@[simp, grind =]
theorem equipartitionGramBlock_apply {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {T r : ℕ} (e : OrthonormalBasis (Fin r) ℂ S)
    (v : Fin (T * r) → S) (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ)
    (t : Fin T) (x : S) :
    equipartitionGramBlock e v π Θ t x =
      LinearMap.adjoint (equipartitionWeightOp e v π Θ t)
        (equipartitionWeightOp e v π Θ t x) := rfl

/-- Frame equipartition variance operator
$\mathcal{L}^\pi(\Theta) = \sum_{t=1}^T L_t^\pi(\Theta)^\dagger L_t^\pi(\Theta)$. -/
def equipartitionVarianceOp {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {T r : ℕ} (e : OrthonormalBasis (Fin r) ℂ S)
    (v : Fin (T * r) → S) (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) :
    S →ₗ[ℂ] S :=
  ∑ t : Fin T, equipartitionGramBlock e v π Θ t

theorem equipartitionVarianceOp_def {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {T r : ℕ} (e : OrthonormalBasis (Fin r) ℂ S)
    (v : Fin (T * r) → S) (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) :
    equipartitionVarianceOp e v π Θ = ∑ t : Fin T, equipartitionGramBlock e v π Θ t := rfl

@[simp, grind =]
theorem equipartitionVarianceOp_apply {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {T r : ℕ} (e : OrthonormalBasis (Fin r) ℂ S)
    (v : Fin (T * r) → S) (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ)
    (x : S) :
    equipartitionVarianceOp e v π Θ x =
      ∑ t : Fin T, equipartitionGramBlock e v π Θ t x := by
  simp [equipartitionVarianceOp_def]

/-- Positivity of each block Gram operator $L_t^\pi(\Theta)^\dagger L_t^\pi(\Theta)$. -/
theorem isPositive_equipartitionGramBlock {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) (t : Fin T) :
    (equipartitionGramBlock e v π Θ t).IsPositive := by
  rw [equipartitionGramBlock_def]
  refine ⟨LinearMap.isSymmetric_adjoint_mul_self _, fun x ↦ ?_⟩
  rw [(LinearMap.isSymmetric_adjoint_mul_self _) _ x]
  exact LinearMap.re_inner_adjoint_mul_self_nonneg _ x

/-- Positivity of the frame equipartition variance operator $\mathcal{L}^\pi(\Theta)$. -/
theorem isPositive_equipartitionVarianceOp {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) :
    (equipartitionVarianceOp e v π Θ).IsPositive := by
  rw [equipartitionVarianceOp_def]
  exact LinearMap.isPositive_sum Finset.univ fun t _ ↦
    isPositive_equipartitionGramBlock e v π Θ t

/-- Matrix elements of the block Gram operator $L_t^\pi(\Theta)^\dagger L_t^\pi(\Theta)$ in the
orthonormal basis $e$. -/
theorem equipartitionGramBlock_inner_basis {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) (t : Fin T) (i j : Fin r) :
    ⟪e i, equipartitionGramBlock e v π Θ t (e j)⟫_ℂ =
      Complex.exp (Complex.I *
        (Θ (π (blockIndexEquiv T r (t, j))) - Θ (π (blockIndexEquiv T r (t, i))))) *
      ⟪v (π (blockIndexEquiv T r (t, i))), v (π (blockIndexEquiv T r (t, j)))⟫_ℂ := by
  rw [equipartitionGramBlock_apply, LinearMap.adjoint_inner_right,
    equipartitionWeightOp_apply_basis, equipartitionWeightOp_apply_basis,
    phaseFrameVec_apply, phaseFrameVec_apply, inner_smul_left, inner_smul_right]
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hexp : Complex.exp (-Complex.I * (Θ (π (blockIndexEquiv T r (t, i))) : ℂ)) *
      Complex.exp (Complex.I * (Θ (π (blockIndexEquiv T r (t, j))) : ℂ)) =
      Complex.exp (Complex.I *
        ((Θ (π (blockIndexEquiv T r (t, j))) : ℂ) -
          (Θ (π (blockIndexEquiv T r (t, i))) : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [← mul_assoc, hexp]

/-- Matrix elements of the equipartition variance operator $\mathcal{L}^\pi(\Theta)$ in the
orthonormal basis $e$. -/
theorem equipartitionVarianceOp_inner_basis {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) (i j : Fin r) :
    ⟪e i, equipartitionVarianceOp e v π Θ (e j)⟫_ℂ =
      ∑ t : Fin T, Complex.exp (Complex.I *
        (Θ (π (blockIndexEquiv T r (t, j))) - Θ (π (blockIndexEquiv T r (t, i))))) *
      ⟪v (π (blockIndexEquiv T r (t, i))), v (π (blockIndexEquiv T r (t, j)))⟫_ℂ := by
  rw [equipartitionVarianceOp_apply, inner_sum]
  refine Finset.sum_congr rfl fun t _ ↦ equipartitionGramBlock_inner_basis e v π Θ t i j

end EquipartitionOperators

/-! ### Reduction of Ambient Projective Measurements to Weighted Measurements -/

section ReductionToWeightedPM

private lemma trace_mul_weightedPM_equipartition {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {T r : ℕ}
    (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S)
    (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ) (σ η : S →ₗ[ℂ] S) :
    ∑ t : Fin T, LinearMap.trace ℂ S
        (σ * weightedPM (ofOrthonormalBasis e) (equipartitionWeightOp e v π Θ t) η) =
      ∑ k : Fin (T * r), LinearMap.trace ℂ S
        (σ * (InnerProductSpace.rankOne ℂ (v k) (v k) : S →ₗ[ℂ] S) *
          η * (InnerProductSpace.rankOne ℂ (v k) (v k) : S →ₗ[ℂ] S)) := by
  let Q := ofOrthonormalBasis e
  let L := equipartitionWeightOp e v π Θ
  have hterm : ∀ t : Fin T,
      LinearMap.trace ℂ S (σ * weightedPM Q (L t) η) =
        ∑ l : Fin r, LinearMap.trace ℂ S
          (σ * (InnerProductSpace.rankOne ℂ
              (v (π (blockIndexEquiv T r (t, l))))
              (v (π (blockIndexEquiv T r (t, l)))) : S →ₗ[ℂ] S) *
            η * (InnerProductSpace.rankOne ℂ
              (v (π (blockIndexEquiv T r (t, l))))
              (v (π (blockIndexEquiv T r (t, l)))) : S →ₗ[ℂ] S)) := fun t ↦ by
    rw [weightedPM_def, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hs : L t * Q l * LinearMap.adjoint (L t) =
        (InnerProductSpace.rankOne ℂ
          (v (π (blockIndexEquiv T r (t, l))))
          (v (π (blockIndexEquiv T r (t, l)))) : S →ₗ[ℂ] S) := by
      simpa [Q, L, ofOrthonormalBasis_apply] using
        equipartitionWeightOp_sandwich_basisProj e v π Θ t l
    have hassoc : σ * (L t * Q l * LinearMap.adjoint (L t) * η * L t * Q l *
        LinearMap.adjoint (L t)) =
        σ * (L t * Q l * LinearMap.adjoint (L t)) * η *
          (L t * Q l * LinearMap.adjoint (L t)) := by
      noncomm_ring
    rw [hassoc, hs]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t,
    ← Fintype.sum_prod_type (fun p : Fin T × Fin r ↦
      LinearMap.trace ℂ S
        (σ * (InnerProductSpace.rankOne ℂ
            (v (π (blockIndexEquiv T r p)))
            (v (π (blockIndexEquiv T r p))) : S →ₗ[ℂ] S) *
          η * (InnerProductSpace.rankOne ℂ
            (v (π (blockIndexEquiv T r p)))
            (v (π (blockIndexEquiv T r p))) : S →ₗ[ℂ] S)))]
  exact Fintype.sum_equiv ((blockIndexEquiv T r).trans π) _
    (fun k ↦ LinearMap.trace ℂ S
      (σ * (InnerProductSpace.rankOne ℂ (v k) (v k) : S →ₗ[ℂ] S) *
        η * (InnerProductSpace.rankOne ℂ (v k) (v k) : S →ₗ[ℂ] S)))
    (fun _ ↦ rfl)

/-- Parametric frame reduction: any ambient rank-one projective measurement on $H$ restricted to a
subspace $S \le H$ of dimension $r \ge 1$ induces a zero-padded Parseval frame $v$ of length
$T r$ ($T = \lceil n/r \rceil$) such that for every block permutation $\pi$ and phase vector
$\Theta$, the ambient channel overlap decomposes as the sum of $T$ equipartition-weighted
measurement overlaps on $S$ whose weights satisfy $\sum_{t=1}^T L_t L_t^\dagger = \mathrm{id}_S$. -/
theorem reduction_to_weightedPM_frame {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    (hr : 1 ≤ Module.finrank ℂ S) {ρ τ : H →ₗ[ℂ] H}
    (hρ : ρ.IsSymmetric) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : τ.IsSymmetric) (hτ_supp : IsSupportedOnSubspace S τ)
    {P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) :
    let r := Module.finrank ℂ S
    let n := Module.finrank ℂ H
    let T := (n + r - 1) / r
    ∃ (e : OrthonormalBasis (Fin r) ℂ S) (v : Fin (T * r) → S),
      FiniteFrame.IsParseval ℂ v ∧
      ∀ (π : Equiv.Perm (Fin (T * r))) (Θ : Fin (T * r) → ℝ),
        let L : Fin T → (S →ₗ[ℂ] S) := fun t ↦ equipartitionWeightOp e v π Θ t
        let Q : Fin r → (S →ₗ[ℂ] S) := ofOrthonormalBasis e
        IsRankOnePMFamily Q ∧
        (LinearMap.trace ℂ H (ρ * pmChannel P τ)).re =
          ∑ t : Fin T, (LinearMap.trace ℂ S
            (restrictSubmodule S ρ * weightedPM Q (L t) (restrictSubmodule S τ))).re ∧
        ∑ t : Fin T, L t * LinearMap.adjoint (L t) = 1 := by
  intro r n T
  have hle : n ≤ T * r := le_ceilDiv_mul n r hr
  let e : OrthonormalBasis (Fin r) ℂ S := stdOrthonormalBasis ℂ S
  let v₀ : Fin n → S := projectedPMFrame S hP
  have hv₀ : FiniteFrame.IsParseval ℂ v₀ := finiteFrame_isParseval_projectedPMFrame S hP
  let v : Fin (T * r) → S := paddedParsevalFrame v₀ hle
  have hv : FiniteFrame.IsParseval ℂ v := finiteFrame_isParseval_paddedParsevalFrame hv₀ hle
  refine ⟨e, v, hv, fun π Θ ↦ ?_⟩
  refine ⟨isRankOnePMFamily_ofOrthonormalBasis e, ?_,
    sum_equipartitionWeightOp_mul_adjoint e hv π Θ⟩
  have htr : ∑ t : Fin T, (LinearMap.trace ℂ S
      (restrictSubmodule S ρ *
        weightedPM (ofOrthonormalBasis e) (equipartitionWeightOp e v π Θ t)
        (restrictSubmodule S τ))).re =
      (LinearMap.trace ℂ H (ρ * pmChannel P τ)).re := by
    rw [← Complex.re_sum,
      trace_mul_weightedPM_equipartition e v π Θ (restrictSubmodule S ρ) (restrictSubmodule S τ),
      Complex.re_sum,
      sum_re_trace_paddedParsevalFrame v₀ hle (restrictSubmodule S ρ) (restrictSubmodule S τ),
      ← sum_re_trace_projectedPMFrame S hρ hρ_supp hτ hτ_supp hP]
  exact htr.symm

private lemma one_le_finrank_of_isDensityOperator_supported {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S : Submodule ℂ H) {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (hsupp : IsSupportedOnSubspace S ρ) :
    1 ≤ Module.finrank ℂ S := by
  by_contra! hlt
  have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact hρ.ne_zero (LinearMap.ext fun x ↦
    hsupp.apply_eq_zero_of_mem_orthogonal (by rw [hbot, Submodule.bot_orthogonal_eq_top]; trivial))

/-- Reduction of an ambient rank-one projective measurement on $H$ restricted to a subspace
$S \le H$ to a sum of $T = \lceil \dim H / \dim S \rceil$ weighted projective measurements on $S$
whose weight operators form a partition of unity $\sum_{t=1}^T L_t L_t^\dagger = \mathrm{id}_S$.
-/
theorem reduction_to_weightedPM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    {ρ τ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : IsDensityOperator τ) (hτ_supp : IsSupportedOnSubspace S τ)
    {P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) :
    let r := Module.finrank ℂ S
    let n := Module.finrank ℂ H
    let T := Nat.ceil ((n : ℝ) / (r : ℝ))
    ∃ (Q : Fin r → (S →ₗ[ℂ] S)) (L : Fin T → (S →ₗ[ℂ] S)),
      IsRankOnePMFamily Q ∧
      (LinearMap.trace ℂ H (ρ * pmChannel P τ)).re =
        ∑ t : Fin T, (LinearMap.trace ℂ S
          (restrictSubmodule S ρ * weightedPM Q (L t) (restrictSubmodule S τ))).re ∧
      ∑ t : Fin T, L t * LinearMap.adjoint (L t) = 1 := by
  intro r n T
  have hr : 1 ≤ r := one_le_finrank_of_isDensityOperator_supported S hρ hρ_supp
  have hT : (n + r - 1) / r = T := ceilDiv_eq_natCeil_div n r hr
  obtain ⟨e, v, _, hprop⟩ := reduction_to_weightedPM_frame S hr
    hρ.isPositive.isSymmetric hρ_supp hτ.isPositive.isSymmetric hτ_supp hP
  obtain ⟨hQ, htr, hsum⟩ := hprop 1 0
  let L : Fin T → (S →ₗ[ℂ] S) := fun t ↦ equipartitionWeightOp e v 1 0 ((finCongr hT).symm t)
  refine ⟨ofOrthonormalBasis e, L, hQ, ?_, ?_⟩
  · rw [htr]
    exact (Fintype.sum_equiv (finCongr hT).symm _
      (fun t ↦ (LinearMap.trace ℂ S (restrictSubmodule S ρ *
        weightedPM (ofOrthonormalBasis e) (equipartitionWeightOp e v 1 0 t)
        (restrictSubmodule S τ))).re)
      (fun _ ↦ rfl)).symm
  · rw [← hsum]
    exact Fintype.sum_equiv (finCongr hT).symm _
      (fun t ↦ equipartitionWeightOp e v 1 0 t *
        LinearMap.adjoint (equipartitionWeightOp e v 1 0 t))
      (fun _ ↦ rfl)

/-- Non-vacuity witness on $\mathbb{C}^3$ with a $2$-dimensional subspace
($T = \lceil 3/2 \rceil = 2$, exercising nontrivial ceiling division and zero-padding). -/
theorem exists_reduction_to_weightedPM_witness :
    ∃ (S : Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
      (ρ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
      (P : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 3))) →
        (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)))
      (Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S))
      (L : Fin (Nat.ceil ((Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) : ℝ) /
        (Module.finrank ℂ S : ℝ))) → (S →ₗ[ℂ] S)),
      Module.finrank ℂ S = 2 ∧
      Nat.ceil ((Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) : ℝ) /
        (Module.finrank ℂ S : ℝ)) = 2 ∧
      IsDensityOperator ρ ∧ IsSupportedOnSubspace S ρ ∧
      IsRankOnePMFamily P ∧ IsRankOnePMFamily Q ∧
      (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3)) (ρ * pmChannel P ρ)).re =
        ∑ t, (LinearMap.trace ℂ S
          (restrictSubmodule S ρ * weightedPM Q (L t) (restrictSubmodule S ρ))).re ∧
      ∑ t, L t * LinearMap.adjoint (L t) = 1 := by
  let E := EuclideanSpace ℂ (Fin 3)
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  let u : Fin 2 → E := fun i ↦ b (Fin.castLE (by decide) i)
  have hu : Orthonormal ℂ u :=
    b.orthonormal.comp (Fin.castLE (by decide)) (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range u)
  have hS_dim : Module.finrank ℂ S = 2 := by
    rw [finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]
  have hT_dim : Nat.ceil ((Module.finrank ℂ E : ℝ) / (Module.finrank ℂ S : ℝ)) = 2 := by
    have hn : Module.finrank ℂ E = 3 := by simp [E]
    rw [hn, hS_dim, ← ceilDiv_eq_natCeil_div 3 2 (by decide)]
  let ρ : E →ₗ[ℂ] E := (InnerProductSpace.rankOne ℂ (u 0) (u 0) : E →ₗ[ℂ] E)
  have hρ : IsDensityOperator ρ := isDensityOperator_rankOne (hu.1 0)
  have hρ_supp : IsSupportedOnSubspace S ρ :=
    isSupportedOnSubspace_rankOne (Submodule.subset_span ⟨0, rfl⟩)
  let b' := b.reindex (finCongr (by simp [E] : 3 = Module.finrank ℂ E))
  let P : Fin (Module.finrank ℂ E) → (E →ₗ[ℂ] E) := ofOrthonormalBasis b'
  have hP : IsRankOnePMFamily P := isRankOnePMFamily_ofOrthonormalBasis b'
  obtain ⟨Q, L, hQ, htr, hsum⟩ := reduction_to_weightedPM S hρ hρ_supp hρ hρ_supp hP
  exact ⟨S, ρ, P, Q, L, hS_dim, hT_dim, hρ, hρ_supp, hP, hQ, htr, hsum⟩

end ReductionToWeightedPM

end Papers.arxiv_2412_12413
