module

public import PaperLib.LinearAlgebra.QuantumInformation.SubspaceSuboptimality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Order.Filter.Extr
import PaperLib.Analysis.InnerProductSpace.FiniteFrame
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
# Preliminaries, Procrustes Problem, Suboptimality Ratio, and Weighted Measurements

Core definitions and foundational propositions for Albert Senen-Cerda,
*"The suboptimality ratio of projective measurements restricted to low-rank subspaces"*
(`arXiv:2412.12413v1`), covering Preliminaries (Section 2), the Selective Procrustes Problem and
unitary first-order stationary condition (Section 2.1), subspace-aligned projective measurements
and arbitrary orthogonal-complement extensions (Section 2.2), the suboptimality ratio $K_{n, r}$
and Conjecture 5 (Section 3 and Section 5), and weighted projective measurements and Gaussian
random weight operators (Sections 4.1 and 4.3).

## Main declarations

- `Papers.arxiv_2412_12413.procrustesExpectedDistSq`,
  `Papers.arxiv_2412_12413.procrustesExpectedDistSq_def`,
  `Papers.arxiv_2412_12413.procrustesExpectedDistSq_apply`,
  `Papers.arxiv_2412_12413.procrustesExpectedDistSq_nonneg`,
  `Papers.arxiv_2412_12413.procrustesExpectedDistSq_eq_sub_two_mul_overlap`,
  `Papers.arxiv_2412_12413.procrustesExpectedDistSq_eq_sub_two_mul_overlap_comm`,
  `Papers.arxiv_2412_12413.procrustesMinOpt`,
  `Papers.arxiv_2412_12413.procrustesMinOpt_def`,
  `Papers.arxiv_2412_12413.procrustesSubspaceMinOpt`,
  `Papers.arxiv_2412_12413.procrustesSubspaceMinOpt_def`,
  `Papers.arxiv_2412_12413.procrustesSubspaceMinOpt_eq_procrustesMinOpt_restrictSubmodule`,
  `Papers.arxiv_2412_12413.frobeniusNormSq_liftSubmodule`,
  `Papers.arxiv_2412_12413.procrustesExpectedDistSq_liftSubmodule`,
  `Papers.arxiv_2412_12413.procrustesMinOpt_eq_sub_two_mul_ambientPMOpt`,
  `Papers.arxiv_2412_12413.procrustesSubspaceMinOpt_eq_sub_two_mul_subspacePMOpt_restrict`,
  `Papers.arxiv_2412_12413.procrustesSubspaceMinOpt_eq_sub_two_mul_subspacePMOpt`,
  `Papers.arxiv_2412_12413.procrustesSubspaceMinOpt_eq_sub_two_mul_subspacePMOpt_of_isSymmetric`
- `Papers.arxiv_2412_12413.unitaryPMOpt`,
  `Papers.arxiv_2412_12413.unitaryPMOpt_def`,
  `Papers.arxiv_2412_12413.exists_linearIsometryEquiv_conjUnitary_eq`,
  `Papers.arxiv_2412_12413.unitaryPMOpt_eq_ambientPMOpt`,
  `Papers.arxiv_2412_12413.IsFirstOrderStationaryPM`,
  `Papers.arxiv_2412_12413.isFirstOrderStationaryPM_def`,
  `Papers.arxiv_2412_12413.isFirstOrderStationaryPM_iff`,
  `Papers.arxiv_2412_12413.isFirstOrderStationaryPM_symm`,
  `Papers.arxiv_2412_12413.isFirstOrderStationaryPM_comm`,
  `Papers.arxiv_2412_12413.frobeniusNormSq_eq_sum_norm_sq`,
  `Papers.arxiv_2412_12413.frobeniusNormSq_eq_zero_iff`,
  `Papers.arxiv_2412_12413.isSelfAdjoint_commutator_sub_of_isMaxOn_unitary`,
  `Papers.arxiv_2412_12413.isFirstOrderStationaryPM_of_isMaxOn_unitary`,
  `Papers.arxiv_2412_12413.isFirstOrderStationaryPM_of_isMaxOn_unitary_density`
- `Papers.arxiv_2412_12413.subspaceExtendPMWith`,
  `Papers.arxiv_2412_12413.subspaceExtendPMWith_def`,
  `Papers.arxiv_2412_12413.subspaceExtendPMWith_apply`,
  `Papers.arxiv_2412_12413.subspaceExtendPMWith_std`,
  `Papers.arxiv_2412_12413.subspaceExtendPMWith_injective`,
  `Papers.arxiv_2412_12413.isRankOnePMFamily_subspaceExtendPMWith`,
  `Papers.arxiv_2412_12413.trace_mul_pmChannel_subspaceExtendPMWith`,
  `Papers.arxiv_2412_12413.re_trace_mul_pmChannel_subspaceExtendPMWith`,
  `Papers.arxiv_2412_12413.le_subspaceSuboptimalityRatio_of_forall_le`,
  `Papers.arxiv_2412_12413.le_subspaceSuboptimalityRatio_of_forall_pmChannel_le`,
  `Papers.arxiv_2412_12413.subspaceSuboptimalityRatio_le_iff`
- `Papers.arxiv_2412_12413.weightedPM`,
  `Papers.arxiv_2412_12413.weightedPM_def`,
  `Papers.arxiv_2412_12413.weightedPM_apply`,
  `Papers.arxiv_2412_12413.weightedPM_eq_comp_pmChannel`,
  `Papers.arxiv_2412_12413.weightedPM_zero`,
  `Papers.arxiv_2412_12413.weightedPM_add`,
  `Papers.arxiv_2412_12413.weightedPM_smul`,
  `Papers.arxiv_2412_12413.weightedPM_zero_left`,
  `Papers.arxiv_2412_12413.weightedPM_one_left`,
  `Papers.arxiv_2412_12413.trace_mul_weightedPM`,
  `Papers.arxiv_2412_12413.re_trace_mul_weightedPM`,
  `Papers.arxiv_2412_12413.weightedPM_smul_left`,
  `Papers.arxiv_2412_12413.weightedPM_real_smul_left`,
  `Papers.arxiv_2412_12413.isPositive_weightedPM`,
  `Papers.arxiv_2412_12413.re_trace_mul_weightedPM_nonneg`,
  `Papers.arxiv_2412_12413.gaussianWeightOp`,
  `Papers.arxiv_2412_12413.gaussianWeightOp_def`,
  `Papers.arxiv_2412_12413.gaussianWeightOp_apply`,
  `Papers.arxiv_2412_12413.gaussianWeightOp_zero`,
  `Papers.arxiv_2412_12413.gaussianWeightOp_add`,
  `Papers.arxiv_2412_12413.gaussianWeightOp_sub`,
  `Papers.arxiv_2412_12413.gaussianWeightOp_neg`,
  `Papers.arxiv_2412_12413.gaussianWeightOp_smul`

## Source correspondence

- Source LaTeX (`arXiv:2412.12413v1`),
  `Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex`:
  - Section 2 (`Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex:709`,
    Eq. (11) at line 725): rank-one projective measurements `QuantumInformation.IsRankOnePMFamily`
    and channel `QuantumInformation.pmChannel`.
  - Section 2.1 (`Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex:743`,
    Eq. (1) at line 427, Eq. (14) at line 748): `procrustesExpectedDistSq`,
    `procrustesExpectedDistSq_eq_sub_two_mul_overlap`, `procrustesMinOpt`,
    `procrustesSubspaceMinOpt`, `procrustesMinOpt_eq_sub_two_mul_ambientPMOpt`,
    `procrustesSubspaceMinOpt_eq_sub_two_mul_subspacePMOpt`.
  - Section 2.1 (Eq. (15) at line 760, Eq. (16) at line 765):
    `unitaryPMOpt`, `unitaryPMOpt_eq_ambientPMOpt`,
    `IsFirstOrderStationaryPM`, `isFirstOrderStationaryPM_symm`,
    `isFirstOrderStationaryPM_of_isMaxOn_unitary` (using `QuantumInformation.conjUnitary`).
  - Section 2.2 (`Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex:775`,
    Eq. (17) at line 797, Eq. (18) at line 805): `subspaceExtendPMWith`,
    `isRankOnePMFamily_subspaceExtendPMWith`, `re_trace_mul_pmChannel_subspaceExtendPMWith`.
  - Section 3 (`Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex:877`,
    Eq. (20) at line 882):
    `le_subspaceSuboptimalityRatio_of_forall_le`,
    `le_subspaceSuboptimalityRatio_of_forall_pmChannel_le`, `subspaceSuboptimalityRatio_le_iff`
    (on canonical `QuantumInformation.subspaceSuboptimalityRatio`).
  - Section 4.1 (Definition 2 at line 996, Eq. (31) at line 1004)
    and Section 4.3 (Eq. (50) at line 1194): `weightedPM`,
    `weightedPM_eq_comp_pmChannel`, `re_trace_mul_weightedPM`, `weightedPM_smul_left`,
    `weightedPM_real_smul_left`, `isPositive_weightedPM`, `re_trace_mul_weightedPM_nonneg`,
    `gaussianWeightOp`, `gaussianWeightOp_add`, `gaussianWeightOp_sub`, `gaussianWeightOp_smul`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Module QuantumInformation
open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2412_12413

/-! ### Selective Procrustes Problem for Projective Measurements -/

section SelectiveProcrustes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Expected squared Frobenius distance
$\mathbb{E}_{X \sim \mu(\rho, \mathcal{P})}[\|\tau - X\|_F^2] =
\sum_i \mathrm{Re}\,\mathrm{Tr}(P_i \rho)\,\|\tau - P_i\|_F^2$
between a target state $\tau$ and the post-measurement state of $\rho$ under $\mathcal{P}$. -/
@[expose] def procrustesExpectedDistSq {ι : Type*} [Fintype ι] (P : ι → (H →ₗ[ℂ] H))
    (ρ τ : H →ₗ[ℂ] H) : ℝ :=
  ∑ i, (LinearMap.trace ℂ H (P i * ρ)).re * frobeniusNormSq (τ - P i)

theorem procrustesExpectedDistSq_def {ι : Type*} [Fintype ι] (P : ι → (H →ₗ[ℂ] H))
    (ρ τ : H →ₗ[ℂ] H) :
    procrustesExpectedDistSq P ρ τ =
      ∑ i, (LinearMap.trace ℂ H (P i * ρ)).re * frobeniusNormSq (τ - P i) := rfl

@[simp, grind =]
theorem procrustesExpectedDistSq_apply {ι : Type*} [Fintype ι] (P : ι → (H →ₗ[ℂ] H))
    (ρ τ : H →ₗ[ℂ] H) :
    procrustesExpectedDistSq P ρ τ =
      ∑ i, (LinearMap.trace ℂ H (P i * ρ)).re * frobeniusNormSq (τ - P i) := rfl

theorem procrustesExpectedDistSq_nonneg {ι : Type*} [Fintype ι] {P : ι → (H →ₗ[ℂ] H)}
    (hP : IsRankOnePMFamily P) {ρ : H →ₗ[ℂ] H} (hρ : ρ.IsPositive) (τ : H →ₗ[ℂ] H) :
    0 ≤ procrustesExpectedDistSq P ρ τ := by
  rw [procrustesExpectedDistSq_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (re_trace_mul_nonneg_of_isPositive (hP.isPositive i) hρ) (frobeniusNormSq_nonneg (τ - P i))

/-- Identity relating expected squared Frobenius distance under a rank-one projective
measurement to the channel overlap $\mathrm{Re}\,\mathrm{Tr}(\tau\,\mathcal{P}[\rho])$. -/
theorem procrustesExpectedDistSq_eq_sub_two_mul_overlap {ι : Type*} [Fintype ι]
    {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (τ : H →ₗ[ℂ] H) :
    procrustesExpectedDistSq P ρ τ =
      frobeniusNormSq τ + 1 - 2 * (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re := by
  rw [procrustesExpectedDistSq_def]
  exact sum_born_mul_frobeniusNormSq_sub hP hρ τ

theorem procrustesExpectedDistSq_eq_sub_two_mul_overlap_comm {ι : Type*} [Fintype ι]
    {P : ι → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (τ : H →ₗ[ℂ] H) :
    procrustesExpectedDistSq P ρ τ =
      frobeniusNormSq τ + 1 - 2 * (LinearMap.trace ℂ H (ρ * pmChannel P τ)).re := by
  rw [procrustesExpectedDistSq_eq_sub_two_mul_overlap hP hρ τ, trace_mul_pmChannel_comm]

variable (H) in
/-- Minimum expected squared Frobenius distance
$\inf_{\mathcal{P} \in P(\mathcal{H})}
\mathbb{E}_{X \sim \mu(\rho, \mathcal{P})}[\|\tau - X\|_F^2]$
over all rank-one projective measurements on $H$. -/
@[expose] def procrustesMinOpt (ρ τ : H →ₗ[ℂ] H) : ℝ :=
  sInf { r : ℝ | ∃ P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H),
    IsRankOnePMFamily P ∧ r = procrustesExpectedDistSq P ρ τ }

variable (H) in
theorem procrustesMinOpt_def (ρ τ : H →ₗ[ℂ] H) :
    procrustesMinOpt H ρ τ = sInf { r : ℝ | ∃ P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H),
      IsRankOnePMFamily P ∧ r = procrustesExpectedDistSq P ρ τ } := rfl

variable (H) in
/-- Subspace-restricted minimum expected squared Frobenius distance
$\inf_{\mathcal{Q} \in P(\mathcal{S})}
\mathbb{E}_{X \sim \mu(\rho, \mathcal{Q})}[\|\tau - X\|_F^2]$
over rank-one projective measurements on a subspace $\mathcal{S} \le H$. -/
@[expose] def procrustesSubspaceMinOpt (S : Submodule ℂ H) (ρ τ : H →ₗ[ℂ] H) : ℝ :=
  sInf { r : ℝ | ∃ Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S),
    IsRankOnePMFamily Q ∧
      r = procrustesExpectedDistSq Q (restrictSubmodule S ρ) (restrictSubmodule S τ) }

variable (H) in
theorem procrustesSubspaceMinOpt_def (S : Submodule ℂ H) (ρ τ : H →ₗ[ℂ] H) :
    procrustesSubspaceMinOpt H S ρ τ = sInf { r : ℝ | ∃ Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S),
      IsRankOnePMFamily Q ∧
        r = procrustesExpectedDistSq Q (restrictSubmodule S ρ) (restrictSubmodule S τ) } := rfl

theorem procrustesSubspaceMinOpt_eq_procrustesMinOpt_restrictSubmodule
    (S : Submodule ℂ H) (ρ τ : H →ₗ[ℂ] H) :
    procrustesSubspaceMinOpt H S ρ τ =
      procrustesMinOpt S (restrictSubmodule S ρ) (restrictSubmodule S τ) := rfl

private lemma adjoint_subtype_eq_orthogonalProjection (S : Submodule ℂ H) :
    LinearMap.adjoint S.subtype = S.orthogonalProjectionOnto.toLinearMap := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  change ⟪S.orthogonalProjectionOnto x, y⟫_ℂ = ⟪x, (y : H)⟫_ℂ
  rw [← inner_conj_symm (𝕜 := ℂ) (S.orthogonalProjectionOnto x) y,
    S.inner_orthogonalProjectionOnto_eq_of_mem_left y x, inner_conj_symm]

private lemma adjoint_liftSubmodule (S : Submodule ℂ H) (σ : S →ₗ[ℂ] S) :
    LinearMap.adjoint (liftSubmodule S σ) = liftSubmodule S (LinearMap.adjoint σ) := by
  rw [liftSubmodule_def, LinearMap.adjoint_comp, LinearMap.adjoint_comp,
    adjoint_subtype_eq_orthogonalProjection, ← adjoint_subtype_eq_orthogonalProjection,
    LinearMap.adjoint_adjoint, adjoint_subtype_eq_orthogonalProjection, LinearMap.comp_assoc,
    liftSubmodule_def]

private lemma trace_liftSubmodule (S : Submodule ℂ H) (σ : S →ₗ[ℂ] S) :
    LinearMap.trace ℂ H (liftSubmodule S σ) = LinearMap.trace ℂ S σ := by
  have h1 : liftSubmodule S σ =
      S.subtype ∘ₗ (σ ∘ₗ S.orthogonalProjectionOnto.toLinearMap) := LinearMap.ext fun _ ↦ rfl
  have h2 : (σ ∘ₗ S.orthogonalProjectionOnto.toLinearMap) ∘ₗ S.subtype = σ :=
    LinearMap.ext fun x ↦ by simp
  rw [h1, LinearMap.trace_comp_comm', h2]

private lemma restrictSubmodule_liftSubmodule (S : Submodule ℂ H) (σ : S →ₗ[ℂ] S) :
    restrictSubmodule S (liftSubmodule S σ) = σ :=
  LinearMap.ext fun x ↦ by simp

theorem frobeniusNormSq_liftSubmodule (S : Submodule ℂ H) (σ : S →ₗ[ℂ] S) :
    frobeniusNormSq (liftSubmodule S σ) = frobeniusNormSq σ := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, adjoint_liftSubmodule, liftSubmodule_mul,
    trace_liftSubmodule]

theorem procrustesExpectedDistSq_liftSubmodule {ι : Type*} [Fintype ι] (S : Submodule ℂ H)
    (Q : ι → (S →ₗ[ℂ] S)) (ρ : H →ₗ[ℂ] H) {τ : H →ₗ[ℂ] H} (hτ : τ.IsSymmetric)
    (hτ_supp : IsSupportedOnSubspace S τ) :
    procrustesExpectedDistSq (fun i ↦ liftSubmodule S (Q i)) ρ τ =
      procrustesExpectedDistSq Q (restrictSubmodule S ρ) (restrictSubmodule S τ) := by
  have hτ_lift : τ = liftSubmodule S (restrictSubmodule S τ) :=
    (liftSubmodule_restrictSubmodule S hτ hτ_supp).symm
  rw [procrustesExpectedDistSq_def, procrustesExpectedDistSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htr : LinearMap.trace ℂ H (liftSubmodule S (Q i) * ρ) =
      LinearMap.trace ℂ S (Q i * restrictSubmodule S ρ) := by
    rw [LinearMap.trace_mul_comm ℂ _ ρ, trace_mul_liftSubmodule, LinearMap.trace_mul_comm]
  have hsub : τ - liftSubmodule S (Q i) = liftSubmodule S (restrictSubmodule S τ - Q i) := by
    nth_rw 1 [hτ_lift]
    exact LinearMap.ext fun x ↦ by simp
  rw [htr, hsub, frobeniusNormSq_liftSubmodule]

private lemma sInf_image_const_sub_two_mul {B : Set ℝ} (hB_ne : B.Nonempty)
    (hB_bdd : BddAbove B) (c : ℝ) :
    sInf ((fun x : ℝ ↦ c - 2 * x) '' B) = c - 2 * sSup B := by
  have himg_ne : ((fun x : ℝ ↦ c - 2 * x) '' B).Nonempty := hB_ne.image _
  refine le_antisymm ?_ ?_
  · have hle : ∀ x ∈ B, sInf ((fun x : ℝ ↦ c - 2 * x) '' B) ≤ c - 2 * x := fun x hx ↦
      csInf_le ⟨c - 2 * sSup B, by rintro _ ⟨y, hy, rfl⟩; linarith [le_csSup hB_bdd hy]⟩
        ⟨x, hx, rfl⟩
    have hsup : sSup B ≤ (c - sInf ((fun x : ℝ ↦ c - 2 * x) '' B)) / 2 :=
      csSup_le hB_ne fun x hx ↦ by linarith [hle x hx]
    linarith
  · refine le_csInf himg_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [le_csSup hB_bdd hx]

/-- Equivalence between the ambient selective Procrustes minimization problem and ambient
projective measurement overlap maximization. -/
theorem procrustesMinOpt_eq_sub_two_mul_ambientPMOpt {ρ : H →ₗ[ℂ] H}
    (hρ : IsDensityOperator ρ) (τ : H →ₗ[ℂ] H) :
    procrustesMinOpt H ρ τ = frobeniusNormSq τ + 1 - 2 * ambientPMOpt H ρ τ := by
  let B : Set ℝ := { x : ℝ | ∃ P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H),
    IsRankOnePMFamily P ∧ x = (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re }
  have hB_ne : B.Nonempty :=
    ⟨_, ofOrthonormalBasis (stdOrthonormalBasis ℂ H), isRankOnePMFamily_ofOrthonormalBasis _, rfl⟩
  have hB_bdd : BddAbove B := bddAbove_ambientPMOpt_set ρ τ
  have hset : { r : ℝ | ∃ P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H),
      IsRankOnePMFamily P ∧ r = procrustesExpectedDistSq P ρ τ } =
      (fun x : ℝ ↦ frobeniusNormSq τ + 1 - 2 * x) '' B := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, B]
    refine ⟨fun ⟨P, hP, hr⟩ ↦ ⟨_, ⟨P, hP, rfl⟩, ?_⟩, fun ⟨x, ⟨P, hP, hx⟩, hr⟩ ↦ ⟨P, hP, ?_⟩⟩
    · rw [hr, procrustesExpectedDistSq_eq_sub_two_mul_overlap hP hρ τ]
    · rw [← hr, hx, procrustesExpectedDistSq_eq_sub_two_mul_overlap hP hρ τ]
  rw [procrustesMinOpt_def, hset, sInf_image_const_sub_two_mul hB_ne hB_bdd, ambientPMOpt_def]

theorem procrustesSubspaceMinOpt_eq_sub_two_mul_subspacePMOpt_restrict (S : Submodule ℂ H)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (hρ_supp : IsSupportedOnSubspace S ρ)
    (τ : H →ₗ[ℂ] H) :
    procrustesSubspaceMinOpt H S ρ τ =
      frobeniusNormSq (restrictSubmodule S τ) + 1 - 2 * subspacePMOpt H S ρ τ := by
  rw [procrustesSubspaceMinOpt_eq_procrustesMinOpt_restrictSubmodule,
    subspacePMOpt_eq_ambientPMOpt_restrictSubmodule]
  exact procrustesMinOpt_eq_sub_two_mul_ambientPMOpt
    (isDensityOperator_restrictSubmodule S hρ hρ_supp) (restrictSubmodule S τ)

theorem procrustesSubspaceMinOpt_eq_sub_two_mul_subspacePMOpt_of_isSymmetric
    (S : Submodule ℂ H) {ρ τ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    (hρ_supp : IsSupportedOnSubspace S ρ) (hτ : τ.IsSymmetric)
    (hτ_supp : IsSupportedOnSubspace S τ) :
    procrustesSubspaceMinOpt H S ρ τ = frobeniusNormSq τ + 1 - 2 * subspacePMOpt H S ρ τ := by
  have hnorm : frobeniusNormSq (restrictSubmodule S τ) = frobeniusNormSq τ := by
    conv_rhs => rw [← liftSubmodule_restrictSubmodule S hτ hτ_supp]
    exact (frobeniusNormSq_liftSubmodule S (restrictSubmodule S τ)).symm
  rw [procrustesSubspaceMinOpt_eq_sub_two_mul_subspacePMOpt_restrict S hρ hρ_supp τ, hnorm]

/-- Equivalence between the subspace-restricted selective Procrustes minimization problem and
subspace projective measurement overlap maximization for states supported on $\mathcal{S}$. -/
theorem procrustesSubspaceMinOpt_eq_sub_two_mul_subspacePMOpt (S : Submodule ℂ H)
    {ρ τ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (hρ_supp : IsSupportedOnSubspace S ρ)
    (hτ : IsDensityOperator τ) (hτ_supp : IsSupportedOnSubspace S τ) :
    procrustesSubspaceMinOpt H S ρ τ = frobeniusNormSq τ + 1 - 2 * subspacePMOpt H S ρ τ :=
  procrustesSubspaceMinOpt_eq_sub_two_mul_subspacePMOpt_of_isSymmetric
    S hρ hρ_supp hτ.isPositive.isSymmetric hτ_supp

end SelectiveProcrustes

/-! ### Unitary Parametrization and First-Order Stationary Condition -/

section UnitaryAndStationary

/-- Maximum expected overlap
$\sup_{U \in U(H)} \mathrm{Re}\,\mathrm{Tr}(\tau\,\mathcal{P}(U)[\rho])$
over all unitary conjugations of a fixed rank-one projective measurement family $\mathcal{P}_0$. -/
@[expose] def unitaryPMOpt (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P₀ : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H)) (ρ τ : H →ₗ[ℂ] H) : ℝ :=
  sSup { r : ℝ | ∃ U : H ≃ₗᵢ[ℂ] H,
    r = (LinearMap.trace ℂ H (τ * pmChannel (conjUnitary U P₀) ρ)).re }

theorem unitaryPMOpt_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P₀ : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H)) (ρ τ : H →ₗ[ℂ] H) :
    unitaryPMOpt H P₀ ρ τ = sSup { r : ℝ | ∃ U : H ≃ₗᵢ[ℂ] H,
      r = (LinearMap.trace ℂ H (τ * pmChannel (conjUnitary U P₀) ρ)).re } := rfl

private noncomputable def rankOneVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P)
    (i : Fin (Module.finrank ℂ H)) : H :=
  (exists_unit_eq_rankOne_of_isStarProjection_finrank_one
    (hP.isStarProjection i) (hP.finrank_range_eq_one i)).choose

private lemma norm_rankOneVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P)
    (i : Fin (Module.finrank ℂ H)) : ‖rankOneVec hP i‖ = 1 :=
  (exists_unit_eq_rankOne_of_isStarProjection_finrank_one
    (hP.isStarProjection i) (hP.finrank_range_eq_one i)).choose_spec.1

private lemma rankOne_rankOneVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P)
    (i : Fin (Module.finrank ℂ H)) :
    (InnerProductSpace.rankOne ℂ (rankOneVec hP i) (rankOneVec hP i) : H →ₗ[ℂ] H) = P i :=
  (exists_unit_eq_rankOne_of_isStarProjection_finrank_one
    (hP.isStarProjection i) (hP.finrank_range_eq_one i)).choose_spec.2.symm

private lemma orthonormal_rankOneVec {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) :
    Orthonormal ℂ (rankOneVec hP) := by
  refine ⟨norm_rankOneVec hP, fun {i j} hij ↦ ?_⟩
  have hmul : (P i * P j) (rankOneVec hP j) = 0 := by rw [hP.mul_eq_zero_of_ne hij]; rfl
  rw [← rankOne_rankOneVec hP i, ← rankOne_rankOneVec hP j] at hmul
  simp [mul_apply_eq_comp, norm_rankOneVec hP j] at hmul
  have hne : rankOneVec hP i ≠ 0 := fun h ↦ by
    have := norm_rankOneVec hP i; rw [h, norm_zero] at this; exact one_ne_zero this.symm
  exact hmul.resolve_right hne

private noncomputable def orthonormalBasisOfRankOnePM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) :
    OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H :=
  OrthonormalBasis.mk (orthonormal_rankOneVec hP) (Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card (orthonormal_rankOneVec hP).linearIndependent,
      Fintype.card_fin])).ge

private lemma ofOrthonormalBasis_orthonormalBasisOfRankOnePM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H)} (hP : IsRankOnePMFamily P) :
    ofOrthonormalBasis (orthonormalBasisOfRankOnePM hP) = P := by
  funext i
  rw [ofOrthonormalBasis_apply, orthonormalBasisOfRankOnePM, OrthonormalBasis.coe_mk,
    rankOne_rankOneVec hP i]

private lemma conjOp_rankOne_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H ≃ₗᵢ[ℂ] H) (u : H) :
    conjOp U (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H) =
      (InnerProductSpace.rankOne ℂ (U u) (U u) : H →ₗ[ℂ] H) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [conjOp_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    map_smul]
  congr 1
  rw [← U.apply_symm_apply x, U.inner_map_map, U.apply_symm_apply]

theorem exists_linearIsometryEquiv_conjUnitary_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {P₀ P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H)}
    (hP₀ : IsRankOnePMFamily P₀) (hP : IsRankOnePMFamily P) :
    ∃ U : H ≃ₗᵢ[ℂ] H, conjUnitary U P₀ = P := by
  let b₀ := orthonormalBasisOfRankOnePM hP₀
  let b := orthonormalBasisOfRankOnePM hP
  refine ⟨b₀.repr.trans b.repr.symm, funext fun i ↦ ?_⟩
  rw [← ofOrthonormalBasis_orthonormalBasisOfRankOnePM hP₀,
    ← ofOrthonormalBasis_orthonormalBasisOfRankOnePM hP]
  have hi : (b₀.repr.trans b.repr.symm) (b₀ i) = b i := by
    rw [LinearIsometryEquiv.trans_apply, OrthonormalBasis.repr_self,
      OrthonormalBasis.repr_symm_single]
  dsimp only [b₀, b] at hi ⊢
  simp only [conjUnitary_apply, ofOrthonormalBasis_apply, conjOp_rankOne_self, hi]

/-- Unitary orbit optimization over $U(H)$ equals the unconstrained ambient rank-one projective
measurement optimum. -/
theorem unitaryPMOpt_eq_ambientPMOpt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {P₀ : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H)} (hP₀ : IsRankOnePMFamily P₀)
    (ρ τ : H →ₗ[ℂ] H) :
    unitaryPMOpt H P₀ ρ τ = ambientPMOpt H ρ τ := by
  let S_U : Set ℝ := { r : ℝ | ∃ U : H ≃ₗᵢ[ℂ] H,
    r = (LinearMap.trace ℂ H (τ * pmChannel (conjUnitary U P₀) ρ)).re }
  let S_P : Set ℝ := { r : ℝ | ∃ P : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H),
    IsRankOnePMFamily P ∧ r = (LinearMap.trace ℂ H (τ * pmChannel P ρ)).re }
  have hsub : S_U ⊆ S_P := by
    rintro r ⟨U, rfl⟩
    exact ⟨conjUnitary U P₀, (isRankOnePMFamily_conjUnitary_iff U P₀).mpr hP₀, rfl⟩
  have hsup : S_P ⊆ S_U := by
    rintro r ⟨P, hP, rfl⟩
    obtain ⟨U, rfl⟩ := exists_linearIsometryEquiv_conjUnitary_eq hP₀ hP
    exact ⟨U, rfl⟩
  have hset : S_U = S_P := Set.Subset.antisymm hsub hsup
  rw [unitaryPMOpt_def, ambientPMOpt_def]
  exact congrArg sSup hset

/-- First-order stationary condition $[\rho, \mathcal{P}[\tau]] = [\mathcal{P}[\rho], \tau]$ for
critical points of the unitary Procrustes optimization problem. -/
@[expose] def IsFirstOrderStationaryPM {H ι : Type*} [AddCommGroup H] [Module ℂ H] [Fintype ι]
    (ρ τ : H →ₗ[ℂ] H) (P : ι → (H →ₗ[ℂ] H)) : Prop :=
  ρ * pmChannel P τ - pmChannel P τ * ρ = pmChannel P ρ * τ - τ * pmChannel P ρ

theorem isFirstOrderStationaryPM_def {H ι : Type*} [AddCommGroup H] [Module ℂ H] [Fintype ι]
    (ρ τ : H →ₗ[ℂ] H) (P : ι → (H →ₗ[ℂ] H)) :
    IsFirstOrderStationaryPM ρ τ P =
      (ρ * pmChannel P τ - pmChannel P τ * ρ = pmChannel P ρ * τ - τ * pmChannel P ρ) := rfl

@[simp, grind =]
theorem isFirstOrderStationaryPM_iff {H ι : Type*} [AddCommGroup H] [Module ℂ H] [Fintype ι]
    (ρ τ : H →ₗ[ℂ] H) (P : ι → (H →ₗ[ℂ] H)) :
    IsFirstOrderStationaryPM ρ τ P ↔
      ρ * pmChannel P τ - pmChannel P τ * ρ = pmChannel P ρ * τ - τ * pmChannel P ρ := Iff.rfl

theorem isFirstOrderStationaryPM_symm {H ι : Type*} [AddCommGroup H] [Module ℂ H] [Fintype ι]
    {ρ τ : H →ₗ[ℂ] H} {P : ι → (H →ₗ[ℂ] H)} (h : IsFirstOrderStationaryPM ρ τ P) :
    IsFirstOrderStationaryPM τ ρ P := by
  rw [isFirstOrderStationaryPM_iff] at h ⊢
  have hneg := congrArg Neg.neg h
  simpa only [neg_sub] using hneg.symm

theorem isFirstOrderStationaryPM_comm {H ι : Type*} [AddCommGroup H] [Module ℂ H] [Fintype ι]
    (ρ τ : H →ₗ[ℂ] H) (P : ι → (H →ₗ[ℂ] H)) :
    IsFirstOrderStationaryPM ρ τ P ↔ IsFirstOrderStationaryPM τ ρ P :=
  ⟨isFirstOrderStationaryPM_symm, isFirstOrderStationaryPM_symm⟩

theorem frobeniusNormSq_eq_sum_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H) :
    frobeniusNormSq A = ∑ i, ‖A (stdOrthonormalBasis ℂ H i)‖ ^ 2 := by
  let b := stdOrthonormalBasis ℂ H
  rw [frobeniusNormSq_def, LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_apply_eq_comp, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem frobeniusNormSq_eq_zero_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (A : H →ₗ[ℂ] H) :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, frobeniusNormSq_zero]⟩
  rw [frobeniusNormSq_eq_sum_norm_sq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h
  refine (stdOrthonormalBasis ℂ H).toBasis.ext fun i ↦ ?_
  have hi := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  simp [norm_eq_zero.mp hi]

private lemma toContinuousLinearMap_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H] (A : H →ₗ[ℂ] H) :
    (LinearMap.adjoint A).toContinuousLinearMap = star A.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  change ⟪y, LinearMap.adjoint A x⟫_ℂ = ⟪y, A.toContinuousLinearMap.adjoint x⟫_ℂ
  rw [LinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  rfl

private noncomputable def skewAdjointExpUnitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Kc : H →L[ℂ] H)
    (hKc : star Kc = -Kc) (t : ℝ) : H ≃ₗᵢ[ℂ] H :=
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  have hskew : t • Kc ∈ skewAdjoint (H →L[ℂ] H) := by
    rw [skewAdjoint.mem_iff, star_smul, star_trivial, hKc, smul_neg]
  Unitary.linearIsometryEquiv ⟨NormedSpace.exp (t • Kc),
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hskew⟩

private lemma skewAdjointExpUnitary_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Kc : H →L[ℂ] H)
    (hKc : star Kc = -Kc) (t : ℝ) (x : H) :
    skewAdjointExpUnitary Kc hKc t x = NormedSpace.exp (t • Kc) x :=
  rfl

private lemma skewAdjointExpUnitary_symm_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Kc : H →L[ℂ] H)
    (hKc : star Kc = -Kc) (t : ℝ) (x : H) :
    (skewAdjointExpUnitary Kc hKc t).symm x = NormedSpace.exp (t • (-Kc)) x := by
  have hstar : star (NormedSpace.exp (t • Kc)) = NormedSpace.exp (t • (-Kc)) := by
    rw [NormedSpace.star_exp, star_smul, star_trivial, hKc]
  change (star (NormedSpace.exp (t • Kc))) x = NormedSpace.exp (t • (-Kc)) x
  rw [hstar]

private lemma toLinearMap_sum_clm {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (f : ι → (H →L[ℂ] H)) :
    (∑ i, f i).toLinearMap = ∑ i, (f i).toLinearMap := by
  ext x
  simp only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe, sum_apply]

private lemma trace_deriv_unitary_expansion {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι]
    (P : ι → (H →ₗ[ℂ] H)) (ρ τ K : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ H (∑ i, ρ * ((K * P i - P i * K) * τ * P i +
      P i * τ * (K * P i - P i * K))) =
      LinearMap.trace ℂ H ((pmChannel P ρ * τ - τ * pmChannel P ρ -
        (ρ * pmChannel P τ - pmChannel P τ * ρ)) * K) := by
  rw [map_sum]
  have hterm : ∀ i : ι,
      LinearMap.trace ℂ H (ρ * ((K * P i - P i * K) * τ * P i +
        P i * τ * (K * P i - P i * K))) =
        LinearMap.trace ℂ H ((P i * ρ * P i * τ - τ * (P i * ρ * P i) -
          (ρ * (P i * τ * P i) - P i * τ * P i * ρ)) * K) := fun i ↦ by
    have h1 : LinearMap.trace ℂ H ((ρ * K) * (P i * τ * P i)) =
        LinearMap.trace ℂ H ((P i * τ * P i * ρ) * K) := by
      rw [LinearMap.trace_mul_comm]; simp only [mul_assoc]
    have h2 : LinearMap.trace ℂ H (((ρ * P i) * K) * (τ * P i)) =
        LinearMap.trace ℂ H ((τ * (P i * ρ * P i)) * K) := by
      rw [LinearMap.trace_mul_comm]; simp only [mul_assoc]
    have h3 : LinearMap.trace ℂ H (((ρ * P i * τ) * K) * P i) =
        LinearMap.trace ℂ H ((P i * ρ * P i * τ) * K) := by
      rw [LinearMap.trace_mul_comm]; simp only [mul_assoc]
    have hexp1 : ρ * ((K * P i - P i * K) * τ * P i + P i * τ * (K * P i - P i * K)) =
        (ρ * K) * (P i * τ * P i) - ((ρ * P i) * K) * (τ * P i) +
          ((ρ * P i * τ) * K) * P i - (ρ * (P i * τ * P i)) * K := by
      noncomm_ring
    have hexp2 : (P i * ρ * P i * τ - τ * (P i * ρ * P i) -
        (ρ * (P i * τ * P i) - P i * τ * P i * ρ)) * K =
        (P i * τ * P i * ρ) * K - (τ * (P i * ρ * P i)) * K +
          (P i * ρ * P i * τ) * K - (ρ * (P i * τ * P i)) * K := by
      noncomm_ring
    rw [hexp1, hexp2, map_sub, map_add, map_sub, map_sub, map_add, map_sub, h1, h2, h3]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← map_sum, ← Finset.sum_mul]
  congr 1
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← pmChannel_def]

private lemma re_trace_mul_skewAdjoint_eq_zero_of_isMaxOn {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H] [Fintype ι]
    (P₀ : ι → (H →ₗ[ℂ] H)) (ρ τ : H →ₗ[ℂ] H) (Ustar : H ≃ₗᵢ[ℂ] H)
    (hmax : IsMaxOn (fun U : H ≃ₗᵢ[ℂ] H ↦
      (LinearMap.trace ℂ H (ρ * pmChannel (conjUnitary U P₀) τ)).re) Set.univ Ustar)
    {K : H →ₗ[ℂ] H} (hK : LinearMap.adjoint K = -K) :
    (LinearMap.trace ℂ H ((pmChannel (conjUnitary Ustar P₀) ρ * τ -
      τ * pmChannel (conjUnitary Ustar P₀) ρ -
      (ρ * pmChannel (conjUnitary Ustar P₀) τ -
        pmChannel (conjUnitary Ustar P₀) τ * ρ)) * K)).re = 0 := by
  let Pstar := conjUnitary Ustar P₀
  let Kc : H →L[ℂ] H := K.toContinuousLinearMap
  have hKc : star Kc = -Kc := by
    rw [← toContinuousLinearMap_adjoint, hK]; ext _; rfl
  let E : ℝ → (H →L[ℂ] H) := fun t ↦ NormedSpace.exp (t • Kc)
  let Einv : ℝ → (H →L[ℂ] H) := fun t ↦ NormedSpace.exp (t • (-Kc))
  have hE0 : E 0 = 1 := by simp [E]
  have hEinv0 : Einv 0 = 1 := by simp [Einv]
  have hEd : HasDerivAt E Kc 0 := by
    simpa [E, hE0] using hasDerivAt_exp_smul_const Kc (0 : ℝ)
  have hEinvd : HasDerivAt Einv (-Kc) 0 := by
    simpa [Einv, hEinv0] using hasDerivAt_exp_smul_const (-Kc) (0 : ℝ)
  let ρc := ρ.toContinuousLinearMap
  let τc := τ.toContinuousLinearMap
  let Pc : ι → (H →L[ℂ] H) := fun i ↦ (Pstar i).toContinuousLinearMap
  let Q : ι → ℝ → (H →L[ℂ] H) := fun i t ↦ E t * Pc i * Einv t
  have hQ0 : ∀ i, Q i 0 = Pc i := fun i ↦ by simp [Q, hE0, hEinv0]
  have hQd : ∀ i, HasDerivAt (Q i) (Kc * Pc i - Pc i * Kc) 0 := fun i ↦ by
    have h1 : HasDerivAt (fun t ↦ E t * Pc i) (Kc * Pc i) 0 := hEd.mul_const (Pc i)
    have h2 : HasDerivAt (fun t ↦ (E t * Pc i) * Einv t)
        (Kc * Pc i * Einv 0 + (E 0 * Pc i) * (-Kc)) 0 := h1.mul hEinvd
    simpa [Q, hE0, hEinv0, sub_eq_add_neg, mul_assoc] using h2
  let term : ι → ℝ → (H →L[ℂ] H) := fun i t ↦ ρc * (Q i t * τc * Q i t)
  have htermd : ∀ i, HasDerivAt (term i)
      (ρc * ((Kc * Pc i - Pc i * Kc) * τc * Pc i + Pc i * τc * (Kc * Pc i - Pc i * Kc))) 0 :=
    fun i ↦ by
      have h1 : HasDerivAt (fun t ↦ Q i t * τc) ((Kc * Pc i - Pc i * Kc) * τc) 0 :=
        (hQd i).mul_const τc
      have h2 : HasDerivAt (fun t ↦ Q i t * τc * Q i t)
          ((Kc * Pc i - Pc i * Kc) * τc * Q i 0 + (Q i 0 * τc) * (Kc * Pc i - Pc i * Kc)) 0 :=
        h1.mul (hQd i)
      rw [hQ0 i] at h2
      exact h2.const_mul ρc
  let F : ℝ → (H →L[ℂ] H) := fun t ↦ ∑ i, term i t
  have hFd : HasDerivAt F
      (∑ i, ρc * ((Kc * Pc i - Pc i * Kc) * τc * Pc i +
        Pc i * τc * (Kc * Pc i - Pc i * Kc))) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ htermd i
  let b := stdOrthonormalBasis ℂ H
  let trLin : (H →L[ℂ] H) →ₗ[ℝ] ℝ :=
    { toFun := fun T ↦ (LinearMap.trace ℂ H T.toLinearMap).re
      map_add' := fun T₁ T₂ ↦ by simp [map_add, Complex.add_re]
      map_smul' := fun r T ↦ by
        change (LinearMap.trace ℂ H ((r : ℂ) • T.toLinearMap)).re =
          r * (LinearMap.trace ℂ H T.toLinearMap).re
        rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul] }
  have htr_bound : ∀ T : H →L[ℂ] H, ‖trLin T‖ ≤ (Module.finrank ℂ H : ℝ) * ‖T‖ := fun T ↦ by
    rw [Real.norm_eq_abs]
    change |(LinearMap.trace ℂ H T.toLinearMap).re| ≤ _
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
    calc
      |∑ i : Fin (Module.finrank ℂ H), (⟪b i, T.toLinearMap (b i)⟫_ℂ).re|
          ≤ ∑ i : Fin (Module.finrank ℂ H),
              |(⟪b i, T.toLinearMap (b i)⟫_ℂ).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (Module.finrank ℂ H), ‖T‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          calc
            |(⟪b i, T (b i)⟫_ℂ).re| ≤ ‖⟪b i, T (b i)⟫_ℂ‖ := Complex.abs_re_le_norm _
            _ ≤ ‖b i‖ * ‖T (b i)‖ := norm_inner_le_norm _ _
            _ ≤ ‖b i‖ * (‖T‖ * ‖b i‖) :=
                mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
            _ = ‖T‖ := by simp [b.orthonormal.1 i]
      _ = (Module.finrank ℂ H : ℝ) * ‖T‖ := by simp
  let trCLM : (H →L[ℂ] H) →L[ℝ] ℝ := trLin.mkContinuous (Module.finrank ℂ H) htr_bound
  have hcomp : HasDerivAt (fun t ↦ trCLM (F t))
      (trCLM (∑ i, ρc * ((Kc * Pc i - Pc i * Kc) * τc * Pc i +
        Pc i * τc * (Kc * Pc i - Pc i * Kc)))) 0 :=
    trCLM.hasFDerivAt.comp_hasDerivAt 0 hFd
  have hF_eq : ∀ t : ℝ, trCLM (F t) =
      (LinearMap.trace ℂ H (ρ * pmChannel (conjUnitary (skewAdjointExpUnitary Kc hKc t * Ustar)
        P₀) τ)).re := fun t ↦ by
    have hmul_conj : conjUnitary (skewAdjointExpUnitary Kc hKc t * Ustar) P₀ =
        conjUnitary (skewAdjointExpUnitary Kc hKc t) (conjUnitary Ustar P₀) :=
      funext fun _ ↦ LinearMap.ext fun _ ↦ rfl
    have hlin : (F t).toLinearMap =
        ρ * pmChannel (conjUnitary (skewAdjointExpUnitary Kc hKc t * Ustar) P₀) τ := by
      rw [hmul_conj, pmChannel_def, Finset.mul_sum]
      ext x
      simp only [F, term, Q, E, Einv, Pstar, ρc, τc, Pc, sum_apply, LinearMap.sum_apply,
        ContinuousLinearMap.coe_coe, mul_apply_eq_comp, conjUnitary_apply, conjOp_apply,
        skewAdjointExpUnitary_apply, skewAdjointExpUnitary_symm_apply]
      rfl
    change (LinearMap.trace ℂ H (F t).toLinearMap).re = _
    rw [hlin]
  have h0_eq : skewAdjointExpUnitary Kc hKc 0 * Ustar = Ustar := by
    ext x
    change NormedSpace.exp ((0 : ℝ) • Kc) (Ustar x) = Ustar x
    simp
  have hlocal : IsLocalMax (fun t : ℝ ↦ trCLM (F t)) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    change trCLM (F t) ≤ trCLM (F 0)
    rw [hF_eq t, hF_eq 0, h0_eq]
    exact hmax (Set.mem_univ _)
  have hderiv0 : trCLM (∑ i, ρc * ((Kc * Pc i - Pc i * Kc) * τc * Pc i +
      Pc i * τc * (Kc * Pc i - Pc i * Kc))) = 0 :=
    hlocal.hasDerivAt_eq_zero hcomp
  have hlin_deriv : (∑ i, ρc * ((Kc * Pc i - Pc i * Kc) * τc * Pc i +
      Pc i * τc * (Kc * Pc i - Pc i * Kc))).toLinearMap =
      ∑ i, ρ * ((K * Pstar i - Pstar i * K) * τ * Pstar i +
        Pstar i * τ * (K * Pstar i - Pstar i * K)) := by
    rw [toLinearMap_sum_clm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext x
    simp only [ContinuousLinearMap.coe_coe, mul_apply_eq_comp, LinearMap.add_apply,
      LinearMap.sub_apply]
    rfl
  change (LinearMap.trace ℂ H _).re = 0
  rw [← trace_deriv_unitary_expansion Pstar ρ τ K, ← hlin_deriv]
  exact hderiv0

theorem isSelfAdjoint_commutator_sub_of_isMaxOn_unitary {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι]
    (P₀ : ι → (H →ₗ[ℂ] H)) (ρ τ : H →ₗ[ℂ] H) (Ustar : H ≃ₗᵢ[ℂ] H)
    (hmax : IsMaxOn (fun U : H ≃ₗᵢ[ℂ] H ↦
      (LinearMap.trace ℂ H (ρ * pmChannel (conjUnitary U P₀) τ)).re) Set.univ Ustar) :
    IsSelfAdjoint (pmChannel (conjUnitary Ustar P₀) ρ * τ -
      τ * pmChannel (conjUnitary Ustar P₀) ρ -
      (ρ * pmChannel (conjUnitary Ustar P₀) τ -
        pmChannel (conjUnitary Ustar P₀) τ * ρ)) := by
  have hcomp : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let M := pmChannel (conjUnitary Ustar P₀) ρ * τ -
    τ * pmChannel (conjUnitary Ustar P₀) ρ -
    (ρ * pmChannel (conjUnitary Ustar P₀) τ -
      pmChannel (conjUnitary Ustar P₀) τ * ρ)
  let D := M - LinearMap.adjoint M
  have hD_adj : LinearMap.adjoint D = -D := by
    rw [map_sub, LinearMap.adjoint_adjoint, neg_sub]
  have hK_adj : LinearMap.adjoint (LinearMap.adjoint D) = -(LinearMap.adjoint D) := by
    rw [LinearMap.adjoint_adjoint, hD_adj, neg_neg]
  have h1 : (LinearMap.trace ℂ H (M * LinearMap.adjoint D)).re = 0 :=
    re_trace_mul_skewAdjoint_eq_zero_of_isMaxOn P₀ ρ τ Ustar hmax hK_adj
  have h2 : (LinearMap.trace ℂ H (M * D)).re = 0 :=
    re_trace_mul_skewAdjoint_eq_zero_of_isMaxOn P₀ ρ τ Ustar hmax hD_adj
  have h3 : (LinearMap.trace ℂ H (LinearMap.adjoint M * LinearMap.adjoint D)).re = 0 := by
    have hadj : LinearMap.adjoint M * LinearMap.adjoint D = LinearMap.adjoint (D * M) :=
      (LinearMap.adjoint_comp D M).symm
    rw [hadj, LinearMap.trace_adjoint, Complex.conj_re, LinearMap.trace_mul_comm]
    exact h2
  have hnorm0 : frobeniusNormSq D = 0 := by
    rw [frobeniusNormSq_def, sub_mul, map_sub, Complex.sub_re, h1, h3, sub_zero]
  have hD0 : D = 0 := (frobeniusNormSq_eq_zero_iff D).mp hnorm0
  rw [LinearMap.isSelfAdjoint_iff']
  exact (sub_eq_zero.mp hD0).symm

private lemma isSelfAdjoint_pmChannel {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι]
    {P : ι → (H →ₗ[ℂ] H)} (hP : ∀ i, IsSelfAdjoint (P i))
    {A : H →ₗ[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (pmChannel P A) := by
  rw [LinearMap.isSelfAdjoint_iff', pmChannel_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hPi : LinearMap.adjoint (P i) = P i := LinearMap.isSelfAdjoint_iff'.mp (hP i)
  have hAi : LinearMap.adjoint A = A := LinearMap.isSelfAdjoint_iff'.mp hA
  change star (P i * A * P i) = P i * A * P i
  rw [star_mul, star_mul, LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint, hPi, hAi, mul_assoc]

private lemma adjoint_commutator_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {A B : H →ₗ[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    LinearMap.adjoint (A * B - B * A) = -(A * B - B * A) := by
  have hA' : LinearMap.adjoint A = A := LinearMap.isSelfAdjoint_iff'.mp hA
  have hB' : LinearMap.adjoint B = B := LinearMap.isSelfAdjoint_iff'.mp hB
  change star (A * B - B * A) = -(A * B - B * A)
  rw [star_sub, star_mul, star_mul, LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint,
    hA', hB', neg_sub]

/-- First-order necessary optimality condition: if $U^\star \in U(H)$ maximizes
$U \mapsto \mathrm{Re}\,\mathrm{Tr}(\rho\,\mathcal{P}(U)[\tau])$ over all unitaries, then
$\mathcal{P}^\star = \mathcal{P}(U^\star)$ satisfies
$[\rho, \mathcal{P}^\star[\tau]] = [\mathcal{P}^\star[\rho], \tau]$. -/
theorem isFirstOrderStationaryPM_of_isMaxOn_unitary {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι]
    {P₀ : ι → (H →ₗ[ℂ] H)} (hP₀ : IsRankOnePMFamily P₀)
    {ρ τ : H →ₗ[ℂ] H} (hρ : IsSelfAdjoint ρ) (hτ : IsSelfAdjoint τ)
    {Ustar : H ≃ₗᵢ[ℂ] H}
    (hmax : IsMaxOn (fun U : H ≃ₗᵢ[ℂ] H ↦
      (LinearMap.trace ℂ H (ρ * pmChannel (conjUnitary U P₀) τ)).re) Set.univ Ustar) :
    IsFirstOrderStationaryPM ρ τ (conjUnitary Ustar P₀) := by
  let Pstar := conjUnitary Ustar P₀
  have hPstar : IsRankOnePMFamily Pstar := (isRankOnePMFamily_conjUnitary_iff Ustar P₀).mpr hP₀
  have hPstar_sa : ∀ i, IsSelfAdjoint (Pstar i) := fun i ↦ (hPstar.isStarProjection i).isSelfAdjoint
  let M := pmChannel Pstar ρ * τ - τ * pmChannel Pstar ρ -
    (ρ * pmChannel Pstar τ - pmChannel Pstar τ * ρ)
  have hM_sa : LinearMap.adjoint M = M := LinearMap.isSelfAdjoint_iff'.mp
    (isSelfAdjoint_commutator_sub_of_isMaxOn_unitary P₀ ρ τ Ustar hmax)
  have hM_skew : LinearMap.adjoint M = -M := by
    rw [map_sub, adjoint_commutator_of_isSelfAdjoint (isSelfAdjoint_pmChannel hPstar_sa hρ) hτ,
      adjoint_commutator_of_isSelfAdjoint hρ (isSelfAdjoint_pmChannel hPstar_sa hτ)]
    dsimp only [M]
    abel
  have hM_neg : M = -M := hM_sa.symm.trans hM_skew
  have hM_two : (2 : ℂ) • M = 0 := by
    rw [two_smul]
    nth_rw 2 [hM_neg]
    exact add_neg_cancel M
  have hM0 : M = 0 := (smul_eq_zero.mp hM_two).resolve_left (by norm_num)
  rw [isFirstOrderStationaryPM_iff]
  exact (sub_eq_zero.mp hM0).symm

theorem isFirstOrderStationaryPM_of_isMaxOn_unitary_density {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι]
    {P₀ : ι → (H →ₗ[ℂ] H)} (hP₀ : IsRankOnePMFamily P₀)
    {ρ τ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (hτ : IsDensityOperator τ)
    {Ustar : H ≃ₗᵢ[ℂ] H}
    (hmax : IsMaxOn (fun U : H ≃ₗᵢ[ℂ] H ↦
      (LinearMap.trace ℂ H (ρ * pmChannel (conjUnitary U P₀) τ)).re) Set.univ Ustar) :
    IsFirstOrderStationaryPM ρ τ (conjUnitary Ustar P₀) :=
  isFirstOrderStationaryPM_of_isMaxOn_unitary
    hP₀ hρ.isPositive.isSelfAdjoint hτ.isPositive.isSelfAdjoint hmax

end UnitaryAndStationary

/-! ### Subspace Alignment, Complement Extension, and Suboptimality Ratio -/

section SubspaceAndRatio

/-- Aligned extension of a rank-one projective measurement family on $\mathcal{S}$ by an arbitrary
rank-one projective measurement family $\mathcal{Q}^\perp$ on $\mathcal{S}^\perp$ to $H$. -/
@[expose] def subspaceExtendPMWith {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    (Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S))
    (Qperp : Fin (Module.finrank ℂ Sᗮ) → (Sᗮ →ₗ[ℂ] Sᗮ)) :
    Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H) :=
  fun k ↦ Sum.elim (fun i ↦ liftSubmodule S (Q i)) (fun j ↦ liftSubmodule Sᗮ (Qperp j))
    ((finSumFinEquiv.trans
      (Fin.castOrderIso (Submodule.finrank_add_finrank_orthogonal S)).toEquiv).symm k)

theorem subspaceExtendPMWith_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    (Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S))
    (Qperp : Fin (Module.finrank ℂ Sᗮ) → (Sᗮ →ₗ[ℂ] Sᗮ)) :
    subspaceExtendPMWith S Q Qperp =
      fun k ↦ Sum.elim (fun i ↦ liftSubmodule S (Q i)) (fun j ↦ liftSubmodule Sᗮ (Qperp j))
        ((finSumFinEquiv.trans
          (Fin.castOrderIso (Submodule.finrank_add_finrank_orthogonal S)).toEquiv).symm k) := rfl

@[simp, grind =]
theorem subspaceExtendPMWith_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    (Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S))
    (Qperp : Fin (Module.finrank ℂ Sᗮ) → (Sᗮ →ₗ[ℂ] Sᗮ))
    (k : Fin (Module.finrank ℂ H)) :
    subspaceExtendPMWith S Q Qperp k =
      Sum.elim (fun i ↦ liftSubmodule S (Q i)) (fun j ↦ liftSubmodule Sᗮ (Qperp j))
        ((finSumFinEquiv.trans
          (Fin.castOrderIso (Submodule.finrank_add_finrank_orthogonal S)).toEquiv).symm k) := rfl

theorem subspaceExtendPMWith_std {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    (Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S)) :
    subspaceExtendPMWith S Q (ofOrthonormalBasis (stdOrthonormalBasis ℂ Sᗮ)) =
      subspaceExtendPM S Q := rfl

theorem subspaceExtendPMWith_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    (Qperp : Fin (Module.finrank ℂ Sᗮ) → (Sᗮ →ₗ[ℂ] Sᗮ)) :
    Function.Injective (fun Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S) ↦
      subspaceExtendPMWith S Q Qperp) := by
  intro Q₁ Q₂ h
  let e := finSumFinEquiv.trans
    (Fin.castOrderIso (Submodule.finrank_add_finrank_orthogonal S)).toEquiv
  funext i
  have hi := congrFun h (e (Sum.inl i))
  change subspaceExtendPMWith S Q₁ Qperp (e (Sum.inl i)) =
    subspaceExtendPMWith S Q₂ Qperp (e (Sum.inl i)) at hi
  rw [subspaceExtendPMWith_apply, subspaceExtendPMWith_apply, Equiv.symm_apply_apply e] at hi
  simp only [Sum.elim_inl] at hi
  rw [← restrictSubmodule_liftSubmodule S (Q₁ i), hi, restrictSubmodule_liftSubmodule S (Q₂ i)]

private lemma isStarProjection_liftSubmodule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {U : Submodule ℂ H} {T : U →ₗ[ℂ] U}
    (hT : IsStarProjection T) : IsStarProjection (liftSubmodule U T) := by
  refine ⟨?_, ?_⟩
  · change liftSubmodule U T * liftSubmodule U T = liftSubmodule U T
    rw [liftSubmodule_mul, hT.isIdempotentElem.eq]
  · rw [LinearMap.isSelfAdjoint_iff', adjoint_liftSubmodule,
      (LinearMap.isSelfAdjoint_iff'.mp hT.isSelfAdjoint)]

private lemma finrank_range_liftSubmodule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {U : Submodule ℂ H} (T : U →ₗ[ℂ] U) :
    Module.finrank ℂ (LinearMap.range (liftSubmodule U T)) =
      Module.finrank ℂ (LinearMap.range T) := by
  have hproj : LinearMap.range U.orthogonalProjectionOnto.toLinearMap = ⊤ :=
    eq_top_iff.mpr fun y _ ↦ ⟨(y : H), Subtype.ext (U.starProjection_eq_self_iff.mpr y.2)⟩
  have hrange : LinearMap.range (liftSubmodule U T) = (LinearMap.range T).map U.subtype := by
    rw [liftSubmodule_def, LinearMap.range_comp, LinearMap.range_comp, hproj, Submodule.map_top]
  rw [hrange, (Submodule.equivMapOfInjective U.subtype U.subtype_injective
    (LinearMap.range T)).finrank_eq.symm]

private lemma liftSubmodule_mul_orthogonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    (σ₁ : S →ₗ[ℂ] S) (σ₂ : Sᗮ →ₗ[ℂ] Sᗮ) :
    liftSubmodule S σ₁ * liftSubmodule Sᗮ σ₂ = 0 :=
  LinearMap.ext fun _ ↦ by
    simp [S.orthogonalProjectionOnto_apply_of_mem_orthogonal (Sᗮ.coe_mem _)]

private lemma liftSubmodule_orthogonal_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    (σ₁ : S →ₗ[ℂ] S) (σ₂ : Sᗮ →ₗ[ℂ] Sᗮ) :
    liftSubmodule Sᗮ σ₂ * liftSubmodule S σ₁ = 0 :=
  LinearMap.ext fun x ↦ by
    have hx : (σ₁ (S.orthogonalProjectionOnto x) : H) ∈ Sᗮᗮ :=
      S.le_orthogonal_orthogonal (S.coe_mem _)
    simp [Sᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal hx]

/-- Extending a rank-one projective measurement on $\mathcal{S}$ by any rank-one projective
measurement on $\mathcal{S}^\perp$ yields a rank-one projective measurement on $H$. -/
theorem isRankOnePMFamily_subspaceExtendPMWith {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    {Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S)} (hQ : IsRankOnePMFamily Q)
    {Qperp : Fin (Module.finrank ℂ Sᗮ) → (Sᗮ →ₗ[ℂ] Sᗮ)} (hQperp : IsRankOnePMFamily Qperp) :
    IsRankOnePMFamily (subspaceExtendPMWith S Q Qperp) := by
  let e := finSumFinEquiv.trans
    (Fin.castOrderIso (Submodule.finrank_add_finrank_orthogonal S)).toEquiv
  rw [isRankOnePMFamily_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_, ?_⟩
  · rcases h : e.symm k with i | j
    · rw [subspaceExtendPMWith_apply, h, Sum.elim_inl]
      exact isStarProjection_liftSubmodule (hQ.isStarProjection i)
    · rw [subspaceExtendPMWith_apply, h, Sum.elim_inr]
      exact isStarProjection_liftSubmodule (hQperp.isStarProjection j)
  · rcases h : e.symm k with i | j
    · rw [subspaceExtendPMWith_apply, h, Sum.elim_inl, finrank_range_liftSubmodule,
        hQ.finrank_range_eq_one i]
    · rw [subspaceExtendPMWith_apply, h, Sum.elim_inr, finrank_range_liftSubmodule,
        hQperp.finrank_range_eq_one j]
  · have hne : e.symm k₁ ≠ e.symm k₂ := fun heq ↦ hk (e.symm.injective heq)
    simp only [subspaceExtendPMWith_apply]
    rcases h₁ : e.symm k₁ with i₁ | j₁ <;> rcases h₂ : e.symm k₂ with i₂ | j₂ <;>
      simp only [Sum.elim_inl, Sum.elim_inr]
    · rw [liftSubmodule_mul, hQ.mul_eq_zero_of_ne (fun heq ↦ hne (by simp [h₁, h₂, heq])),
        liftSubmodule_zero]
    · exact liftSubmodule_mul_orthogonal S _ _
    · exact liftSubmodule_orthogonal_mul S _ _
    · rw [liftSubmodule_mul, hQperp.mul_eq_zero_of_ne (fun heq ↦ hne (by simp [h₁, h₂, heq])),
        liftSubmodule_zero]
  · simp only [subspaceExtendPMWith_apply]
    rw [Fintype.sum_equiv e.symm _
      (Sum.elim (fun i ↦ liftSubmodule S (Q i)) (fun j ↦ liftSubmodule Sᗮ (Qperp j)))
      (fun _ ↦ rfl), Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hsum1 : ∑ i, liftSubmodule S (Q i) = S.starProjection.toLinearMap :=
      LinearMap.ext fun _ ↦ by simp [← liftSubmodule_one S, ← hQ.sum_eq_one]
    have hsum2 : ∑ j, liftSubmodule Sᗮ (Qperp j) = Sᗮ.starProjection.toLinearMap :=
      LinearMap.ext fun _ ↦ by simp [← liftSubmodule_one Sᗮ, ← hQperp.sum_eq_one]
    rw [hsum1, hsum2]
    exact LinearMap.ext S.starProjection_add_starProjection_orthogonal

private lemma liftSubmodule_sandwich {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (U : Submodule ℂ H) (T : U →ₗ[ℂ] U)
    (A : H →ₗ[ℂ] H) :
    liftSubmodule U T * A * liftSubmodule U T = liftSubmodule U (T * restrictSubmodule U A * T) :=
  LinearMap.ext fun _ ↦ rfl

theorem trace_mul_pmChannel_subspaceExtendPMWith {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    (Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S))
    (Qperp : Fin (Module.finrank ℂ Sᗮ) → (Sᗮ →ₗ[ℂ] Sᗮ))
    {ρ : H →ₗ[ℂ] H} (hsupp : IsSupportedOnSubspace S ρ) (τ : H →ₗ[ℂ] H) :
    LinearMap.trace ℂ H (τ * pmChannel (subspaceExtendPMWith S Q Qperp) ρ) =
      LinearMap.trace ℂ S (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ)) := by
  let e := finSumFinEquiv.trans
    (Fin.castOrderIso (Submodule.finrank_add_finrank_orthogonal S)).toEquiv
  have hperp : restrictSubmodule Sᗮ ρ = 0 :=
    LinearMap.ext fun y ↦ by simp [hsupp.apply_eq_zero_of_mem_orthogonal y.2]
  have hpm : pmChannel (subspaceExtendPMWith S Q Qperp) ρ =
      liftSubmodule S (pmChannel Q (restrictSubmodule S ρ)) := by
    rw [pmChannel_def, Fintype.sum_equiv e.symm _
      (Sum.elim (fun i ↦ liftSubmodule S (Q i) * ρ * liftSubmodule S (Q i))
        (fun j ↦ liftSubmodule Sᗮ (Qperp j) * ρ * liftSubmodule Sᗮ (Qperp j)))
      (fun k ↦ by simp only [subspaceExtendPMWith_apply]; cases e.symm k <;> rfl),
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ i, liftSubmodule S (Q i) * ρ * liftSubmodule S (Q i) =
        liftSubmodule S (pmChannel Q (restrictSubmodule S ρ)) :=
      LinearMap.ext fun _ ↦ by simp [liftSubmodule_sandwich, pmChannel_def]
    have h2 : ∑ j, liftSubmodule Sᗮ (Qperp j) * ρ * liftSubmodule Sᗮ (Qperp j) = 0 :=
      LinearMap.ext fun _ ↦ by simp [liftSubmodule_sandwich, hperp]
    rw [h1, h2, add_zero]
  rw [hpm, trace_mul_liftSubmodule]

/-- Invariance of the expected overlap $\mathrm{Re}\,\mathrm{Tr}(\tau\,\mathcal{Q}[\rho])$ under
any orthogonal-complement extension $\iota(\mathcal{Q})$ when $\rho$ is supported on
$\mathcal{S}$. -/
theorem re_trace_mul_pmChannel_subspaceExtendPMWith {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (S : Submodule ℂ H)
    (Q : Fin (Module.finrank ℂ S) → (S →ₗ[ℂ] S))
    (Qperp : Fin (Module.finrank ℂ Sᗮ) → (Sᗮ →ₗ[ℂ] Sᗮ))
    {ρ : H →ₗ[ℂ] H} (hsupp : IsSupportedOnSubspace S ρ) (τ : H →ₗ[ℂ] H) :
    (LinearMap.trace ℂ H (τ * pmChannel (subspaceExtendPMWith S Q Qperp) ρ)).re =
      (LinearMap.trace ℂ S (restrictSubmodule S τ * pmChannel Q (restrictSubmodule S ρ))).re :=
  congrArg Complex.re (trace_mul_pmChannel_subspaceExtendPMWith S Q Qperp hsupp τ)

private lemma nonempty_ratio_set {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    { q : ℝ | ∃ (S : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
      (ρ τ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
      Module.finrank ℂ S = r ∧ IsDensityOperator ρ ∧ IsSupportedOnSubspace S ρ ∧
      IsDensityOperator τ ∧ IsSupportedOnSubspace S τ ∧
      q = ambientPMOpt (EuclideanSpace ℂ (Fin n)) ρ τ /
        subspacePMOpt (EuclideanSpace ℂ (Fin n)) S ρ τ }.Nonempty := by
  let E := EuclideanSpace ℂ (Fin n)
  let v : Fin r → E := fun i ↦ EuclideanSpace.basisFun (Fin n) ℂ (Fin.castLE hrn i)
  have hv_ortho : Orthonormal ℂ v := (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.comp
    (Fin.castLE hrn) (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range v)
  have hS_dim : Module.finrank ℂ S = r := by
    rw [finrank_span_eq_card hv_ortho.linearIndependent, Fintype.card_fin]
  let ρ : E →ₗ[ℂ] E := InnerProductSpace.rankOne ℂ (v ⟨0, hr1⟩) (v ⟨0, hr1⟩)
  exact ⟨_, S, ρ, ρ, hS_dim, isDensityOperator_rankOne (hv_ortho.1 ⟨0, hr1⟩),
    isSupportedOnSubspace_rankOne (Submodule.subset_span ⟨⟨0, hr1⟩, rfl⟩),
    isDensityOperator_rankOne (hv_ortho.1 ⟨0, hr1⟩),
    isSupportedOnSubspace_rankOne (Submodule.subset_span ⟨⟨0, hr1⟩, rfl⟩), rfl⟩

/-- Minimality property of $K_{n, r}$: any constant $K$ bounding the ambient-to-subspace optimum
ratio across all $r$-dimensional subspaces $\mathcal{S} \le \mathbb{C}^n$ satisfies
$K_{n, r} \le K$. -/
theorem le_subspaceSuboptimalityRatio_of_forall_le {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) {K : ℝ}
    (hK : ∀ (S : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
      (ρ τ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
      Module.finrank ℂ S = r → IsDensityOperator ρ → IsSupportedOnSubspace S ρ →
      IsDensityOperator τ → IsSupportedOnSubspace S τ →
      ambientPMOpt (EuclideanSpace ℂ (Fin n)) ρ τ ≤
        K * subspacePMOpt (EuclideanSpace ℂ (Fin n)) S ρ τ) :
    QuantumInformation.subspaceSuboptimalityRatio n r ≤ K := by
  rw [QuantumInformation.subspaceSuboptimalityRatio_def]
  refine csSup_le (nonempty_ratio_set hr1 hrn) ?_
  rintro q ⟨S, ρ, τ, hr, hρ, hρ_supp, hτ, hτ_supp, rfl⟩
  have hdim : 1 ≤ Module.finrank ℂ S := hr ▸ hr1
  have hinv := inv_finrank_le_subspacePMOpt S hdim hρ hρ_supp hτ hτ_supp
  rw [hr] at hinv
  have hsub_pos : 0 < subspacePMOpt (EuclideanSpace ℂ (Fin n)) S ρ τ :=
    lt_of_lt_of_le (one_div_pos.mpr (Nat.cast_pos.mpr hr1)) hinv
  exact (div_le_iff₀ hsub_pos).mpr (hK S ρ τ hr hρ hρ_supp hτ hτ_supp)

theorem le_subspaceSuboptimalityRatio_of_forall_pmChannel_le {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {K : ℝ} (hK : ∀ (S : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
      (ρ τ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
      Module.finrank ℂ S = r → IsDensityOperator ρ → IsSupportedOnSubspace S ρ →
      IsDensityOperator τ → IsSupportedOnSubspace S τ →
      ∀ (P : Fin n → (EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))),
      IsRankOnePMFamily P →
      (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n)) (τ * pmChannel P ρ)).re ≤
        K * subspacePMOpt (EuclideanSpace ℂ (Fin n)) S ρ τ) :
    QuantumInformation.subspaceSuboptimalityRatio n r ≤ K := by
  refine le_subspaceSuboptimalityRatio_of_forall_le hr1 hrn fun S ρ τ hr hρ hρ_supp hτ hτ_supp ↦ ?_
  let B : Set ℝ := { x : ℝ | ∃ P : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) →
    (EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
    IsRankOnePMFamily P ∧
      x = (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin n)) (τ * pmChannel P ρ)).re }
  have hB_ne : B.Nonempty :=
    ⟨_, ofOrthonormalBasis (stdOrthonormalBasis ℂ (EuclideanSpace ℂ (Fin n))),
      isRankOnePMFamily_ofOrthonormalBasis _, rfl⟩
  rw [ambientPMOpt_def]
  refine csSup_le hB_ne ?_
  rintro x ⟨P, hP, rfl⟩
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  let P' : Fin n → (EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) :=
    fun i ↦ P (finCongr hn.symm i)
  have hP' : IsRankOnePMFamily P' := by
    rw [isRankOnePMFamily_iff]
    refine ⟨fun i ↦ hP.isStarProjection _, fun i ↦ hP.finrank_range_eq_one _,
      fun i j hij ↦ hP.mul_eq_zero_of_ne (fun heq ↦ hij ((finCongr hn.symm).injective heq)), ?_⟩
    rw [Fintype.sum_equiv (finCongr hn.symm) _ P (fun _ ↦ rfl)]
    exact hP.sum_eq_one
  have hpm : pmChannel P' ρ = pmChannel P ρ := by
    rw [pmChannel_def, pmChannel_def,
      Fintype.sum_equiv (finCongr hn.symm) _ (fun i ↦ P i * ρ * P i) (fun _ ↦ rfl)]
  rw [← hpm]
  exact hK S ρ τ hr hρ hρ_supp hτ hτ_supp P' hP'

theorem subspaceSuboptimalityRatio_le_iff {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (K : ℝ) :
    QuantumInformation.subspaceSuboptimalityRatio n r ≤ K ↔
      ∀ (S : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
        (ρ τ : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
        Module.finrank ℂ S = r → IsDensityOperator ρ → IsSupportedOnSubspace S ρ →
        IsDensityOperator τ → IsSupportedOnSubspace S τ →
        ambientPMOpt (EuclideanSpace ℂ (Fin n)) ρ τ ≤
          K * subspacePMOpt (EuclideanSpace ℂ (Fin n)) S ρ τ := by
  refine ⟨fun h S ρ τ hr hρ hρ_supp hτ hτ_supp ↦ ?_,
    le_subspaceSuboptimalityRatio_of_forall_le hr1 hrn⟩
  have hdim : 1 ≤ Module.finrank ℂ S := hr ▸ hr1
  have hle :=
    QuantumInformation.ambientPMOpt_le_subspaceSuboptimalityRatio_mul
      S hdim hρ hρ_supp hτ hτ_supp
  rw [finrank_euclideanSpace_fin, hr] at hle
  exact hle.trans
    (mul_le_mul_of_nonneg_right h (subspacePMOpt_nonneg S hρ.isPositive hτ.isPositive))

end SubspaceAndRatio

/-! ### Weighted Projective Measurements and Gaussian Weight Operator -/

section WeightedPMAndGaussian

variable {S : Type*}

section WeightedPM

variable [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]

/-- Weighted projective measurement channel
$\mathcal{Q}_L[A] = \sum_i L Q_i L^\dagger A L Q_i L^\dagger$
associated to a projective measurement family $\mathcal{Q}$ and weight operator $L$. -/
@[expose] def weightedPM {ι : Type*} [Fintype ι] (Q : ι → (S →ₗ[ℂ] S))
    (L : S →ₗ[ℂ] S) (A : S →ₗ[ℂ] S) : S →ₗ[ℂ] S :=
  ∑ i, L * Q i * LinearMap.adjoint L * A * L * Q i * LinearMap.adjoint L

theorem weightedPM_def {ι : Type*} [Fintype ι] (Q : ι → (S →ₗ[ℂ] S))
    (L : S →ₗ[ℂ] S) (A : S →ₗ[ℂ] S) :
    weightedPM Q L A =
      ∑ i, L * Q i * LinearMap.adjoint L * A * L * Q i * LinearMap.adjoint L := rfl

@[simp, grind =]
theorem weightedPM_apply {ι : Type*} [Fintype ι] (Q : ι → (S →ₗ[ℂ] S))
    (L : S →ₗ[ℂ] S) (A : S →ₗ[ℂ] S) (x : S) :
    weightedPM Q L A x =
      ∑ i, L (Q i (LinearMap.adjoint L (A (L (Q i (LinearMap.adjoint L x)))))) := by
  simp [weightedPM_def]

/-- Factorization $\mathcal{Q}_L[A] = L\,\mathcal{Q}[L^\dagger A L]\,L^\dagger$ of a weighted
projective measurement channel through the unweighted channel $\mathcal{Q}$. -/
theorem weightedPM_eq_comp_pmChannel {ι : Type*} [Fintype ι] (Q : ι → (S →ₗ[ℂ] S))
    (L : S →ₗ[ℂ] S) (A : S →ₗ[ℂ] S) :
    weightedPM Q L A = L * pmChannel Q (LinearMap.adjoint L * A * L) * LinearMap.adjoint L := by
  rw [weightedPM_def, pmChannel_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  noncomm_ring

@[simp]
theorem weightedPM_zero {ι : Type*} [Fintype ι] (Q : ι → (S →ₗ[ℂ] S)) (L : S →ₗ[ℂ] S) :
    weightedPM Q L 0 = 0 := by
  simp [weightedPM_def]

theorem weightedPM_add {ι : Type*} [Fintype ι] (Q : ι → (S →ₗ[ℂ] S))
    (L A B : S →ₗ[ℂ] S) :
    weightedPM Q L (A + B) = weightedPM Q L A + weightedPM Q L B := by
  simp [weightedPM_def, mul_add, add_mul, Finset.sum_add_distrib]

theorem weightedPM_smul {ι : Type*} [Fintype ι] (Q : ι → (S →ₗ[ℂ] S))
    (L : S →ₗ[ℂ] S) (c : ℂ) (A : S →ₗ[ℂ] S) :
    weightedPM Q L (c • A) = c • weightedPM Q L A := by
  simp [weightedPM_def, Finset.smul_sum]

@[simp]
theorem weightedPM_zero_left {ι : Type*} [Fintype ι] (Q : ι → (S →ₗ[ℂ] S)) (A : S →ₗ[ℂ] S) :
    weightedPM Q 0 A = 0 := by
  simp [weightedPM_def]

@[simp]
theorem weightedPM_one_left {ι : Type*} [Fintype ι] (Q : ι → (S →ₗ[ℂ] S)) (A : S →ₗ[ℂ] S) :
    weightedPM Q 1 A = pmChannel Q A := by
  simp [weightedPM_eq_comp_pmChannel]

theorem trace_mul_weightedPM {ι : Type*} [Fintype ι] (Q : ι → (S →ₗ[ℂ] S))
    (L ρ τ : S →ₗ[ℂ] S) :
    LinearMap.trace ℂ S (ρ * weightedPM Q L τ) =
      LinearMap.trace ℂ S
        ((LinearMap.adjoint L * ρ * L) * pmChannel Q (LinearMap.adjoint L * τ * L)) := by
  rw [weightedPM_eq_comp_pmChannel]
  have h1 : ρ * (L * pmChannel Q (LinearMap.adjoint L * τ * L) * LinearMap.adjoint L) =
      (ρ * L * pmChannel Q (LinearMap.adjoint L * τ * L)) * LinearMap.adjoint L := by
    noncomm_ring
  have h2 : LinearMap.adjoint L * (ρ * L * pmChannel Q (LinearMap.adjoint L * τ * L)) =
      (LinearMap.adjoint L * ρ * L) * pmChannel Q (LinearMap.adjoint L * τ * L) := by
    noncomm_ring
  rw [h1, LinearMap.trace_mul_comm, h2]

/-- Trace identity
$\mathrm{Re}\,\mathrm{Tr}(\rho\,\mathcal{Q}_L[\tau]) =
\mathrm{Re}\,\mathrm{Tr}((L^\dagger \rho L)\,\mathcal{Q}[L^\dagger \tau L])$
for weighted projective measurements. -/
theorem re_trace_mul_weightedPM {ι : Type*} [Fintype ι] (Q : ι → (S →ₗ[ℂ] S))
    (L ρ τ : S →ₗ[ℂ] S) :
    (LinearMap.trace ℂ S (ρ * weightedPM Q L τ)).re =
      (LinearMap.trace ℂ S
        ((LinearMap.adjoint L * ρ * L) * pmChannel Q (LinearMap.adjoint L * τ * L))).re :=
  congrArg Complex.re (trace_mul_weightedPM Q L ρ τ)

/-- Quartic homogeneity $\mathcal{Q}_{c L}[A] = \|c\|^4\,\mathcal{Q}_L[A]$ of weighted projective
measurements under complex scalar multiplication of the weight operator $L$. -/
theorem weightedPM_smul_left {ι : Type*} [Fintype ι] (Q : ι → (S →ₗ[ℂ] S))
    (c : ℂ) (L A : S →ₗ[ℂ] S) :
    weightedPM Q (c • L) A = ((‖c‖ : ℂ) ^ 4) • weightedPM Q L A := by
  rw [weightedPM_def, weightedPM_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadj : LinearMap.adjoint (c • L) = starRingEnd ℂ c • LinearMap.adjoint L :=
    map_smulₛₗ LinearMap.adjoint c L
  have hnorm : starRingEnd ℂ c * c * starRingEnd ℂ c * c = ((‖c‖ : ℂ) ^ 4) := by
    have hmul : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hmul' : starRingEnd ℂ c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, hmul]
    rw [mul_assoc (starRingEnd ℂ c * c), hmul']
    push_cast
    ring
  rw [hadj]
  simp only [smul_mul_assoc, mul_smul_comm]
  rw [smul_smul, smul_smul, smul_smul, hnorm]

theorem weightedPM_real_smul_left {ι : Type*} [Fintype ι] (Q : ι → (S →ₗ[ℂ] S))
    (r : ℝ) (L A : S →ₗ[ℂ] S) :
    weightedPM Q ((r : ℂ) • L) A = ((r ^ 4 : ℝ) : ℂ) • weightedPM Q L A := by
  rw [weightedPM_smul_left]
  congr 1
  have habs : (‖(r : ℂ)‖ : ℂ) ^ 4 = ((r ^ 4 : ℝ) : ℂ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hpow : |r| ^ 4 = r ^ 4 := by
      calc
        |r| ^ 4 = (|r| ^ 2) ^ 2 := by ring
        _ = (r ^ 2) ^ 2 := by rw [sq_abs]
        _ = r ^ 4 := by ring
    exact_mod_cast hpow
  exact habs

private lemma isPositive_adjoint_mul_mul (M : S →ₗ[ℂ] S) {B : S →ₗ[ℂ] S}
    (hB : B.IsPositive) :
    (LinearMap.adjoint M * B * M).IsPositive := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [mul_apply_eq_comp, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
    exact hB.isSymmetric (M x) (M y)
  · simp only [mul_apply_eq_comp, LinearMap.adjoint_inner_left]
    exact hB.re_inner_nonneg_left (M x)

/-- Positivity preservation: for any projective measurement family $\mathcal{Q}$ and weight
operator $L$, $\mathcal{Q}_L[A]$ is positive whenever $A$ is positive. -/
theorem isPositive_weightedPM {ι : Type*} [Fintype ι] {Q : ι → (S →ₗ[ℂ] S)}
    (hQ : IsRankOnePMFamily Q) (L : S →ₗ[ℂ] S) {A : S →ₗ[ℂ] S} (hA : A.IsPositive) :
    (weightedPM Q L A).IsPositive := by
  rw [weightedPM_eq_comp_pmChannel]
  have h1 : (LinearMap.adjoint L * A * L).IsPositive := isPositive_adjoint_mul_mul L hA
  have h2 : (pmChannel Q (LinearMap.adjoint L * A * L)).IsPositive := isPositive_pmChannel hQ h1
  have h3 := isPositive_adjoint_mul_mul (LinearMap.adjoint L) h2
  rwa [LinearMap.adjoint_adjoint] at h3

/-- Nonnegativity of $\mathrm{Re}\,\mathrm{Tr}(\rho\,\mathcal{Q}_L[\tau])$ for positive operators
$\rho, \tau$. -/
theorem re_trace_mul_weightedPM_nonneg {ι : Type*} [Fintype ι] {Q : ι → (S →ₗ[ℂ] S)}
    (hQ : IsRankOnePMFamily Q) (L : S →ₗ[ℂ] S) {ρ τ : S →ₗ[ℂ] S}
    (hρ : ρ.IsPositive) (hτ : τ.IsPositive) :
    0 ≤ (LinearMap.trace ℂ S (ρ * weightedPM Q L τ)).re :=
  re_trace_mul_nonneg_of_isPositive hρ (isPositive_weightedPM hQ L hτ)

end WeightedPM

section GaussianWeight

variable [AddCommMonoid S] [Module ℂ S]

/-- Gaussian random weight operator $\hat{L} = \sum_{t=1}^T g_t L_t$ formed from weight operators
$L_1, \dots, L_T$ and real coefficients $g_1, \dots, g_T$. -/
@[expose] def gaussianWeightOp {T : ℕ} (L : Fin T → (S →ₗ[ℂ] S)) (g : Fin T → ℝ) : S →ₗ[ℂ] S :=
  ∑ t, (g t : ℂ) • L t

theorem gaussianWeightOp_def {T : ℕ} (L : Fin T → (S →ₗ[ℂ] S)) (g : Fin T → ℝ) :
    gaussianWeightOp L g = ∑ t, (g t : ℂ) • L t := rfl

@[simp, grind =]
theorem gaussianWeightOp_apply {T : ℕ} (L : Fin T → (S →ₗ[ℂ] S)) (g : Fin T → ℝ) (x : S) :
    gaussianWeightOp L g x = ∑ t, (g t : ℂ) • L t x := by
  simp [gaussianWeightOp_def]

@[simp]
theorem gaussianWeightOp_zero {T : ℕ} (L : Fin T → (S →ₗ[ℂ] S)) :
    gaussianWeightOp L 0 = 0 := by
  simp [gaussianWeightOp_def]

theorem gaussianWeightOp_add {T : ℕ} (L : Fin T → (S →ₗ[ℂ] S)) (g₁ g₂ : Fin T → ℝ) :
    gaussianWeightOp L (g₁ + g₂) = gaussianWeightOp L g₁ + gaussianWeightOp L g₂ := by
  simp [gaussianWeightOp_def, add_smul, Finset.sum_add_distrib]

theorem gaussianWeightOp_sub {S' : Type*} [AddCommGroup S'] [Module ℂ S'] {T : ℕ}
    (L : Fin T → (S' →ₗ[ℂ] S')) (g₁ g₂ : Fin T → ℝ) :
    gaussianWeightOp L (g₁ - g₂) = gaussianWeightOp L g₁ - gaussianWeightOp L g₂ := by
  simp [gaussianWeightOp_def, sub_smul, Finset.sum_sub_distrib]

theorem gaussianWeightOp_neg {S' : Type*} [AddCommGroup S'] [Module ℂ S'] {T : ℕ}
    (L : Fin T → (S' →ₗ[ℂ] S')) (g : Fin T → ℝ) :
    gaussianWeightOp L (-g) = -gaussianWeightOp L g := by
  simp [gaussianWeightOp_def]

theorem gaussianWeightOp_smul {T : ℕ} (L : Fin T → (S →ₗ[ℂ] S)) (c : ℝ) (g : Fin T → ℝ) :
    gaussianWeightOp L (c • g) = (c : ℂ) • gaussianWeightOp L g := by
  simp [gaussianWeightOp_def, mul_smul, Finset.smul_sum]

end GaussianWeight

end WeightedPMAndGaussian

end Papers.arxiv_2412_12413
