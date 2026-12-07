module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661 (v2), https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Papers.arxiv_2407_06661.EdgeSobolev

import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Metric-Graph Sobolev Spaces and T-Coercive Lax--Milgram Theory

This module defines the Hilbert product and vertex-transmission Sobolev spaces on star-shaped,
two-edge tadpole, and three-edge tadpole metric graphs together with the general $T$-coercive
Lax--Milgram theorem underlying Ammari--Bonnetier--Duca (`arXiv:2407.06661v2`).

## Main declarations

* Star-graph Hilbert and Sobolev spaces:
  `Papers.arxiv_2407_06661.StarL2`, `Papers.arxiv_2407_06661.StarH1Hat`,
  `Papers.arxiv_2407_06661.StarH2Hat`, `Papers.arxiv_2407_06661.starH1HatToL2`,
  `Papers.arxiv_2407_06661.starH1Submodule`, `Papers.arxiv_2407_06661.StarH1`,
  `Papers.arxiv_2407_06661.starH10Submodule`, `Papers.arxiv_2407_06661.StarH10`,
  `Papers.arxiv_2407_06661.StarHMinus1`, `Papers.arxiv_2407_06661.starH1MixedSubmodule`,
  `Papers.arxiv_2407_06661.StarH1Mixed`, and `Papers.arxiv_2407_06661.StarHMinus1Mixed`.
* Two-edge and three-edge tadpole spaces:
  `Papers.arxiv_2407_06661.TadpoleL2`, `Papers.arxiv_2407_06661.TadpoleH1Hat`,
  `Papers.arxiv_2407_06661.tadpoleH10Submodule`, `Papers.arxiv_2407_06661.TadpoleH10`,
  `Papers.arxiv_2407_06661.TadpoleHMinus1`, `Papers.arxiv_2407_06661.tadpoleH1Submodule`,
  `Papers.arxiv_2407_06661.TadpoleH1`, `Papers.arxiv_2407_06661.threeTadpoleH10Submodule`,
  `Papers.arxiv_2407_06661.ThreeTadpoleH10`, `Papers.arxiv_2407_06661.ThreeTadpoleHMinus1`,
  `Papers.arxiv_2407_06661.threeTadpoleH1Submodule`, and
  `Papers.arxiv_2407_06661.ThreeTadpoleH1`.
* Abstract $T$-coercivity on real Hilbert spaces:
  `Papers.arxiv_2407_06661.IsTCoercive`,
  `Papers.arxiv_2407_06661.IsTCoercive.existsUnique_forall_eq`, and
  `Papers.arxiv_2407_06661.IsTCoercive.toDualEquiv`.

## Source correspondence

* Section 1 (`\ref{prob_intro}`): $T$-coercive variational framework (`IsTCoercive`,
  `IsTCoercive.existsUnique_forall_eq`, `IsTCoercive.toDualEquiv`).
* Section 2 (`\ref{star_2materials_costant}`, `\ref{mainxSNK}`): star-graph spaces
  $L^2(\mathscr{S})$, $\widehat H^1(\mathscr{S})$, $H^1(\mathscr{S})$, $H^1_0(\mathscr{S})$, and
  $H^{-1}(\mathscr{S})$.
* Section 3 (`\ref{star_neumann}`, `\ref{mainxSNK_Neumann}`): mixed Dirichlet--Neumann star-graph
  spaces (`StarH1Mixed`, `StarHMinus1Mixed`).
* Section 4 (`\ref{section_general_graphs}`, `\ref{mainxT}`, `\ref{mainxT_weird}`): two-edge and
  three-edge tadpole spaces (`TadpoleH10`, `ThreeTadpoleH10`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### Star-graph Hilbert and Sobolev spaces -/

/-- The `L²` Hilbert space `∏_{j=1}^N L²(0, L_j)` on an `N`-edge star graph with Euclidean
product norm. -/
abbrev StarL2 {N : ℕ} (L : Fin N → ℝ) : Type := PiLp 2 (fun j : Fin N ↦ EdgeL2 (L j))

/-- The ambient broken Sobolev Hilbert space `∏_{j=1}^N H¹(0, L_j)` on an `N`-edge star graph. -/
abbrev StarH1Hat {N : ℕ} (L : Fin N → ℝ) : Type := PiLp 2 (fun j : Fin N ↦ EdgeH1 (L j))

/-- The broken second-order Sobolev product space `∏_{j=1}^N H²(0, L_j)` on an `N`-edge star
graph. -/
abbrev StarH2Hat {N : ℕ} (L : Fin N → ℝ) : Type := ∀ j : Fin N, EdgeH2 (L j)

/-- Continuous linear coordinate projection on `StarL2 L`. -/
def starL2Proj {N : ℕ} (L : Fin N → ℝ) (j : Fin N) : StarL2 L →L[ℝ] EdgeL2 (L j) :=
  (ContinuousLinearMap.proj j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun i : Fin N ↦ EdgeL2 (L i))).toContinuousLinearMap

@[simp]
theorem starL2Proj_apply {N : ℕ} (L : Fin N → ℝ) (j : Fin N) (ψ : StarL2 L) :
    starL2Proj L j ψ = ψ j := (rfl)

/-- Continuous linear coordinate projection on `StarH1Hat L`. -/
def starH1HatProj {N : ℕ} (L : Fin N → ℝ) (j : Fin N) : StarH1Hat L →L[ℝ] EdgeH1 (L j) :=
  (ContinuousLinearMap.proj j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun i : Fin N ↦ EdgeH1 (L i))).toContinuousLinearMap

@[simp]
theorem starH1HatProj_apply {N : ℕ} (L : Fin N → ℝ) (j : Fin N) (ψ : StarH1Hat L) :
    starH1HatProj L j ψ = ψ j := (rfl)

/-- Continuous linear embedding `StarH1Hat L →L[ℝ] StarL2 L` taking each edge component to its
`L²` value class. -/
def starH1HatToL2 {N : ℕ} (L : Fin N → ℝ) : StarH1Hat L →L[ℝ] StarL2 L :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun j : Fin N ↦ EdgeL2 (L j))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin N ↦ (edgeValueL2 (L j)).comp (starH1HatProj L j))

theorem starH1HatToL2_def {N : ℕ} (L : Fin N → ℝ) :
    starH1HatToL2 L =
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun j : Fin N ↦ EdgeL2 (L j))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j : Fin N ↦ (edgeValueL2 (L j)).comp (starH1HatProj L j)) :=
  (rfl)

@[simp]
theorem starH1HatToL2_apply {N : ℕ} (L : Fin N → ℝ) (ψ : StarH1Hat L) (j : Fin N) :
    starH1HatToL2 L ψ j = edgeValueL2 (L j) (ψ j) := (rfl)

/-- The `StarH1Hat` embedding into `StarL2` is injective. -/
theorem starH1HatToL2_injective {N : ℕ} (L : Fin N → ℝ) : Function.Injective (starH1HatToL2 L) :=
  fun _ _ h ↦ PiLp.ext fun j ↦ ext_edgeValueL2 (congrArg (fun f : StarL2 L ↦ f j) h)

/-- Inner product on `StarL2 L` as the sum over edges. -/
theorem inner_starL2_eq_sum {N : ℕ} {L : Fin N → ℝ} (ψ φ : StarL2 L) :
    ⟪ψ, φ⟫_ℝ = ∑ j : Fin N, ⟪ψ j, φ j⟫_ℝ := by simp [PiLp.inner_apply]

/-- Squared norm on `StarL2 L` as the sum of squared edge norms. -/
theorem norm_starL2_sq_eq_sum {N : ℕ} {L : Fin N → ℝ} (ψ : StarL2 L) :
    ‖ψ‖ ^ 2 = ∑ j : Fin N, ‖ψ j‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ ψ

/-- Inner product on `StarH1Hat L` as the sum over edges. -/
theorem inner_starH1Hat_eq_sum {N : ℕ} {L : Fin N → ℝ} (ψ φ : StarH1Hat L) :
    ⟪ψ, φ⟫_ℝ = ∑ j : Fin N, ⟪ψ j, φ j⟫_ℝ := by simp [PiLp.inner_apply]

/-- Squared norm on `StarH1Hat L` as the sum of squared edge `H¹` norms. -/
theorem norm_starH1Hat_sq_eq_sum {N : ℕ} {L : Fin N → ℝ} (ψ : StarH1Hat L) :
    ‖ψ‖ ^ 2 = ∑ j : Fin N, ‖ψ j‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ ψ

/-- Submodule `H¹(𝒮) ⊆ Ĥ¹(𝒮)` of continuous star-graph states agreeing at the central vertex
`x = L_j`. -/
def starH1Submodule {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    Submodule ℝ (StarH1Hat L) where
  carrier := {ψ | ∀ i j : Fin N, edgeTraceL (hL i) (ψ i) = edgeTraceL (hL j) (ψ j)}
  zero_mem' i j := by simp
  add_mem' {ψ φ} hψ hφ i j := by simp only [PiLp.add_apply, map_add, hψ i j, hφ i j]
  smul_mem' c {ψ} hψ i j := by simp only [PiLp.smul_apply, map_smul, hψ i j]

theorem starH1Submodule_def {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    (starH1Submodule L hL : Set (StarH1Hat L)) =
      {ψ | ∀ i j : Fin N, edgeTraceL (hL i) (ψ i) = edgeTraceL (hL j) (ψ j)} := (rfl)

@[simp]
theorem mem_starH1Submodule_iff {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j} {ψ : StarH1Hat L} :
    ψ ∈ starH1Submodule L hL ↔
      ∀ i j : Fin N, edgeTraceL (hL i) (ψ i) = edgeTraceL (hL j) (ψ j) :=
  Iff.rfl

/-- `starH1Submodule` is a closed subspace of `StarH1Hat L`. -/
scoped instance instIsClosedStarH1Submodule {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    IsClosed (starH1Submodule L hL : Set (StarH1Hat L)) := by
  have heq : (starH1Submodule L hL : Set (StarH1Hat L)) =
      ⋂ i : Fin N, ⋂ j : Fin N,
        {ψ | ((edgeTraceL (hL i)).comp (starH1HatProj L i)) ψ =
          ((edgeTraceL (hL j)).comp (starH1HatProj L j)) ψ} := by ext ψ; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq ((edgeTraceL (hL i)).comp (starH1HatProj L i)).continuous
      ((edgeTraceL (hL j)).comp (starH1HatProj L j)).continuous

/-- The Hilbert space `H¹(𝒮)` of star-graph Sobolev functions continuous at the central vertex. -/
abbrev StarH1 {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) : Type := ↥(starH1Submodule L hL)

/-- Completeness of `StarH1 L hL`. -/
scoped instance instCompleteSpaceStarH1 {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    CompleteSpace (StarH1 L hL) := (instIsClosedStarH1Submodule L hL).completeSpace_coe

/-- Submodule `H¹₀(𝒮) ⊆ Ĥ¹(𝒮)` of star-graph states continuous at the central vertex and
vanishing at every external boundary `x = 0`. -/
def starH10Submodule {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    Submodule ℝ (StarH1Hat L) where
  carrier := {ψ | ψ ∈ starH1Submodule L hL ∧ ∀ j : Fin N, edgeTrace0 (hL j) (ψ j) = 0}
  zero_mem' := ⟨(starH1Submodule L hL).zero_mem, fun _ ↦ by simp⟩
  add_mem' {ψ φ} hψ hφ := ⟨(starH1Submodule L hL).add_mem hψ.1 hφ.1,
    fun j ↦ by simp [hψ.2 j, hφ.2 j]⟩
  smul_mem' c {ψ} hψ := ⟨(starH1Submodule L hL).smul_mem c hψ.1, fun j ↦ by simp [hψ.2 j]⟩

theorem starH10Submodule_def {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    (starH10Submodule L hL : Set (StarH1Hat L)) =
      {ψ | ψ ∈ starH1Submodule L hL ∧ ∀ j : Fin N, edgeTrace0 (hL j) (ψ j) = 0} := (rfl)

@[simp]
theorem mem_starH10Submodule_iff {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j} {ψ : StarH1Hat L} :
    ψ ∈ starH10Submodule L hL ↔
      (∀ i j : Fin N, edgeTraceL (hL i) (ψ i) = edgeTraceL (hL j) (ψ j)) ∧
        ∀ j : Fin N, edgeTrace0 (hL j) (ψ j) = 0 := Iff.rfl

/-- `starH10Submodule` is a closed subspace of `StarH1Hat L`. -/
scoped instance instIsClosedStarH10Submodule {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    IsClosed (starH10Submodule L hL : Set (StarH1Hat L)) := by
  have heq : (starH10Submodule L hL : Set (StarH1Hat L)) =
      (starH1Submodule L hL : Set (StarH1Hat L)) ∩
        ⋂ j : Fin N, {ψ | ((edgeTrace0 (hL j)).comp (starH1HatProj L j)) ψ = 0} := by
    ext ψ; simp [starH10Submodule_def]
  rw [heq]
  exact (instIsClosedStarH1Submodule L hL).inter (isClosed_iInter fun j ↦
    isClosed_eq ((edgeTrace0 (hL j)).comp (starH1HatProj L j)).continuous continuous_const)

/-- The Dirichlet star-graph Hilbert space `H¹₀(𝒮)`. -/
abbrev StarH10 {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) : Type := ↥(starH10Submodule L hL)

/-- Completeness of `StarH10 L hL`. -/
scoped instance instCompleteSpaceStarH10 {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    CompleteSpace (StarH10 L hL) := (instIsClosedStarH10Submodule L hL).completeSpace_coe

/-- The dual space `H⁻¹(𝒮)` of the Dirichlet star-graph Sobolev space `H¹₀(𝒮)`. -/
abbrev StarHMinus1 {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) : Type :=
  StrongDual ℝ (StarH10 L hL)

/-- Global Poincaré inequality on `StarH10 L hL`: if every edge length satisfies `L j ≤ M`,
then `‖ψ‖ ^ 2 ≤ (1 + M ^ 2) * ∑ j, ‖edgeDerivL2 (L j) (ψ.1 j)‖ ^ 2`. -/
theorem norm_starH10_sq_le_sum_edgeDerivL2_sq {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {M : ℝ} (hLM : ∀ j, L j ≤ M) (ψ : StarH10 L hL) :
    ‖ψ‖ ^ 2 ≤ (1 + M ^ 2) * ∑ j : Fin N, ‖edgeDerivL2 (L j) (ψ.1 j)‖ ^ 2 := by
  have hcoe : ‖ψ‖ = ‖(ψ : StarH1Hat L)‖ := (Submodule.norm_coe ψ).symm
  rw [hcoe, norm_starH1Hat_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj := norm_edgeH1_sq_le_of_edgeTrace0_eq_zero (hL j) (ψ.2.2 j)
  have hLsq : (L j) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hL j).le (hLM j) 2
  exact hj.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- Edgewise rescaling equivalence `StarH1Hat L ≃L[ℝ] StarH1Hat (fun _ ↦ 1)`. -/
def starRescaleH1Hat {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) :
    StarH1Hat L ≃L[ℝ] StarH1Hat (fun _ : Fin N ↦ (1 : ℝ)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun j : Fin N ↦ EdgeH1 (L j))).trans
    ((ContinuousLinearEquiv.piCongrRight fun j : Fin N ↦ edgeRescaleH1 (hL j)).trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ EdgeH1 1)).symm)

@[simp]
theorem starRescaleH1Hat_apply {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (ψ : StarH1Hat L) (j : Fin N) :
    starRescaleH1Hat hL ψ j = edgeRescaleH1 (hL j) (ψ j) := (rfl)

@[simp]
theorem starRescaleH1Hat_symm_apply {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (φ : StarH1Hat (fun _ : Fin N ↦ (1 : ℝ))) (j : Fin N) :
    (starRescaleH1Hat hL).symm φ j = (edgeRescaleH1 (hL j)).symm (φ j) := (rfl)

/-- Edgewise rescaling equivalence `StarH10 L hL ≃L[ℝ] StarH10 (fun _ ↦ 1) (fun _ ↦ zero_lt_one)`
reducing general edge lengths to the unit-edge star graph. -/
def starRescaleH10 {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) :
    StarH10 L hL ≃L[ℝ] StarH10 (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) :=
  ContinuousLinearEquiv.equivOfInverse
    (((starRescaleH1Hat hL).toContinuousLinearMap.comp
      (starH10Submodule L hL).subtypeL).codRestrict
      (starH10Submodule (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one))
      (fun ψ ↦ ⟨fun i j ↦ by simp [ψ.2.1 i j], fun j ↦ by simp [ψ.2.2 j]⟩))
    (((starRescaleH1Hat hL).symm.toContinuousLinearMap.comp
      (starH10Submodule (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).subtypeL).codRestrict
      (starH10Submodule L hL)
      (fun φ ↦ ⟨fun i j ↦ by simp [φ.2.1 i j], fun j ↦ by simp [φ.2.2 j]⟩))
    (fun ψ ↦ Subtype.ext <| PiLp.ext fun j ↦ (edgeRescaleH1 (hL j)).symm_apply_apply (ψ.1 j))
    (fun φ ↦ Subtype.ext <| PiLp.ext fun j ↦ (edgeRescaleH1 (hL j)).apply_symm_apply (φ.1 j))

@[simp]
theorem starRescaleH10_coe_apply {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (ψ : StarH10 L hL) (j : Fin N) :
    (starRescaleH10 hL ψ).1 j = edgeRescaleH1 (hL j) (ψ.1 j) := (rfl)

@[simp]
theorem starRescaleH10_symm_coe_apply {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (φ : StarH10 (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)) (j : Fin N) :
    ((starRescaleH10 hL).symm φ).1 j = (edgeRescaleH1 (hL j)).symm (φ.1 j) := (rfl)

/-- Mixed Dirichlet--Neumann submodule of `StarH1Hat L`, imposing continuity at `x = L_j` and
`ψ_j(0) = 0` on edges `j` satisfying `isDir j`. -/
def starH1MixedSubmodule {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) : Submodule ℝ (StarH1Hat L) where
  carrier := {ψ | ψ ∈ starH1Submodule L hL ∧ ∀ j : Fin N, isDir j → edgeTrace0 (hL j) (ψ j) = 0}
  zero_mem' := ⟨(starH1Submodule L hL).zero_mem, fun _ _ ↦ by simp⟩
  add_mem' {ψ φ} hψ hφ := ⟨(starH1Submodule L hL).add_mem hψ.1 hφ.1,
    fun j hj ↦ by simp [hψ.2 j hj, hφ.2 j hj]⟩
  smul_mem' c {ψ} hψ := ⟨(starH1Submodule L hL).smul_mem c hψ.1, fun j hj ↦ by simp [hψ.2 j hj]⟩

theorem starH1MixedSubmodule_def {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) :
    (starH1MixedSubmodule L hL isDir : Set (StarH1Hat L)) =
      {ψ | ψ ∈ starH1Submodule L hL ∧
        ∀ j : Fin N, isDir j → edgeTrace0 (hL j) (ψ j) = 0} := (rfl)

@[simp]
theorem mem_starH1MixedSubmodule_iff {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {ψ : StarH1Hat L} :
    ψ ∈ starH1MixedSubmodule L hL isDir ↔
      (∀ i j : Fin N, edgeTraceL (hL i) (ψ i) = edgeTraceL (hL j) (ψ j)) ∧
        ∀ j : Fin N, isDir j → edgeTrace0 (hL j) (ψ j) = 0 := Iff.rfl

/-- `starH1MixedSubmodule` is a closed subspace of `StarH1Hat L`. -/
scoped instance instIsClosedStarH1MixedSubmodule {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) : IsClosed (starH1MixedSubmodule L hL isDir : Set (StarH1Hat L)) := by
  have heq : (starH1MixedSubmodule L hL isDir : Set (StarH1Hat L)) =
      (starH1Submodule L hL : Set (StarH1Hat L)) ∩
        ⋂ j : Fin N, ⋂ (_ : isDir j),
          {ψ | ((edgeTrace0 (hL j)).comp (starH1HatProj L j)) ψ = 0} := by
    ext ψ; simp [starH1MixedSubmodule_def]
  rw [heq]
  exact (instIsClosedStarH1Submodule L hL).inter (isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((edgeTrace0 (hL j)).comp (starH1HatProj L j)).continuous continuous_const)

/-- The mixed-boundary star-graph Hilbert space associated with `isDir`. -/
abbrev StarH1Mixed {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (isDir : Fin N → Prop) : Type :=
  ↥(starH1MixedSubmodule L hL isDir)

/-- Completeness of `StarH1Mixed L hL isDir`. -/
scoped instance instCompleteSpaceStarH1Mixed {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) : CompleteSpace (StarH1Mixed L hL isDir) :=
  (instIsClosedStarH1MixedSubmodule L hL isDir).completeSpace_coe

/-- The dual space of the mixed-boundary star-graph Hilbert space `StarH1Mixed L hL isDir`. -/
abbrev StarHMinus1Mixed {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) : Type := StrongDual ℝ (StarH1Mixed L hL isDir)

/-! ### Two-edge tadpole Hilbert and Sobolev spaces -/

/-- The `L²` Hilbert space `L²(0, L₁) ×₂ L²(0, L₂)` on a two-edge tadpole graph. -/
abbrev TadpoleL2 (L₁ L₂ : ℝ) : Type := WithLp 2 (EdgeL2 L₁ × EdgeL2 L₂)

/-- The broken first-order Sobolev Hilbert space `H¹(0, L₁) ×₂ H¹(0, L₂)` on a two-edge tadpole
graph. -/
abbrev TadpoleH1Hat (L₁ L₂ : ℝ) : Type := WithLp 2 (EdgeH1 L₁ × EdgeH1 L₂)

/-- Continuous linear embedding `TadpoleH1Hat L₁ L₂ →L[ℝ] TadpoleL2 L₁ L₂`. -/
def tadpoleH1HatToL2 (L₁ L₂ : ℝ) : TadpoleH1Hat L₁ L₂ →L[ℝ] TadpoleL2 L₁ L₂ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EdgeL2 L₁) (EdgeL2 L₂)).symm.toContinuousLinearMap.comp
    (((edgeValueL2 L₁).comp (WithLp.fstL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂))).prod
      ((edgeValueL2 L₂).comp (WithLp.sndL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂))))

@[simp]
theorem tadpoleH1HatToL2_fst (L₁ L₂ : ℝ) (ψ : TadpoleH1Hat L₁ L₂) :
    (tadpoleH1HatToL2 L₁ L₂ ψ).fst = edgeValueL2 L₁ ψ.fst := (rfl)

@[simp]
theorem tadpoleH1HatToL2_snd (L₁ L₂ : ℝ) (ψ : TadpoleH1Hat L₁ L₂) :
    (tadpoleH1HatToL2 L₁ L₂ ψ).snd = edgeValueL2 L₂ ψ.snd := (rfl)

/-- Inner product on `TadpoleL2 L₁ L₂`. -/
theorem inner_tadpoleL2_eq {L₁ L₂ : ℝ} (ψ φ : TadpoleL2 L₁ L₂) :
    ⟪ψ, φ⟫_ℝ = ⟪ψ.fst, φ.fst⟫_ℝ + ⟪ψ.snd, φ.snd⟫_ℝ := WithLp.prod_inner_apply ψ φ

/-- Inner product on `TadpoleH1Hat L₁ L₂`. -/
theorem inner_tadpoleH1Hat_eq {L₁ L₂ : ℝ} (ψ φ : TadpoleH1Hat L₁ L₂) :
    ⟪ψ, φ⟫_ℝ = ⟪ψ.fst, φ.fst⟫_ℝ + ⟪ψ.snd, φ.snd⟫_ℝ := WithLp.prod_inner_apply ψ φ

/-- Squared norm on `TadpoleH1Hat L₁ L₂`. -/
theorem norm_tadpoleH1Hat_sq_eq {L₁ L₂ : ℝ} (ψ : TadpoleH1Hat L₁ L₂) :
    ‖ψ‖ ^ 2 = ‖ψ.fst‖ ^ 2 + ‖ψ.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 ψ

/-- Pure-Neumann transmission submodule `H¹(𝒯) ⊆ Ĥ¹(𝒯)` on a two-edge tadpole graph:
`ψ₁(0) = ψ₁(L₁) = ψ₂(L₂)`. -/
def tadpoleH1Submodule {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    Submodule ℝ (TadpoleH1Hat L₁ L₂) where
  carrier := {ψ | edgeTrace0 hL₁ ψ.fst = edgeTraceL hL₁ ψ.fst ∧
    edgeTraceL hL₁ ψ.fst = edgeTraceL hL₂ ψ.snd}
  zero_mem' := by simp
  add_mem' {ψ φ} hψ hφ := ⟨by simp [hψ.1, hφ.1], by simp [hψ.2, hφ.2]⟩
  smul_mem' c {ψ} hψ := ⟨by simp [hψ.1], by simp [hψ.2]⟩

theorem tadpoleH1Submodule_def {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    (tadpoleH1Submodule hL₁ hL₂ : Set (TadpoleH1Hat L₁ L₂)) =
      {ψ | edgeTrace0 hL₁ ψ.fst = edgeTraceL hL₁ ψ.fst ∧
        edgeTraceL hL₁ ψ.fst = edgeTraceL hL₂ ψ.snd} := (rfl)

@[simp]
theorem mem_tadpoleH1Submodule_iff {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {ψ : TadpoleH1Hat L₁ L₂} :
    ψ ∈ tadpoleH1Submodule hL₁ hL₂ ↔
      edgeTrace0 hL₁ ψ.fst = edgeTraceL hL₁ ψ.fst ∧
        edgeTraceL hL₁ ψ.fst = edgeTraceL hL₂ ψ.snd := Iff.rfl

/-- `tadpoleH1Submodule` is closed in `TadpoleH1Hat L₁ L₂`. -/
scoped instance instIsClosedTadpoleH1Submodule {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    IsClosed (tadpoleH1Submodule hL₁ hL₂ : Set (TadpoleH1Hat L₁ L₂)) := by
  let fstL := WithLp.fstL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂)
  let sndL := WithLp.sndL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂)
  exact (isClosed_eq ((edgeTrace0 hL₁).comp fstL).continuous
    ((edgeTraceL hL₁).comp fstL).continuous).inter
    (isClosed_eq ((edgeTraceL hL₁).comp fstL).continuous ((edgeTraceL hL₂).comp sndL).continuous)

/-- Pure-Neumann two-edge tadpole Hilbert space `H¹(𝒯)`. -/
abbrev TadpoleH1 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) : Type :=
  ↥(tadpoleH1Submodule hL₁ hL₂)

/-- Completeness of `TadpoleH1 hL₁ hL₂`. -/
scoped instance instCompleteSpaceTadpoleH1 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    CompleteSpace (TadpoleH1 hL₁ hL₂) :=
  (instIsClosedTadpoleH1Submodule hL₁ hL₂).completeSpace_coe

/-- Dirichlet-tail transmission submodule `H¹₀(𝒯) ⊆ Ĥ¹(𝒯)` on a two-edge tadpole graph:
`ψ₂(0) = 0` and `ψ₁(0) = ψ₁(L₁) = ψ₂(L₂)`. -/
def tadpoleH10Submodule {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    Submodule ℝ (TadpoleH1Hat L₁ L₂) where
  carrier := {ψ | edgeTrace0 hL₂ ψ.snd = 0 ∧ edgeTrace0 hL₁ ψ.fst = edgeTraceL hL₁ ψ.fst ∧
    edgeTraceL hL₁ ψ.fst = edgeTraceL hL₂ ψ.snd}
  zero_mem' := by simp
  add_mem' {ψ φ} hψ hφ := ⟨by simp [hψ.1, hφ.1], (tadpoleH1Submodule hL₁ hL₂).add_mem hψ.2 hφ.2⟩
  smul_mem' c {ψ} hψ := ⟨by simp [hψ.1], (tadpoleH1Submodule hL₁ hL₂).smul_mem c hψ.2⟩

theorem tadpoleH10Submodule_def {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    (tadpoleH10Submodule hL₁ hL₂ : Set (TadpoleH1Hat L₁ L₂)) =
      {ψ | edgeTrace0 hL₂ ψ.snd = 0 ∧ edgeTrace0 hL₁ ψ.fst = edgeTraceL hL₁ ψ.fst ∧
        edgeTraceL hL₁ ψ.fst = edgeTraceL hL₂ ψ.snd} := (rfl)

@[simp]
theorem mem_tadpoleH10Submodule_iff {L₁ L₂ : ℝ} {hL₁ : 0 < L₁} {hL₂ : 0 < L₂}
    {ψ : TadpoleH1Hat L₁ L₂} :
    ψ ∈ tadpoleH10Submodule hL₁ hL₂ ↔ edgeTrace0 hL₂ ψ.snd = 0 ∧
      edgeTrace0 hL₁ ψ.fst = edgeTraceL hL₁ ψ.fst ∧
      edgeTraceL hL₁ ψ.fst = edgeTraceL hL₂ ψ.snd := Iff.rfl

/-- `tadpoleH10Submodule` is closed in `TadpoleH1Hat L₁ L₂`. -/
scoped instance instIsClosedTadpoleH10Submodule {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    IsClosed (tadpoleH10Submodule hL₁ hL₂ : Set (TadpoleH1Hat L₁ L₂)) := by
  let sndL := WithLp.sndL 2 ℝ (EdgeH1 L₁) (EdgeH1 L₂)
  exact (isClosed_eq ((edgeTrace0 hL₂).comp sndL).continuous continuous_const).inter
    (instIsClosedTadpoleH1Submodule hL₁ hL₂)

/-- Dirichlet-tail two-edge tadpole Hilbert space `H¹₀(𝒯)`. -/
abbrev TadpoleH10 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) : Type :=
  ↥(tadpoleH10Submodule hL₁ hL₂)

/-- Completeness of `TadpoleH10 hL₁ hL₂`. -/
scoped instance instCompleteSpaceTadpoleH10 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    CompleteSpace (TadpoleH10 hL₁ hL₂) :=
  (instIsClosedTadpoleH10Submodule hL₁ hL₂).completeSpace_coe

/-- The dual space `H⁻¹(𝒯)` of `TadpoleH10 hL₁ hL₂`. -/
abbrev TadpoleHMinus1 {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) : Type :=
  StrongDual ℝ (TadpoleH10 hL₁ hL₂)

/-! ### Three-edge tadpole Hilbert and Sobolev spaces -/

/-- Pure-Neumann transmission submodule `H¹(𝒯̃) ⊆ Ĥ¹(𝒯̃)` on a three-edge tadpole graph:
`ψ₀(0) = ψ₁(0)` and `ψ₀(L₀) = ψ₁(L₁) = ψ₂(L₂)`. -/
def threeTadpoleH1Submodule (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    Submodule ℝ (StarH1Hat L) where
  carrier := {ψ | edgeTrace0 (hL 0) (ψ 0) = edgeTrace0 (hL 1) (ψ 1) ∧
    edgeTraceL (hL 0) (ψ 0) = edgeTraceL (hL 1) (ψ 1) ∧
    edgeTraceL (hL 1) (ψ 1) = edgeTraceL (hL 2) (ψ 2)}
  zero_mem' := by simp
  add_mem' {ψ φ} hψ hφ :=
    ⟨by simp [hψ.1, hφ.1], by simp [hψ.2.1, hφ.2.1], by simp [hψ.2.2, hφ.2.2]⟩
  smul_mem' c {ψ} hψ := ⟨by simp [hψ.1], by simp [hψ.2.1], by simp [hψ.2.2]⟩

theorem threeTadpoleH1Submodule_def (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    (threeTadpoleH1Submodule L hL : Set (StarH1Hat L)) =
      {ψ | edgeTrace0 (hL 0) (ψ 0) = edgeTrace0 (hL 1) (ψ 1) ∧
        edgeTraceL (hL 0) (ψ 0) = edgeTraceL (hL 1) (ψ 1) ∧
        edgeTraceL (hL 1) (ψ 1) = edgeTraceL (hL 2) (ψ 2)} := (rfl)

@[simp]
theorem mem_threeTadpoleH1Submodule_iff {L : Fin 3 → ℝ} {hL : ∀ j, 0 < L j} {ψ : StarH1Hat L} :
    ψ ∈ threeTadpoleH1Submodule L hL ↔ edgeTrace0 (hL 0) (ψ 0) = edgeTrace0 (hL 1) (ψ 1) ∧
      edgeTraceL (hL 0) (ψ 0) = edgeTraceL (hL 1) (ψ 1) ∧
      edgeTraceL (hL 1) (ψ 1) = edgeTraceL (hL 2) (ψ 2) := Iff.rfl

/-- `threeTadpoleH1Submodule` is closed in `StarH1Hat L`. -/
scoped instance instIsClosedThreeTadpoleH1Submodule (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    IsClosed (threeTadpoleH1Submodule L hL : Set (StarH1Hat L)) :=
  (isClosed_eq ((edgeTrace0 (hL 0)).comp (starH1HatProj L 0)).continuous
    ((edgeTrace0 (hL 1)).comp (starH1HatProj L 1)).continuous).inter
    ((isClosed_eq ((edgeTraceL (hL 0)).comp (starH1HatProj L 0)).continuous
      ((edgeTraceL (hL 1)).comp (starH1HatProj L 1)).continuous).inter
      (isClosed_eq ((edgeTraceL (hL 1)).comp (starH1HatProj L 1)).continuous
        ((edgeTraceL (hL 2)).comp (starH1HatProj L 2)).continuous))

/-- Pure-Neumann three-edge tadpole Hilbert space `H¹(𝒯̃)`. -/
abbrev ThreeTadpoleH1 (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) : Type :=
  ↥(threeTadpoleH1Submodule L hL)

/-- Completeness of `ThreeTadpoleH1 L hL`. -/
scoped instance instCompleteSpaceThreeTadpoleH1 (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    CompleteSpace (ThreeTadpoleH1 L hL) :=
  (instIsClosedThreeTadpoleH1Submodule L hL).completeSpace_coe

/-- Dirichlet-tail transmission submodule `H¹₀(𝒯̃) ⊆ Ĥ¹(𝒯̃)` on a three-edge tadpole graph:
`ψ₂(0) = 0`, `ψ₀(0) = ψ₁(0)`, and `ψ₀(L₀) = ψ₁(L₁) = ψ₂(L₂)`. -/
def threeTadpoleH10Submodule (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    Submodule ℝ (StarH1Hat L) where
  carrier := {ψ | edgeTrace0 (hL 2) (ψ 2) = 0 ∧ edgeTrace0 (hL 0) (ψ 0) = edgeTrace0 (hL 1) (ψ 1) ∧
    edgeTraceL (hL 0) (ψ 0) = edgeTraceL (hL 1) (ψ 1) ∧
    edgeTraceL (hL 1) (ψ 1) = edgeTraceL (hL 2) (ψ 2)}
  zero_mem' := by simp
  add_mem' {ψ φ} hψ hφ := ⟨by simp [hψ.1, hφ.1], (threeTadpoleH1Submodule L hL).add_mem hψ.2 hφ.2⟩
  smul_mem' c {ψ} hψ := ⟨by simp [hψ.1], (threeTadpoleH1Submodule L hL).smul_mem c hψ.2⟩

theorem threeTadpoleH10Submodule_def (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    (threeTadpoleH10Submodule L hL : Set (StarH1Hat L)) =
      {ψ | edgeTrace0 (hL 2) (ψ 2) = 0 ∧ edgeTrace0 (hL 0) (ψ 0) = edgeTrace0 (hL 1) (ψ 1) ∧
        edgeTraceL (hL 0) (ψ 0) = edgeTraceL (hL 1) (ψ 1) ∧
        edgeTraceL (hL 1) (ψ 1) = edgeTraceL (hL 2) (ψ 2)} := (rfl)

@[simp]
theorem mem_threeTadpoleH10Submodule_iff {L : Fin 3 → ℝ} {hL : ∀ j, 0 < L j} {ψ : StarH1Hat L} :
    ψ ∈ threeTadpoleH10Submodule L hL ↔
      edgeTrace0 (hL 2) (ψ 2) = 0 ∧ edgeTrace0 (hL 0) (ψ 0) = edgeTrace0 (hL 1) (ψ 1) ∧
        edgeTraceL (hL 0) (ψ 0) = edgeTraceL (hL 1) (ψ 1) ∧
        edgeTraceL (hL 1) (ψ 1) = edgeTraceL (hL 2) (ψ 2) := Iff.rfl

/-- `threeTadpoleH10Submodule` is closed in `StarH1Hat L`. -/
scoped instance instIsClosedThreeTadpoleH10Submodule (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    IsClosed (threeTadpoleH10Submodule L hL : Set (StarH1Hat L)) :=
  (isClosed_eq ((edgeTrace0 (hL 2)).comp (starH1HatProj L 2)).continuous continuous_const).inter
    (instIsClosedThreeTadpoleH1Submodule L hL)

/-- Dirichlet-tail three-edge tadpole Hilbert space `H¹₀(𝒯̃)`. -/
abbrev ThreeTadpoleH10 (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) : Type :=
  ↥(threeTadpoleH10Submodule L hL)

/-- Completeness of `ThreeTadpoleH10 L hL`. -/
scoped instance instCompleteSpaceThreeTadpoleH10 (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) :
    CompleteSpace (ThreeTadpoleH10 L hL) :=
  (instIsClosedThreeTadpoleH10Submodule L hL).completeSpace_coe

/-- The dual space `H⁻¹(𝒯̃)` of `ThreeTadpoleH10 L hL`. -/
abbrev ThreeTadpoleHMinus1 (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) : Type :=
  StrongDual ℝ (ThreeTadpoleH10 L hL)

/-! ### General $T$-Coercivity Lax--Milgram Theorem -/

section TCoercivity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A continuous bilinear form `B : V →L[ℝ] V →L[ℝ] ℝ` on a real inner product space `V` is
$T$-coercive if there exists a continuous linear equivalence `T : V ≃L[ℝ] V` such that
`(u, v) ↦ B u (T v)` is coercive. -/
def IsTCoercive (B : V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  ∃ T : V ≃L[ℝ] V, IsCoercive (B.flip.comp T.toContinuousLinearMap).flip

theorem isTCoercive_def (B : V →L[ℝ] V →L[ℝ] ℝ) :
    IsTCoercive B ↔ ∃ T : V ≃L[ℝ] V, IsCoercive (B.flip.comp T.toContinuousLinearMap).flip :=
  Iff.rfl

@[simp]
theorem isTCoercive_iff {B : V →L[ℝ] V →L[ℝ] ℝ} :
    IsTCoercive B ↔ ∃ T : V ≃L[ℝ] V, ∃ c > 0, ∀ u : V, c * ‖u‖ * ‖u‖ ≤ B u (T u) := by
  simp [IsTCoercive, IsCoercive]

/-- Characterization of $T$-coercivity in terms of squared norms `c * ‖u‖ ^ 2 ≤ B u (T u)`. -/
theorem isTCoercive_iff_sq {B : V →L[ℝ] V →L[ℝ] ℝ} :
    IsTCoercive B ↔ ∃ T : V ≃L[ℝ] V, ∃ c > 0, ∀ u : V, c * ‖u‖ ^ 2 ≤ B u (T u) := by
  rw [isTCoercive_iff]
  refine exists_congr fun T ↦ exists_congr fun c ↦ and_congr_right fun _ ↦ forall_congr' fun u ↦ ?_
  rw [sq, mul_assoc]

/-- Constructor for `IsTCoercive` from an explicit test-slot isomorphism `T` and constant
`c > 0`. -/
theorem IsTCoercive.of_apply_right {B : V →L[ℝ] V →L[ℝ] ℝ} (T : V ≃L[ℝ] V) {c : ℝ}
    (hc : 0 < c) (hle : ∀ u : V, c * ‖u‖ ^ 2 ≤ B u (T u)) : IsTCoercive B :=
  isTCoercive_iff_sq.mpr ⟨T, c, hc, hle⟩

/-- Every coercive bilinear form is $T$-coercive with `T = id`. -/
theorem isTCoercive_of_isCoercive {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) : IsTCoercive B := by
  rcases hB with ⟨c, hc, hle⟩
  exact isTCoercive_iff.mpr ⟨ContinuousLinearEquiv.refl ℝ V, c, hc, hle⟩

variable [CompleteSpace V]

/-- **The $T$-Coercive Lax--Milgram Theorem**: if `B : V →L[ℝ] V →L[ℝ] ℝ` is $T$-coercive on a
real Hilbert space `V`, then for every continuous linear functional `f : StrongDual ℝ V` there
exists a unique `u : V` satisfying `B u v = f v` for all `v : V`. -/
theorem IsTCoercive.existsUnique_forall_eq {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsTCoercive B)
    (f : StrongDual ℝ V) : ∃! u : V, ∀ v : V, B u v = f v := by
  obtain ⟨T, hBT⟩ := hB
  obtain ⟨u, hu, huniq⟩ := hBT.existsUnique_forall_eq (f.comp T.toContinuousLinearMap)
  refine ⟨u, fun v ↦ ?_, fun u' hu' ↦ huniq u' fun w ↦ ?_⟩
  · simpa using hu (T.symm v)
  · simpa using hu' (T w)

private def precompDualL (T : V ≃L[ℝ] V) : StrongDual ℝ V →L[ℝ] StrongDual ℝ V :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.comp T.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    ‖T.toContinuousLinearMap‖
    (fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, mul_comm]
      exact f.opNorm_comp_le T.toContinuousLinearMap)

private def IsTCoercive.solutionMap {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsTCoercive B) :
    StrongDual ℝ V →L[ℝ] V :=
  hB.choose_spec.solutionOfFunctional.comp (precompDualL hB.choose)

/-- Bundled continuous linear equivalence `V ≃L[ℝ] StrongDual ℝ V` induced by a $T$-coercive
continuous bilinear form `B` on a real Hilbert space `V`. -/
def IsTCoercive.toDualEquiv {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsTCoercive B) :
    V ≃L[ℝ] StrongDual ℝ V :=
  ContinuousLinearEquiv.equivOfInverse B hB.solutionMap
    (fun u ↦ (hB.choose_spec.eq_solutionOfFunctional
      (ℓ := (B u).comp hB.choose.toContinuousLinearMap) (u := u) fun _ ↦ rfl).symm)
    (fun f ↦ ContinuousLinearMap.ext fun v ↦ by
      simpa [IsTCoercive.solutionMap, precompDualL, LinearMap.coe_mk, AddHom.coe_mk] using
        hB.choose_spec.apply_solutionOfFunctional_eq
          (f.comp hB.choose.toContinuousLinearMap) (hB.choose.symm v))

@[simp]
theorem IsTCoercive.coe_toDualEquiv {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsTCoercive B) :
    (hB.toDualEquiv : V →L[ℝ] StrongDual ℝ V) = B := (rfl)

@[simp]
theorem IsTCoercive.toDualEquiv_apply {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsTCoercive B) (u v : V) :
    hB.toDualEquiv u v = B u v := (rfl)

@[simp]
theorem IsTCoercive.apply_toDualEquiv_symm {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsTCoercive B)
    (f : StrongDual ℝ V) (v : V) : B (hB.toDualEquiv.symm f) v = f v := by
  rw [← hB.toDualEquiv_apply, hB.toDualEquiv.apply_symm_apply]

/-- A vector `u : V` satisfies `∀ v, B u v = f v` if and only if `u = hB.toDualEquiv.symm f`. -/
theorem IsTCoercive.forall_eq_iff_eq_toDualEquiv_symm {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hB : IsTCoercive B) (f : StrongDual ℝ V) (u : V) :
    (∀ v : V, B u v = f v) ↔ u = hB.toDualEquiv.symm f := by
  refine ⟨fun hu ↦ ?_, fun hu v ↦ hu ▸ hB.apply_toDualEquiv_symm f v⟩
  exact hB.toDualEquiv.injective (ContinuousLinearMap.ext fun v ↦ by simp [hu v])

end TCoercivity

end Papers.arxiv_2407_06661
