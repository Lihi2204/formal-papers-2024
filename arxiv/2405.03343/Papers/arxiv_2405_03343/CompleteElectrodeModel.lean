module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Pragliola, Daniela Calvetti, and Erkki
   Somersalo, "An efficient hierarchical Bayesian method for the Kuopio tomography challenge 2023",
   arXiv:2405.03343 (v1), https://arxiv.org/abs/2405.03343. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.Disc

import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complete Electrode Model and Discrete EIT Forward Operator

This module formalizes the continuous and Galerkin finite-element Complete Electrode Model (CEM)
for Electrical Impedance Tomography (EIT) on bounded connected Lipschitz domains, together with the
discrete $L \times L$ resistance matrix and a concrete two-electrode non-vacuity witness on the
planar unit disc.

## Main declarations

* `Papers.«arxiv-2405.03343».zeroSumSpace`: the zero-sum electrode subspace
  `{U : EuclideanSpace ℝ (Fin L) | ∑ ℓ, U ℓ = 0}`, with `zeroSumSpace_def`,
  `mem_zeroSumSpace_iff`, `isClosed_zeroSumSpace`, `completeSpace_zeroSumSpace`,
  `finrank_zeroSumSpace` (`Module.finrank ℝ (zeroSumSpace L) = L - 1` for `0 < L`), and
  `exists_basis_zeroSumSpace`.
* `Papers.«arxiv-2405.03343».frontierMeasure`,
  `Papers.«arxiv-2405.03343».euclideanHausdorffMeasure_frontier_lt_top`: normalized boundary
  Hausdorff measure on `frontier Ω` and finiteness of total boundary measure on bounded Lipschitz
  domains.
* `Papers.«arxiv-2405.03343».CEMState`, `Papers.«arxiv-2405.03343».cemBilinForm`,
  `Papers.«arxiv-2405.03343».cemCurrentFunctional`: the product Hilbert state space
  `WithLp 2 (W1p volume Ω 2 × zeroSumSpace L)`, the continuous weak CEM bilinear form
  $B_{\sigma,z}((u, U), (v, V))$, and the current forcing functional
  $(v, V) \mapsto \langle I, V \rangle$.
* `Papers.«arxiv-2405.03343».cemBilinForm_symm`,
  `Papers.«arxiv-2405.03343».isCoercive_cemBilinForm`: symmetry and coercivity of the CEM weak
  bilinear form via the Poincaré–Wirtinger inequality on bounded connected Lipschitz domains,
  continuity of the boundary trace, and the zero-sum electrode Pythagorean identity.
* `Papers.«arxiv-2405.03343».existsUnique_cemWeakSol`, `Papers.«arxiv-2405.03343».cemWeakSolOp`,
  `Papers.«arxiv-2405.03343».cemResistanceOp`, `Papers.«arxiv-2405.03343».cemResistanceOp_symm`,
  `Papers.«arxiv-2405.03343».cemResistanceOp_inner_pos`: existence and uniqueness of the weak CEM
  solution, and symmetry and strict positivity of the continuous current-to-voltage resistance
  operator.
* `Papers.«arxiv-2405.03343».cemGalerkinSubspace`, `Papers.«arxiv-2405.03343».cemGalerkinSolOp`,
  `Papers.«arxiv-2405.03343».cemGalerkin_cea_bound`,
  `Papers.«arxiv-2405.03343».cemGalerkinResistanceOp`,
  `Papers.«arxiv-2405.03343».cemResistanceMatrix`: conforming Galerkin discretization over a closed
  subspace $V_h \le W^{1,2}(\Omega)$, Céa quasi-optimality error bound, discrete resistance
  operator, and $L \times L$ resistance matrix $\mathsf{R}_{\sigma,z}$ satisfying
  $U = \mathsf{R}_{\sigma,z} I$ (`cemResistanceMatrix_mulVec_eq`), symmetry
  (`isSymm_cemResistanceMatrix`), positive semidefiniteness (`posSemidef_cemResistanceMatrix`),
  strict positivity on nonzero admissible currents (`cemResistanceMatrix_dotProduct_mulVec_pos`),
  and zero-sum range (`sum_cemResistanceMatrix_mulVec_eq_zero`), together with the noisy forward
  observation map `cemNoisyVoltageObs`.
* `Papers.«arxiv-2405.03343».unitDiscElectrodes`, `Papers.«arxiv-2405.03343».unitDiscCurrent`,
  `Papers.«arxiv-2405.03343».exists_cem_unitDisc_witness`: concrete non-vacuity instantiation on
  `TauCeti.unitDisc` with two disjoint circular-arc electrodes of positive finite arc-length
  measure, affine finite-element subspace $V_h \le W^{1,2}(D)$, and nonzero current $(1, -1)$.

## Source correspondence

* `paper_arxiv.tex`, Section 2 (`\label{sec:eit}`, lines 221–267):
  * Equations `\label{eq:CEM1}`, `\label{eq:CEM2}`, `\label{eq:CEM3}`, and `\label{eq:cond_ui}`:
    `zeroSumSpace`, `finrank_zeroSumSpace`, `CEMState`, `cemBilinForm`, `cemCurrentFunctional`,
    `cemBilinForm_symm`, `isCoercive_cemBilinForm`, `existsUnique_cemWeakSol`, `cemResistanceOp`,
    `cemResistanceOp_symm`, `cemResistanceOp_inner_pos`.
  * Equation `\label{eq:forw}`: `cemGalerkinSubspace`, `cemGalerkinSolOp`,
    `cemGalerkin_cea_bound`, `cemGalerkinResistanceOp`, `cemResistanceMatrix`,
    `cemResistanceMatrix_mulVec_eq`, `isSymm_cemResistanceMatrix`,
    `posSemidef_cemResistanceMatrix`, `cemResistanceMatrix_dotProduct_mulVec_pos`,
    `sum_cemResistanceMatrix_mulVec_eq_zero`.
  * `\label{eq:inpb1}` (`Problem 2.1`): `cemNoisyVoltageObs`, `cemNoisyVoltageObs_zero_noise`,
    `exists_basis_cemNoisyVoltageObs`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2405_03343

private lemma real_inner_eq_mul (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  simp [mul_comm]

private lemma norm_sub_toLp_snd {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (p : WithLp 2 (A × B)) (a : A) :
    ‖p - WithLp.toLp 2 (a, p.snd)‖ = ‖p.fst - a‖ := by
  have hsq : ‖p - WithLp.toLp 2 (a, p.snd)‖ ^ 2 = ‖p.fst - a‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
    change ‖p.fst - a‖ ^ 2 + ‖p.snd - p.snd‖ ^ 2 = ‖p.fst - a‖ ^ 2
    rw [sub_self, norm_zero]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ### 1. Zero-Sum Electrode Subspace -/

section ZeroSumSpace

/-- The subspace of electrode voltage or current vectors in `EuclideanSpace ℝ (Fin L)` whose
components sum to zero: `{U | ∑ ℓ, U ℓ = 0}`. -/
def zeroSumSpace (L : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin L)) where
  carrier := {U | ∑ ℓ : Fin L, U ℓ = 0}
  add_mem' ha hb := by
    rw [mem_ofPred_eq] at ha hb ⊢
    simp only [PiLp.add_apply, Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c _ h := by
    rw [mem_ofPred_eq] at h ⊢
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, h, mul_zero]

/-- Carrier unfolding of `zeroSumSpace`. -/
theorem zeroSumSpace_def (L : ℕ) :
    (zeroSumSpace L : Set (EuclideanSpace ℝ (Fin L))) = {U | ∑ ℓ : Fin L, U ℓ = 0} := by
  rfl

/-- Membership characterization of `zeroSumSpace`. -/
@[simp, grind =]
theorem mem_zeroSumSpace_iff {L : ℕ} {U : EuclideanSpace ℝ (Fin L)} :
    U ∈ zeroSumSpace L ↔ ∑ ℓ : Fin L, U ℓ = 0 := by
  rfl

/-- Every vector in `zeroSumSpace L` has vanishing coordinate sum. -/
@[simp]
theorem sum_coe_zeroSumSpace {L : ℕ} (U : zeroSumSpace L) :
    ∑ ℓ : Fin L, (U : EuclideanSpace ℝ (Fin L)) ℓ = 0 :=
  U.2

/-- The zero-sum electrode subspace is closed in `EuclideanSpace ℝ (Fin L)`. -/
theorem isClosed_zeroSumSpace (L : ℕ) :
    IsClosed (zeroSumSpace L : Set (EuclideanSpace ℝ (Fin L))) :=
  (zeroSumSpace L).isClosed_of_finiteDimensional

/-- The zero-sum electrode subspace is a complete Hilbert space. -/
theorem completeSpace_zeroSumSpace (L : ℕ) : CompleteSpace (zeroSumSpace L) :=
  FiniteDimensional.completeSpace ℝ (zeroSumSpace L)

private def electrodeSumLM (L : ℕ) : EuclideanSpace ℝ (Fin L) →ₗ[ℝ] ℝ where
  toFun U := ∑ ℓ : Fin L, U ℓ
  map_add' U V := by simp [Finset.sum_add_distrib]
  map_smul' c U := by simp [Finset.mul_sum]

private lemma ker_electrodeSumLM (L : ℕ) : LinearMap.ker (electrodeSumLM L) = zeroSumSpace L := by
  ext U; rfl

/-- For `0 < L` electrodes, the zero-sum subspace `zeroSumSpace L` has dimension `L - 1`. -/
theorem finrank_zeroSumSpace {L : ℕ} (hL : 0 < L) :
    Module.finrank ℝ (zeroSumSpace L) = L - 1 := by
  have hker := LinearMap.finrank_range_add_finrank_ker (electrodeSumLM L)
  rw [ker_electrodeSumLM, finrank_euclideanSpace_fin] at hker
  have hsurj : Function.Surjective (electrodeSumLM L) := fun c ↦ by
    let ℓ₀ : Fin L := ⟨0, hL⟩
    refine ⟨WithLp.toLp 2 (Pi.single ℓ₀ c), ?_⟩
    change ∑ ℓ : Fin L, (Pi.single ℓ₀ c : Fin L → ℝ) ℓ = c
    simp
  have hrange : Module.finrank ℝ (LinearMap.range (electrodeSumLM L)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  omega

/-- For `0 < L`, `zeroSumSpace L` admits an `ℝ`-basis indexed by `Fin (L - 1)`. -/
theorem exists_basis_zeroSumSpace {L : ℕ} (hL : 0 < L) :
    Nonempty (Module.Basis (Fin (L - 1)) ℝ (zeroSumSpace L)) :=
  ⟨Module.finBasisOfFinrankEq ℝ (zeroSumSpace L) (finrank_zeroSumSpace hL)⟩

/-- **Zero-sum Pythagorean shift identity**: for any scalar `c : ℝ` and `U : zeroSumSpace L`,
`∑ ℓ, (c - U ℓ) ^ 2 = L * c ^ 2 + ‖U‖ ^ 2`. -/
theorem sum_sub_sq_eq_of_zeroSumSpace {L : ℕ} (c : ℝ) (U : zeroSumSpace L) :
    ∑ ℓ : Fin L, (c - (U : EuclideanSpace ℝ (Fin L)) ℓ) ^ 2 = (L : ℝ) * c ^ 2 + ‖U‖ ^ 2 := by
  have hnorm : ‖U‖ ^ 2 = ∑ ℓ : Fin L, ((U : EuclideanSpace ℝ (Fin L)) ℓ) ^ 2 := by
    change ‖(U : EuclideanSpace ℝ (Fin L))‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hexp : ∀ ℓ : Fin L, (c - (U : EuclideanSpace ℝ (Fin L)) ℓ) ^ 2 =
      c ^ 2 - 2 * c * (U : EuclideanSpace ℝ (Fin L)) ℓ +
        ((U : EuclideanSpace ℝ (Fin L)) ℓ) ^ 2 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_coe_zeroSumSpace U, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hnorm]

private def zeroSumProjCLM (L : ℕ) : EuclideanSpace ℝ (Fin L) →L[ℝ] zeroSumSpace L :=
  (zeroSumSpace L).starProjection.codRestrict (zeroSumSpace L)
    (zeroSumSpace L).starProjection_apply_mem

private lemma zeroSumProjCLM_of_mem {L : ℕ} (I : zeroSumSpace L) :
    zeroSumProjCLM L (I : EuclideanSpace ℝ (Fin L)) = I := by
  apply Subtype.ext
  exact Submodule.starProjection_eq_self_iff.mpr I.2

private lemma inner_coe_zeroSum_eq_inner_proj {L : ℕ} (A : zeroSumSpace L)
    (y : EuclideanSpace ℝ (Fin L)) :
    ⟪(A : EuclideanSpace ℝ (Fin L)), y⟫_ℝ = ⟪A, zeroSumProjCLM L y⟫_ℝ := by
  have horth : ⟪(A : EuclideanSpace ℝ (Fin L)), y - (zeroSumSpace L).starProjection y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (zeroSumSpace L).starProjection_inner_eq_zero y A.1 A.2
  have hdecomp : y = (zeroSumSpace L).starProjection y +
      (y - (zeroSumSpace L).starProjection y) := (add_sub_cancel _ _).symm
  nth_rw 1 [hdecomp]
  rw [inner_add_right, horth, add_zero]
  rfl

private lemma linearIndependent_ofLp_zeroSumSpace {L : ℕ} {ι : Type*}
    (B : Module.Basis ι ℝ (zeroSumSpace L)) :
    LinearIndependent ℝ (fun j : ι ↦ (B j).1.ofLp) := by
  rw [linearIndependent_iff']
  intro s c hc j hj
  refine linearIndependent_iff'.mp B.linearIndependent s c ?_ j hj
  apply Subtype.ext
  apply (WithLp.ext_iff 2).mpr
  ext ℓ
  have hℓ := congrFun hc ℓ
  simpa [Finset.sum_apply] using hℓ

end ZeroSumSpace

/-! ### 2. Boundary Surface Measure Finiteness and Continuous CEM Weak Formulation -/

section AmbientDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized `(finrank ℝ E)`-dimensional Euclidean Hausdorff surface measure restricted to
`frontier Ω` on `WithLp 2 (ℝ × E)`. -/
abbrev frontierMeasure (Ω : Opens (WithLp 2 (ℝ × E))) : Measure (WithLp 2 (ℝ × E)) :=
  (μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω : Set (WithLp 2 (ℝ × E))))

/-- On any bounded Lipschitz domain `Ω ⊆ WithLp 2 (ℝ × E)`, the frontier `frontier Ω` has finite
normalized Euclidean Hausdorff surface measure. -/
theorem euclideanHausdorffMeasure_frontier_lt_top {Ω : Opens (WithLp 2 (ℝ × E))} {K : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith K)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    (μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E)))
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))) < ∞ := by
  classical
  obtain ⟨t, e, φ, a, b, hchart, hcover⟩ := hΩ.exists_finset_isLipschitzChartWith_cover hb
  have hcov' : frontier (Ω : Set (WithLp 2 (ℝ × E))) ⊆
      ⋃ x ∈ t, frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩
        e x ⁻¹' TauCeti.normalCylinder (a x) (b x) := fun y hy ↦ by
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcover hy)
    exact mem_iUnion₂.2 ⟨x, hxt, hy, hyx⟩
  refine lt_of_le_of_lt ((measure_mono hcov').trans (measure_biUnion_finset_le t _)) ?_
  rw [ENNReal.sum_lt_top]
  intro x hxt
  refine lt_of_le_of_lt (hchart x hxt).2.2.euclideanHausdorffMeasure_frontier_inter_le ?_
  have hsub : TauCeti.normalGraphEmbedding (φ x) ⁻¹' TauCeti.normalCylinder (a x) (b x) ⊆
      ball (0 : E) (b x) := fun z hz ↦ by
    rw [mem_preimage, TauCeti.mem_normalCylinder] at hz
    simpa [mem_ball_zero_iff] using hz.2.2
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    ((measure_mono hsub).trans_lt measure_ball_lt_top)

/-- For a bounded Lipschitz domain `Ω`, `frontierMeasure Ω` is a finite measure. -/
theorem isFiniteMeasure_frontierMeasure {Ω : Opens (WithLp 2 (ℝ × E))} {K : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith K)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    IsFiniteMeasure (frontierMeasure Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact euclideanHausdorffMeasure_frontier_lt_top hΩ hb⟩

/-- A measurable conductivity `σ` satisfying `σ₁ ≤ σ(x) ≤ σ₂` almost everywhere on `Ω` belongs to
`L^∞(Ω)`. -/
theorem memLp_top_of_ae_bounds {Ω : Opens (WithLp 2 (ℝ × E))}
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₁ σ₂ : ℝ}
    (hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σ₁ ≤ σ x)
    (hσ_ub : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σ x ≤ σ₂) :
    MemLp σ ∞ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) := by
  refine memLp_top_of_bound hσ_meas (max |σ₁| |σ₂|) ?_
  filter_upwards [hσ_lb, hσ_ub] with x h1 h2
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le σ₁, le_max_left |σ₁| |σ₂|],
    by linarith [le_abs_self σ₂, le_max_right |σ₁| |σ₂|]⟩

/-- The Hilbert state space `H¹(Ω) × ℝ_◇^L` of the Complete Electrode Model, equipped with the
Euclidean `ℓ²` product norm `‖(u, U)‖² = ‖u‖_{W^{1,2}(Ω)}² + ‖U‖₂²`. -/
abbrev CEMState (Ω : Opens (WithLp 2 (ℝ × E))) (L : ℕ) : Type _ :=
  WithLp 2 (TauCeti.W1p volume Ω 2 × zeroSumSpace L)

/-- Squared norm decomposition on `CEMState Ω L`: `‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2`. -/
theorem cemState_norm_sq {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℕ} (p : CEMState Ω L) :
    ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 p

/-- The continuous linear current forcing functional `(v, V) ↦ ⟪I, V⟫_ℝ = ∑ ℓ, I ℓ * V ℓ` on
`CEMState Ω L` induced by an admissible zero-sum current pattern `I : zeroSumSpace L`. -/
def cemCurrentFunctional {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℕ}
    (I : zeroSumSpace L) : StrongDual ℝ (CEMState Ω L) :=
  (innerSL ℝ I).comp (WithLp.sndL 2 ℝ (TauCeti.W1p volume Ω 2) (zeroSumSpace L))

/-- Operator-composition formula for `cemCurrentFunctional`. -/
theorem cemCurrentFunctional_def {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℕ}
    (I : zeroSumSpace L) :
    cemCurrentFunctional (Ω := Ω) I =
      (innerSL ℝ I).comp (WithLp.sndL 2 ℝ (TauCeti.W1p volume Ω 2) (zeroSumSpace L)) := by
  rfl

/-- Evaluation of `cemCurrentFunctional I` on `q : CEMState Ω L` as `⟪I, q.snd⟫_ℝ`. -/
@[simp, grind =]
theorem cemCurrentFunctional_apply {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℕ}
    (I : zeroSumSpace L) (q : CEMState Ω L) :
    cemCurrentFunctional I q = ⟪I, q.snd⟫_ℝ := by
  rfl

/-- Coordinate sum formula `cemCurrentFunctional I q = ∑ ℓ, I ℓ * q.snd ℓ`. -/
theorem cemCurrentFunctional_eq_sum {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℕ}
    (I : zeroSumSpace L) (q : CEMState Ω L) :
    cemCurrentFunctional I q = ∑ ℓ : Fin L, I.1 ℓ * q.snd.1 ℓ := by
  rw [cemCurrentFunctional_apply, Submodule.coe_inner, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun ℓ _ ↦ real_inner_eq_mul _ _

private def cemCurrentFunctionalCLM (Ω : Opens (WithLp 2 (ℝ × E))) (L : ℕ) :
    zeroSumSpace L →L[ℝ] StrongDual ℝ (CEMState Ω L) :=
  ((ContinuousLinearMap.compL ℝ (CEMState Ω L) (zeroSumSpace L) ℝ).flip
    (WithLp.sndL 2 ℝ (TauCeti.W1p volume Ω 2) (zeroSumSpace L))).comp
    (InnerProductSpace.toDual ℝ (zeroSumSpace L)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma cemCurrentFunctionalCLM_apply {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℕ}
    (I : zeroSumSpace L) :
    cemCurrentFunctionalCLM Ω L I = cemCurrentFunctional I := by
  ext q; rfl

/-- The conforming CEM Galerkin trial and test subspace `{(u, U) : CEMState Ω L | u ∈ V_h}`
associated with a subspace `V_h ≤ W^{1,2}(Ω)`. -/
def cemGalerkinSubspace {Ω : Opens (WithLp 2 (ℝ × E))} (L : ℕ)
    (V_h : Submodule ℝ (TauCeti.W1p volume Ω 2)) :
    Submodule ℝ (CEMState Ω L) :=
  V_h.comap (WithLp.fstL 2 ℝ (TauCeti.W1p volume Ω 2) (zeroSumSpace L)).toLinearMap

/-- Carrier unfolding of `cemGalerkinSubspace`. -/
theorem cemGalerkinSubspace_def {Ω : Opens (WithLp 2 (ℝ × E))} (L : ℕ)
    (V_h : Submodule ℝ (TauCeti.W1p volume Ω 2)) :
    (cemGalerkinSubspace L V_h : Set (CEMState Ω L)) = {p | p.fst ∈ V_h} := by
  rfl

/-- Membership characterization of `cemGalerkinSubspace`. -/
@[simp, grind =]
theorem mem_cemGalerkinSubspace_iff {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℕ}
    {V_h : Submodule ℝ (TauCeti.W1p volume Ω 2)} {p : CEMState Ω L} :
    p ∈ cemGalerkinSubspace L V_h ↔ p.fst ∈ V_h := by
  rfl

/-- If `V_h` is closed in `W^{1,2}(Ω)`, then `cemGalerkinSubspace L V_h` is closed in
`CEMState Ω L`. -/
theorem isClosed_cemGalerkinSubspace {Ω : Opens (WithLp 2 (ℝ × E))} (L : ℕ)
    {V_h : Submodule ℝ (TauCeti.W1p volume Ω 2)}
    (hV_h : IsClosed (V_h : Set (TauCeti.W1p volume Ω 2))) :
    IsClosed (cemGalerkinSubspace L V_h : Set (CEMState Ω L)) :=
  hV_h.preimage (WithLp.fstL 2 ℝ (TauCeti.W1p volume Ω 2) (zeroSumSpace L)).continuous

/-- Completeness of `cemGalerkinSubspace L V_h` whenever `V_h` is complete. -/
instance instCompleteSpaceCEMGalerkinSubspace {Ω : Opens (WithLp 2 (ℝ × E))} (L : ℕ)
    (V_h : Submodule ℝ (TauCeti.W1p volume Ω 2)) [CompleteSpace V_h] :
    CompleteSpace (cemGalerkinSubspace L V_h) :=
  (isClosed_cemGalerkinSubspace L
    (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace V_h›).isClosed).completeSpace_coe

/-! ### CEM Weak Bilinear Form -/

section BilinForm

variable {Ω : Opens (WithLp 2 (ℝ × E))} {K : ℝ≥0} {L : ℕ}
  (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith K)
  (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
  {σ : WithLp 2 (ℝ × E) → ℝ}
  (hσ : MemLp σ ∞ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
  (z : Fin L → ℝ) (e : Fin L → Set (WithLp 2 (ℝ × E)))

private def cemInteriorGradMulCLM :
    Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →L[ℝ]
      Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := WithLp 2 (ℝ × E))).holderL
    (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) ∞ 2 2 (hσ.toLp σ)

private def cemElectrodeGapCLM (ℓ : Fin L) :
    CEMState Ω L →L[ℝ] Lp ℝ 2 ((frontierMeasure Ω).restrict (e ℓ)) :=
  let _ : IsFiniteMeasure (frontierMeasure Ω) := isFiniteMeasure_frontierMeasure hΩ hb
  (LpToLpRestrictCLM (WithLp 2 (ℝ × E)) ℝ ℝ (frontierMeasure Ω) 2 (e ℓ)).comp
      ((TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb).comp
        (WithLp.fstL 2 ℝ (TauCeti.W1p volume Ω 2) (zeroSumSpace L))) -
    (Lp.constL (E := ℝ) 2 ((frontierMeasure Ω).restrict (e ℓ)) ℝ).comp
      ((EuclideanSpace.proj ℓ).comp
        ((zeroSumSpace L).subtypeL.comp
          (WithLp.sndL 2 ℝ (TauCeti.W1p volume Ω 2) (zeroSumSpace L))))

private lemma cemElectrodeGapCLM_coeFn_ae (ℓ : Fin L) (p : CEMState Ω L) :
    cemElectrodeGapCLM hΩ hb e ℓ p =ᵐ[(frontierMeasure Ω).restrict (e ℓ)]
      fun x ↦
        TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst x - p.snd.1 ℓ := by
  have : IsFiniteMeasure (frontierMeasure Ω) := isFiniteMeasure_frontierMeasure hΩ hb
  change ((LpToLpRestrictCLM (WithLp 2 (ℝ × E)) ℝ ℝ (frontierMeasure Ω) 2 (e ℓ))
      (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst) -
      Lp.const 2 ((frontierMeasure Ω).restrict (e ℓ)) (p.snd.1 ℓ) :
        Lp ℝ 2 ((frontierMeasure Ω).restrict (e ℓ))) =ᵐ[_] _
  filter_upwards [Lp.coeFn_sub
      ((LpToLpRestrictCLM (WithLp 2 (ℝ × E)) ℝ ℝ (frontierMeasure Ω) 2 (e ℓ))
        (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst))
      (Lp.const 2 ((frontierMeasure Ω).restrict (e ℓ)) (p.snd.1 ℓ)),
    LpToLpRestrictCLM_coeFn ℝ (e ℓ)
      (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst),
    Lp.coeFn_const 2 ((frontierMeasure Ω).restrict (e ℓ)) (p.snd.1 ℓ)] with x hsub hres hcst
  rw [hsub, Pi.sub_apply, hres, hcst, Function.const_apply]

/-- The continuous weak bilinear form `CEMState Ω L →L[ℝ] CEMState Ω L →L[ℝ] ℝ` of the Complete
Electrode Model:
$$B_{\sigma, z}((u, U), (v, V)) = \int_\Omega \sigma(x)\langle \nabla u(x), \nabla v(x)\rangle\,dx
  + \sum_{\ell=1}^L z_\ell^{-1} \int_{e_\ell} (\gamma u(x) - U_\ell)(\gamma v(x) - V_\ell)\,dS(x).$$
-/
def cemBilinForm : CEMState Ω L →L[ℝ] CEMState Ω L →L[ℝ] ℝ :=
  ((innerSL ℝ).bilinearComp
      ((cemInteriorGradMulCLM hσ).comp
        ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp
          (WithLp.fstL 2 ℝ (TauCeti.W1p volume Ω 2) (zeroSumSpace L))))
      ((TauCeti.W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp
        (WithLp.fstL 2 ℝ (TauCeti.W1p volume Ω 2) (zeroSumSpace L)))) +
    ∑ ℓ : Fin L, (z ℓ)⁻¹ •
      ((innerSL ℝ).bilinearComp (cemElectrodeGapCLM hΩ hb e ℓ) (cemElectrodeGapCLM hΩ hb e ℓ))

private lemma cemBilinForm_eq_inner (p q : CEMState Ω L) :
    cemBilinForm hΩ hb hσ z e p q =
      ⟪cemInteriorGradMulCLM hσ (TauCeti.W1p.gradient p.fst), TauCeti.W1p.gradient q.fst⟫_ℝ +
        ∑ ℓ : Fin L, (z ℓ)⁻¹ *
          ⟪cemElectrodeGapCLM hΩ hb e ℓ p, cemElectrodeGapCLM hΩ hb e ℓ q⟫_ℝ := by
  simp [cemBilinForm, ContinuousLinearMap.bilinearComp_apply, sum_apply]

/-- Integral formula for `cemBilinForm`. -/
@[simp, grind =]
theorem cemBilinForm_apply (p q : CEMState Ω L) :
    cemBilinForm hΩ hb hσ z e p q =
      (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        σ x * ⟪TauCeti.W1p.gradient p.fst x, TauCeti.W1p.gradient q.fst x⟫_ℝ) +
        ∑ ℓ : Fin L, (z ℓ)⁻¹ *
          ∫ x in e ℓ,
            (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst x - p.snd.1 ℓ) *
              (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb q.fst x - q.snd.1 ℓ)
            ∂frontierMeasure Ω := by
  rw [cemBilinForm_eq_inner]
  congr 1
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ (E := WithLp 2 (ℝ × E))).coeFn_holder (r := 2)
        (hσ.toLp σ) (TauCeti.W1p.gradient p.fst),
      hσ.coeFn_toLp] with x hmul hσx
    change ⟪cemInteriorGradMulCLM hσ (TauCeti.W1p.gradient p.fst) x,
      TauCeti.W1p.gradient q.fst x⟫_ℝ = _
    unfold cemInteriorGradMulCLM
    rw [ContinuousLinearMap.holderL_apply_apply, hmul, hσx, ContinuousLinearMap.lsmul_apply,
      real_inner_smul_left]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ congrArg ((z ℓ)⁻¹ * ·) ?_
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [cemElectrodeGapCLM_coeFn_ae hΩ hb e ℓ p,
      cemElectrodeGapCLM_coeFn_ae hΩ hb e ℓ q] with x hp hq
    rw [real_inner_eq_mul, hp, hq]

/-- Untraced integral characterization of `cemBilinForm` on pairs `(p, q)`. -/
theorem cemBilinForm_def (p q : CEMState Ω L) :
    cemBilinForm hΩ hb hσ z e p q =
      (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        σ x * ⟪TauCeti.W1p.gradient p.fst x, TauCeti.W1p.gradient q.fst x⟫_ℝ) +
        ∑ ℓ : Fin L, (z ℓ)⁻¹ *
          ∫ x in e ℓ,
            (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst x - p.snd.1 ℓ) *
              (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb q.fst x - q.snd.1 ℓ)
            ∂frontierMeasure Ω :=
  cemBilinForm_apply hΩ hb hσ z e p q

/-- Diagonal energy formula for `cemBilinForm p p`. -/
theorem cemBilinForm_apply_self (p : CEMState Ω L) :
    cemBilinForm hΩ hb hσ z e p p =
      (∫ x in (Ω : Set (WithLp 2 (ℝ × E))), σ x * ‖TauCeti.W1p.gradient p.fst x‖ ^ 2) +
        ∑ ℓ : Fin L, (z ℓ)⁻¹ *
          ∫ x in e ℓ,
            (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.fst x -
              p.snd.1 ℓ) ^ 2 ∂frontierMeasure Ω := by
  rw [cemBilinForm_apply]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [real_inner_self_eq_norm_sq]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ congrArg ((z ℓ)⁻¹ * ·) ?_
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring

/-- **Symmetry of the CEM weak bilinear form**: `B_{\sigma, z}(p, q) = B_{\sigma, z}(q, p)`. -/
theorem cemBilinForm_symm (p q : CEMState Ω L) :
    cemBilinForm hΩ hb hσ z e p q = cemBilinForm hΩ hb hσ z e q p := by
  rw [cemBilinForm_apply, cemBilinForm_apply]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [real_inner_comm]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ congrArg ((z ℓ)⁻¹ * ·) ?_
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; ring

end BilinForm

/-! ### Coercivity, Continuous Weak Solution, and Resistance Operator -/

private theorem frontierTrace_const {Ω : Opens (WithLp 2 (ℝ × E))} {K : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith K)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    [IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))]
    [IsFiniteMeasure (frontierMeasure Ω)] (c : ℝ) :
    TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (TauCeti.W1p.const c) =
      Lp.const 2 (frontierMeasure Ω) c := by
  refine Lp.ext ?_
  have htr := TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ hb
    (f := fun _ ↦ c) continuousOn_const
    (by rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 _ c)
  exact htr.trans (Lp.coeFn_const 2 (frontierMeasure Ω) c).symm

private theorem grad_sq_mul_le_interior {Ω : Opens (WithLp 2 (ℝ × E))}
    {σ : WithLp 2 (ℝ × E) → ℝ}
    (hσ : MemLp σ ∞ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    {σ₁ : ℝ} (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σ₁ ≤ σ x)
    (u : TauCeti.W1p volume Ω 2) :
    σ₁ * ‖TauCeti.W1p.gradient u‖ ^ 2 ≤
      ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), σ x * ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  let ν := volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))
  have hint_g : Integrable (fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u))).mp
      (Lp.memLp (TauCeti.W1p.gradient u))
  have hfin : eLpNormEssSup σ ν ≠ ∞ := by
    rw [← eLpNorm_exponent_top hσ.aestronglyMeasurable]
    exact hσ.eLpNorm_lt_top.ne
  have hσ_ae_bdd : ∀ᵐ x ∂ν, ‖σ x‖ ≤ (eLpNormEssSup σ ν).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := σ) (μ := ν)] with x hx
    have h := ENNReal.toReal_mono hfin hx
    rwa [toReal_eNorm] at h
  have hint_σg : Integrable (fun x ↦ σ x * ‖TauCeti.W1p.gradient u x‖ ^ 2) ν := by
    refine (hint_g.const_mul (eLpNormEssSup σ ν).toReal).mono'
      (hσ.aestronglyMeasurable.mul hint_g.aestronglyMeasurable) ?_
    filter_upwards [hσ_ae_bdd] with x hx
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  calc
    σ₁ * ‖TauCeti.W1p.gradient u‖ ^ 2
      = ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), σ₁ * ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
        rw [integral_const_mul, TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    _ ≤ ∫ x in (Ω : Set (WithLp 2 (ℝ × E))), σ x * ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
        refine integral_mono_ae (hint_g.const_mul σ₁) hint_σg ?_
        filter_upwards [hσ_lb] with x hx
        exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

private lemma integrable_trace_sub_const_sq {Ω : Opens (WithLp 2 (ℝ × E))} {K : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith K)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    [IsFiniteMeasure (frontierMeasure Ω)]
    (u : TauCeti.W1p volume Ω 2) (c : ℝ) :
    Integrable
      (fun x ↦ (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x - c) ^ 2)
      (frontierMeasure Ω) := by
  let γu := TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u
  have hmem : MemLp (fun x ↦ γu x - c) 2 (frontierMeasure Ω) :=
    (Lp.memLp γu).sub (memLp_const c)
  exact ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem).congr
    (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])

private lemma electrode_const_sub_sq_le {Ω : Opens (WithLp 2 (ℝ × E))} {K : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith K)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    [IsFiniteMeasure (frontierMeasure Ω)]
    (s : Set (WithLp 2 (ℝ × E))) (c u_el : ℝ) (u : TauCeti.W1p volume Ω 2) :
    (frontierMeasure Ω).real s * (c - u_el) ^ 2 ≤
      2 * ‖TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u -
            Lp.const 2 (frontierMeasure Ω) c‖ ^ 2 +
        2 * ∫ x in s,
          (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x - u_el) ^ 2
          ∂frontierMeasure Ω := by
  let μ := frontierMeasure Ω
  let γu := TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u
  have hint_c : Integrable (fun x ↦ (γu x - c) ^ 2) μ :=
    integrable_trace_sub_const_sq hΩ hb u c
  have hint_u : Integrable (fun x ↦ (γu x - u_el) ^ 2) μ :=
    integrable_trace_sub_const_sq hΩ hb u u_el
  have hpt : ∀ x, (c - u_el) ^ 2 ≤ 2 * (γu x - c) ^ 2 + 2 * (γu x - u_el) ^ 2 := fun x ↦ by
    nlinarith [sq_nonneg ((γu x - c) + (γu x - u_el))]
  have hmono : ∫ _ in s, (c - u_el) ^ 2 ∂μ ≤
      ∫ x in s, (2 * (γu x - c) ^ 2 + 2 * (γu x - u_el) ^ 2) ∂μ :=
    integral_mono (integrable_const _)
      ((hint_c.integrableOn.const_mul 2).add (hint_u.integrableOn.const_mul 2)) hpt
  rw [setIntegral_const, smul_eq_mul,
    integral_add (hint_c.integrableOn.const_mul 2) (hint_u.integrableOn.const_mul 2),
    integral_const_mul, integral_const_mul] at hmono
  have hset_le : ∫ x in s, (γu x - c) ^ 2 ∂μ ≤ ∫ x, (γu x - c) ^ 2 ∂μ :=
    setIntegral_le_integral hint_c (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hint_norm : ∫ x, (γu x - c) ^ 2 ∂μ = ‖γu - Lp.const 2 μ c‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub γu (Lp.const 2 μ c), Lp.coeFn_const 2 μ c] with x hsub hcst
    rw [hsub, Pi.sub_apply, hcst, Function.const_apply, Real.norm_eq_abs, sq_abs]
  linarith

private lemma poincare_trace_sq_bounds {Ω : Opens (WithLp 2 (ℝ × E))} {K : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith K)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    [IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))]
    [IsFiniteMeasure (frontierMeasure Ω)]
    {C_P : ℝ} (hC_P0 : 0 ≤ C_P)
    (hPW : ∀ u : TauCeti.W1p volume Ω 2,
      eLpNorm (fun x ↦ TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (WithLp 2 (ℝ × E))), TauCeti.W1p.value u y) 2
        (volume.restrict Ω) ≤ ENNReal.ofReal C_P * ‖TauCeti.W1p.gradient u‖ₑ)
    (u : TauCeti.W1p volume Ω 2) :
    let u_bar := ⨍ y in (Ω : Set (WithLp 2 (ℝ × E))), TauCeti.W1p.value u y
    let γ := TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
    ‖γ u - Lp.const 2 (frontierMeasure Ω) u_bar‖ ^ 2 ≤
      ‖γ‖ ^ 2 * (C_P ^ 2 + 1) * ‖TauCeti.W1p.gradient u‖ ^ 2 ∧
    ‖TauCeti.W1p.value u‖ ^ 2 ≤
      2 * C_P ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 +
        2 * (‖Lp.constL (E := ℝ) 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) ℝ‖ ^ 2 + 1) *
          u_bar ^ 2 := by
  intro u_bar γ
  let Ωs : Set (WithLp 2 (ℝ × E)) := (Ω : Set (WithLp 2 (ℝ × E)))
  let cL := Lp.constL (E := ℝ) 2 (volume.restrict Ωs) ℝ
  let w : TauCeti.W1p volume Ω 2 := u - TauCeti.W1p.const u_bar
  have hvw : TauCeti.W1p.value w =
      TauCeti.W1p.value u - Lp.const 2 (volume.restrict Ωs) u_bar := by
    rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.value_const]
  have hgw : TauCeti.W1p.gradient w = TauCeti.W1p.gradient u := by
    rw [TauCeti.W1p.gradient_sub, TauCeti.W1p.gradient_const, sub_zero]
  have hPW_u : ‖TauCeti.W1p.value w‖ ≤ C_P * ‖TauCeti.W1p.gradient u‖ := by
    have henorm : ‖TauCeti.W1p.value w‖ₑ ≤ ENNReal.ofReal C_P * ‖TauCeti.W1p.gradient u‖ₑ := by
      rw [hvw, ← TauCeti.eLpNorm_sub_const_eq_enorm]; exact hPW u
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) henorm
    rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_P0, toReal_eNorm] at htr
  have hvw_sq : ‖TauCeti.W1p.value w‖ ^ 2 ≤ C_P ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    calc
      ‖TauCeti.W1p.value w‖ ^ 2 ≤ (C_P * ‖TauCeti.W1p.gradient u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hPW_u 2
      _ = C_P ^ 2 * ‖TauCeti.W1p.gradient u‖ ^ 2 := by ring
  have hw_sq : ‖w‖ ^ 2 ≤ (C_P ^ 2 + 1) * ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hgw]; linarith
  refine ⟨?_, ?_⟩
  · have hγw : γ w = γ u - Lp.const 2 (frontierMeasure Ω) u_bar := by
      rw [map_sub, frontierTrace_const]
    rw [← hγw]
    calc
      ‖γ w‖ ^ 2 ≤ (‖γ‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (γ.le_opNorm w) 2
      _ = ‖γ‖ ^ 2 * ‖w‖ ^ 2 := by ring
      _ ≤ ‖γ‖ ^ 2 * ((C_P ^ 2 + 1) * ‖TauCeti.W1p.gradient u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hw_sq (sq_nonneg _)
      _ = ‖γ‖ ^ 2 * (C_P ^ 2 + 1) * ‖TauCeti.W1p.gradient u‖ ^ 2 := by ring
  · have hv_eq : TauCeti.W1p.value u = TauCeti.W1p.value w + cL u_bar := by
      change TauCeti.W1p.value u = TauCeti.W1p.value w + Lp.const 2 (volume.restrict Ωs) u_bar
      rw [hvw, sub_add_cancel]
    have htri_u : ‖TauCeti.W1p.value u‖ ≤ ‖TauCeti.W1p.value w‖ + ‖cL‖ * ‖u_bar‖ := by
      rw [hv_eq]
      linarith [norm_add_le (TauCeti.W1p.value w) (cL u_bar), cL.le_opNorm u_bar]
    have hsq_u : ‖TauCeti.W1p.value u‖ ^ 2 ≤
        2 * ‖TauCeti.W1p.value w‖ ^ 2 + 2 * (‖cL‖ * ‖u_bar‖) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri_u 2
      nlinarith [sq_nonneg (‖TauCeti.W1p.value w‖ - ‖cL‖ * ‖u_bar‖)]
    have hbar_sq : (‖cL‖ * ‖u_bar‖) ^ 2 ≤ (‖cL‖ ^ 2 + 1) * u_bar ^ 2 := by
      rw [mul_pow, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg u_bar]
    linarith

private lemma cem_coercive_scalar_bound {L : ℕ}
    {C_P G_tr K_c m_min z_max σ₁ grad_sq val_sq u_bar U_sq T_dev B_int B_full p_sq : ℝ}
    {z el_int : Fin L → ℝ}
    (hG_tr : 0 ≤ G_tr) (hK_c : 1 ≤ 2 * K_c)
    (hm_min : 0 < m_min) (hz_max : 0 < z_max) (hσ₁ : 0 < σ₁)
    (hz : ∀ ℓ, 0 < z ℓ) (hel_nn : ∀ ℓ, 0 ≤ el_int ℓ)
    (htr_sq : T_dev ≤ G_tr * (C_P ^ 2 + 1) * grad_sq)
    (hu_val_sq : val_sq ≤ 2 * C_P ^ 2 * grad_sq + 2 * K_c * u_bar ^ 2)
    (hpyth_sum : m_min * (u_bar ^ 2 + U_sq) ≤
      ∑ ℓ : Fin L, (2 * T_dev + 2 * z_max * ((z ℓ)⁻¹ * el_int ℓ)))
    (hB_int_lb : σ₁ * grad_sq ≤ B_int)
    (hgrad_nn : 0 ≤ grad_sq) (hU_nn : 0 ≤ U_sq)
    (hp_decomp : p_sq = val_sq + grad_sq + U_sq)
    (hB_eq : B_full = B_int + ∑ ℓ : Fin L, (z ℓ)⁻¹ * el_int ℓ) :
    let K_tr : ℝ := 2 * (L : ℝ) * G_tr * (C_P ^ 2 + 1)
    let K_grad : ℝ := 2 * C_P ^ 2 + 1 + 2 * K_c * K_tr / m_min
    let K_bdry : ℝ := 2 * K_c * (2 * z_max) / m_min
    let M_inv : ℝ := K_grad / σ₁ + K_bdry + 1
    0 < M_inv ∧ p_sq ≤ M_inv * B_full := by
  intro K_tr K_grad K_bdry M_inv
  have h2Kc : 0 ≤ 2 * K_c := by linarith
  have hKc0 : 0 ≤ K_c := by linarith
  have hM_inv_pos : 0 < M_inv := by positivity
  refine ⟨hM_inv_pos, ?_⟩
  let B_bdry : ℝ := ∑ ℓ : Fin L, (z ℓ)⁻¹ * el_int ℓ
  have hB_bdry_nn : 0 ≤ B_bdry :=
    Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (inv_nonneg.mpr (hz ℓ).le) (hel_nn ℓ)
  have hsum_el : m_min * (u_bar ^ 2 + U_sq) ≤ K_tr * grad_sq + 2 * z_max * B_bdry := by
    have hsum_eq : (∑ ℓ : Fin L, (2 * T_dev + 2 * z_max * ((z ℓ)⁻¹ * el_int ℓ))) =
        2 * (L : ℝ) * T_dev + 2 * z_max * B_bdry := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]; ring
    have htr_mul : 2 * (L : ℝ) * T_dev ≤ K_tr * grad_sq := by
      dsimp only [K_tr]
      linarith [mul_le_mul_of_nonneg_left htr_sq (by positivity : 0 ≤ 2 * (L : ℝ))]
    linarith
  have pbar_bound : u_bar ^ 2 + U_sq ≤
      (K_tr / m_min) * grad_sq + (2 * z_max / m_min) * B_bdry := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hm_min]; linarith
  have hp_step2 : p_sq ≤ K_grad * grad_sq + K_bdry * B_bdry := by
    have hp_step1 : p_sq ≤ (2 * C_P ^ 2 + 1) * grad_sq + 2 * K_c * (u_bar ^ 2 + U_sq) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left pbar_bound h2Kc
    have heq_alg : (2 * C_P ^ 2 + 1) * grad_sq +
        2 * K_c * ((K_tr / m_min) * grad_sq + (2 * z_max / m_min) * B_bdry) =
        K_grad * grad_sq + K_bdry * B_bdry := by
      dsimp only [K_grad, K_bdry]; ring
    linarith
  have hgrad_le_B : grad_sq ≤ B_int / σ₁ := by
    rw [le_div_iff₀ hσ₁, mul_comm]; exact hB_int_lb
  have hB_int_nn : 0 ≤ B_int := le_trans (by positivity) hB_int_lb
  calc
    p_sq ≤ K_grad * (B_int / σ₁) + K_bdry * B_bdry := by
      linarith [mul_le_mul_of_nonneg_left hgrad_le_B (by positivity : 0 ≤ K_grad)]
    _ = (K_grad / σ₁) * B_int + K_bdry * B_bdry := by ring
    _ ≤ M_inv * (B_int + B_bdry) := by
      dsimp only [M_inv]
      have hKg : 0 ≤ K_grad / σ₁ := by positivity
      have hKb : 0 ≤ K_bdry := by positivity
      nlinarith
    _ = M_inv * B_full := by rw [hB_eq]

section CoerciveCEM

variable {Ω : Opens (WithLp 2 (ℝ × E))} {K : ℝ≥0} {L : ℕ}
  (hL : 0 < L)
  (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith K)
  (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
  (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
  {σ : WithLp 2 (ℝ × E) → ℝ}
  (hσ : MemLp σ ∞ (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
  {σ₁ : ℝ} (hσ₁ : 0 < σ₁)
  (hσ_lb : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))), σ₁ ≤ σ x)
  {z : Fin L → ℝ} (hz : ∀ ℓ, 0 < z ℓ)
  {e : Fin L → Set (WithLp 2 (ℝ × E))}
  (he_sub : ∀ ℓ, e ℓ ⊆ frontier (Ω : Set (WithLp 2 (ℝ × E))))
  (he_meas : ∀ ℓ, MeasurableSet (e ℓ))
  (he_pos : ∀ ℓ, 0 < μHE[Module.finrank ℝ E] (e ℓ))

include hL hconn hσ₁ hσ_lb hz he_sub he_meas he_pos in
/-- **Coercivity of the CEM weak bilinear form**: on a bounded preconnected Lipschitz domain `Ω`
with `0 < L` measurable boundary electrodes `e ℓ ⊆ frontier Ω` of positive surface measure,
uniformly positive conductivity `0 < σ₁ ≤ σ` a.e., and positive contact impedances `0 < z ℓ`,
`cemBilinForm` is coercive on `CEMState Ω L`. -/
theorem isCoercive_cemBilinForm : IsCoercive (cemBilinForm hΩ hb hσ z e) := by
  let Ωs : Set (WithLp 2 (ℝ × E)) := (Ω : Set (WithLp 2 (ℝ × E)))
  have hfinΩ : IsFiniteMeasure (volume.restrict Ωs) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  have hfinF : IsFiniteMeasure (frontierMeasure Ω) := isFiniteMeasure_frontierMeasure hΩ hb
  let ℓ₀ : Fin L := ⟨0, hL⟩
  have hFin_ne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨ℓ₀, Finset.mem_univ _⟩
  have hΩ_ne : Ωs.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have he0 : e ℓ₀ = ∅ := subset_empty_iff.mp ((he_sub ℓ₀).trans (by simp [Ωs, hemp]))
    exact (he_pos ℓ₀).ne' (by simp [he0])
  obtain ⟨C_P, hC_P0, hPW⟩ :=
    TauCeti.W1p.exists_eLpNorm_value_sub_setAverage_le_of_isLipschitzDomainWith
      (p := 2) hΩ hb hconn subset_rfl (Ω.isOpen.measure_pos volume hΩ_ne).ne'
  let m : Fin L → ℝ := fun ℓ ↦ (frontierMeasure Ω).real (e ℓ)
  have hm_pos : ∀ ℓ, 0 < m ℓ := fun ℓ ↦ by
    have heq : frontierMeasure Ω (e ℓ) = μHE[Module.finrank ℝ E] (e ℓ) := by
      rw [Measure.restrict_apply (he_meas ℓ), inter_eq_self_of_subset_left (he_sub ℓ)]
    exact ENNReal.toReal_pos (heq ▸ (he_pos ℓ).ne') (measure_ne_top (frontierMeasure Ω) (e ℓ))
  let m_min : ℝ := Finset.univ.inf' hFin_ne m
  have hm_min_pos : 0 < m_min := (Finset.lt_inf'_iff hFin_ne).mpr fun ℓ _ ↦ hm_pos ℓ
  have hm_min_le : ∀ ℓ, m_min ≤ m ℓ := fun ℓ ↦ Finset.inf'_le m (Finset.mem_univ ℓ)
  let z_max : ℝ := Finset.univ.sup' hFin_ne z
  have hz_max_pos : 0 < z_max := lt_of_lt_of_le (hz ℓ₀) (Finset.le_sup' z (Finset.mem_univ ℓ₀))
  have hz_le_max : ∀ ℓ, z ℓ ≤ z_max := fun ℓ ↦ Finset.le_sup' z (Finset.mem_univ ℓ)
  let γ := TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  let K_c : ℝ := ‖Lp.constL (E := ℝ) 2 (volume.restrict Ωs) ℝ‖ ^ 2 + 1
  let K_tr : ℝ := 2 * (L : ℝ) * ‖γ‖ ^ 2 * (C_P ^ 2 + 1)
  let K_grad : ℝ := 2 * C_P ^ 2 + 1 + 2 * K_c * K_tr / m_min
  let K_bdry : ℝ := 2 * K_c * (2 * z_max) / m_min
  let M_inv : ℝ := K_grad / σ₁ + K_bdry + 1
  have hM_inv_pos : 0 < M_inv := by positivity
  refine ⟨M_inv⁻¹, inv_pos.mpr hM_inv_pos, fun p ↦ ?_⟩
  let u := p.fst; let U := p.snd
  let u_bar : ℝ := ⨍ y in Ωs, TauCeti.W1p.value u y
  obtain ⟨htr_sq, hu_val_sq⟩ := poincare_trace_sq_bounds hΩ hb hC_P0 hPW u
  let el_int : Fin L → ℝ := fun ℓ ↦ ∫ x in e ℓ, (γ u x - U.1 ℓ) ^ 2 ∂frontierMeasure Ω
  have hel_nn : ∀ ℓ, 0 ≤ el_int ℓ := fun ℓ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hpyth_sum : m_min * (u_bar ^ 2 + ‖U‖ ^ 2) ≤
      ∑ ℓ : Fin L,
        (2 * ‖γ u - Lp.const 2 (frontierMeasure Ω) u_bar‖ ^ 2 +
          2 * z_max * ((z ℓ)⁻¹ * el_int ℓ)) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
    have hpyth : m_min * (u_bar ^ 2 + ‖U‖ ^ 2) ≤ ∑ ℓ : Fin L, m ℓ * (u_bar - U.1 ℓ) ^ 2 := by
      calc
        m_min * (u_bar ^ 2 + ‖U‖ ^ 2)
          ≤ m_min * ((L : ℝ) * u_bar ^ 2 + ‖U‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u_bar]) hm_min_pos.le
        _ = ∑ ℓ : Fin L, m_min * (u_bar - U.1 ℓ) ^ 2 := by
            rw [← sum_sub_sq_eq_of_zeroSumSpace, Finset.mul_sum]
        _ ≤ ∑ ℓ : Fin L, m ℓ * (u_bar - U.1 ℓ) ^ 2 :=
            Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right (hm_min_le ℓ) (sq_nonneg _)
    refine hpyth.trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    have hel := electrode_const_sub_sq_le hΩ hb (e ℓ) u_bar (U.1 ℓ) u
    have hz_inv : 1 ≤ z_max * (z ℓ)⁻¹ :=
      (le_mul_inv_iff₀ (hz ℓ)).mpr (by simpa using hz_le_max ℓ)
    have hgap_le : el_int ℓ ≤ z_max * ((z ℓ)⁻¹ * el_int ℓ) := by
      have hmul := mul_le_mul_of_nonneg_right hz_inv (hel_nn ℓ)
      linarith
    linarith
  have hKc_ge : 1 ≤ 2 * K_c := by
    dsimp only [K_c]
    nlinarith [sq_nonneg ‖Lp.constL (E := ℝ) 2 (volume.restrict Ωs) ℝ‖]
  have hp_decomp : ‖p‖ ^ 2 =
      ‖TauCeti.W1p.value u‖ ^ 2 + ‖TauCeti.W1p.gradient u‖ ^ 2 + ‖U‖ ^ 2 := by
    rw [cemState_norm_sq, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  have hp_sq := (cem_coercive_scalar_bound (sq_nonneg ‖γ‖) hKc_ge
    hm_min_pos hz_max_pos hσ₁ hz hel_nn htr_sq hu_val_sq
    hpyth_sum (grad_sq_mul_le_interior hσ hσ_lb u) (sq_nonneg _) (sq_nonneg _) hp_decomp
    (cemBilinForm_apply_self hΩ hb hσ z e p)).2
  rw [mul_assoc, inv_mul_le_iff₀ hM_inv_pos, ← sq]
  exact hp_sq

include hL hconn hσ₁ hσ_lb hz he_sub he_meas he_pos in
/-- **Existence and uniqueness of the weak CEM forward solution**: for every admissible current
pattern `I ∈ zeroSumSpace L`, there exists a unique state `p = (u, U) ∈ CEMState Ω L` satisfying
`cemBilinForm hΩ hb hσ z e p q = cemCurrentFunctional I q` for all `q ∈ CEMState Ω L`. -/
theorem existsUnique_cemWeakSol (I : zeroSumSpace L) :
    ∃! p : CEMState Ω L, ∀ q : CEMState Ω L,
      cemBilinForm hΩ hb hσ z e p q = cemCurrentFunctional I q :=
  (isCoercive_cemBilinForm hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas
    he_pos).existsUnique_forall_eq (cemCurrentFunctional I)

/-- The continuous linear CEM weak solution operator `zeroSumSpace L →L[ℝ] CEMState Ω L` mapping an
admissible boundary current `I` to its unique weak state `(u, U)`. -/
def cemWeakSolOp : zeroSumSpace L →L[ℝ] CEMState Ω L :=
  (isCoercive_cemBilinForm hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas
    he_pos).solutionOfFunctional.comp (cemCurrentFunctionalCLM Ω L)

/-- Unfolding of `cemWeakSolOp` via `IsCoercive.solutionOfFunctional`. -/
theorem cemWeakSolOp_def (I : zeroSumSpace L) :
    cemWeakSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos I =
      (isCoercive_cemBilinForm hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas
        he_pos).solutionOfFunctional (cemCurrentFunctional I) := by
  simp [cemWeakSolOp, cemCurrentFunctionalCLM_apply]

/-- Defining variational identity for `cemWeakSolOp`. -/
theorem cemBilinForm_cemWeakSolOp_eq (I : zeroSumSpace L) (q : CEMState Ω L) :
    cemBilinForm hΩ hb hσ z e
        (cemWeakSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos I) q =
      cemCurrentFunctional I q := by
  rw [cemWeakSolOp_def]
  exact IsCoercive.apply_solutionOfFunctional_eq _ _ _

/-- The continuous linear current-to-voltage resistance operator
`zeroSumSpace L →L[ℝ] zeroSumSpace L` mapping an admissible current `I` to the electrode voltage
vector `U` of the weak CEM solution `(u, U)`. -/
def cemResistanceOp : zeroSumSpace L →L[ℝ] zeroSumSpace L :=
  (WithLp.sndL 2 ℝ (TauCeti.W1p volume Ω 2) (zeroSumSpace L)).comp
    (cemWeakSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos)

/-- Unfolding of `cemResistanceOp` as the electrode-voltage component of `cemWeakSolOp`. -/
theorem cemResistanceOp_def :
    cemResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos =
      (WithLp.sndL 2 ℝ (TauCeti.W1p volume Ω 2) (zeroSumSpace L)).comp
        (cemWeakSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos) := by
  rfl

/-- Evaluation of `cemResistanceOp` at a current `I`. -/
@[simp, grind =]
theorem cemResistanceOp_apply (I : zeroSumSpace L) :
    cemResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos I =
      (cemWeakSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos I).snd := by
  rfl

/-- **Symmetry (reciprocity) of the continuous CEM resistance operator**:
`⟪cemResistanceOp I, J⟫_ℝ = ⟪I, cemResistanceOp J⟫_ℝ`. -/
theorem cemResistanceOp_symm (I J : zeroSumSpace L) :
    ⟪cemResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos I, J⟫_ℝ =
      ⟪I, cemResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos J⟫_ℝ := by
  rw [cemResistanceOp_apply, cemResistanceOp_apply]
  set p_I := cemWeakSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos I
  set p_J := cemWeakSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos J
  have h1 : cemBilinForm hΩ hb hσ z e p_I p_J = ⟪I, p_J.snd⟫_ℝ :=
    cemBilinForm_cemWeakSolOp_eq hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos I p_J
  have h2 : cemBilinForm hΩ hb hσ z e p_J p_I = ⟪J, p_I.snd⟫_ℝ :=
    cemBilinForm_cemWeakSolOp_eq hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos J p_I
  rw [real_inner_comm J p_I.snd, ← h2, cemBilinForm_symm hΩ hb hσ z e p_J p_I, h1]

/-- **Strict positivity of power dissipation for the continuous CEM resistance operator**:
for every nonzero admissible current `I ≠ 0`, `0 < ⟪cemResistanceOp I, I⟫_ℝ`. -/
theorem cemResistanceOp_inner_pos {I : zeroSumSpace L} (hI : I ≠ 0) :
    0 < ⟪cemResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos I, I⟫_ℝ := by
  obtain ⟨C, hC, hle⟩ := isCoercive_cemBilinForm hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas
    he_pos
  set p_I := cemWeakSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos I
  have hp_ne : p_I ≠ 0 := by
    intro hp0
    let q : CEMState Ω L := WithLp.toLp 2 (0, I)
    have hvar :=
      cemBilinForm_cemWeakSolOp_eq hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos I q
    change cemBilinForm hΩ hb hσ z e p_I q = ⟪I, I⟫_ℝ at hvar
    rw [hp0, map_zero, zero_apply] at hvar
    exact hI (inner_self_eq_zero.mp hvar.symm)
  have hvar_self : cemBilinForm hΩ hb hσ z e p_I p_I = ⟪p_I.snd, I⟫_ℝ := by
    rw [real_inner_comm]
    exact cemBilinForm_cemWeakSolOp_eq hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos I p_I
  have hp_pos : 0 < ‖p_I‖ := norm_pos_iff.mpr hp_ne
  rw [cemResistanceOp_apply, ← hvar_self]
  exact lt_of_lt_of_le (by positivity) (hle p_I)

/-! ### 3. Galerkin Finite Element Discretization and Discrete Resistance Matrix -/

section GalerkinCEM

variable (V_h : Submodule ℝ (TauCeti.W1p volume Ω 2)) [CompleteSpace V_h]

include hL hconn hσ₁ hσ_lb hz he_sub he_meas he_pos in
/-- **Existence and uniqueness of the discrete Galerkin CEM solution** in
`cemGalerkinSubspace L V_h`. -/
theorem existsUnique_cemGalerkinSol (I : zeroSumSpace L) :
    ∃! p_h : CEMState Ω L, p_h ∈ cemGalerkinSubspace L V_h ∧
      ∀ q ∈ cemGalerkinSubspace L V_h,
        cemBilinForm hΩ hb hσ z e p_h q = cemCurrentFunctional I q :=
  (isCoercive_cemBilinForm hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas
    he_pos).existsUnique_mem_forall_eq (cemGalerkinSubspace L V_h) (cemCurrentFunctional I)

/-- The continuous linear discrete Galerkin CEM solution operator
`zeroSumSpace L →L[ℝ] cemGalerkinSubspace L V_h` obtained via `IsCoercive.restrictSubmodule` and
`IsCoercive.galerkinSolution`. -/
def cemGalerkinSolOp : zeroSumSpace L →L[ℝ] cemGalerkinSubspace L V_h :=
  ((isCoercive_cemBilinForm hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas
    he_pos).galerkinSolution (cemGalerkinSubspace L V_h)).comp (cemCurrentFunctionalCLM Ω L)

/-- Unfolding of `cemGalerkinSolOp` via `IsCoercive.galerkinSolution`. -/
theorem cemGalerkinSolOp_def (I : zeroSumSpace L) :
    cemGalerkinSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h I =
      (isCoercive_cemBilinForm hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas
        he_pos).galerkinSolution (cemGalerkinSubspace L V_h) (cemCurrentFunctional I) := by
  simp [cemGalerkinSolOp, cemCurrentFunctionalCLM_apply]

/-- Discrete variational equation satisfied by `cemGalerkinSolOp`. -/
theorem cemBilinForm_cemGalerkinSolOp_eq (I : zeroSumSpace L)
    {q : CEMState Ω L} (hq : q ∈ cemGalerkinSubspace L V_h) :
    cemBilinForm hΩ hb hσ z e
        (cemGalerkinSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h I :
          CEMState Ω L) q =
      cemCurrentFunctional I q := by
  rw [cemGalerkinSolOp_def]
  exact IsCoercive.apply_galerkinSolution_eq _ _ _ hq

/-- **Symmetric Céa quasi-optimality error bound for the CEM Galerkin approximation**: if
`cemBilinForm` has coercivity constant `α > 0`, then for every finite element trial function
`v_h ∈ V_h`, the combined potential-and-voltage error is bounded solely by the `W^{1,2}(Ω)`
approximation error `√(‖cemBilinForm‖ / α) * ‖u - v_h‖`. -/
theorem cemGalerkin_cea_bound {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ p : CEMState Ω L, α * ‖p‖ ^ 2 ≤ cemBilinForm hΩ hb hσ z e p p)
    (I : zeroSumSpace L) {v_h : TauCeti.W1p volume Ω 2} (hv_h : v_h ∈ V_h) :
    ‖cemWeakSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos I -
        (cemGalerkinSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h I :
          CEMState Ω L)‖ ≤
      Real.sqrt (‖cemBilinForm hΩ hb hσ z e‖ / α) *
        ‖(cemWeakSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos I).fst - v_h‖ := by
  let hB := isCoercive_cemBilinForm hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos
  let p_ex := cemWeakSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos I
  let w : CEMState Ω L := WithLp.toLp 2 (v_h, p_ex.snd)
  have hw : w ∈ cemGalerkinSubspace L V_h := hv_h
  have hgal_eq :
      (cemGalerkinSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h I :
        CEMState Ω L) =
        hB.galerkinProjector (cemGalerkinSubspace L V_h) p_ex := by
    rw [cemGalerkinSolOp_def, hB.coe_galerkinSolution_eq_galerkinProjector]
    exact congrArg (hB.galerkinProjector (cemGalerkinSubspace L V_h))
      (cemWeakSolOp_def hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos I).symm
  refine le_of_eq_of_le (congrArg (fun x ↦ ‖p_ex - x‖) hgal_eq) ?_
  refine (hB.norm_sub_galerkinProjector_le_sqrt (cemGalerkinSubspace L V_h)
    (cemBilinForm_symm hΩ hb hσ z e) hα hcoer p_ex hw).trans_eq ?_
  exact congrArg (Real.sqrt (‖cemBilinForm hΩ hb hσ z e‖ / α) * ·)
    (norm_sub_toLp_snd p_ex v_h)

/-- The discrete Galerkin current-to-voltage resistance operator
`zeroSumSpace L →L[ℝ] zeroSumSpace L` mapping an admissible current `I` to the discrete electrode
voltage `U_h` of `(u_h, U_h) = cemGalerkinSolOp ... V_h I`. -/
def cemGalerkinResistanceOp : zeroSumSpace L →L[ℝ] zeroSumSpace L :=
  (WithLp.sndL 2 ℝ (TauCeti.W1p volume Ω 2) (zeroSumSpace L)).comp
    ((cemGalerkinSubspace L V_h).subtypeL.comp
      (cemGalerkinSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h))

/-- Unfolding of `cemGalerkinResistanceOp` via `cemGalerkinSolOp`. -/
theorem cemGalerkinResistanceOp_def :
    cemGalerkinResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h =
      (WithLp.sndL 2 ℝ (TauCeti.W1p volume Ω 2) (zeroSumSpace L)).comp
        ((cemGalerkinSubspace L V_h).subtypeL.comp
          (cemGalerkinSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h)) := by
  rfl

/-- Evaluation of `cemGalerkinResistanceOp` at a current `I`. -/
@[simp, grind =]
theorem cemGalerkinResistanceOp_apply (I : zeroSumSpace L) :
    cemGalerkinResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h I =
      (cemGalerkinSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h I :
        CEMState Ω L).snd := by
  rfl

/-- **Symmetry of the discrete Galerkin CEM resistance operator**:
`⟪cemGalerkinResistanceOp I, J⟫_ℝ = ⟪I, cemGalerkinResistanceOp J⟫_ℝ`. -/
theorem cemGalerkinResistanceOp_symm (I J : zeroSumSpace L) :
    ⟪cemGalerkinResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h I, J⟫_ℝ =
      ⟪I,
        cemGalerkinResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h J⟫_ℝ := by
  rw [cemGalerkinResistanceOp_apply, cemGalerkinResistanceOp_apply]
  set p_I := cemGalerkinSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h I
  set p_J := cemGalerkinSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h J
  have h1 : cemBilinForm hΩ hb hσ z e (p_I : CEMState Ω L) (p_J : CEMState Ω L) =
      ⟪I, (p_J : CEMState Ω L).snd⟫_ℝ :=
    cemBilinForm_cemGalerkinSolOp_eq hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h I
      p_J.2
  have h2 : cemBilinForm hΩ hb hσ z e (p_J : CEMState Ω L) (p_I : CEMState Ω L) =
      ⟪J, (p_I : CEMState Ω L).snd⟫_ℝ :=
    cemBilinForm_cemGalerkinSolOp_eq hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h J
      p_I.2
  exact (real_inner_comm J (p_I : CEMState Ω L).snd).trans
    (h2.symm.trans ((cemBilinForm_symm hΩ hb hσ z e (p_J : CEMState Ω L)
      (p_I : CEMState Ω L)).trans h1))

/-- **Strict positivity of the discrete Galerkin CEM resistance operator** on nonzero admissible
currents `I ≠ 0`. -/
theorem cemGalerkinResistanceOp_inner_pos {I : zeroSumSpace L} (hI : I ≠ 0) :
    0 < ⟪cemGalerkinResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h I,
          I⟫_ℝ := by
  obtain ⟨C, hC, hle⟩ := isCoercive_cemBilinForm hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas
    he_pos
  set p_I := cemGalerkinSolOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h I
  have hp_ne : (p_I : CEMState Ω L) ≠ 0 := by
    intro hp0
    let q : CEMState Ω L := WithLp.toLp 2 (0, I)
    have hq : q ∈ cemGalerkinSubspace L V_h := V_h.zero_mem
    have hvar :=
      cemBilinForm_cemGalerkinSolOp_eq hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h I
        hq
    change cemBilinForm hΩ hb hσ z e (p_I : CEMState Ω L) q = ⟪I, I⟫_ℝ at hvar
    rw [hp0, map_zero, zero_apply] at hvar
    exact hI (inner_self_eq_zero.mp hvar.symm)
  have hvar_self :
      cemBilinForm hΩ hb hσ z e (p_I : CEMState Ω L) (p_I : CEMState Ω L) =
        ⟪(p_I : CEMState Ω L).snd, I⟫_ℝ := by
    rw [real_inner_comm]
    exact cemBilinForm_cemGalerkinSolOp_eq hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos
      V_h I p_I.2
  have hp_pos : 0 < ‖(p_I : CEMState Ω L)‖ := norm_pos_iff.mpr hp_ne
  rw [cemGalerkinResistanceOp_apply, ← hvar_self]
  exact lt_of_lt_of_le (by positivity) (hle p_I)

/-- Nonnegativity of `⟪cemGalerkinResistanceOp I, I⟫_ℝ` for all `I : zeroSumSpace L`. -/
theorem cemGalerkinResistanceOp_inner_nonneg (I : zeroSumSpace L) :
    0 ≤ ⟪cemGalerkinResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h I,
          I⟫_ℝ := by
  by_cases hI : I = 0
  · subst hI; simp
  · exact (cemGalerkinResistanceOp_inner_pos hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos
      V_h hI).le

private def cemResistanceExtCLM :
    EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin L) :=
  (zeroSumSpace L).subtypeL.comp
    ((cemGalerkinResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h).comp
      (zeroSumProjCLM L))

private lemma inner_cemResistanceExtCLM_eq (x y : EuclideanSpace ℝ (Fin L)) :
    ⟪cemResistanceExtCLM hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h x, y⟫_ℝ =
      ⟪cemGalerkinResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h
          (zeroSumProjCLM L x),
        zeroSumProjCLM L y⟫_ℝ :=
  inner_coe_zeroSum_eq_inner_proj _ y

/-- The $L \times L$ discrete CEM resistance matrix
$\mathsf{R}_{\sigma, z} \in \mathbb{R}^{L \times L}$, obtained by extending
`cemGalerkinResistanceOp` by zero on the orthogonal complement $\mathbb{R} \cdot \mathbf{1}$ of
`zeroSumSpace L` via `Submodule.starProjection`. -/
def cemResistanceMatrix : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.toEuclideanLin.symm
    (cemResistanceExtCLM hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h).toLinearMap

/-- Characterization of `cemResistanceMatrix.toEuclideanLin` on `EuclideanSpace ℝ (Fin L)`. -/
theorem toEuclideanLin_cemResistanceMatrix (x : EuclideanSpace ℝ (Fin L)) :
    (cemResistanceMatrix hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos
        V_h).toEuclideanLin x =
      ((cemGalerkinResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h
        ((zeroSumSpace L).starProjection.codRestrict (zeroSumSpace L)
          (zeroSumSpace L).starProjection_apply_mem x)) : EuclideanSpace ℝ (Fin L)) := by
  unfold cemResistanceMatrix
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Unfolding of `cemResistanceMatrix` via its action on `Fin L → ℝ`. -/
theorem cemResistanceMatrix_def (v : Fin L → ℝ) :
    cemResistanceMatrix hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h *ᵥ v =
      ((cemGalerkinResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h
        ((zeroSumSpace L).starProjection.codRestrict (zeroSumSpace L)
          (zeroSumSpace L).starProjection_apply_mem (WithLp.toLp 2 v))) :
          EuclideanSpace ℝ (Fin L)).ofLp := by
  have h := congrArg WithLp.ofLp
    (toEuclideanLin_cemResistanceMatrix hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h
      (WithLp.toLp 2 v))
  rwa [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_toLp] at h

/-- **Discrete CEM forward equation $U = \mathsf{R}_{\sigma, z} I$**: for every admissible current
`I : zeroSumSpace L`, matrix-vector multiplication by `cemResistanceMatrix` reproduces the discrete
Galerkin electrode voltage `(cemGalerkinResistanceOp ... V_h I).1`. -/
@[simp, grind =]
theorem cemResistanceMatrix_mulVec_eq (I : zeroSumSpace L) :
    cemResistanceMatrix hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h *ᵥ I.1.ofLp =
      (cemGalerkinResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h
        I).1.ofLp := by
  rw [cemResistanceMatrix_def, WithLp.toLp_ofLp]
  exact congrArg (fun J : zeroSumSpace L ↦ J.1.ofLp) (congrArg
    (cemGalerkinResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h)
    (zeroSumProjCLM_of_mem I))

private lemma isSymmetric_toEuclideanLin_cemResistanceMatrix :
    (cemResistanceMatrix hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos
      V_h).toEuclideanLin.IsSymmetric := by
  unfold cemResistanceMatrix
  rw [LinearEquiv.apply_symm_apply]
  intro x y
  change ⟪cemResistanceExtCLM hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h x, y⟫_ℝ =
    ⟪x, cemResistanceExtCLM hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h y⟫_ℝ
  rw [inner_cemResistanceExtCLM_eq hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h x y,
    real_inner_comm _ x,
    inner_cemResistanceExtCLM_eq hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h y x,
    cemGalerkinResistanceOp_symm, real_inner_comm]

/-- **Positive semidefiniteness of the $L \times L$ discrete resistance matrix**:
`(cemResistanceMatrix ...).PosSemidef`. -/
theorem posSemidef_cemResistanceMatrix :
    (cemResistanceMatrix hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos
      V_h).PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff]
  refine ⟨isSymmetric_toEuclideanLin_cemResistanceMatrix hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub
    he_meas he_pos V_h, fun x ↦ ?_⟩
  unfold cemResistanceMatrix
  rw [LinearEquiv.apply_symm_apply]
  change 0 ≤ ⟪cemResistanceExtCLM hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h x, x⟫_ℝ
  rw [inner_cemResistanceExtCLM_eq]
  exact cemGalerkinResistanceOp_inner_nonneg hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos
    V_h (zeroSumProjCLM L x)

/-- **Symmetry of the $L \times L$ discrete resistance matrix**:
`(cemResistanceMatrix ...).IsSymm`. -/
theorem isSymm_cemResistanceMatrix :
    (cemResistanceMatrix hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h).IsSymm := by
  have hH := (posSemidef_cemResistanceMatrix hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas
    he_pos V_h).isHermitian
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using hH

/-- **Strict positivity of `cemResistanceMatrix` on nonzero admissible currents**:
for every `I ∈ zeroSumSpace L` with `I ≠ 0`, `0 < I.1 ⬝ᵥ (cemResistanceMatrix ... *ᵥ I.1)`. -/
theorem cemResistanceMatrix_dotProduct_mulVec_pos {I : zeroSumSpace L} (hI : I ≠ 0) :
    0 < I.1.ofLp ⬝ᵥ
      (cemResistanceMatrix hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h *ᵥ
        I.1.ofLp) := by
  rw [cemResistanceMatrix_mulVec_eq]
  have hinner := cemGalerkinResistanceOp_inner_pos hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas
    he_pos V_h hI
  rwa [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hinner

/-- **Zero-sum range of `cemResistanceMatrix`**: for every vector `v : Fin L → ℝ`, the entries of
`cemResistanceMatrix ... *ᵥ v` sum to zero. -/
@[simp, grind =]
theorem sum_cemResistanceMatrix_mulVec_eq_zero (v : Fin L → ℝ) :
    ∑ ℓ : Fin L,
      (cemResistanceMatrix hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h *ᵥ v) ℓ =
      0 := by
  rw [cemResistanceMatrix_def]
  exact sum_coe_zeroSumSpace _

/-- The noisy discrete EIT boundary voltage observation `U^j = R_{σ, z} I^j + ε^j` for a family of
`m` current injection patterns `I_pat : Fin m → Fin L → ℝ` and additive measurement noise
realizations `ε : Fin m → Fin L → ℝ`. -/
def cemNoisyVoltageObs {m : ℕ} (I_pat ε : Fin m → Fin L → ℝ) (j : Fin m) : Fin L → ℝ :=
  cemResistanceMatrix hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h *ᵥ I_pat j + ε j

/-- Unfolding of `cemNoisyVoltageObs`. -/
theorem cemNoisyVoltageObs_def {m : ℕ} (I_pat ε : Fin m → Fin L → ℝ) (j : Fin m) :
    cemNoisyVoltageObs hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h I_pat ε j =
      cemResistanceMatrix hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h *ᵥ I_pat j +
        ε j := by
  rfl

/-- At zero measurement noise `ε = 0`, `cemNoisyVoltageObs` reduces to `R_{σ, z} *ᵥ I_pat j`. -/
@[simp, grind =]
theorem cemNoisyVoltageObs_zero_noise {m : ℕ} (I_pat : Fin m → Fin L → ℝ) (j : Fin m) :
    cemNoisyVoltageObs hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h I_pat 0 j =
      cemResistanceMatrix hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h *ᵥ I_pat j := by
  simp [cemNoisyVoltageObs_def]

/-- For `0 < L`, there exists a basis `I_basis` of `L - 1` linearly independent zero-sum current
patterns in `zeroSumSpace L` whose noiseless observations reproduce `cemGalerkinResistanceOp`. -/
theorem exists_basis_cemNoisyVoltageObs :
    ∃ I_basis : Module.Basis (Fin (L - 1)) ℝ (zeroSumSpace L),
      LinearIndependent ℝ (fun j : Fin (L - 1) ↦ (I_basis j).1.ofLp) ∧
      ∀ j : Fin (L - 1),
        cemNoisyVoltageObs hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h
            (fun k ↦ (I_basis k).1.ofLp) 0 j =
          (cemGalerkinResistanceOp hL hΩ hb hconn hσ hσ₁ hσ_lb hz he_sub he_meas he_pos V_h
            (I_basis j)).1.ofLp := by
  obtain ⟨B⟩ := exists_basis_zeroSumSpace hL
  refine ⟨B, linearIndependent_ofLp_zeroSumSpace B, fun j ↦ ?_⟩
  rw [cemNoisyVoltageObs_zero_noise, cemResistanceMatrix_mulVec_eq]

end GalerkinCEM

end CoerciveCEM

end AmbientDomain

/-! ### 4. Concrete Non-Vacuity Witness on the Planar Unit Disc -/

section UnitDiscWitness

/-- Two non-overlapping open semicircular-arc electrodes on the unit circle
`sphere 0 1 = frontier TauCeti.unitDisc`: the upper arc `{x ∈ S¹ | 0 < x.fst}` and the lower arc
`{x ∈ S¹ | x.fst < 0}`. -/
def unitDiscElectrodes (ℓ : Fin 2) : Set (WithLp 2 (ℝ × ℝ)) :=
  if ℓ = 0 then {x | x ∈ sphere (0 : WithLp 2 (ℝ × ℝ)) 1 ∧ 0 < x.fst}
  else {x | x ∈ sphere (0 : WithLp 2 (ℝ × ℝ)) 1 ∧ x.fst < 0}

/-- Definitional formula for `unitDiscElectrodes`. -/
theorem unitDiscElectrodes_def (ℓ : Fin 2) :
    unitDiscElectrodes ℓ =
      if ℓ = 0 then {x | x ∈ sphere (0 : WithLp 2 (ℝ × ℝ)) 1 ∧ 0 < x.fst}
      else {x | x ∈ sphere (0 : WithLp 2 (ℝ × ℝ)) 1 ∧ x.fst < 0} := by
  rfl

/-- Each electrode in `unitDiscElectrodes` lies in `frontier TauCeti.unitDisc`. -/
theorem unitDiscElectrodes_subset_frontier (ℓ : Fin 2) :
    unitDiscElectrodes ℓ ⊆ frontier (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))) := by
  rw [TauCeti.frontier_unitDisc, unitDiscElectrodes_def]
  split_ifs <;> exact fun _ hx ↦ hx.1

/-- Each electrode in `unitDiscElectrodes` is Borel measurable. -/
theorem measurableSet_unitDiscElectrodes (ℓ : Fin 2) :
    MeasurableSet (unitDiscElectrodes ℓ) := by
  rw [unitDiscElectrodes_def]
  split_ifs
  · exact isClosed_sphere.measurableSet.inter
      (isOpen_lt continuous_const (WithLp.continuous_fst 2 ℝ ℝ)).measurableSet
  · exact isClosed_sphere.measurableSet.inter
      (isOpen_lt (WithLp.continuous_fst 2 ℝ ℝ) continuous_const).measurableSet

/-- The two unit-circle electrodes `unitDiscElectrodes 0` and `unitDiscElectrodes 1` are
disjoint. -/
theorem disjoint_unitDiscElectrodes :
    Disjoint (unitDiscElectrodes 0) (unitDiscElectrodes 1) := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  simp only [unitDiscElectrodes_def, ↓reduceIte, Fin.one_eq_zero_iff, mem_ofPred_eq] at hx0 hx1
  linarith [hx0.2, hx1.2]

/-- Each electrode in `unitDiscElectrodes` has strictly positive and finite `1`-dimensional
Euclidean Hausdorff (arc-length) measure `0 < μHE[1] (unitDiscElectrodes ℓ) < ∞`. -/
theorem unitDiscElectrodes_measure_pos_and_lt_top (ℓ : Fin 2) :
    0 < μHE[1] (unitDiscElectrodes ℓ) ∧ μHE[1] (unitDiscElectrodes ℓ) < ∞ := by
  have hfin : μHE[1] (unitDiscElectrodes ℓ) < ∞ := by
    have hfront := euclideanHausdorffMeasure_frontier_lt_top
      (TauCeti.isLipschitzDomainWith_unitDisc one_pos) TauCeti.isBounded_unitDisc
    rw [Module.finrank_self] at hfront
    exact (measure_mono (unitDiscElectrodes_subset_frontier ℓ)).trans_lt hfront
  refine ⟨?_, hfin⟩
  let s : Set ℝ := Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)
  have hs_pos : 0 < volume s := by rw [Real.volume_Ioo]; norm_num
  fin_cases ℓ
  · let φ_pos : ℝ → ℝ := fun y ↦ Real.sqrt (1 - y ^ 2)
    have himg : TauCeti.normalGraphEmbedding φ_pos '' s ⊆ unitDiscElectrodes 0 := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_Ioo] at hy
      have hsub_pos : 0 < 1 - y ^ 2 := by nlinarith
      simp only [unitDiscElectrodes_def, ↓reduceIte, mem_ofPred_eq, mem_sphere_zero_iff_norm,
        TauCeti.normalGraphEmbedding_fst]
      refine ⟨?_, Real.sqrt_pos.mpr hsub_pos⟩
      have hnsq : ‖TauCeti.normalGraphEmbedding φ_pos y‖ ^ 2 = 1 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, TauCeti.normalGraphEmbedding_fst,
          TauCeti.normalGraphEmbedding_snd, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt hsub_pos.le, Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [norm_nonneg (TauCeti.normalGraphEmbedding φ_pos y)]
    have hle := TauCeti.volume_le_euclideanHausdorffMeasure_normalGraphEmbedding_image φ_pos s
    rw [Module.finrank_self] at hle
    exact hs_pos.trans_le (hle.trans (measure_mono himg))
  · let φ_neg : ℝ → ℝ := fun y ↦ -Real.sqrt (1 - y ^ 2)
    have himg : TauCeti.normalGraphEmbedding φ_neg '' s ⊆ unitDiscElectrodes 1 := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_Ioo] at hy
      have hsub_pos : 0 < 1 - y ^ 2 := by nlinarith
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [unitDiscElectrodes_def, h10, ↓reduceIte, mem_ofPred_eq, mem_sphere_zero_iff_norm,
        TauCeti.normalGraphEmbedding_fst]
      refine ⟨?_, neg_lt_zero.mpr (Real.sqrt_pos.mpr hsub_pos)⟩
      have hnsq : ‖TauCeti.normalGraphEmbedding φ_neg y‖ ^ 2 = 1 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, TauCeti.normalGraphEmbedding_fst,
          TauCeti.normalGraphEmbedding_snd]
        dsimp only [φ_neg]
        rw [norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hsub_pos.le,
          Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [norm_nonneg (TauCeti.normalGraphEmbedding φ_neg y)]
    have hle := TauCeti.volume_le_euclideanHausdorffMeasure_normalGraphEmbedding_image φ_neg s
    rw [Module.finrank_self] at hle
    exact hs_pos.trans_le (hle.trans (measure_mono himg))

/-- The nonzero admissible two-electrode current injection pattern `I = (1, -1)` in
`zeroSumSpace 2`. -/
def unitDiscCurrent : zeroSumSpace 2 :=
  ⟨WithLp.toLp 2 fun ℓ : Fin 2 ↦ if ℓ = 0 then (1 : ℝ) else -1, by
    rw [mem_zeroSumSpace_iff, Fin.sum_univ_two]; norm_num⟩

/-- Coordinate formula for `unitDiscCurrent`. -/
@[simp, grind =]
theorem unitDiscCurrent_apply (ℓ : Fin 2) :
    (unitDiscCurrent : EuclideanSpace ℝ (Fin 2)) ℓ = if ℓ = 0 then (1 : ℝ) else -1 := by
  rfl

/-- The current pattern `unitDiscCurrent = (1, -1)` is nonzero. -/
theorem unitDiscCurrent_ne_zero : unitDiscCurrent ≠ 0 := by
  intro h0
  have h := congrArg (fun I : zeroSumSpace 2 ↦ (I : EuclideanSpace ℝ (Fin 2)) 0) h0
  simp at h

/-- **Concrete intended-domain non-vacuity witness on `TauCeti.unitDisc`**: on the planar open unit
disc `Ω = B(0, 1) ⊆ ℝ²` with two disjoint circular-arc electrodes of positive finite arc-length
measure, constant conductivity `σ ≡ σ₀ > 0`, contact impedances `z ≡ z₀ > 0`, nonzero current
`I = (1, -1)`, and a genuine affine finite-element subspace `V_h ≤ W^{1,2}(Ω)` containing both
constants and nonconstant linear potentials, the continuous CEM weak solution exists uniquely, the
continuous resistance operator is strictly positive at `I`, and the $2 \times 2$ discrete resistance
matrix is symmetric, positive semidefinite, zero-sum, strictly positive on `I`, and satisfies
$U_h = \mathsf{R}_{\sigma, z} I$. -/
theorem exists_cem_unitDisc_witness {σ₀ z₀ : ℝ} (hσ₀ : 0 < σ₀) (hz₀ : 0 < z₀) :
    let hΩ := TauCeti.isLipschitzDomainWith_unitDisc (L := 1) one_pos
    let hb := TauCeti.isBounded_unitDisc
    let hconn : IsPreconnected (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))) :=
      by rw [TauCeti.coe_unitDisc]; exact (convex_ball 0 1).isPreconnected
    let hσ : MemLp (fun _ : WithLp 2 (ℝ × ℝ) ↦ σ₀) ∞
        (volume.restrict (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ)))) := memLp_top_const σ₀
    let hσ_lb : ∀ᵐ _ ∂volume.restrict (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))), σ₀ ≤ σ₀ :=
      Eventually.of_forall fun _ ↦ le_rfl
    let hz : ∀ _ : Fin 2, 0 < z₀ := fun _ ↦ hz₀
    let he_pos : ∀ ℓ : Fin 2, 0 < μHE[Module.finrank ℝ ℝ] (unitDiscElectrodes ℓ) := fun ℓ ↦ by
      rw [Module.finrank_self]; exact (unitDiscElectrodes_measure_pos_and_lt_top ℓ).1
    Disjoint (unitDiscElectrodes 0) (unitDiscElectrodes 1) ∧
    (∀ ℓ : Fin 2, 0 < μHE[1] (unitDiscElectrodes ℓ) ∧ μHE[1] (unitDiscElectrodes ℓ) < ∞) ∧
    (∃! p : CEMState TauCeti.unitDisc 2, ∀ q : CEMState TauCeti.unitDisc 2,
      cemBilinForm hΩ hb hσ (fun _ ↦ z₀) unitDiscElectrodes p q =
        cemCurrentFunctional unitDiscCurrent q) ∧
    0 < ⟪cemResistanceOp (by decide) hΩ hb hconn hσ hσ₀ hσ_lb hz
          unitDiscElectrodes_subset_frontier measurableSet_unitDiscElectrodes he_pos
          unitDiscCurrent,
        unitDiscCurrent⟫_ℝ ∧
    ∃ (V_h : Submodule ℝ (TauCeti.W1p volume TauCeti.unitDisc 2)) (_ : FiniteDimensional ℝ V_h),
      (∃ u_lin ∈ V_h, TauCeti.W1p.gradient u_lin ≠ 0) ∧
      (let R := cemResistanceMatrix (by decide) hΩ hb hconn hσ hσ₀ hσ_lb hz
          unitDiscElectrodes_subset_frontier measurableSet_unitDiscElectrodes he_pos V_h
       R *ᵥ unitDiscCurrent.1.ofLp =
         (cemGalerkinResistanceOp (by decide) hΩ hb hconn hσ hσ₀ hσ_lb hz
           unitDiscElectrodes_subset_frontier measurableSet_unitDiscElectrodes he_pos V_h
           unitDiscCurrent).1.ofLp ∧
       R.IsSymm ∧ R.PosSemidef ∧
       0 < unitDiscCurrent.1.ofLp ⬝ᵥ (R *ᵥ unitDiscCurrent.1.ofLp) ∧
       ∑ ℓ : Fin 2, (R *ᵥ unitDiscCurrent.1.ofLp) ℓ = 0) := by
  intro hΩ hb hconn hσ hσ_lb hz he_pos
  have hfinΩ : IsFiniteMeasure
      (volume.restrict (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨u_x, -, hu_x_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2) hb
      (WithLp.fstL 2 ℝ ℝ ℝ)
  have hu_x_grad_ne : TauCeti.W1p.gradient u_x ≠ 0 := by
    intro hg0
    have hvol_pos : 0 < volume (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))) := by
      rw [TauCeti.coe_unitDisc]; exact measure_ball_pos volume 0 one_pos
    have hv_ne :
        (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × ℝ))).symm (WithLp.fstL 2 ℝ ℝ ℝ) ≠ 0 := by
      intro hv0
      have hf0 : WithLp.fstL 2 ℝ ℝ ℝ = 0 := by
        simpa using congrArg (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × ℝ))) hv0
      have h10 := DFunLike.congr_fun hf0 (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))
      simp at h10
    have hae_false : ∀ᵐ _ ∂volume.restrict (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))), False := by
      filter_upwards [hu_x_grad,
        Lp.coeFn_zero (WithLp 2 (ℝ × ℝ)) 2
          (volume.restrict (TauCeti.unitDisc : Set (WithLp 2 (ℝ × ℝ))))] with x hx hz0
      rw [hg0] at hx
      exact hv_ne (hx.symm.trans hz0)
    rw [ae_iff] at hae_false
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae_false
    exact hvol_pos.ne' hae_false
  let S_gen : Set (TauCeti.W1p volume TauCeti.unitDisc 2) := {TauCeti.W1p.const 1, u_x}
  let V_h : Submodule ℝ (TauCeti.W1p volume TauCeti.unitDisc 2) := Submodule.span ℝ S_gen
  have hfd : FiniteDimensional ℝ V_h := FiniteDimensional.span_of_finite ℝ (Set.toFinite S_gen)
  have hcomp : CompleteSpace V_h := FiniteDimensional.completeSpace ℝ V_h
  refine ⟨disjoint_unitDiscElectrodes, unitDiscElectrodes_measure_pos_and_lt_top,
    existsUnique_cemWeakSol (by decide) hΩ hb hconn hσ hσ₀ hσ_lb hz
      unitDiscElectrodes_subset_frontier measurableSet_unitDiscElectrodes he_pos unitDiscCurrent,
    cemResistanceOp_inner_pos (by decide) hΩ hb hconn hσ hσ₀ hσ_lb hz
      unitDiscElectrodes_subset_frontier measurableSet_unitDiscElectrodes he_pos
      unitDiscCurrent_ne_zero,
    V_h, hfd, ⟨u_x, Submodule.subset_span (by simp [S_gen]), hu_x_grad_ne⟩, ?_⟩
  exact ⟨cemResistanceMatrix_mulVec_eq (by decide) hΩ hb hconn hσ hσ₀ hσ_lb hz
      unitDiscElectrodes_subset_frontier measurableSet_unitDiscElectrodes he_pos V_h
      unitDiscCurrent,
    isSymm_cemResistanceMatrix (by decide) hΩ hb hconn hσ hσ₀ hσ_lb hz
      unitDiscElectrodes_subset_frontier measurableSet_unitDiscElectrodes he_pos V_h,
    posSemidef_cemResistanceMatrix (by decide) hΩ hb hconn hσ hσ₀ hσ_lb hz
      unitDiscElectrodes_subset_frontier measurableSet_unitDiscElectrodes he_pos V_h,
    cemResistanceMatrix_dotProduct_mulVec_pos (by decide) hΩ hb hconn hσ hσ₀ hσ_lb hz
      unitDiscElectrodes_subset_frontier measurableSet_unitDiscElectrodes he_pos V_h
      unitDiscCurrent_ne_zero,
    sum_cemResistanceMatrix_mulVec_eq_zero (by decide) hΩ hb hconn hσ hσ₀ hσ_lb hz
      unitDiscElectrodes_subset_frontier measurableSet_unitDiscElectrodes he_pos V_h
      unitDiscCurrent.1.ofLp⟩

end UnitDiscWitness

end Papers.arxiv_2405_03343
