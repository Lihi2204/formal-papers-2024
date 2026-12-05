module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Toon Ingelaere, Giovanni
   Samaey, "Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods",
   arXiv:2405.10146 (2024), https://arxiv.org/abs/2405.10146. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2405_10146/README.md.
-/

public import Papers.arxiv_2405_10146.Framework
public import Papers.arxiv_2405_10146.SampleStatistics
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Verification of Estimator Regularity for Sample Means and (Cross-)Covariances

Formalization of the estimator regularity proofs in Appendix A (`\label{sec:apdx-proofs}`,
pp. 14–15) of Arne Bouillon, Toon Ingelaere, and Giovanni Samaey, *Single-ensemble multilevel
Monte Carlo for discrete ensemble Kalman methods* (`arXiv:2405.10146v1`,
`ms.tex`), proved under standard Lean axioms:

1. **Uniform local $L^p$-boundedness of admissible model families**: `IsLocallyBoundedFamily`,
   `IsHierarchyMember`, and `IsModelHierarchy.isLocallyBoundedFamily` (extracting uniform local
   $L^p$ bounds across both $\{G_\ell\}_\ell$ and `G` from `\label{ass:frame:def:G}`).
2. **Self-adjoint covariance carriers and $L^p$ bridges**: `selfAdjointCov` and
   `selfAdjointSampleCov` valued in `selfAdjoint (Matrix (Fin d) (Fin d) ℝ)` under
   `Matrix.Norms.L2Operator`, positive semidefiniteness, and `AEStronglyMeasurable`, `MemLp`,
   `MemLpGeTwo`, and `rvLpNorm` equivalences with `Matrix (Fin d) (Fin d) ℝ`.
3. **Expectation / sample-mean estimator regularity**:
   `isEstimatorRegular_meanVec_state` and `isEstimatorRegular_meanVec_model`.
4. **(Cross-)covariance estimator regularity and method parameter tuples**:
   `isEstimatorRegular_cov_state`, `isEstimatorRegular_selfAdjointCov_state`,
   `isEstimatorRegular_cov_model`, `isEstimatorRegular_selfAdjointCov_model`,
   `isEstimatorRegular_crossCov_state_model`, and product corollaries
   `isEstimatorRegular_denkfTheta`, `isEstimatorRegular_ekiTheta`, and
   `isEstimatorRegular_eksTheta`.

## Main declarations

* **Admissible model families**: `IsLocallyBoundedFamily`, `isLocallyBoundedFamily_iff`,
  `IsLocallyBoundedFamily.mono`, `IsHierarchyMember`, `isHierarchyMember_iff`,
  `isHierarchyMember_exact`, `isHierarchyMember_approx`,
  `IsModelHierarchy.isLocallyBoundedFamily`.
* **Self-adjoint covariances**: `selfAdjointCov`, `selfAdjointCov_coe`,
  `posSemidef_selfAdjointCov`, `selfAdjointSampleCov`, `selfAdjointSampleCov_apply_coe`,
  `posSemidef_selfAdjointSampleCov`, `aestronglyMeasurable_selfAdjoint_coe_iff`,
  `memLp_selfAdjoint_coe_iff`, `memLpGeTwo_selfAdjoint_coe_iff`, `rvLpNorm_selfAdjoint_coe`.
* **Mean estimators**: `isEstimatorRegular_meanVec_state`, `isEstimatorRegular_meanVec_model`.
* **(Cross-)covariance and Kalman parameter estimators**: `isEstimatorRegular_cov_state`,
  `isEstimatorRegular_selfAdjointCov_state`, `isEstimatorRegular_cov_model`,
  `isEstimatorRegular_selfAdjointCov_model`, `isEstimatorRegular_crossCov_state_model`,
  `isEstimatorRegular_denkfTheta`, `isEstimatorRegular_ekiTheta`, `isEstimatorRegular_eksTheta`.

## Source correspondence

Anchored to `ms.tex`, Appendix A:
* `\label{ass:frame:def:G}`(ii) (uniform local $L^p$-boundedness across hierarchy and limit):
  `IsLocallyBoundedFamily`, `IsHierarchyMember`, `IsModelHierarchy.isLocallyBoundedFamily`.
* `\label{rem:apdx-proofs:ipm:cov}` (symmetric positive-semidefinite covariance carriers):
  `selfAdjointCov`, `selfAdjointSampleCov`, `posSemidef_selfAdjointCov`,
  `posSemidef_selfAdjointSampleCov`.
* `\label{lmm:apdx-proofs:theta:E}` (verification of `\label{ass:frame:def:theta}` for
  $\mathbb{E}[\cdot]$ and $E(\cdot)$): `isEstimatorRegular_meanVec_state`,
  `isEstimatorRegular_meanVec_model`.
* Unnamed covariance lemma in Appendix A (`ms.tex`, lines 533–538; verification of
  `\label{ass:frame:def:theta}` for $\mathbb{C}[\cdot]$, $\mathbb{C}[g(\cdot)]$, and
  $\mathbb{C}[\cdot, g(\cdot)]$): `isEstimatorRegular_cov_state`,
  `isEstimatorRegular_selfAdjointCov_state`, `isEstimatorRegular_cov_model`,
  `isEstimatorRegular_selfAdjointCov_model`, `isEstimatorRegular_crossCov_state_model`,
  `isEstimatorRegular_denkfTheta`, `isEstimatorRegular_ekiTheta`, `isEstimatorRegular_eksTheta`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_10146

open ProbabilityTheory

universe u

/-! ### 1. Uniform Local $L^p$-Boundedness of Admissible Model Families -/

section LocallyBoundedFamily

/-- Uniform local $L^p$-boundedness of an admissible forward-model family `IsAdmissible`: for
every `p ≥ 2` and reference random vector `u₀ ∈ L^{\ge 2}(P)`, there exist a locality radius
`d > 0`, a uniform bound `Cg > 0`, and an exponent `r ≥ 2` such that for any probability-space
extension `(Ω', P', π)` preserving `P`, any admissible model `g`, and any `u ∈ L^{\ge 2}(P')`
within `L^r`-distance `d` of `u₀ ∘ π`, `rvLpNorm P' p (evalModel g π u) ≤ Cg`. -/
def IsLocallyBoundedFamily {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} (P : Measure Ω)
    (IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop) :
    Prop :=
  ∀ p : ℝ, 2 ≤ p → ∀ {u₀ : Ω → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P u₀ →
    ∃ d > (0 : ℝ), ∃ Cg > (0 : ℝ), ∃ r ≥ (2 : ℝ),
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (π : Ω' → Ω), MeasurePreserving π P' P →
        ∀ {g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}, IsAdmissible g →
          ∀ {u : Ω' → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P' u →
            rvLpNorm P' r (u - u₀ ∘ π) ≤ d →
            rvLpNorm P' p (evalModel g π u) ≤ Cg

theorem isLocallyBoundedFamily_def {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} (P : Measure Ω)
    (IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop) :
    IsLocallyBoundedFamily P IsAdmissible =
      (∀ p : ℝ, 2 ≤ p → ∀ {u₀ : Ω → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P u₀ →
        ∃ d > (0 : ℝ), ∃ Cg > (0 : ℝ), ∃ r ≥ (2 : ℝ),
          ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
            (π : Ω' → Ω), MeasurePreserving π P' P →
            ∀ {g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}, IsAdmissible g →
              ∀ {u : Ω' → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P' u →
                rvLpNorm P' r (u - u₀ ∘ π) ≤ d →
                rvLpNorm P' p (evalModel g π u) ≤ Cg) := by
  unfold IsLocallyBoundedFamily; rfl

@[simp, grind =]
theorem isLocallyBoundedFamily_iff {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} {P : Measure Ω}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop} :
    IsLocallyBoundedFamily P IsAdmissible ↔
      ∀ p : ℝ, 2 ≤ p → ∀ {u₀ : Ω → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P u₀ →
        ∃ d > (0 : ℝ), ∃ Cg > (0 : ℝ), ∃ r ≥ (2 : ℝ),
          ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
            (π : Ω' → Ω), MeasurePreserving π P' P →
            ∀ {g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}, IsAdmissible g →
              ∀ {u : Ω' → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P' u →
                rvLpNorm P' r (u - u₀ ∘ π) ≤ d →
                rvLpNorm P' p (evalModel g π u) ≤ Cg := by
  unfold IsLocallyBoundedFamily; rfl

/-- Antitonicity of `IsLocallyBoundedFamily` with respect to the admissibility predicate. -/
theorem IsLocallyBoundedFamily.mono {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} {P : Measure Ω}
    {IsAdmissible₁ IsAdmissible₂ :
      (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (h : IsLocallyBoundedFamily P IsAdmissible₂)
    (hsub : ∀ {g}, IsAdmissible₁ g → IsAdmissible₂ g) :
    IsLocallyBoundedFamily P IsAdmissible₁ := by
  intro p hp u₀ hu₀
  obtain ⟨d, hd, Cg, hCg, r, hr, hbound⟩ := h p hp hu₀
  exact ⟨d, hd, Cg, hCg, r, hr, fun Ω' _ P' _ π hπ _ hg u hu hb ↦
    hbound Ω' P' π hπ (hsub hg) hu hb⟩

/-- Canonical admissibility predicate identifying the exact forward model `G` together with all
approximation levels `G_approx ℓ` (`ℓ : ℕ`). -/
def IsHierarchyMember {Ω : Type u} {du dg : ℕ}
    (G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) : Prop :=
  g = G ∨ ∃ ℓ : ℕ, g = G_approx ℓ

theorem isHierarchyMember_def {Ω : Type u} {du dg : ℕ}
    (G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) :
    IsHierarchyMember G G_approx g = (g = G ∨ ∃ ℓ : ℕ, g = G_approx ℓ) := by
  unfold IsHierarchyMember; rfl

@[simp, grind =]
theorem isHierarchyMember_iff {Ω : Type u} {du dg : ℕ}
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)} :
    IsHierarchyMember G G_approx g ↔ (g = G ∨ ∃ ℓ : ℕ, g = G_approx ℓ) := by
  unfold IsHierarchyMember; rfl

/-- The exact forward model `G` belongs to `IsHierarchyMember G G_approx`. -/
theorem isHierarchyMember_exact {Ω : Type u} {du dg : ℕ}
    (G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) :
    IsHierarchyMember G G_approx G :=
  Or.inl rfl

/-- Every approximation model `G_approx ℓ` belongs to `IsHierarchyMember G G_approx`. -/
theorem isHierarchyMember_approx {Ω : Type u} {du dg : ℕ}
    (G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg))
    (G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) (ℓ : ℕ) :
    IsHierarchyMember G G_approx (G_approx ℓ) :=
  Or.inr ⟨ℓ, rfl⟩

/-- Any model hierarchy `(G, G_approx)` satisfying `IsModelHierarchy` induces a uniformly locally
$L^p$-bounded family `IsHierarchyMember G G_approx`, bounding each `G_approx ℓ` directly and the
exact model `G` via `G_approx 0` and the level-`0` approximation error. -/
theorem IsModelHierarchy.isLocallyBoundedFamily {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω}
    {G : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {G_approx : ℕ → EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}
    {cost : ℕ → ℝ} {β γ : ℝ}
    (hG : IsModelHierarchy P G G_approx cost β γ) :
    IsLocallyBoundedFamily P (IsHierarchyMember G G_approx) := by
  rw [isLocallyBoundedFamily_iff]
  intro p hp u₀ hu₀
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨d, hd, _, _, c₂, hc₂, c₃, hc₃, _, _, r, hr, hbound⟩ :=
    (isModelHierarchy_iff.mp hG).2.2 p hp hu₀
  refine ⟨d, hd, c₂ + c₃, add_pos hc₂ hc₃, r, hr, ?_⟩
  intro Ω' _ P' _ π hπ g hg u hu hball
  rcases isHierarchyMember_iff.mp hg with hg_eq | ⟨ℓ, hg_eq⟩
  · rw [hg_eq]
    obtain ⟨hm₀, hmG, -, hle₀, herr₀, -⟩ := hbound Ω' P' π hπ hu hu hball hball 0
    have herr₀' : rvLpNorm P' p (evalModel (G_approx 0) π u - evalModel G π u) ≤ c₃ := by
      simpa only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one] using herr₀
    have hdecomp : evalModel G π u = fun ω' ↦
        evalModel (G_approx 0) π u ω' -
          (evalModel (G_approx 0) π u ω' - evalModel G π u ω') := by
      ext ω' i; simp only [PiLp.sub_apply]; ring
    rw [hdecomp]
    exact (rvLpNorm_sub_le hp1 (hm₀.memLp p hp) ((hm₀.sub hmG).memLp p hp)).trans
      (add_le_add hle₀ herr₀')
  · rw [hg_eq]
    exact (hbound Ω' P' π hπ hu hu hball hball ℓ).2.2.2.1.trans (le_add_of_nonneg_right hc₃.le)

end LocallyBoundedFamily

/-! ### 2. Self-Adjoint Covariance Carriers and $L^p$ Bridges -/

section SelfAdjointCov

/-- Population covariance matrix $\mathbb{C}[u]$ packaged as an element of
`selfAdjoint (Matrix (Fin d) (Fin d) ℝ)`. -/
def selfAdjointCov {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (u : Ω → EuclideanSpace ℝ (Fin d)) : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
  ⟨crossCovMatrix P u u,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_crossCovMatrix_self P u)⟩

theorem selfAdjointCov_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (u : Ω → EuclideanSpace ℝ (Fin d)) :
    selfAdjointCov P u = ⟨crossCovMatrix P u u,
      Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_crossCovMatrix_self P u)⟩ := by
  unfold selfAdjointCov; rfl

@[simp, grind =]
theorem selfAdjointCov_coe {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (u : Ω → EuclideanSpace ℝ (Fin d)) :
    (selfAdjointCov P u : Matrix (Fin d) (Fin d) ℝ) = crossCovMatrix P u u := by
  unfold selfAdjointCov; rfl

/-- On a probability space, the underlying matrix of `selfAdjointCov P u` is positive semidefinite
for every `u ∈ L^{\ge 2}(P)`. -/
theorem posSemidef_selfAdjointCov {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : MemLpGeTwo P u) :
    (selfAdjointCov P u : Matrix (Fin d) (Fin d) ℝ).PosSemidef :=
  posSemidef_crossCovMatrix_self P hu

/-- Unbiased sample covariance matrix $C(\bm u)(\omega)$ packaged as an element of
`selfAdjoint (Matrix (Fin d) (Fin d) ℝ)`. -/
def selfAdjointSampleCov {Ω : Type*} {J d : ℕ}
    (u : Fin J → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
  ⟨sampleCov u ω, Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_sampleCov u ω)⟩

theorem selfAdjointSampleCov_def {Ω : Type*} {J d : ℕ}
    (u : Fin J → Ω → EuclideanSpace ℝ (Fin d)) :
    selfAdjointSampleCov u = fun ω ↦
      ⟨sampleCov u ω, Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_sampleCov u ω)⟩ := by
  unfold selfAdjointSampleCov; rfl

@[simp, grind =]
theorem selfAdjointSampleCov_apply_coe {Ω : Type*} {J d : ℕ}
    (u : Fin J → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    (selfAdjointSampleCov u ω : Matrix (Fin d) (Fin d) ℝ) = sampleCov u ω := by
  unfold selfAdjointSampleCov; rfl

/-- The underlying matrix of `selfAdjointSampleCov u ω` is positive semidefinite for all `J : ℕ`
and `ω : Ω`. -/
theorem posSemidef_selfAdjointSampleCov {Ω : Type*} {J d : ℕ}
    (u : Fin J → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    (selfAdjointSampleCov u ω : Matrix (Fin d) (Fin d) ℝ).PosSemidef :=
  posSemidef_sampleCov u ω

private def symmProj (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
  ⟨(2⁻¹ : ℝ) • (M + Mᵀ), Matrix.isHermitian_iff_isSelfAdjoint.mp <| by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j
    simp [add_comm]⟩

private lemma continuous_symmProj (d : ℕ) : Continuous (symmProj d) := by
  have htr : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ Mᵀ) :=
    (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℝ ℝ).toLinearMap.continuous_of_finiteDimensional
  exact Continuous.subtype_mk ((continuous_id.add htr).const_smul (2⁻¹ : ℝ)) _

private lemma symmProj_coe {d : ℕ} (A : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    symmProj d (A : Matrix (Fin d) (Fin d) ℝ) = A := by
  have hsymm : (A : Matrix (Fin d) (Fin d) ℝ)ᵀ = (A : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2)
  ext i j
  change (2⁻¹ : ℝ) * ((A : Matrix (Fin d) (Fin d) ℝ) i j + (A : Matrix (Fin d) (Fin d) ℝ)ᵀ i j) =
    (A : Matrix (Fin d) (Fin d) ℝ) i j
  rw [hsymm]
  ring

/-- Almost-everywhere strong measurability of a `selfAdjoint (Matrix (Fin d) (Fin d) ℝ)`-valued
random matrix is equivalent to that of its ambient `Matrix (Fin d) (Fin d) ℝ` coercion. -/
theorem aestronglyMeasurable_selfAdjoint_coe_iff {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {d : ℕ} {f : Ω' → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)} :
    AEStronglyMeasurable (fun ω' ↦ (f ω' : Matrix (Fin d) (Fin d) ℝ)) P' ↔
      AEStronglyMeasurable f P' := by
  refine ⟨fun hcoe ↦ ?_, fun hf ↦ continuous_subtype_val.comp_aestronglyMeasurable hf⟩
  have hcomp := (continuous_symmProj d).comp_aestronglyMeasurable hcoe
  simpa only [Function.comp_def, symmProj_coe] using hcomp

/-- `MeasureTheory.MemLp` membership of a `selfAdjoint (Matrix (Fin d) (Fin d) ℝ)`-valued random
matrix is equivalent to that of its ambient `Matrix (Fin d) (Fin d) ℝ` coercion. -/
theorem memLp_selfAdjoint_coe_iff {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {d : ℕ}
    {q : ℝ≥0∞} {f : Ω' → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)} :
    MemLp (fun ω' ↦ (f ω' : Matrix (Fin d) (Fin d) ℝ)) q P' ↔ MemLp f q P' :=
  ⟨fun hcoe ↦ memLp_of_ae_norm_le
      (aestronglyMeasurable_selfAdjoint_coe_iff.mp hcoe.aestronglyMeasurable) hcoe
      (Eventually.of_forall fun _ ↦ le_rfl),
   fun hf ↦ memLp_of_ae_norm_le
      (aestronglyMeasurable_selfAdjoint_coe_iff.mpr hf.aestronglyMeasurable) hf
      (Eventually.of_forall fun _ ↦ le_rfl)⟩

/-- `MemLpGeTwo` membership of a `selfAdjoint (Matrix (Fin d) (Fin d) ℝ)`-valued random matrix is
equivalent to that of its ambient `Matrix (Fin d) (Fin d) ℝ` coercion. -/
theorem memLpGeTwo_selfAdjoint_coe_iff {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {d : ℕ} {f : Ω' → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)} :
    MemLpGeTwo P' (fun ω' ↦ (f ω' : Matrix (Fin d) (Fin d) ℝ)) ↔ MemLpGeTwo P' f := by
  simp only [memLpGeTwo_iff, memLp_selfAdjoint_coe_iff]

/-- Coercing a `selfAdjoint (Matrix (Fin d) (Fin d) ℝ)`-valued random matrix into
`Matrix (Fin d) (Fin d) ℝ` preserves `rvLpNorm` under `Matrix.Norms.L2Operator`. -/
@[simp]
theorem rvLpNorm_selfAdjoint_coe {Ω' : Type*} [MeasurableSpace Ω'] {d : ℕ}
    (P' : Measure Ω') (p : ℝ) (f : Ω' → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    rvLpNorm P' p (fun ω' ↦ (f ω' : Matrix (Fin d) (Fin d) ℝ)) = rvLpNorm P' p f := by
  simp only [rvLpNorm_def, AddSubgroup.coe_norm]

private lemma isEstimatorRegular_of_selfAdjoint_coe {Ω : Type u} [MeasurableSpace Ω]
    {du dg d : ℕ} {P : Measure Ω}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    {Θ_mat : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) →
      Matrix (Fin d) (Fin d) ℝ}
    {thetaHat_mat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → Matrix (Fin d) (Fin d) ℝ}
    {Θ_sa : (Ω → EuclideanSpace ℝ (Fin du)) → (Ω → EuclideanSpace ℝ (Fin dg)) →
      selfAdjoint (Matrix (Fin d) (Fin d) ℝ)}
    {thetaHat_sa : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ},
      (Fin J → Ω' → EuclideanSpace ℝ (Fin du)) →
      (Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) → Ω' → selfAdjoint (Matrix (Fin d) (Fin d) ℝ)}
    (hΘ : ∀ u gu, (Θ_sa u gu : Matrix (Fin d) (Fin d) ℝ) = Θ_mat u gu)
    (hthetaHat : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {J : ℕ}
      (u : Fin J → Ω' → EuclideanSpace ℝ (Fin du))
      (gu : Fin J → Ω' → EuclideanSpace ℝ (Fin dg)) (ω' : Ω'),
      (thetaHat_sa u gu ω' : Matrix (Fin d) (Fin d) ℝ) = thetaHat_mat u gu ω')
    (hreg : IsEstimatorRegular P IsAdmissible Θ_mat thetaHat_mat) :
    IsEstimatorRegular P IsAdmissible Θ_sa thetaHat_sa := by
  rw [isEstimatorRegular_iff] at hreg ⊢
  intro u₀ hu₀ p hp
  obtain ⟨r, hr, rad, hrad, c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, h_i, h_ii, h_iii, h_iv⟩ :=
    hreg hu₀ p hp
  refine ⟨r, hr, rad, hrad, c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, ?_, ?_, ?_, ?_⟩
  · intro Ω' _ P' _ J hJ π hπ g₁ g₂ hg₁ hg₂ u₁ u₂ hu₁ hu₂ hgu₁ hgu₂ hb₁ hb₂
    obtain ⟨hm, hsub⟩ := h_i Ω' P' hJ π hπ hg₁ hg₂ hu₁ hu₂ hgu₁ hgu₂ hb₁ hb₂
    refine ⟨?_, ?_⟩
    · rw [← memLpGeTwo_selfAdjoint_coe_iff]
      simpa only [hthetaHat] using hm
    · have h_eq :
          (fun ω' ↦ ((thetaHat_sa u₁ (fun j ↦ evalModel g₁ (π j) (u₁ j)) -
              thetaHat_sa u₂ (fun j ↦ evalModel g₂ (π j) (u₂ j))) ω' :
              Matrix (Fin d) (Fin d) ℝ)) =
            thetaHat_mat u₁ (fun j ↦ evalModel g₁ (π j) (u₁ j)) -
              thetaHat_mat u₂ (fun j ↦ evalModel g₂ (π j) (u₂ j)) := by
        ext ω' i j
        simp only [Pi.sub_apply, AddSubgroup.coe_sub, hthetaHat]
      rw [← rvLpNorm_selfAdjoint_coe, h_eq]
      exact hsub
  · intro Ω' _ P' _ J hJ π hindep hπ g₁ g₂ hg₁ hg₂ u₁ u₂ hu₁ hu₂ hgu₁ hgu₂ hb₁ hb₂
    rw [← rvLpNorm_selfAdjoint_coe]
    simpa only [AddSubgroup.coe_sub, hthetaHat, hΘ] using
      h_ii Ω' P' hJ π hindep hπ hg₁ hg₂ hu₁ hu₂ hgu₁ hgu₂ hb₁ hb₂
  · intro Ω' _ P' _ J hJ π hindep hπ g₁ hg₁ u₁ hu₁ hgu₁ hb₁
    rw [← rvLpNorm_selfAdjoint_coe]
    simpa only [AddSubgroup.coe_sub, hthetaHat, hΘ] using
      h_iii Ω' P' hJ π hindep hπ hg₁ hu₁ hgu₁ hb₁
  · refine ⟨fun {g₁} hg₁ {u₁} hu₁ hgu₁ hb₁ ↦ ?_,
        fun Ω' _ P' _ J hJ π hπ {g₁} hg₁ {u₁} hu₁ hgu₁ hb₁ ↦ ?_⟩
    · change ‖(Θ_sa u₁ (evalModel g₁ id u₁) : Matrix (Fin d) (Fin d) ℝ)‖ ≤ c₄
      rw [hΘ]
      exact h_iv.1 hg₁ hu₁ hgu₁ hb₁
    · rw [← rvLpNorm_selfAdjoint_coe]
      simpa only [hthetaHat] using h_iv.2 Ω' P' hJ π hπ hg₁ hu₁ hgu₁ hb₁

end SelfAdjointCov

/-! ### 3. Component Selector Infrastructure and Mean Estimators -/

section MeanAndSelectorHelpers

private lemma rvLpNorm_ball_mono_local {Ω' E : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [NormedAddCommGroup E] {r r' d d' : ℝ}
    (hr : 2 ≤ r) (hrr : r ≤ r') (hdd : d' ≤ d) {u v : Ω' → E}
    (hu : MemLpGeTwo P' u) (hv : MemLpGeTwo P' v) (hb : rvLpNorm P' r' (u - v) ≤ d') :
    rvLpNorm P' r (u - v) ≤ d :=
  (rvLpNorm_le_of_le (by linarith) hrr ((hu.sub hv).memLp r' (hr.trans hrr))).trans (hb.trans hdd)

private lemma rvLpNorm_le_add_of_sub_le {Ω' E : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [NormedAddCommGroup E] {q d : ℝ} (hq : 1 ≤ q) {u v : Ω' → E}
    (hu : MemLp u (ENNReal.ofReal q) P') (hv : MemLp v (ENNReal.ofReal q) P')
    (hb : rvLpNorm P' q (u - v) ≤ d) :
    rvLpNorm P' q u ≤ rvLpNorm P' q v + d := by
  have heq : u = fun ω' ↦ v ω' + (u ω' - v ω') := by ext ω'; abel
  rw [heq]
  exact (rvLpNorm_add_le hq hv (hu.sub hv)).trans (add_le_add le_rfl hb)

/-- Internal selector packaging either the state component `(u, gu) ↦ u` or the model-output
component `(u, gu) ↦ gu` together with its local $L^q$-boundedness certificate. -/
private structure ComponentSelector {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} (P : Measure Ω)
    (IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop)
    (m : ℕ) where
  sel : ∀ {α : Type u}, (α → EuclideanSpace ℝ (Fin du)) →
    (α → EuclideanSpace ℝ (Fin dg)) → α → EuclideanSpace ℝ (Fin m)
  comp_eq : ∀ {Ω' : Type u} (π : Ω' → Ω) (u : Ω → EuclideanSpace ℝ (Fin du))
    (gu : Ω → EuclideanSpace ℝ (Fin dg)),
    sel (fun ω' ↦ u (π ω')) (fun ω' ↦ gu (π ω')) = fun ω' ↦ sel u gu (π ω')
  memLpGeTwo : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {u : Ω' → EuclideanSpace ℝ (Fin du)} {gu : Ω' → EuclideanSpace ℝ (Fin dg)},
    MemLpGeTwo P' u → MemLpGeTwo P' gu → MemLpGeTwo P' (sel u gu)
  diff_le : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {q r : ℝ}, 2 ≤ q → q ≤ r →
    ∀ {u₁ u₂ : Ω' → EuclideanSpace ℝ (Fin du)} {gu₁ gu₂ : Ω' → EuclideanSpace ℝ (Fin dg)},
      MemLpGeTwo P' u₁ → MemLpGeTwo P' u₂ → MemLpGeTwo P' gu₁ → MemLpGeTwo P' gu₂ →
      rvLpNorm P' q (sel u₁ gu₁ - sel u₂ gu₂) ≤
        rvLpNorm P' r (u₁ - u₂) + rvLpNorm P' r (gu₁ - gu₂)
  diff_sup_le : ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {J : ℕ} (hne : (Finset.univ : Finset (Fin J)).Nonempty) {q r : ℝ}, 2 ≤ q → q ≤ r →
    ∀ {u₁ u₂ : Fin J → Ω' → EuclideanSpace ℝ (Fin du)}
      {gu₁ gu₂ : Fin J → Ω' → EuclideanSpace ℝ (Fin dg)},
      (∀ j, MemLpGeTwo P' (u₁ j)) → (∀ j, MemLpGeTwo P' (u₂ j)) →
      (∀ j, MemLpGeTwo P' (gu₁ j)) → (∀ j, MemLpGeTwo P' (gu₂ j)) →
      ∀ j : Fin J, rvLpNorm P' q (sel (u₁ j) (gu₁ j) - sel (u₂ j) (gu₂ j)) ≤
        Finset.univ.sup' hne (fun k ↦ rvLpNorm P' r (u₁ k - u₂ k)) +
          Finset.univ.sup' hne (fun k ↦ rvLpNorm P' r (gu₁ k - gu₂ k))
  local_bound : ∀ {u₀ : Ω → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P u₀ → ∀ q : ℝ, 2 ≤ q →
    ∃ r₀ ≥ (2 : ℝ), ∃ d₀ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
        (π : Ω' → Ω), MeasurePreserving π P' P →
        ∀ {g : EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)}, IsAdmissible g →
          ∀ {u : Ω' → EuclideanSpace ℝ (Fin du)}, MemLpGeTwo P' u →
            rvLpNorm P' r₀ (u - u₀ ∘ π) ≤ d₀ →
            rvLpNorm P' q (sel u (evalModel g π u)) ≤ C

private def stateSelector {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} (P : Measure Ω)
    (IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop) :
    ComponentSelector P IsAdmissible du where
  sel := fun u _ ↦ u
  comp_eq := fun _ _ _ ↦ rfl
  memLpGeTwo := fun hu _ ↦ hu
  diff_le := fun {Ω'} _ {P'} _ {q r} hq hqr {u₁ u₂ gu₁ gu₂} hu₁ hu₂ _ _ ↦
    (rvLpNorm_le_of_le (by linarith) hqr ((hu₁.sub hu₂).memLp r (hq.trans hqr))).trans
      (le_add_of_nonneg_right (rvLpNorm_nonneg P' r (gu₁ - gu₂)))
  diff_sup_le := fun {Ω'} _ {P'} _ {J} hne {q r} hq hqr {u₁ u₂ gu₁ gu₂} hu₁ hu₂ _ _ j ↦ by
    have ⟨j₀, hj₀⟩ := hne
    have hgu_nn : 0 ≤ Finset.univ.sup' hne (fun k ↦ rvLpNorm P' r (gu₁ k - gu₂ k)) :=
      (rvLpNorm_nonneg P' r _).trans
        (Finset.le_sup' (fun k ↦ rvLpNorm P' r (gu₁ k - gu₂ k)) hj₀)
    exact ((rvLpNorm_le_of_le (by linarith) hqr
      (((hu₁ j).sub (hu₂ j)).memLp r (hq.trans hqr))).trans
      (Finset.le_sup' (fun k ↦ rvLpNorm P' r (u₁ k - u₂ k)) (Finset.mem_univ j))).trans
      (le_add_of_nonneg_right hgu_nn)
  local_bound := fun {u₀} hu₀ q hq ↦ by
    refine ⟨q, hq, 1, zero_lt_one, rvLpNorm P q u₀ + 1,
      add_pos_of_nonneg_of_pos (rvLpNorm_nonneg P q u₀) zero_lt_one, ?_⟩
    intro Ω' _ P' _ π hπ _ _ u hu hb
    have hq1 : 1 ≤ q := by linarith
    have hu₀_mp := hu₀.comp_measurePreserving hπ
    have hle := rvLpNorm_le_add_of_sub_le hq1 (hu.memLp q hq) (hu₀_mp.memLp q hq) hb
    rwa [rvLpNorm_comp_measurePreserving hu₀.aestronglyMeasurable hπ] at hle

private def modelSelector {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ} {P : Measure Ω}
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible) :
    ComponentSelector P IsAdmissible dg where
  sel := fun _ gu ↦ gu
  comp_eq := fun _ _ _ ↦ rfl
  memLpGeTwo := fun _ hgu ↦ hgu
  diff_le := fun {Ω'} _ {P'} _ {q r} hq hqr {u₁ u₂ gu₁ gu₂} _ _ hgu₁ hgu₂ ↦
    (rvLpNorm_le_of_le (by linarith) hqr ((hgu₁.sub hgu₂).memLp r (hq.trans hqr))).trans
      (le_add_of_nonneg_left (rvLpNorm_nonneg P' r (u₁ - u₂)))
  diff_sup_le := fun {Ω'} _ {P'} _ {J} hne {q r} hq hqr {u₁ u₂ gu₁ gu₂} _ _ hgu₁ hgu₂ j ↦ by
    have ⟨j₀, hj₀⟩ := hne
    have hu_nn : 0 ≤ Finset.univ.sup' hne (fun k ↦ rvLpNorm P' r (u₁ k - u₂ k)) :=
      (rvLpNorm_nonneg P' r _).trans
        (Finset.le_sup' (fun k ↦ rvLpNorm P' r (u₁ k - u₂ k)) hj₀)
    exact ((rvLpNorm_le_of_le (by linarith) hqr
      (((hgu₁ j).sub (hgu₂ j)).memLp r (hq.trans hqr))).trans
      (Finset.le_sup' (fun k ↦ rvLpNorm P' r (gu₁ k - gu₂ k)) (Finset.mem_univ j))).trans
      (le_add_of_nonneg_left hu_nn)
  local_bound := fun {u₀} hu₀ q hq ↦ by
    obtain ⟨d₀, hd₀, Cg, hCg, r₀, hr₀, hbound⟩ := (isLocallyBoundedFamily_iff.mp hAdm) q hq hu₀
    exact ⟨r₀, hr₀, d₀, hd₀, Cg, hCg, hbound⟩

private lemma isEstimatorRegular_meanVec_of_selector {Ω : Type u} [MeasurableSpace Ω]
    {du dg m : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (S : ComponentSelector P IsAdmissible m) :
    IsEstimatorRegular P IsAdmissible
      (fun u gu ↦ meanVec P (S.sel u gu))
      (fun u gu ↦ sampleMeanVec (fun j ↦ S.sel (u j) (gu j))) := by
  rw [isEstimatorRegular_iff]
  intro u₀ hu₀ p hp
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨r₀, hr₀, d₀, hd₀, C, hC, hloc⟩ := S.local_bound hu₀ p hp
  let r := max p r₀
  have hr : 2 ≤ r := hp.trans (le_max_left p r₀)
  have hpr : p ≤ r := le_max_left p r₀
  have hr₀r : r₀ ≤ r := le_max_right p r₀
  let K : ℝ := 2 * max (m : ℝ) 1 * √(p - 1)
  have hK : 0 < K := by
    have : 0 < p - 1 := by linarith
    positivity
  refine ⟨r, hr, d₀, hd₀, 1, zero_lt_one, K, hK, K * C, mul_pos hK hC, C, hC, ?_, ?_, ?_, ?_⟩
  · intro Ω' _ P' _ J hJ π _ g₁ g₂ _ _ u₁ u₂ hu₁ hu₂ hgu₁ hgu₂ _ _
    refine ⟨memLpGeTwo_sampleMeanVec fun j ↦ S.memLpGeTwo (hu₁ j) (hgu₁ j), ?_⟩
    have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hJ)
    rw [one_mul]
    exact rvLpNorm_sampleMeanVec_sub_le hJ hp1
      (fun j ↦ ((S.memLpGeTwo (hu₁ j) (hgu₁ j)).sub
        (S.memLpGeTwo (hu₂ j) (hgu₂ j))).memLp p hp)
      (S.diff_sup_le hne hp hpr hu₁ hu₂ hgu₁ hgu₂)
  · intro Ω' _ P' _ J hJ π hindep hπ g₁ g₂ _ _ u₁ u₂ hu₁ hu₂ hgu₁ hgu₂ _ _
    have hmz := rvLpNorm_sampleMeanVec_sub_sub_meanVec_le hJ hπ hindep
      (S.memLpGeTwo hu₁ hgu₁) (S.memLpGeTwo hu₂ hgu₂) hp
    have h₁ : (fun j ω'' ↦ S.sel u₁ (evalModel g₁ id u₁) (π j ω'')) =
        fun j ↦ S.sel (fun ω'' ↦ u₁ (π j ω'')) (fun ω'' ↦ evalModel g₁ id u₁ (π j ω'')) :=
      funext fun j ↦ (S.comp_eq (π j) u₁ (evalModel g₁ id u₁)).symm
    have h₂ : (fun j ω'' ↦ S.sel u₂ (evalModel g₂ id u₂) (π j ω'')) =
        fun j ↦ S.sel (fun ω'' ↦ u₂ (π j ω'')) (fun ω'' ↦ evalModel g₂ id u₂ (π j ω'')) :=
      funext fun j ↦ (S.comp_eq (π j) u₂ (evalModel g₂ id u₂)).symm
    rw [h₁, h₂] at hmz
    have hJnn : 0 ≤ (J : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg J) _
    exact hmz.trans (mul_le_mul_of_nonneg_left
      (S.diff_le hp hpr hu₁ hu₂ hgu₁ hgu₂) (mul_nonneg hK.le hJnn))
  · intro Ω' _ P' _ J hJ π hindep hπ g₁ hg₁ u₁ hu₁ hgu₁ hb₁
    have hmz := rvLpNorm_sampleMeanVec_sub_meanVec_le hJ hπ hindep (S.memLpGeTwo hu₁ hgu₁) hp
    have h₁ : (fun j ω'' ↦ S.sel u₁ (evalModel g₁ id u₁) (π j ω'')) =
        fun j ↦ S.sel (fun ω'' ↦ u₁ (π j ω'')) (fun ω'' ↦ evalModel g₁ id u₁ (π j ω'')) :=
      funext fun j ↦ (S.comp_eq (π j) u₁ (evalModel g₁ id u₁)).symm
    rw [h₁] at hmz
    have hb₁' := rvLpNorm_ball_mono_local hr₀ hr₀r le_rfl hu₁ hu₀ hb₁
    have hle := hloc Ω P id (MeasurePreserving.id P) hg₁ hu₁ hb₁'
    have hJnn : 0 ≤ (J : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg J) _
    calc rvLpNorm P' p _
        ≤ K * (J : ℝ) ^ (-(1 / 2 : ℝ)) * rvLpNorm P p (S.sel u₁ (evalModel g₁ id u₁)) := hmz
      _ ≤ K * (J : ℝ) ^ (-(1 / 2 : ℝ)) * C :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg hK.le hJnn)
      _ = (K * C) * (J : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  · refine ⟨fun {g₁} hg₁ {u₁} hu₁ hgu₁ hb₁ ↦ ?_,
        fun Ω' _ P' _ J hJ π hπ {g₁} hg₁ {u₁} hu₁ hgu₁ hb₁ ↦ ?_⟩
    · have hb₁' := rvLpNorm_ball_mono_local hr₀ hr₀r le_rfl hu₁ hu₀ hb₁
      exact (norm_meanVec_le hp1 ((S.memLpGeTwo hu₁ hgu₁).memLp p hp)).trans
        (hloc Ω P id (MeasurePreserving.id P) hg₁ hu₁ hb₁')
    · exact rvLpNorm_sampleMeanVec_le hJ hp1
        (fun j ↦ (S.memLpGeTwo (hu₁ j) (hgu₁ j)).memLp p hp) fun j ↦
        hloc Ω' P' (π j) (hπ j) hg₁ (hu₁ j)
          (rvLpNorm_ball_mono_local hr₀ hr₀r le_rfl (hu₁ j)
            (hu₀.comp_measurePreserving (hπ j)) (hb₁ j))

/-- The state expectation $\mathbb{E}[u]$ (`meanVec P u`) and state sample mean $E(\bm u)$
(`sampleMeanVec u`) satisfy `IsEstimatorRegular` unconditionally for every admissibility predicate
`IsAdmissible`. -/
theorem isEstimatorRegular_meanVec_state {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop} :
    IsEstimatorRegular P IsAdmissible
      (fun u _ ↦ meanVec P u)
      (fun u _ ↦ sampleMeanVec u) :=
  isEstimatorRegular_meanVec_of_selector (stateSelector P IsAdmissible)

/-- Under uniform local $L^p$-boundedness `IsLocallyBoundedFamily P IsAdmissible`, the
model-output expectation $\mathbb{E}[g(u)]$ (`meanVec P gu`) and model-output sample mean
$E(g(\bm u))$ (`sampleMeanVec gu`) satisfy `IsEstimatorRegular`. -/
theorem isEstimatorRegular_meanVec_model {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible) :
    IsEstimatorRegular P IsAdmissible
      (fun _ gu ↦ meanVec P gu)
      (fun _ gu ↦ sampleMeanVec gu) :=
  isEstimatorRegular_meanVec_of_selector (modelSelector hAdm)

end MeanAndSelectorHelpers

/-! ### 4. (Cross-)Covariance Estimators and Ensemble Kalman Method Parameters -/

section CovarianceAndMethodEstimators

private lemma isEstimatorRegular_crossCov_of_selectors {Ω : Type u} [MeasurableSpace Ω]
    {du dg m n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (S₁ : ComponentSelector P IsAdmissible m)
    (S₂ : ComponentSelector P IsAdmissible n) :
    IsEstimatorRegular P IsAdmissible
      (fun u gu ↦ crossCovMatrix P (S₁.sel u gu) (S₂.sel u gu))
      (fun u gu ↦ sampleCrossCov (fun j ↦ S₁.sel (u j) (gu j))
        (fun j ↦ S₂.sel (u j) (gu j))) := by
  rw [isEstimatorRegular_iff]
  intro u₀ hu₀ p hp
  have hp1 : 1 ≤ p := by linarith
  have h2p : 2 ≤ 2 * p := by linarith
  obtain ⟨r₁, hr₁, d₁, hd₁, C₁, hC₁, hloc₁⟩ := S₁.local_bound hu₀ (2 * p) h2p
  obtain ⟨r₂, hr₂, d₂, hd₂, C₂, hC₂, hloc₂⟩ := S₂.local_bound hu₀ (2 * p) h2p
  let r := max (2 * p) (max r₁ r₂)
  have hr : 2 ≤ r := h2p.trans (le_max_left _ _)
  have h2pr : 2 * p ≤ r := le_max_left _ _
  have hr₁r : r₁ ≤ r := (le_max_left r₁ r₂).trans (le_max_right _ _)
  have hr₂r : r₂ ≤ r := (le_max_right r₁ r₂).trans (le_max_right _ _)
  let d := min d₁ d₂
  have hd : 0 < d := lt_min hd₁ hd₂
  let K : ℝ := 20 * max (m : ℝ) 1 * max (n : ℝ) 1 * √(2 * p - 1)
  have hK : 0 < K := by
    have : 0 < 2 * p - 1 := by linarith
    positivity
  refine ⟨r, hr, d, hd,
    8 * (C₁ + C₂), by positivity,
    K * (C₁ + C₂), mul_pos hK (add_pos hC₁ hC₂),
    K * (C₁ * C₂), mul_pos hK (mul_pos hC₁ hC₂),
    8 * C₁ * C₂, by positivity, ?_, ?_, ?_, ?_⟩
  · intro Ω' _ P' _ J hJ π hπ g₁ g₂ hg₁ hg₂ u₁ u₂ hu₁ hu₂ hgu₁ hgu₂ hb₁ hb₂
    refine ⟨memLpGeTwo_sampleCrossCov
      (fun j ↦ S₁.memLpGeTwo (hu₁ j) (hgu₁ j))
      (fun j ↦ S₂.memLpGeTwo (hu₁ j) (hgu₁ j)), ?_⟩
    have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hJ)
    let D := Finset.univ.sup' hne (fun k ↦ rvLpNorm P' r (u₁ k - u₂ k)) +
      Finset.univ.sup' hne (fun k ↦ rvLpNorm P' r (evalModel g₁ (π k) (u₁ k) -
        evalModel g₂ (π k) (u₂ k)))
    have hsub := rvLpNorm_sampleCrossCov_sub_le hJ (Du := D) (Dv := D) (Cv₁ := C₂) (Cu₂ := C₁) hp1
      (fun j ↦ (S₁.memLpGeTwo (hu₁ j) (hgu₁ j)).memLp (2 * p) h2p)
      (fun j ↦ (S₁.memLpGeTwo (hu₂ j) (hgu₂ j)).memLp (2 * p) h2p)
      (fun j ↦ (S₂.memLpGeTwo (hu₁ j) (hgu₁ j)).memLp (2 * p) h2p)
      (fun j ↦ (S₂.memLpGeTwo (hu₂ j) (hgu₂ j)).memLp (2 * p) h2p)
      (S₁.diff_sup_le hne h2p h2pr hu₁ hu₂ hgu₁ hgu₂)
      (S₂.diff_sup_le hne h2p h2pr hu₁ hu₂ hgu₁ hgu₂)
      (fun j ↦ hloc₂ Ω' P' (π j) (hπ j) hg₁ (hu₁ j)
        (rvLpNorm_ball_mono_local hr₂ hr₂r (min_le_right d₁ d₂) (hu₁ j)
          (hu₀.comp_measurePreserving (hπ j)) (hb₁ j)))
      (fun j ↦ hloc₁ Ω' P' (π j) (hπ j) hg₂ (hu₂ j)
        (rvLpNorm_ball_mono_local hr₁ hr₁r (min_le_left d₁ d₂) (hu₂ j)
          (hu₀.comp_measurePreserving (hπ j)) (hb₂ j)))
    exact hsub.trans_eq (by ring)
  · intro Ω' _ P' _ J hJ π hindep hπ g₁ g₂ hg₁ hg₂ u₁ u₂ hu₁ hu₂ hgu₁ hgu₂ hb₁ hb₂
    have hmz := rvLpNorm_sampleCrossCov_sub_sub_crossCovMatrix_le hJ hπ hindep
      (S₁.memLpGeTwo hu₁ hgu₁) (S₁.memLpGeTwo hu₂ hgu₂)
      (S₂.memLpGeTwo hu₁ hgu₁) (S₂.memLpGeTwo hu₂ hgu₂) hp
    have h₁₁ : (fun j ω'' ↦ S₁.sel u₁ (evalModel g₁ id u₁) (π j ω'')) =
        fun j ↦ S₁.sel (fun ω'' ↦ u₁ (π j ω'')) (fun ω'' ↦ evalModel g₁ id u₁ (π j ω'')) :=
      funext fun j ↦ (S₁.comp_eq (π j) u₁ (evalModel g₁ id u₁)).symm
    have h₁₂ : (fun j ω'' ↦ S₁.sel u₂ (evalModel g₂ id u₂) (π j ω'')) =
        fun j ↦ S₁.sel (fun ω'' ↦ u₂ (π j ω'')) (fun ω'' ↦ evalModel g₂ id u₂ (π j ω'')) :=
      funext fun j ↦ (S₁.comp_eq (π j) u₂ (evalModel g₂ id u₂)).symm
    have h₂₁ : (fun j ω'' ↦ S₂.sel u₁ (evalModel g₁ id u₁) (π j ω'')) =
        fun j ↦ S₂.sel (fun ω'' ↦ u₁ (π j ω'')) (fun ω'' ↦ evalModel g₁ id u₁ (π j ω'')) :=
      funext fun j ↦ (S₂.comp_eq (π j) u₁ (evalModel g₁ id u₁)).symm
    have h₂₂ : (fun j ω'' ↦ S₂.sel u₂ (evalModel g₂ id u₂) (π j ω'')) =
        fun j ↦ S₂.sel (fun ω'' ↦ u₂ (π j ω'')) (fun ω'' ↦ evalModel g₂ id u₂ (π j ω'')) :=
      funext fun j ↦ (S₂.comp_eq (π j) u₂ (evalModel g₂ id u₂)).symm
    rw [h₁₁, h₁₂, h₂₁, h₂₂] at hmz
    let D := rvLpNorm P r (u₁ - u₂) + rvLpNorm P r (evalModel g₁ id u₁ - evalModel g₂ id u₂)
    have hD0 : 0 ≤ D := add_nonneg (rvLpNorm_nonneg P r _) (rvLpNorm_nonneg P r _)
    have hdu : rvLpNorm P (2 * p)
        (fun ω ↦ S₁.sel u₁ (evalModel g₁ id u₁) ω - S₁.sel u₂ (evalModel g₂ id u₂) ω) ≤ D :=
      S₁.diff_le h2p h2pr hu₁ hu₂ hgu₁ hgu₂
    have hdv : rvLpNorm P (2 * p)
        (fun ω ↦ S₂.sel u₁ (evalModel g₁ id u₁) ω - S₂.sel u₂ (evalModel g₂ id u₂) ω) ≤ D :=
      S₂.diff_le h2p h2pr hu₁ hu₂ hgu₁ hgu₂
    have hv₁ : rvLpNorm P (2 * p) (S₂.sel u₁ (evalModel g₁ id u₁)) ≤ C₂ :=
      hloc₂ Ω P id (MeasurePreserving.id P) hg₁ hu₁
        (rvLpNorm_ball_mono_local hr₂ hr₂r (min_le_right d₁ d₂) hu₁ hu₀ hb₁)
    have hu₂_le : rvLpNorm P (2 * p) (S₁.sel u₂ (evalModel g₂ id u₂)) ≤ C₁ :=
      hloc₁ Ω P id (MeasurePreserving.id P) hg₂ hu₂
        (rvLpNorm_ball_mono_local hr₁ hr₁r (min_le_left d₁ d₂) hu₂ hu₀ hb₂)
    have hprod :
        rvLpNorm P (2 * p) (fun ω ↦
            S₁.sel u₁ (evalModel g₁ id u₁) ω - S₁.sel u₂ (evalModel g₂ id u₂) ω) *
          rvLpNorm P (2 * p) (S₂.sel u₁ (evalModel g₁ id u₁)) +
        rvLpNorm P (2 * p) (S₁.sel u₂ (evalModel g₂ id u₂)) *
          rvLpNorm P (2 * p) (fun ω ↦
            S₂.sel u₁ (evalModel g₁ id u₁) ω - S₂.sel u₂ (evalModel g₂ id u₂) ω) ≤
        D * C₂ + C₁ * D :=
      add_le_add
        (mul_le_mul hdu hv₁ (rvLpNorm_nonneg P _ _) hD0)
        (mul_le_mul hu₂_le hdv (rvLpNorm_nonneg P _ _) hC₁.le)
    have hJnn : 0 ≤ (J : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg J) _
    calc rvLpNorm P' p _
        ≤ K * (J : ℝ) ^ (-(1 / 2 : ℝ)) * (D * C₂ + C₁ * D) :=
          hmz.trans (mul_le_mul_of_nonneg_left hprod (mul_nonneg hK.le hJnn))
      _ = (K * (C₁ + C₂)) * (J : ℝ) ^ (-(1 / 2 : ℝ)) * D := by ring
  · intro Ω' _ P' _ J hJ π hindep hπ g₁ hg₁ u₁ hu₁ hgu₁ hb₁
    have hmz := rvLpNorm_sampleCrossCov_sub_crossCovMatrix_le hJ hπ hindep
      (S₁.memLpGeTwo hu₁ hgu₁) (S₂.memLpGeTwo hu₁ hgu₁) hp
    have h₁ : (fun j ω'' ↦ S₁.sel u₁ (evalModel g₁ id u₁) (π j ω'')) =
        fun j ↦ S₁.sel (fun ω'' ↦ u₁ (π j ω'')) (fun ω'' ↦ evalModel g₁ id u₁ (π j ω'')) :=
      funext fun j ↦ (S₁.comp_eq (π j) u₁ (evalModel g₁ id u₁)).symm
    have h₂ : (fun j ω'' ↦ S₂.sel u₁ (evalModel g₁ id u₁) (π j ω'')) =
        fun j ↦ S₂.sel (fun ω'' ↦ u₁ (π j ω'')) (fun ω'' ↦ evalModel g₁ id u₁ (π j ω'')) :=
      funext fun j ↦ (S₂.comp_eq (π j) u₁ (evalModel g₁ id u₁)).symm
    rw [h₁, h₂] at hmz
    have hx₁ : rvLpNorm P (2 * p) (S₁.sel u₁ (evalModel g₁ id u₁)) ≤ C₁ :=
      hloc₁ Ω P id (MeasurePreserving.id P) hg₁ hu₁
        (rvLpNorm_ball_mono_local hr₁ hr₁r (min_le_left d₁ d₂) hu₁ hu₀ hb₁)
    have hy₁ : rvLpNorm P (2 * p) (S₂.sel u₁ (evalModel g₁ id u₁)) ≤ C₂ :=
      hloc₂ Ω P id (MeasurePreserving.id P) hg₁ hu₁
        (rvLpNorm_ball_mono_local hr₂ hr₂r (min_le_right d₁ d₂) hu₁ hu₀ hb₁)
    have hJnn : 0 ≤ (J : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg J) _
    calc rvLpNorm P' p _
        ≤ K * (J : ℝ) ^ (-(1 / 2 : ℝ)) * (C₁ * C₂) :=
          hmz.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul hx₁ hy₁ (rvLpNorm_nonneg P _ _) hC₁.le) (mul_nonneg hK.le hJnn))
      _ = (K * (C₁ * C₂)) * (J : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  · refine ⟨fun {g₁} hg₁ {u₁} hu₁ hgu₁ hb₁ ↦ ?_,
        fun Ω' _ P' _ J hJ π hπ {g₁} hg₁ {u₁} hu₁ hgu₁ hb₁ ↦ ?_⟩
    · have hm₁ := S₁.memLpGeTwo hu₁ hgu₁
      have hm₂ := S₂.memLpGeTwo hu₁ hgu₁
      have hm₁_two : MemLp (S₁.sel u₁ (evalModel g₁ id u₁)) 2 P := by
        simpa only [ENNReal.ofReal_ofNat] using hm₁.memLp 2 le_rfl
      have hm₂_two : MemLp (S₂.sel u₁ (evalModel g₁ id u₁)) 2 P := by
        simpa only [ENNReal.ofReal_ofNat] using hm₂.memLp 2 le_rfl
      have hx₁ : rvLpNorm P 2 (S₁.sel u₁ (evalModel g₁ id u₁)) ≤ C₁ :=
        (rvLpNorm_le_of_le two_pos h2p (hm₁.memLp (2 * p) h2p)).trans
          (hloc₁ Ω P id (MeasurePreserving.id P) hg₁ hu₁
            (rvLpNorm_ball_mono_local hr₁ hr₁r (min_le_left d₁ d₂) hu₁ hu₀ hb₁))
      have hy₁ : rvLpNorm P 2 (S₂.sel u₁ (evalModel g₁ id u₁)) ≤ C₂ :=
        (rvLpNorm_le_of_le two_pos h2p (hm₂.memLp (2 * p) h2p)).trans
          (hloc₂ Ω P id (MeasurePreserving.id P) hg₁ hu₁
            (rvLpNorm_ball_mono_local hr₂ hr₂r (min_le_right d₁ d₂) hu₁ hu₀ hb₁))
      calc ‖crossCovMatrix P (S₁.sel u₁ (evalModel g₁ id u₁))
              (S₂.sel u₁ (evalModel g₁ id u₁))‖
          ≤ rvLpNorm P 2 (S₁.sel u₁ (evalModel g₁ id u₁)) *
              rvLpNorm P 2 (S₂.sel u₁ (evalModel g₁ id u₁)) :=
            norm_crossCovMatrix_le hm₁_two hm₂_two
        _ ≤ C₁ * C₂ := mul_le_mul hx₁ hy₁ (rvLpNorm_nonneg P 2 _) hC₁.le
        _ ≤ 8 * C₁ * C₂ := by nlinarith [mul_pos hC₁ hC₂]
    · exact rvLpNorm_sampleCrossCov_le hJ hp1
        (fun j ↦ (S₁.memLpGeTwo (hu₁ j) (hgu₁ j)).memLp (2 * p) h2p)
        (fun j ↦ (S₂.memLpGeTwo (hu₁ j) (hgu₁ j)).memLp (2 * p) h2p)
        (fun j ↦ hloc₁ Ω' P' (π j) (hπ j) hg₁ (hu₁ j)
          (rvLpNorm_ball_mono_local hr₁ hr₁r (min_le_left d₁ d₂) (hu₁ j)
            (hu₀.comp_measurePreserving (hπ j)) (hb₁ j)))
        (fun j ↦ hloc₂ Ω' P' (π j) (hπ j) hg₁ (hu₁ j)
          (rvLpNorm_ball_mono_local hr₂ hr₂r (min_le_right d₁ d₂) (hu₁ j)
            (hu₀.comp_measurePreserving (hπ j)) (hb₁ j)))

/-- The state covariance $\mathbb{C}[u]$ (`crossCovMatrix P u u`) and state sample covariance
$C(\bm u)$ (`sampleCov u`), valued in `Matrix (Fin du) (Fin du) ℝ`, satisfy `IsEstimatorRegular`
unconditionally for every admissibility predicate `IsAdmissible`. -/
theorem isEstimatorRegular_cov_state {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop} :
    IsEstimatorRegular P IsAdmissible
      (fun u _ ↦ crossCovMatrix P u u)
      (fun u _ ↦ sampleCov u) :=
  isEstimatorRegular_crossCov_of_selectors (stateSelector P IsAdmissible)
    (stateSelector P IsAdmissible)

/-- The state covariance $\mathbb{C}[u]$ (`selfAdjointCov P u`) and state sample covariance
$C(\bm u)$ (`selfAdjointSampleCov u`), valued in `selfAdjoint (Matrix (Fin du) (Fin du) ℝ)`,
satisfy `IsEstimatorRegular` unconditionally for every admissibility predicate `IsAdmissible`. -/
theorem isEstimatorRegular_selfAdjointCov_state {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop} :
    IsEstimatorRegular P IsAdmissible
      (fun u _ ↦ selfAdjointCov P u)
      (fun u _ ↦ selfAdjointSampleCov u) :=
  isEstimatorRegular_of_selfAdjoint_coe
    (d := du)
    (IsAdmissible := IsAdmissible)
    (Θ_mat := fun u _ ↦ crossCovMatrix P u u)
    (thetaHat_mat := fun u _ ↦ sampleCov u)
    (Θ_sa := fun u _ ↦ selfAdjointCov P u)
    (thetaHat_sa := fun u _ ↦ selfAdjointSampleCov u)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (@isEstimatorRegular_cov_state Ω _ du dg P _ IsAdmissible)

/-- Under uniform local $L^p$-boundedness `IsLocallyBoundedFamily P IsAdmissible`, the
model-output covariance $\mathbb{C}[g(u)]$ (`crossCovMatrix P gu gu`) and model-output sample
covariance $C(g(\bm u))$ (`sampleCov gu`), valued in `Matrix (Fin dg) (Fin dg) ℝ`, satisfy
`IsEstimatorRegular`. -/
theorem isEstimatorRegular_cov_model {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible) :
    IsEstimatorRegular P IsAdmissible
      (fun _ gu ↦ crossCovMatrix P gu gu)
      (fun _ gu ↦ sampleCov gu) :=
  isEstimatorRegular_crossCov_of_selectors (modelSelector hAdm) (modelSelector hAdm)

/-- Under uniform local $L^p$-boundedness `IsLocallyBoundedFamily P IsAdmissible`, the
model-output covariance $\mathbb{C}[g(u)]$ (`selfAdjointCov P gu`) and model-output sample
covariance $C(g(\bm u))$ (`selfAdjointSampleCov gu`), valued in
`selfAdjoint (Matrix (Fin dg) (Fin dg) ℝ)`, satisfy `IsEstimatorRegular`. -/
theorem isEstimatorRegular_selfAdjointCov_model {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible) :
    IsEstimatorRegular P IsAdmissible
      (fun _ gu ↦ selfAdjointCov P gu)
      (fun _ gu ↦ selfAdjointSampleCov gu) :=
  isEstimatorRegular_of_selfAdjoint_coe
    (Θ_mat := fun _ gu ↦ crossCovMatrix P gu gu)
    (thetaHat_mat := fun _ gu ↦ sampleCov gu)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (isEstimatorRegular_cov_model hAdm)

/-- Under uniform local $L^p$-boundedness `IsLocallyBoundedFamily P IsAdmissible`, the
state-to-model cross-covariance $\mathbb{C}[u, g(u)]$ (`crossCovMatrix P u gu`) and sample
cross-covariance $C(\bm u, g(\bm u))$ (`sampleCrossCov u gu`), valued in
`Matrix (Fin du) (Fin dg) ℝ`, satisfy `IsEstimatorRegular`. -/
theorem isEstimatorRegular_crossCov_state_model {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible) :
    IsEstimatorRegular P IsAdmissible
      (fun u gu ↦ crossCovMatrix P u gu)
      (fun u gu ↦ sampleCrossCov u gu) :=
  isEstimatorRegular_crossCov_of_selectors (stateSelector P IsAdmissible) (modelSelector hAdm)

/-- Under `IsLocallyBoundedFamily P IsAdmissible`, the deterministic ensemble Kalman filter
(DEnKF) interaction parameter $(\mathbb{E}[g(u)], \mathbb{C}[g(u)])$ and sample estimator
$(E(g(\bm u)), C(g(\bm u)))$ satisfy `IsEstimatorRegular`. -/
theorem isEstimatorRegular_denkfTheta {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible) :
    IsEstimatorRegular P IsAdmissible
      (fun _ gu ↦ (meanVec P gu, selfAdjointCov P gu))
      (fun _ gu ω' ↦ (sampleMeanVec gu ω', selfAdjointSampleCov gu ω')) :=
  isEstimatorRegular_prod
    (Θ₁ := fun _ gu ↦ meanVec P gu)
    (thetaHat₁ := fun _ gu ↦ sampleMeanVec gu)
    (isEstimatorRegular_meanVec_model hAdm)
    (isEstimatorRegular_selfAdjointCov_model hAdm)

/-- Under `IsLocallyBoundedFamily P IsAdmissible`, the ensemble Kalman inversion (EKI)
interaction parameter $(\mathbb{C}[g(u)], \mathbb{C}[u, g(u)])$ and sample estimator
$(C(g(\bm u)), C(\bm u, g(\bm u)))$ satisfy `IsEstimatorRegular`. -/
theorem isEstimatorRegular_ekiTheta {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible) :
    IsEstimatorRegular P IsAdmissible
      (fun u gu ↦ (selfAdjointCov P gu, crossCovMatrix P u gu))
      (fun u gu ω' ↦ (selfAdjointSampleCov gu ω', sampleCrossCov u gu ω')) :=
  isEstimatorRegular_prod
    (Θ₁ := fun _ gu ↦ selfAdjointCov P gu)
    (thetaHat₁ := fun _ gu ↦ selfAdjointSampleCov gu)
    (isEstimatorRegular_selfAdjointCov_model hAdm)
    (isEstimatorRegular_crossCov_state_model hAdm)

/-- Under `IsLocallyBoundedFamily P IsAdmissible`, the ensemble Kalman sampling (EKS)
interaction parameter $(\mathbb{C}[u], \mathbb{C}[u, g(u)])$ and sample estimator
$(C(\bm u), C(\bm u, g(\bm u)))$ satisfy `IsEstimatorRegular`. -/
theorem isEstimatorRegular_eksTheta {Ω : Type u} [MeasurableSpace Ω] {du dg : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {IsAdmissible : (EuclideanSpace ℝ (Fin du) → Ω → EuclideanSpace ℝ (Fin dg)) → Prop}
    (hAdm : IsLocallyBoundedFamily P IsAdmissible) :
    IsEstimatorRegular P IsAdmissible
      (fun u gu ↦ (selfAdjointCov P u, crossCovMatrix P u gu))
      (fun u gu ω' ↦ (selfAdjointSampleCov u ω', sampleCrossCov u gu ω')) :=
  isEstimatorRegular_prod
    (Θ₁ := fun u _ ↦ selfAdjointCov P u)
    (thetaHat₁ := fun u _ ↦ selfAdjointSampleCov u)
    isEstimatorRegular_selfAdjointCov_state
    (isEstimatorRegular_crossCov_state_model hAdm)

end CovarianceAndMethodEstimators

end Papers.arxiv_2405_10146
