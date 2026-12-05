module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2405_07224.Shahshahani
public import TauCeti.Geometry.Manifold.Riemannian.Induced

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Multi-Player Effective Product Shahshahani Metric and Block Matrices

This module constructs the multi-player open corner of cube `openCornerWeights a₀`
($\mathcal{C}^\circ = \prod_i \mathcal{C}_i^\circ$), equips it with the product effective
Shahshahani Riemannian metric `effProdShahMetric a₀` via Akin's map `akinEffWeightsMap a₀`, and
establishes the block-diagonal matrix representation `effProdShahMatrix`, its Sherman–Morrison
inverse `effProdShahInvMatrix`, positive-definiteness, and determinant formula (`App-Reduction.tex`,
`App-RD.tex`).

## Main declarations

- `Papers.arxiv_2405_07224.effWeights_eq_sum_smul_effBasisVec`: coordinate basis expansion in
  `EffWeights A a₀`.
- `Papers.arxiv_2405_07224.openCornerWeights`,
  `Papers.arxiv_2405_07224.akinEffWeightsMap`,
  `Papers.arxiv_2405_07224.effProdShahMetric`: open submanifold and smooth Riemannian metric.
- `Papers.arxiv_2405_07224.effProdShahMatrix`,
  `Papers.arxiv_2405_07224.effProdShahInvMatrix`,
  `Papers.arxiv_2405_07224.det_effProdShahMatrix`,
  `Papers.arxiv_2405_07224.effProdShahMatrix_posDef`: block-diagonal metric tensor, inverse,
  determinant, and positive-definiteness.
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open scoped Bundle ContDiff Manifold Matrix RealInnerProductSpace

section EffectiveProductMetric

variable {ι : Type*} {A : ι → Type*}

/-- Effective weights equal the finite sum of their coordinates along `effBasisVec`. -/
theorem effWeights_eq_sum_smul_effBasisVec [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) (v : EffWeights A a₀) :
    v = ∑ i : ι, ∑ μ : EffAction A a₀ i, v i μ • effBasisVec a₀ i μ := by
  ext i μ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, effBasisVec_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hνμ; simp [hνμ.symm]
    · intro hmem; exact (hmem (Finset.mem_univ μ)).elim
  · intro j _ hji
    exact Finset.sum_eq_zero fun ν _ ↦ by simp [hji.symm]
  · intro hmem; exact (hmem (Finset.mem_univ i)).elim

/-- Multi-player open corner of cube $\mathcal{C}^\circ = \prod_i \mathcal{C}_i^\circ$ as an
open submanifold of `EffWeights A a₀`. -/
def openCornerWeights [Finite ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) : TopologicalSpace.Opens (EffWeights A a₀) :=
  ⟨openCornerOfCube a₀, isOpen_openCornerOfCube a₀⟩

@[simp]
theorem mem_openCornerWeights_iff [Finite ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) {xe : EffWeights A a₀} :
    xe ∈ openCornerWeights a₀ ↔ xe ∈ openCornerOfCube a₀ :=
  Iff.rfl

/-- Multi-player Akin map $x \mapsto (2\sqrt{x_{i,a}})_{i,a}$ on `openCornerWeights a₀` into
`EuclideanSpace ℝ (Σ i, A i)`. -/
noncomputable def akinEffWeightsMap [Finite ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) (xe : openCornerWeights a₀) :
    EuclideanSpace ℝ (Σ i, A i) :=
  (EuclideanSpace.equiv (Σ i, A i) ℝ).symm fun p ↦ 2 * Real.sqrt (iotaZero a₀ xe.1 p.1 p.2)

private theorem hasFDerivAt_akinEffWeightsRaw [Finite ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) {xe : EffWeights A a₀}
    (hxe : xe ∈ openCornerOfCube a₀) :
    HasFDerivAt
      (fun ye : EffWeights A a₀ ↦
        ((EuclideanSpace.equiv (Σ i, A i) ℝ).symm
          fun p ↦ 2 * Real.sqrt (iotaZero a₀ ye p.1 p.2) : EuclideanSpace ℝ (Σ i, A i)))
      (((EuclideanSpace.equiv (Σ i, A i) ℝ).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun p : Σ i, A i ↦
          ((1 / Real.sqrt (iotaZero a₀ xe p.1 p.2)) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A p.1 ↦ ℝ) p.2).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ A j → ℝ) p.1))).comp
            (iotaZeroCLM a₀)))
      xe := by
  let _ := Fintype.ofFinite ι
  have hxpos : ∀ i a, 0 < iotaZero a₀ xe i a :=
    fun i a ↦ ((iotaZero_mem_interiorSimplexWeights_iff a₀ xe).mpr hxe i).1 a
  have hpi : HasFDerivAt (fun ye : EffWeights A a₀ ↦ fun p : Σ i, A i ↦
        2 * Real.sqrt (iotaZero a₀ ye p.1 p.2))
      (ContinuousLinearMap.pi fun p : Σ i, A i ↦
        ((1 / Real.sqrt (iotaZero a₀ xe p.1 p.2)) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A p.1 ↦ ℝ) p.2).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ A j → ℝ) p.1))).comp
          (iotaZeroCLM a₀)) xe := by
    refine hasFDerivAt_pi.mpr fun p ↦ ?_
    have hcoord : HasFDerivAt (fun ye : EffWeights A a₀ ↦ iotaZero a₀ ye p.1 p.2)
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A p.1 ↦ ℝ) p.2).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ A j → ℝ) p.1)).comp
          (iotaZeroCLM a₀)) xe :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A p.1 ↦ ℝ) p.2).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ A j → ℝ) p.1)).hasFDerivAt).comp xe
        (hasFDerivAt_iotaZero a₀ xe)
    have hsqrt :=
      ((Real.hasDerivAt_sqrt (hxpos p.1 p.2).ne').comp_hasFDerivAt xe hcoord).const_mul 2
    refine hsqrt.congr_fderiv ?_
    ext v
    have hsq : Real.sqrt (iotaZero a₀ xe p.1 p.2) ≠ 0 := (Real.sqrt_pos.mpr (hxpos p.1 p.2)).ne'
    simp only [smul_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    field_simp [hsq]
  exact ((EuclideanSpace.equiv (Σ i, A i) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp xe hpi

theorem contMDiff_akinEffWeightsMap [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) :
    ContMDiff 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EuclideanSpace ℝ (Σ i, A i)) (⊤ + 1 : ℕ∞ω)
      (akinEffWeightsMap a₀) := by
  intro xe
  have hxpos : ∀ i a, 0 < iotaZero a₀ xe.1 i a :=
    fun i a ↦ ((iotaZero_mem_interiorSimplexWeights_iff a₀ xe.1).mpr xe.2 i).1 a
  have hpi : ContDiffAt ℝ ⊤
      (fun ye : EffWeights A a₀ ↦ fun p : Σ i, A i ↦
        2 * Real.sqrt (iotaZero a₀ ye p.1 p.2)) xe.1 := by
    refine contDiffAt_pi.mpr fun p ↦ ?_
    have hcoord : ContDiffAt ℝ ⊤ (fun ye : EffWeights A a₀ ↦ iotaZero a₀ ye p.1 p.2) xe.1 :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A p.1 ↦ ℝ) p.2).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ A j → ℝ) p.1)).contDiff.comp
        (contDiff_iotaZero a₀)).contDiffAt
    have hsqrt : ContDiffAt ℝ ⊤ Real.sqrt (iotaZero a₀ xe.1 p.1 p.2) := by
      simpa using (Real.contDiffAt_sqrt (hxpos p.1 p.2).ne' (n := (⊤ : ℕ∞ω)))
    exact contDiffAt_const.mul (hsqrt.comp xe.1 hcoord)
  have hraw : ContDiffAt ℝ ⊤
      (fun ye : EffWeights A a₀ ↦
        ((EuclideanSpace.equiv (Σ i, A i) ℝ).symm
          fun p ↦ 2 * Real.sqrt (iotaZero a₀ ye p.1 p.2) : EuclideanSpace ℝ (Σ i, A i)))
      xe.1 :=
    ((EuclideanSpace.equiv (Σ i, A i) ℝ).symm.toContinuousLinearMap.contDiff.contDiffAt).comp
      xe.1 hpi
  have htop : (⊤ + 1 : ℕ∞ω) = ⊤ := by simp
  rw [htop]
  exact hraw.contMDiffAt.comp xe (contMDiff_subtype_val xe)

theorem mvfderiv_akinEffWeightsMap_apply [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) (xe : openCornerWeights a₀)
    (v : TangentSpace 𝓘(ℝ, EffWeights A a₀) xe) (i : ι) (a : A i) :
    (mvfderiv 𝓘(ℝ, EffWeights A a₀) (akinEffWeightsMap a₀) xe v) ⟨i, a⟩ =
      iotaZeroLinear a₀
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffWeights A a₀)
          (TauCeti.Manifold.tangentSpaceOpenEquiv xe v)) i a /
      Real.sqrt (iotaZero a₀ xe.1 i a) := by
  have hfd := hasFDerivAt_akinEffWeightsRaw a₀ xe.2
  have hmd : MDifferentiableAt 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EuclideanSpace ℝ (Σ j, A j))
      (fun ye : EffWeights A a₀ ↦
        ((EuclideanSpace.equiv (Σ j, A j) ℝ).symm
          fun p ↦ 2 * Real.sqrt (iotaZero a₀ ye p.1 p.2) : EuclideanSpace ℝ (Σ j, A j)))
      xe.1 :=
    hfd.differentiableAt.mdifferentiableAt
  have hsub : MDifferentiableAt 𝓘(ℝ, EffWeights A a₀) 𝓘(ℝ, EffWeights A a₀)
      (Subtype.val : openCornerWeights a₀ → EffWeights A a₀) xe :=
    contMDiff_subtype_val.mdifferentiable one_ne_zero xe
  have hcomp : akinEffWeightsMap a₀ =
      (fun ye : EffWeights A a₀ ↦
        ((EuclideanSpace.equiv (Σ j, A j) ℝ).symm
          fun p ↦ 2 * Real.sqrt (iotaZero a₀ ye p.1 p.2) : EuclideanSpace ℝ (Σ j, A j))) ∘
        Subtype.val := rfl
  rw [mvfderiv_apply_eq_mfderiv_apply, hcomp, mfderiv_comp_apply xe hmd hsub v,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply, hfd.fderiv]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
  change (1 / Real.sqrt (iotaZero a₀ xe.1 i a)) *
    iotaZeroLinear a₀
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffWeights A a₀)
        (TauCeti.Manifold.tangentSpaceOpenEquiv xe v)) i a = _
  ring

theorem injective_mvfderiv_akinEffWeightsMap [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) (xe : openCornerWeights a₀) :
    Function.Injective (mvfderiv 𝓘(ℝ, EffWeights A a₀) (akinEffWeightsMap a₀) xe) := by
  intro v w hvw
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv xe).injective
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffWeights A a₀)).injective
  ext i μ
  have hμ := congrArg (fun z : EuclideanSpace ℝ (Σ j, A j) ↦ z ⟨i, μ.1⟩) hvw
  rw [mvfderiv_akinEffWeightsMap_apply, mvfderiv_akinEffWeightsMap_apply,
    iotaZeroLinear_apply_eff, iotaZeroLinear_apply_eff] at hμ
  have hxpos : 0 < iotaZero a₀ xe.1 i μ.1 :=
    ((iotaZero_mem_interiorSimplexWeights_iff a₀ xe.1).mpr xe.2 i).1 μ.1
  exact (div_left_inj₀ (Real.sqrt_pos.mpr hxpos).ne').mp hμ

/-- Product effective Shahshahani Riemannian metric on `openCornerWeights a₀`
(`Body/Decomposition.tex`, `App-RD.tex`). -/
noncomputable def effProdShahMetric [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EffWeights A a₀) ⊤ (EffWeights A a₀)
      (fun xe : openCornerWeights a₀ ↦ TangentSpace 𝓘(ℝ, EffWeights A a₀) xe) :=
  TauCeti.inducedRiemannianMetric (akinEffWeightsMap a₀) (contMDiff_akinEffWeightsMap a₀)
    (injective_mvfderiv_akinEffWeightsMap a₀)

theorem effProdShahMetric_inner [Fintype ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) (xe : openCornerWeights a₀)
    (v w : TangentSpace 𝓘(ℝ, EffWeights A a₀) xe) :
    (effProdShahMetric a₀).inner xe v w =
      let v' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffWeights A a₀)
        (TauCeti.Manifold.tangentSpaceOpenEquiv xe v)
      let w' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffWeights A a₀)
        (TauCeti.Manifold.tangentSpaceOpenEquiv xe w)
      ∑ i : ι,
        ((∑ μ : EffAction A a₀ i, v' i μ * w' i μ / xe.1 i μ) +
          (∑ μ : EffAction A a₀ i, v' i μ) * (∑ ν : EffAction A a₀ i, w' i ν) /
            (1 - ∑ ρ : EffAction A a₀ i, xe.1 i ρ)) := by
  let v' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffWeights A a₀)
    (TauCeti.Manifold.tangentSpaceOpenEquiv xe v)
  let w' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffWeights A a₀)
    (TauCeti.Manifold.tangentSpaceOpenEquiv xe w)
  rw [effProdShahMetric, TauCeti.inducedRiemannianMetric_inner, PiLp.inner_apply,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_base_add_sum_eff a₀ i, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [mvfderiv_akinEffWeightsMap_apply, mvfderiv_akinEffWeightsMap_apply,
      iotaZeroLinear_apply_eff, iotaZeroLinear_apply_eff, iotaZero_apply_eff]
    have hmul : Real.sqrt (xe.1 i μ) * Real.sqrt (xe.1 i μ) = xe.1 i μ :=
      Real.mul_self_sqrt ((xe.2 i).1 μ).le
    simp only [RCLike.inner_apply, conj_trivial]
    change w' i μ / Real.sqrt (xe.1 i μ) * (v' i μ / Real.sqrt (xe.1 i μ)) =
      v' i μ * w' i μ / xe.1 i μ
    calc
      w' i μ / Real.sqrt (xe.1 i μ) * (v' i μ / Real.sqrt (xe.1 i μ)) =
          v' i μ * w' i μ / (Real.sqrt (xe.1 i μ) * Real.sqrt (xe.1 i μ)) := by ring
      _ = v' i μ * w' i μ / xe.1 i μ := by rw [hmul]
  · rw [mvfderiv_akinEffWeightsMap_apply, mvfderiv_akinEffWeightsMap_apply,
      iotaZeroLinear_apply_base, iotaZeroLinear_apply_base, iotaZero_apply_base]
    have hmul : Real.sqrt (1 - ∑ ρ : EffAction A a₀ i, xe.1 i ρ) *
        Real.sqrt (1 - ∑ ρ : EffAction A a₀ i, xe.1 i ρ) =
        1 - ∑ ρ : EffAction A a₀ i, xe.1 i ρ :=
      Real.mul_self_sqrt (sub_pos.mpr (xe.2 i).2).le
    simp only [RCLike.inner_apply, conj_trivial]
    change (-∑ ν : EffAction A a₀ i, w' i ν) / Real.sqrt (1 - ∑ ρ, xe.1 i ρ) *
        ((-∑ μ : EffAction A a₀ i, v' i μ) / Real.sqrt (1 - ∑ ρ, xe.1 i ρ)) =
      (∑ μ, v' i μ) * (∑ ν, w' i ν) / (1 - ∑ ρ, xe.1 i ρ)
    calc
      (-∑ ν, w' i ν) / Real.sqrt (1 - ∑ ρ, xe.1 i ρ) *
          ((-∑ μ, v' i μ) / Real.sqrt (1 - ∑ ρ, xe.1 i ρ)) =
          (∑ μ, v' i μ) * (∑ ν, w' i ν) /
            (Real.sqrt (1 - ∑ ρ, xe.1 i ρ) * Real.sqrt (1 - ∑ ρ, xe.1 i ρ)) := by ring
      _ = _ := by rw [hmul]

/-- Block-diagonal effective Shahshahani metric matrix across all players. -/
noncomputable def effProdShahMatrix [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) (xe : EffWeights A a₀) :
    Matrix (Σ i, EffAction A a₀ i) (Σ i, EffAction A a₀ i) ℝ :=
  Matrix.blockDiagonal' fun i ↦ effShahMatrix (a₀ i) (xe i)

@[simp]
theorem effProdShahMatrix_apply_eq [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) (xe : EffWeights A a₀) (i : ι)
    (μ ν : EffAction A a₀ i) :
    effProdShahMatrix a₀ xe ⟨i, μ⟩ ⟨i, ν⟩ = effShahMatrix (a₀ i) (xe i) μ ν :=
  Matrix.blockDiagonal'_apply_eq (fun k ↦ effShahMatrix (a₀ k) (xe k)) i μ ν

@[simp]
theorem effProdShahMatrix_apply_ne [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) (xe : EffWeights A a₀) {i j : ι}
    (h : i ≠ j) (μ : EffAction A a₀ i) (ν : EffAction A a₀ j) :
    effProdShahMatrix a₀ xe ⟨i, μ⟩ ⟨j, ν⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne (fun k ↦ effShahMatrix (a₀ k) (xe k)) μ ν h

/-- Block-diagonal inverse effective Shahshahani metric matrix across all players. -/
def effProdShahInvMatrix [DecidableEq ι] [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    (xe : EffWeights A a₀) :
    Matrix (Σ i, EffAction A a₀ i) (Σ i, EffAction A a₀ i) ℝ :=
  Matrix.blockDiagonal' fun i ↦ effShahInvMatrix (a₀ i) (xe i)

@[simp]
theorem effProdShahInvMatrix_apply_eq [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) (xe : EffWeights A a₀) (i : ι) (μ ν : EffAction A a₀ i) :
    effProdShahInvMatrix a₀ xe ⟨i, μ⟩ ⟨i, ν⟩ = effShahInvMatrix (a₀ i) (xe i) μ ν :=
  Matrix.blockDiagonal'_apply_eq (fun k ↦ effShahInvMatrix (a₀ k) (xe k)) i μ ν

@[simp]
theorem effProdShahInvMatrix_apply_ne [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) (xe : EffWeights A a₀) {i j : ι}
    (h : i ≠ j) (μ : EffAction A a₀ i) (ν : EffAction A a₀ j) :
    effProdShahInvMatrix a₀ xe ⟨i, μ⟩ ⟨j, ν⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne (fun k ↦ effShahInvMatrix (a₀ k) (xe k)) μ ν h

theorem effProdShahMatrix_mul_inv [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) {xe : EffWeights A a₀}
    (hx_ne : ∀ i μ, xe i μ ≠ 0) (hx0 : ∀ i, 1 - ∑ ρ, xe i ρ ≠ 0) :
    effProdShahMatrix a₀ xe * effProdShahInvMatrix a₀ xe = 1 := by
  rw [effProdShahMatrix, effProdShahInvMatrix, ← Matrix.blockDiagonal'_mul]
  have hblk : (fun i : ι ↦ effShahMatrix (a₀ i) (xe i) * effShahInvMatrix (a₀ i) (xe i)) =
      (1 : ∀ i : ι, Matrix (EffAction A a₀ i) (EffAction A a₀ i) ℝ) := by
    ext i μ ν
    exact congrFun (congrFun (effShahMatrix_mul_inv (a₀ i) (hx_ne i) (hx0 i)) μ) ν
  rw [hblk, Matrix.blockDiagonal'_one]

theorem effProdShahInvMatrix_mul [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) {xe : EffWeights A a₀}
    (hx_ne : ∀ i μ, xe i μ ≠ 0) (hx0 : ∀ i, 1 - ∑ ρ, xe i ρ ≠ 0) :
    effProdShahInvMatrix a₀ xe * effProdShahMatrix a₀ xe = 1 := by
  rw [effProdShahInvMatrix, effProdShahMatrix, ← Matrix.blockDiagonal'_mul]
  have hblk : (fun i : ι ↦ effShahInvMatrix (a₀ i) (xe i) * effShahMatrix (a₀ i) (xe i)) =
      (1 : ∀ i : ι, Matrix (EffAction A a₀ i) (EffAction A a₀ i) ℝ) := by
    ext i μ ν
    exact congrFun (congrFun (effShahInvMatrix_mul (a₀ i) (hx_ne i) (hx0 i)) μ) ν
  rw [hblk, Matrix.blockDiagonal'_one]

theorem det_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o] {m' : o → Type*}
    [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)] {R : Type*} [CommRing R]
    (M : ∀ i, Matrix (m' i) (m' i) R) :
    (Matrix.blockDiagonal' M).det = ∏ i : o, (M i).det := by
  let e : o ≃ Fin (Fintype.card o) := Fintype.equivFin o
  let b : (Σ i, m' i) → Fin (Fintype.card o) := fun p ↦ e p.1
  have htri : (Matrix.blockDiagonal' M).BlockTriangular b := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hlt
    have hne : i ≠ j := fun h ↦ by subst h; exact hlt.false
    exact Matrix.blockDiagonal'_apply_ne M x y hne
  rw [Matrix.BlockTriangular.det_fintype htri, ← Fintype.prod_equiv e.symm
    (fun k ↦ ((Matrix.blockDiagonal' M).toSquareBlock b k).det) (fun i ↦ (M i).det)]
  intro k
  let σ : {p : Σ i, m' i // b p = k} ≃ m' (e.symm k) :=
    { toFun := fun ⟨⟨i, x⟩, hi⟩ ↦ by
        have h : i = e.symm k := (e.symm_apply_eq.mpr hi.symm).symm
        exact h ▸ x
      invFun := fun x ↦ ⟨⟨e.symm k, x⟩, by simp [b]⟩
      left_inv := by
        rintro ⟨⟨i, x⟩, hi⟩
        have h : i = e.symm k := (e.symm_apply_eq.mpr hi.symm).symm
        subst h
        rfl
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_reindex_self σ]
  congr 1
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk,
    Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.blockDiagonal'_apply_eq, σ]

theorem det_effProdShahMatrix [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) {xe : EffWeights A a₀}
    (hx_ne : ∀ i μ, xe i μ ≠ 0) (hx0 : ∀ i, 1 - ∑ ρ, xe i ρ ≠ 0) :
    (effProdShahMatrix a₀ xe).det =
      ∏ i : ι, ((1 - ∑ ρ : EffAction A a₀ i, xe i ρ) * ∏ μ : EffAction A a₀ i, xe i μ)⁻¹ := by
  rw [effProdShahMatrix, det_blockDiagonal']
  exact Finset.prod_congr rfl fun i _ ↦ det_effShahMatrix (a₀ i) (hx_ne i) (hx0 i)

theorem effProdShahMatrix_posDef [Finite ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) {xe : EffWeights A a₀}
    (hxe : xe ∈ openCornerOfCube a₀) :
    (effProdShahMatrix a₀ xe).PosDef := by
  let _ := Fintype.ofFinite ι
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, star_trivial, effProdShahMatrix,
      Matrix.blockDiagonal'_apply]
    rcases p with ⟨i, μ⟩; rcases q with ⟨j, ν⟩
    by_cases h : i = j
    · subst h
      simp only [dite_true, effShahMatrix_apply]
      by_cases hμν : μ = ν <;> simp [hμν, eq_comm]
    · simp [h, Ne.symm h]
  · have hquad : (star v) ⬝ᵥ (effProdShahMatrix a₀ xe *ᵥ v) =
        ∑ i : ι, (star (fun μ ↦ v ⟨i, μ⟩)) ⬝ᵥ
          (effShahMatrix (a₀ i) (xe i) *ᵥ (fun μ ↦ v ⟨i, μ⟩)) := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sigma, effProdShahMatrix]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
      congr 1
      rw [Fintype.sum_eq_single i]
      · refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Matrix.blockDiagonal'_apply_eq]
      · intro j hj
        exact Finset.sum_eq_zero fun ν _ ↦ by
          rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj.symm, zero_mul]
    rw [hquad]
    obtain ⟨⟨i₀, μ₀⟩, hne⟩ := Function.ne_iff.mp hv
    have hi₀_ne : (fun μ ↦ v ⟨i₀, μ⟩) ≠ 0 := fun h ↦ hne (congrFun h μ₀)
    have hpd : ∀ i : ι, (effShahMatrix (a₀ i) (xe i)).PosDef :=
      fun i ↦ effShahMatrix_posDef (a₀ i) ((mem_openCornerOfCube_iff a₀).mp hxe i)
    have hpos : 0 < (star (fun μ ↦ v ⟨i₀, μ⟩)) ⬝ᵥ
        (effShahMatrix (a₀ i₀) (xe i₀) *ᵥ (fun μ ↦ v ⟨i₀, μ⟩)) :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp (hpd i₀)).2 hi₀_ne
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ (star (fun μ ↦ v ⟨i, μ⟩)) ⬝ᵥ
        (effShahMatrix (a₀ i) (xe i) *ᵥ (fun μ ↦ v ⟨i, μ⟩)) := fun i _ ↦ by
      by_cases hi : (fun μ ↦ v ⟨i, μ⟩) = 0
      · simp [hi]
      · exact ((Matrix.posDef_iff_dotProduct_mulVec.mp (hpd i)).2 hi).le
    exact Finset.sum_pos' (fun i hi ↦ hnn i hi) ⟨i₀, Finset.mem_univ _, hpos⟩

theorem effProdShahMetric_inner_eq_blockMatrix [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) (xe : openCornerWeights a₀)
    (v w : TangentSpace 𝓘(ℝ, EffWeights A a₀) xe) :
    (effProdShahMetric a₀).inner xe v w =
      let v' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffWeights A a₀)
        (TauCeti.Manifold.tangentSpaceOpenEquiv xe v)
      let w' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffWeights A a₀)
        (TauCeti.Manifold.tangentSpaceOpenEquiv xe w)
      ∑ p : Σ i, EffAction A a₀ i, ∑ q : Σ i, EffAction A a₀ i,
        effProdShahMatrix a₀ xe.1 p q * v' p.1 p.2 * w' q.1 q.2 := by
  let v' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffWeights A a₀)
    (TauCeti.Manifold.tangentSpaceOpenEquiv xe v)
  let w' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (xe : EffWeights A a₀)
    (TauCeti.Manifold.tangentSpaceOpenEquiv xe w)
  rw [effProdShahMetric_inner]
  simp_rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : (∑ μ : EffAction A a₀ i, ∑ j : ι, ∑ ν : EffAction A a₀ j,
        effProdShahMatrix a₀ xe.1 ⟨i, μ⟩ ⟨j, ν⟩ * v' i μ * w' j ν) =
      ∑ μ : EffAction A a₀ i, ∑ ν : EffAction A a₀ i,
        effShahMatrix (a₀ i) (xe.1 i) μ ν * v' i μ * w' i ν := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Fintype.sum_eq_single i]
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [effProdShahMatrix_apply_eq]
    · intro j hj
      exact Finset.sum_eq_zero fun ν _ ↦ by
        rw [effProdShahMatrix_apply_ne _ _ hj.symm]
        ring
  rw [hinner]
  simp only [effShahMatrix_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  · dsimp only [v', w']
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    ring

end EffectiveProductMetric

end Papers.arxiv_2405_07224
