module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Bary Pradelski, "A geometric decomposition of finite games: Convergence vs. recurrence under
   exponential weights", arXiv:2405.07224, https://arxiv.org/abs/2405.07224v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2405_07224.Divergence
public import Papers.arxiv_2405_07224.ShahProduct
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Shahshahani Divergence, `TauCeti` Bridge, and Incompressible Games

This module defines the Shahshahani divergence `shahDiv` on `EffWeights A a₀`, defines
incompressible games `IsIncompressibleGame` (`def:incompressible`), bridges
`TauCeti.Manifold.divergence` of `effRepField` on `TauCeti.WithMetric (effProdShahMetric a₀)` to
`shahDiv`, and computes the logarithmic volume-density derivative of `effShahMatrix`.

## Main declarations

- `Papers.arxiv_2405_07224.shahDivPlayer`, `Papers.arxiv_2405_07224.shahDiv`: player-wise and
  product Shahshahani divergence (`eq:div-payfield`, `eq:div-Shah`).
- `Papers.arxiv_2405_07224.IsIncompressibleGame`: Definition `def:incompressible`.
- `Papers.arxiv_2405_07224.tauCeti_divergence_effRepField_eq_shahDiv`: identification with
  `TauCeti.Manifold.divergence` on `TauCeti.WithMetric (effProdShahMetric a₀)`.
- `Papers.arxiv_2405_07224.fderiv_sqrt_det_effShahMatrix_div`: logarithmic derivative of the
  effective Shahshahani volume density (`App-Incompressible.tex:115`).
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open scoped ContDiff Manifold Matrix Topology

section ShahshahaniDivergence

/-- Single-player coordinate Shahshahani divergence $\mathrm{div}_i X(\tilde{x})$
(`eq:div-payfield`). -/
noncomputable def shahDivPlayer {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) (i : ι)
    (X : EffWeights A a₀ → EffWeights A a₀) (xe : EffWeights A a₀) : ℝ :=
  (Real.sqrt (effShahMatrix (a₀ i) (xe i)).det)⁻¹ *
    ∑ μ : EffAction A a₀ i,
      fderiv ℝ
        (fun w : EffAction A a₀ i → ℝ ↦
          Real.sqrt (effShahMatrix (a₀ i) w).det * X (Function.update xe i w) i μ)
        (xe i) (Pi.single μ 1)

theorem shahDivPlayer_def {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i) (i : ι)
    (X : EffWeights A a₀ → EffWeights A a₀) (xe : EffWeights A a₀) :
    shahDivPlayer a₀ i X xe =
      (Real.sqrt (effShahMatrix (a₀ i) (xe i)).det)⁻¹ *
        ∑ μ : EffAction A a₀ i,
          fderiv ℝ
            (fun w : EffAction A a₀ i → ℝ ↦
              Real.sqrt (effShahMatrix (a₀ i) w).det * X (Function.update xe i w) i μ)
            (xe i) (Pi.single μ 1) :=
  rfl

/-- Product effective Shahshahani divergence $\mathrm{div} X(\tilde{x}) =
\sum_i \mathrm{div}_i X(\tilde{x})$ (`eq:div-Shah`, `eq:incompressible`). -/
noncomputable def shahDiv {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    (X : EffWeights A a₀ → EffWeights A a₀) (xe : EffWeights A a₀) : ℝ :=
  ∑ i : ι, shahDivPlayer a₀ i X xe

theorem shahDiv_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    (X : EffWeights A a₀ → EffWeights A a₀) (xe : EffWeights A a₀) :
    shahDiv a₀ X xe = ∑ i : ι, shahDivPlayer a₀ i X xe :=
  rfl

/-- **Definition `def:incompressible`** (`Body/Decomposition.tex:373-382`): a finite game is
incompressible relative to the effective Shahshahani metric when $\mathrm{div}\tilde{v}^\sharp
= 0$ everywhere on the open corner of cube. -/
def IsIncompressibleGame {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) : Prop :=
  ∀ xe ∈ openCornerOfCube a₀, shahDiv a₀ (effRepField u a₀) xe = 0

theorem isIncompressibleGame_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i) :
    IsIncompressibleGame u a₀ ↔
      ∀ xe ∈ openCornerOfCube a₀, shahDiv a₀ (effRepField u a₀) xe = 0 :=
  Iff.rfl

/-- Coordinate basis of `EffWeights A a₀` indexed by `Σ i, EffAction A a₀ i`. -/
noncomputable def effWeightsBasis {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (a₀ : ∀ i, A i) :
    Module.Basis (Σ i, EffAction A a₀ i) ℝ (EffWeights A a₀) :=
  Module.Basis.ofEquivFun
    { toFun := fun v p ↦ v p.1 p.2
      invFun := fun f i μ ↦ f ⟨i, μ⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem effWeightsBasis_repr {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (a₀ : ∀ i, A i)
    (v : EffWeights A a₀) (p : Σ i, EffAction A a₀ i) :
    (effWeightsBasis a₀).repr v p = v p.1 p.2 :=
  rfl

@[simp]
theorem effWeightsBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    (p : Σ i, EffAction A a₀ i) :
    effWeightsBasis a₀ p = effBasisVec a₀ p.1 p.2 := by
  apply (effWeightsBasis a₀).repr.injective
  ext q
  rw [Module.Basis.repr_self, effWeightsBasis_repr, effBasisVec_apply, Finsupp.single_apply]
  rcases p with ⟨i, μ⟩
  rcases q with ⟨j, ν⟩
  by_cases hji : i = j
  · subst hji
    by_cases hμν : μ = ν <;> simp [hμν, eq_comm]
  · simp [hji, Ne.symm hji]

private theorem contDiffOn_effProdShahMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (a₀ : ∀ i, A i)
    (p q : Σ i, EffAction A a₀ i) :
    ContDiffOn ℝ 1 (fun xe : EffWeights A a₀ ↦ effProdShahMatrix a₀ xe p q)
      (openCornerWeights a₀) := by
  rcases p with ⟨i, μ⟩; rcases q with ⟨j, ν⟩
  by_cases hji : i = j
  · subst hji
    have heq : (fun xe : EffWeights A a₀ ↦ effProdShahMatrix a₀ xe ⟨i, μ⟩ ⟨i, ν⟩) =
        fun xe ↦ (if μ = ν then (xe i μ)⁻¹ else 0) + (1 - ∑ ρ, xe i ρ)⁻¹ := by
      ext xe; simp
    rw [heq]
    have h1 : ContDiffOn ℝ 1 (fun xe : EffWeights A a₀ ↦ if μ = ν then (xe i μ)⁻¹ else 0)
        (openCornerWeights a₀) := by
      by_cases hμν : μ = ν
      · subst hμν
        simp only [ite_true]
        have hproj : ContDiffOn ℝ 1 (fun xe : EffWeights A a₀ ↦ xe i μ)
            (openCornerWeights a₀) :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ) μ).comp
            (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun k ↦ EffAction A a₀ k → ℝ) i)).contDiff.contDiffOn
        exact hproj.inv fun xe hxe ↦ ((hxe i).1 μ).ne'
      · simp only [hμν, ite_false]; exact contDiffOn_const
    have h2 : ContDiffOn ℝ 1 (fun xe : EffWeights A a₀ ↦ (1 - ∑ ρ, xe i ρ)⁻¹)
        (openCornerWeights a₀) := by
      have hden : ContDiffOn ℝ 1 (fun xe : EffWeights A a₀ ↦ 1 - ∑ ρ, xe i ρ)
          (openCornerWeights a₀) := by
        refine contDiffOn_const.sub (ContDiffOn.sum fun ρ _ ↦ ?_)
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : EffAction A a₀ i ↦ ℝ) ρ).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun k ↦ EffAction A a₀ k → ℝ) i)).contDiff.contDiffOn
      exact hden.inv fun xe hxe ↦ (sub_pos.mpr (hxe i).2).ne'
    exact h1.add h2
  · have heq : (fun xe : EffWeights A a₀ ↦ effProdShahMatrix a₀ xe ⟨i, μ⟩ ⟨j, ν⟩) = fun _ ↦ 0 := by
      ext xe; exact effProdShahMatrix_apply_ne a₀ xe hji μ ν
    rw [heq]
    exact contDiffOn_const

private theorem tauCeti_divergence_effProdShah_eq_coordDiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (a₀ : ∀ i, A i) {X : EffWeights A a₀ → EffWeights A a₀}
    (hX : ContDiff ℝ 1 X) (z : TauCeti.WithMetric (effProdShahMetric a₀)) :
    TauCeti.Manifold.divergence 𝓘(ℝ, EffWeights A a₀)
        (liftWithMetricField (effProdShahMetric a₀) X) z =
      coordDivBasis (effWeightsBasis a₀) (effProdShahMatrix a₀) X z.ofWithMetric.1 := by
  refine tauCeti_divergence_eq_coordDivBasis (effWeightsBasis a₀) ?_
    (contDiffOn_effProdShahMatrix a₀) ?_ hX.contDiffOn z
  · intro xe v w
    rw [effProdShahMetric_inner_eq_blockMatrix a₀ xe v w]
    dsimp only
    rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
    rfl
  · intro xe hxe
    exact (effProdShahMatrix_posDef a₀ hxe).det_pos

/-- Equivalence between `shahDiv a₀ (effRepField u a₀) xe` and `TauCeti.Manifold.divergence` on
`TauCeti.WithMetric (effProdShahMetric a₀)`. -/
theorem tauCeti_divergence_effRepField_eq_shahDiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    (z : TauCeti.WithMetric (effProdShahMetric a₀)) :
    TauCeti.Manifold.divergence 𝓘(ℝ, EffWeights A a₀)
        (liftWithMetricField (effProdShahMetric a₀) (effRepField u a₀)) z =
      shahDiv a₀ (effRepField u a₀) z.ofWithMetric.1 := by
  let xe := z.ofWithMetric.1
  have hxe : xe ∈ openCornerOfCube a₀ := z.ofWithMetric.2
  rw [tauCeti_divergence_effProdShah_eq_coordDiv a₀ (contDiff_effRepField u a₀) z]
  let eκ : (EffWeights A a₀) ≃L[ℝ] ((Σ i, EffAction A a₀ i) → ℝ) :=
    { toFun := fun v p ↦ v p.1 p.2
      invFun := fun f i μ ↦ f ⟨i, μ⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun :=
        continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)
      continuous_invFun :=
        continuous_pi fun i ↦ continuous_pi fun μ ↦
          continuous_apply (ι := Σ k, EffAction A a₀ k) ⟨i, μ⟩ }
  have hcoord_eq :
      coordDivBasis (effWeightsBasis a₀) (effProdShahMatrix a₀) (effRepField u a₀) xe =
        coordDiv (fun w : (Σ i, EffAction A a₀ i) → ℝ ↦
            effProdShahMatrix a₀ (eκ.symm w))
          (fun w : (Σ i, EffAction A a₀ i) → ℝ ↦
            eκ (effRepField u a₀ (eκ.symm w))) (eκ xe) := by
    rw [coordDivBasis_def, coordDiv_def]
    have hleft : eκ.symm (eκ xe) = xe := eκ.symm_apply_apply xe
    rw [hleft]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    let f : ((Σ i, EffAction A a₀ i) → ℝ) → ℝ :=
      fun w ↦ Real.sqrt (effProdShahMatrix a₀ (eκ.symm w)).det *
        effRepField u a₀ (eκ.symm w) p.1 p.2
    have heq : (fun y : EffWeights A a₀ ↦
          Real.sqrt (effProdShahMatrix a₀ y).det * effRepField u a₀ y p.1 p.2) =
        f ∘ eκ := by
      ext y; simp [f, eκ.symm_apply_apply]
    have hek : eκ (effWeightsBasis a₀ p) = Pi.single p (1 : ℝ) := by
      ext ⟨j, ν⟩
      rw [effWeightsBasis_apply]
      change effBasisVec a₀ p.1 p.2 j ν =
        (Pi.single p (1 : ℝ) : (Σ k, EffAction A a₀ k) → ℝ) ⟨j, ν⟩
      rw [effBasisVec_apply]
      rcases p with ⟨i, μ⟩
      by_cases hji : j = i
      · subst hji
        by_cases hνμ : ν = μ
        · subst hνμ; simp
        · simp [hνμ]
      · simp [hji]
    simp_rw [effWeightsBasis_repr]
    rw [heq]
    by_cases hf : DifferentiableAt ℝ f (eκ xe)
    · rw [(hf.hasFDerivAt.comp xe eκ.hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearEquiv.coe_coe, hek]
      rfl
    · have hf' : ¬ DifferentiableAt ℝ (f ∘ eκ) xe := fun h ↦ by
        have h' : DifferentiableAt ℝ (f ∘ eκ) (eκ.symm (eκ xe)) := by
          rwa [eκ.symm_apply_apply]
        have hcomp := h'.comp (eκ xe) eκ.symm.differentiableAt
        have heqf : (f ∘ eκ) ∘ eκ.symm = f := by
          ext w; simp [eκ.apply_symm_apply]
        rw [heqf] at hcomp
        exact hf hcomp
      change fderiv ℝ (f ∘ eκ) xe (effWeightsBasis a₀ p) =
        fderiv ℝ f (eκ xe) (Pi.single p 1)
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hf']
      simp
  rw [hcoord_eq]
  have hG_eq :
      (fun w : (Σ i, EffAction A a₀ i) → ℝ ↦ effProdShahMatrix a₀ (eκ.symm w)) =
        fun w ↦ Matrix.blockDiagonal' fun i ↦ effShahMatrix (a₀ i) (fun μ ↦ w ⟨i, μ⟩) := by
    ext w p q; rfl
  have hG_diff : ∀ i (w : EffAction A a₀ i → ℝ) μ ν,
      (∀ ρ, w ρ ≠ 0) → 1 - ∑ ρ, w ρ ≠ 0 →
      DifferentiableAt ℝ (fun y ↦ effShahMatrix (a₀ i) y μ ν) w := by
    intro i w μ ν hw_ne hw0
    simp only [effShahMatrix_apply]
    refine DifferentiableAt.add ?_ ?_
    · by_cases hμν : μ = ν
      · subst hμν
        simp only [ite_true]
        exact (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : EffAction A a₀ i ↦ ℝ) μ).differentiableAt.inv (hw_ne μ)
      · simp only [hμν, ite_false]; exact differentiableAt_const 0
    · refine DifferentiableAt.inv ?_ hw0
      refine (differentiableAt_const (1 : ℝ)).sub (DifferentiableAt.fun_sum fun ρ _ ↦ ?_)
      exact (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : EffAction A a₀ i ↦ ℝ) ρ).differentiableAt
  have hblk_diff : ∀ p q, DifferentiableAt ℝ (fun w : (Σ i, EffAction A a₀ i) → ℝ ↦
        (Matrix.blockDiagonal' fun i ↦ effShahMatrix (a₀ i) (fun μ ↦ w ⟨i, μ⟩)) p q)
      (eκ xe) := by
    rintro ⟨i, μ⟩ ⟨j, ν⟩
    by_cases hji : i = j
    · subst hji
      have heq : (fun w : (Σ k, EffAction A a₀ k) → ℝ ↦
            (Matrix.blockDiagonal' fun k ↦ effShahMatrix (a₀ k) (fun ρ ↦ w ⟨k, ρ⟩))
              ⟨i, μ⟩ ⟨i, ν⟩) =
          fun w ↦ effShahMatrix (a₀ i) (fun ρ ↦ w ⟨i, ρ⟩) μ ν := by
        ext w
        exact Matrix.blockDiagonal'_apply_eq
          (fun k ↦ effShahMatrix (a₀ k) (fun ρ ↦ w ⟨k, ρ⟩)) i μ ν
      rw [heq]
      have hproj : DifferentiableAt ℝ
          (fun w : (Σ k, EffAction A a₀ k) → ℝ ↦ fun ρ ↦ w ⟨i, ρ⟩) (eκ xe) :=
        differentiableAt_pi.mpr fun ρ ↦
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Σ k, EffAction A a₀ k ↦ ℝ) ⟨i, ρ⟩).differentiableAt
      have hxi := (hxe i)
      exact (hG_diff i _ μ ν (fun ρ ↦ (hxi.1 ρ).ne') (sub_pos.mpr hxi.2).ne').comp (eκ xe) hproj
    · have heq : (fun w : (Σ k, EffAction A a₀ k) → ℝ ↦
            (Matrix.blockDiagonal' fun k ↦ effShahMatrix (a₀ k) (fun ρ ↦ w ⟨k, ρ⟩))
              ⟨i, μ⟩ ⟨j, ν⟩) = fun _ ↦ 0 := by
        ext w
        exact Matrix.blockDiagonal'_apply_ne
          (fun k ↦ effShahMatrix (a₀ k) (fun ρ ↦ w ⟨k, ρ⟩)) μ ν hji
      rw [heq]; exact differentiableAt_const 0
  have hdet_blk (w : (Σ i, EffAction A a₀ i) → ℝ) :
      (Matrix.blockDiagonal' fun i ↦ effShahMatrix (a₀ i) (fun μ ↦ w ⟨i, μ⟩)).det =
        ∏ i : ι, (effShahMatrix (a₀ i) (fun μ ↦ w ⟨i, μ⟩)).det :=
    det_blockDiagonal' _
  have hdet_blk_pos :
      0 < (Matrix.blockDiagonal' fun i ↦ effShahMatrix (a₀ i) (fun μ ↦ eκ xe ⟨i, μ⟩)).det := by
    rw [hdet_blk]
    exact Finset.prod_pos fun i _ ↦ (effShahMatrix_posDef (a₀ i) (hxe i)).det_pos
  have hX_blk_diff : DifferentiableAt ℝ
      (fun w : (Σ i, EffAction A a₀ i) → ℝ ↦ eκ (effRepField u a₀ (eκ.symm w))) (eκ xe) :=
    ((eκ.differentiableAt.comp _ ((contDiff_effRepField u a₀).differentiable one_ne_zero _)).comp
      (eκ xe) eκ.symm.differentiableAt)
  rw [hG_eq, coordDiv_eq_two_terms hblk_diff hdet_blk_pos hX_blk_diff, euclideanDiv_def,
    Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  rw [shahDiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hxi := hxe i
  have hGi_diff : ∀ μ ν, DifferentiableAt ℝ (fun w ↦ effShahMatrix (a₀ i) w μ ν) (xe i) :=
    fun μ ν ↦ hG_diff i (xe i) μ ν (fun ρ ↦ (hxi.1 ρ).ne') (sub_pos.mpr hxi.2).ne'
  have hGi_pos : 0 < (effShahMatrix (a₀ i) (xe i)).det :=
    (effShahMatrix_posDef (a₀ i) (hxi)).det_pos
  have hXi_diff : DifferentiableAt ℝ (fun w ↦ effRepField u a₀ (Function.update xe i w) i)
      (xe i) := by
    have hupd : DifferentiableAt ℝ (fun w : EffAction A a₀ i → ℝ ↦ Function.update xe i w)
        (xe i) := by
      refine differentiableAt_pi.mpr fun j ↦ ?_
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, differentiableAt_const]
    have hproj : DifferentiableAt ℝ (fun ye : EffWeights A a₀ ↦ ye i)
        (effRepField u a₀ (Function.update xe i (xe i))) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun k ↦ EffAction A a₀ k → ℝ) i).differentiableAt
    have hrep : DifferentiableAt ℝ (effRepField u a₀) (Function.update xe i (xe i)) :=
      (contDiff_effRepField u a₀).differentiable one_ne_zero (Function.update xe i (xe i))
    exact (hproj.comp (Function.update xe i (xe i)) hrep).comp (xe i) hupd
  have hshah_two : shahDivPlayer a₀ i (effRepField u a₀) xe =
      coordDiv (effShahMatrix (a₀ i)) (fun w ↦ effRepField u a₀ (Function.update xe i w) i)
        (xe i) := rfl
  rw [hshah_two, coordDiv_eq_two_terms hGi_diff hGi_pos hXi_diff, euclideanDiv_def]
  have h1 (μ : EffAction A a₀ i) :
      fderiv ℝ (fun w : (Σ k, EffAction A a₀ k) → ℝ ↦
            Real.sqrt (Matrix.blockDiagonal' fun k ↦
              effShahMatrix (a₀ k) (fun ρ ↦ w ⟨k, ρ⟩)).det)
          (eκ xe) (Pi.single ⟨i, μ⟩ 1) /
        Real.sqrt (Matrix.blockDiagonal' fun k ↦
          effShahMatrix (a₀ k) (fun ρ ↦ eκ xe ⟨k, ρ⟩)).det =
      fderiv ℝ (fun w ↦ Real.sqrt (effShahMatrix (a₀ i) w).det) (xe i) (Pi.single μ 1) /
        Real.sqrt (effShahMatrix (a₀ i) (xe i)).det := by
    let e_iμ : (Σ k, EffAction A a₀ k) → ℝ := Pi.single ⟨i, μ⟩ 1
    let e_μ : EffAction A a₀ i → ℝ := Pi.single μ 1
    let c : ℝ := ∏ j ∈ Finset.univ.erase i, Real.sqrt (effShahMatrix (a₀ j) (xe j)).det
    have hc_pos : 0 < c :=
      Finset.prod_pos fun j _ ↦ Real.sqrt_pos.mpr (effShahMatrix_posDef (a₀ j) (hxe j)).det_pos
    have hline : (fun t : ℝ ↦ Real.sqrt (Matrix.blockDiagonal' fun k ↦
          effShahMatrix (a₀ k) (fun ρ ↦ (eκ xe + t • e_iμ) ⟨k, ρ⟩)).det) =ᶠ[𝓝 0]
        fun t : ℝ ↦ c * Real.sqrt (effShahMatrix (a₀ i) (xe i + t • e_μ)).det := by
      have ht_mem :
          ∀ᶠ t : ℝ in nhds 0, xe i + t • e_μ ∈ openCornerFactor (A i) (a₀ i) := by
        have hcont : Continuous fun t : ℝ ↦ xe i + t • e_μ := by fun_prop
        have h0_mem : (fun t : ℝ ↦ xe i + t • e_μ) 0 ∈ openCornerFactor (A i) (a₀ i) := by
          simpa [mem_openCornerFactor_iff] using hxi
        exact hcont.continuousAt.eventually ((openCornerFactor (A i) (a₀ i)).isOpen.mem_nhds h0_mem)
      filter_upwards [ht_mem] with t ht
      rw [hdet_blk, Real.sqrt_prod _ fun j _ ↦ by
        by_cases hji : j = i
        · subst hji
          have hupd : (fun ρ ↦ (eκ xe + t • e_iμ) ⟨j, ρ⟩) = xe j + t • e_μ := by
            ext ρ
            simp only [e_iμ, e_μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
            have hek_j : eκ xe ⟨j, ρ⟩ = xe j ρ := rfl
            rw [hek_j]
            by_cases hρμ : ρ = μ <;> simp [hρμ]
          rw [hupd]
          exact (effShahMatrix_posDef (a₀ j) ht).det_pos.le
        · have hupd : (fun ρ ↦ (eκ xe + t • e_iμ) ⟨j, ρ⟩) = xe j := by
            ext ρ
            simp only [e_iμ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
              Sigma.mk.inj_iff, hji, false_and, ↓reduceIte, mul_zero, add_zero]
            rfl
          rw [hupd]
          exact (effShahMatrix_posDef (a₀ j) (hxe j)).det_pos.le]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have hupd : (fun ρ ↦ (eκ xe + t • e_iμ) ⟨j, ρ⟩) = xe j := by
          ext ρ
          simp only [e_iμ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            Sigma.mk.inj_iff, hji, false_and, ↓reduceIte, mul_zero, add_zero]
          rfl
        rw [hupd]
      · have hupd_i : (fun ρ ↦ (eκ xe + t • e_iμ) ⟨i, ρ⟩) = xe i + t • e_μ := by
          ext ρ
          simp only [e_iμ, e_μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          have hek_i : eκ xe ⟨i, ρ⟩ = xe i ρ := rfl
          rw [hek_i]
          by_cases hρμ : ρ = μ <;> simp [hρμ]
        rw [hupd_i]
    have hdet_blk_diff : DifferentiableAt ℝ (fun w : (Σ k, EffAction A a₀ k) → ℝ ↦
          (Matrix.blockDiagonal' fun k ↦ effShahMatrix (a₀ k) (fun ρ ↦ w ⟨k, ρ⟩)).det)
        (eκ xe) := by
      have heq : (fun w : (Σ k, EffAction A a₀ k) → ℝ ↦
            (Matrix.blockDiagonal' fun k ↦ effShahMatrix (a₀ k) (fun ρ ↦ w ⟨k, ρ⟩)).det) =
          fun w ↦ ∑ σ : Equiv.Perm (Σ k, EffAction A a₀ k),
            (Equiv.Perm.sign σ : ℝ) * ∏ j,
              (Matrix.blockDiagonal' fun k ↦ effShahMatrix (a₀ k) (fun ρ ↦ w ⟨k, ρ⟩)) (σ j) j := by
        ext w; rw [Matrix.det_apply]; simp [Units.smul_def]
      rw [heq]
      refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
      exact (HasFDerivAt.finsetProd fun j _ ↦ (hblk_diff (σ j) j).hasFDerivAt).differentiableAt
    have hdet_i_diff : DifferentiableAt ℝ (fun w : EffAction A a₀ i → ℝ ↦
          (effShahMatrix (a₀ i) w).det) (xe i) := by
      have heq : (fun w ↦ (effShahMatrix (a₀ i) w).det) =
          fun w ↦ ∑ σ : Equiv.Perm (EffAction A a₀ i),
            (Equiv.Perm.sign σ : ℝ) * ∏ j, effShahMatrix (a₀ i) w (σ j) j := by
        ext w; rw [Matrix.det_apply]; simp [Units.smul_def]
      rw [heq]
      refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
      exact (HasFDerivAt.finsetProd fun j _ ↦ (hGi_diff (σ j) j).hasFDerivAt).differentiableAt
    have hd_lhs : HasDerivAt (fun t : ℝ ↦ Real.sqrt (Matrix.blockDiagonal' fun k ↦
            effShahMatrix (a₀ k) (fun ρ ↦ (eκ xe + t • e_iμ) ⟨k, ρ⟩)).det)
        (fderiv ℝ (fun w ↦ Real.sqrt (Matrix.blockDiagonal' fun k ↦
            effShahMatrix (a₀ k) (fun ρ ↦ w ⟨k, ρ⟩)).det) (eκ xe) e_iμ) 0 := by
      have hsq : DifferentiableAt ℝ (fun w : (Σ k, EffAction A a₀ k) → ℝ ↦
            Real.sqrt (Matrix.blockDiagonal' fun k ↦
              effShahMatrix (a₀ k) (fun ρ ↦ w ⟨k, ρ⟩)).det) (eκ xe) :=
        (Real.hasDerivAt_sqrt hdet_blk_pos.ne').differentiableAt.comp (eκ xe) hdet_blk_diff
      have hpath := ((hasDerivAt_id (0 : ℝ)).smul_const e_iμ).const_add (eκ xe)
      rw [one_smul] at hpath
      have hpt : eκ xe + (0 : ℝ) • e_iμ = eκ xe := by simp
      have hsq' : HasFDerivAt (fun w : (Σ k, EffAction A a₀ k) → ℝ ↦
            Real.sqrt (Matrix.blockDiagonal' fun k ↦
              effShahMatrix (a₀ k) (fun ρ ↦ w ⟨k, ρ⟩)).det)
          (fderiv ℝ (fun w ↦ Real.sqrt (Matrix.blockDiagonal' fun k ↦
            effShahMatrix (a₀ k) (fun ρ ↦ w ⟨k, ρ⟩)).det) (eκ xe)) (eκ xe + (0 : ℝ) • e_iμ) := by
        rw [hpt]; exact hsq.hasFDerivAt
      exact hsq'.comp_hasDerivAt 0 hpath
    have hd_rhs : HasDerivAt
        (fun t : ℝ ↦ c * Real.sqrt (effShahMatrix (a₀ i) (xe i + t • e_μ)).det)
        (c * fderiv ℝ (fun w ↦ Real.sqrt (effShahMatrix (a₀ i) w).det) (xe i) e_μ)
        0 := by
      have hsq : DifferentiableAt ℝ (fun w : EffAction A a₀ i → ℝ ↦
            Real.sqrt (effShahMatrix (a₀ i) w).det) (xe i) :=
        (Real.hasDerivAt_sqrt hGi_pos.ne').differentiableAt.comp (xe i) hdet_i_diff
      have hpath := ((hasDerivAt_id (0 : ℝ)).smul_const e_μ).const_add (xe i)
      rw [one_smul] at hpath
      have hpt : xe i + (0 : ℝ) • e_μ = xe i := by simp
      have hsq' : HasFDerivAt (fun w ↦ Real.sqrt (effShahMatrix (a₀ i) w).det)
          (fderiv ℝ (fun w ↦ Real.sqrt (effShahMatrix (a₀ i) w).det) (xe i))
          (xe i + (0 : ℝ) • e_μ) := by
        rw [hpt]; exact hsq.hasFDerivAt
      exact (hsq'.comp_hasDerivAt 0 hpath).const_mul c
    have hd_lhs' := hd_lhs.congr_of_eventuallyEq hline.symm
    have heq_deriv := hd_lhs'.unique hd_rhs
    have hsq_full : Real.sqrt (Matrix.blockDiagonal' fun k ↦
          effShahMatrix (a₀ k) (fun ρ ↦ eκ xe ⟨k, ρ⟩)).det =
        c * Real.sqrt (effShahMatrix (a₀ i) (xe i)).det := by
      have heq_k : (fun k ↦ (effShahMatrix (a₀ k) (fun ρ ↦ eκ xe ⟨k, ρ⟩)).det) =
          fun k ↦ (effShahMatrix (a₀ k) (xe k)).det := rfl
      rw [hdet_blk, heq_k,
        Real.sqrt_prod _ fun j _ ↦ (effShahMatrix_posDef (a₀ j) (hxe j)).det_pos.le,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
    change fderiv ℝ (fun w : (Σ k, EffAction A a₀ k) → ℝ ↦
        Real.sqrt (Matrix.blockDiagonal' fun k ↦
          effShahMatrix (a₀ k) (fun ρ ↦ w ⟨k, ρ⟩)).det) (eκ xe) e_iμ / _ =
      fderiv ℝ (fun w ↦ Real.sqrt (effShahMatrix (a₀ i) w).det) (xe i) e_μ / _
    rw [heq_deriv, hsq_full]
    have hsqi : Real.sqrt (effShahMatrix (a₀ i) (xe i)).det ≠ 0 := (Real.sqrt_pos.mpr hGi_pos).ne'
    field_simp [hc_pos.ne', hsqi]
  have h2 (μ : EffAction A a₀ i) :
      fderiv ℝ (fun w : (Σ k, EffAction A a₀ k) → ℝ ↦
            eκ (effRepField u a₀ (eκ.symm w)) ⟨i, μ⟩)
          (eκ xe) (Pi.single ⟨i, μ⟩ 1) =
        fderiv ℝ (fun w ↦ effRepField u a₀ (Function.update xe i w) i μ)
          (xe i) (Pi.single μ 1) := by
    let e_iμ : (Σ k, EffAction A a₀ k) → ℝ := Pi.single ⟨i, μ⟩ 1
    let e_μ : EffAction A a₀ i → ℝ := Pi.single μ 1
    have hline : (fun t : ℝ ↦ eκ (effRepField u a₀ (eκ.symm (eκ xe + t • e_iμ))) ⟨i, μ⟩) =
        fun t : ℝ ↦ effRepField u a₀ (Function.update xe i (xe i + t • e_μ)) i μ := by
      ext t
      have hupd : eκ.symm (eκ xe + t • e_iμ) =
          Function.update xe i (xe i + t • e_μ) := by
        ext k ν
        by_cases hki : k = i
        · subst hki
          rw [Function.update_self]
          change (eκ xe + t • e_iμ) ⟨k, ν⟩ = (xe k + t • e_μ) ν
          simp only [e_iμ, e_μ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          have hek_k : eκ xe ⟨k, ν⟩ = xe k ν := rfl
          rw [hek_k]
          by_cases hνμ : ν = μ <;> simp [hνμ]
        · change (eκ xe + t • e_iμ) ⟨k, ν⟩ = Function.update xe i (xe i + t • e_μ) k ν
          simp [e_iμ, eκ, hki]
      rw [hupd]
      rfl
    have hl : HasDerivAt
        (fun t : ℝ ↦ eκ (effRepField u a₀ (eκ.symm (eκ xe + t • e_iμ))) ⟨i, μ⟩)
        (fderiv ℝ (fun w ↦ eκ (effRepField u a₀ (eκ.symm w)) ⟨i, μ⟩)
          (eκ xe) e_iμ) 0 := by
      have hpath := ((hasDerivAt_id (0 : ℝ)).smul_const e_iμ).const_add (eκ xe)
      rw [one_smul] at hpath
      have hpt : eκ xe + (0 : ℝ) • e_iμ = eκ xe := by simp
      have hc : DifferentiableAt ℝ (fun w ↦ eκ (effRepField u a₀ (eκ.symm w)) ⟨i, μ⟩) (eκ xe) :=
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Σ k, EffAction A a₀ k ↦ ℝ) ⟨i, μ⟩).differentiableAt).comp (eκ xe)
          hX_blk_diff
      have hc' : HasFDerivAt (fun w ↦ eκ (effRepField u a₀ (eκ.symm w)) ⟨i, μ⟩)
          (fderiv ℝ (fun w ↦ eκ (effRepField u a₀ (eκ.symm w)) ⟨i, μ⟩) (eκ xe))
          (eκ xe + (0 : ℝ) • e_iμ) := by
        rw [hpt]; exact hc.hasFDerivAt
      exact hc'.comp_hasDerivAt 0 hpath
    have hr : HasDerivAt
        (fun t : ℝ ↦ effRepField u a₀ (Function.update xe i (xe i + t • e_μ)) i μ)
        (fderiv ℝ (fun w ↦ effRepField u a₀ (Function.update xe i w) i μ) (xe i)
          e_μ) 0 := by
      have hpath := ((hasDerivAt_id (0 : ℝ)).smul_const e_μ).const_add (xe i)
      rw [one_smul] at hpath
      have hpt : xe i + (0 : ℝ) • e_μ = xe i := by simp
      have hc : DifferentiableAt ℝ (fun w ↦ effRepField u a₀ (Function.update xe i w) i μ)
          (xe i) := by
        have hpj : DifferentiableAt ℝ (fun w : EffAction A a₀ i → ℝ ↦ w μ)
            (effRepField u a₀ (Function.update xe i (xe i)) i) :=
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : EffAction A a₀ i ↦ ℝ) μ).differentiableAt
        exact hpj.comp (xe i) hXi_diff
      have hc' : HasFDerivAt (fun w ↦ effRepField u a₀ (Function.update xe i w) i μ)
          (fderiv ℝ (fun w ↦ effRepField u a₀ (Function.update xe i w) i μ) (xe i))
          (xe i + (0 : ℝ) • e_μ) := by
        rw [hpt]; exact hc.hasFDerivAt
      exact hc'.comp_hasDerivAt 0 hpath
    rw [hline] at hl
    exact hl.unique hr
  have hX_eq_coord (μ : EffAction A a₀ i) :
      eκ (effRepField u a₀ (eκ.symm (eκ xe))) ⟨i, μ⟩ =
        effRepField u a₀ (Function.update xe i (xe i)) i μ := by
    rw [eκ.symm_apply_apply, Function.update_eq_self]
    rfl
  congr 1
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [h1 μ, hX_eq_coord μ]
  · exact Finset.sum_congr rfl fun μ _ ↦ h2 μ

/-- Derivative of $\sqrt{\det\tilde{g}_i(\tilde{x}_i)}$ along coordinate $\tilde{x}_{i,\mu}$
(`App-Incompressible.tex:115`):
$\partial_\mu \sqrt{\det\tilde{g}_i} / \sqrt{\det\tilde{g}_i} = -\frac{1}{2} (x_0 - \tilde{x}_\mu) /
(x_0 \tilde{x}_\mu)$. -/
theorem fderiv_sqrt_det_effShahMatrix_div {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    {xe : EffFactor α a₀ → ℝ} (hxe : xe ∈ openCornerFactor α a₀) (μ : EffFactor α a₀) :
    fderiv ℝ (fun w : EffFactor α a₀ → ℝ ↦ Real.sqrt (effShahMatrix a₀ w).det) xe (Pi.single μ 1) /
        Real.sqrt (effShahMatrix a₀ xe).det =
      -(1 / 2) * (1 / xe μ - 1 / (1 - ∑ ρ : EffFactor α a₀, xe ρ)) := by
  let v : EffFactor α a₀ → ℝ := Pi.single μ (1 : ℝ)
  have hx0 : 0 < 1 - ∑ ρ : EffFactor α a₀, xe ρ := sub_pos.mpr hxe.2
  have hdet_pos : 0 < (effShahMatrix a₀ xe).det := (effShahMatrix_posDef a₀ hxe).det_pos
  have hsq_pos : 0 < Real.sqrt (effShahMatrix a₀ xe).det := Real.sqrt_pos.mpr hdet_pos
  have hev : (fun t : ℝ ↦ Real.sqrt (effShahMatrix a₀ (xe + t • v)).det) =ᶠ[𝓝 0]
      fun t : ℝ ↦
        (Real.sqrt (1 - ∑ ρ, xe ρ - t) * Real.sqrt (xe μ + t) *
          ∏ ν ∈ Finset.univ.erase μ, Real.sqrt (xe ν))⁻¹ := by
    have hcont : Continuous fun t : ℝ ↦ xe + t • v := by fun_prop
    have h0_mem : (fun t : ℝ ↦ xe + t • v) 0 ∈ openCornerFactor α a₀ := by
      simpa [mem_openCornerFactor_iff] using hxe
    filter_upwards [hcont.continuousAt.eventually ((openCornerFactor α a₀).isOpen.mem_nhds h0_mem)]
      with t ht
    rw [det_effShahMatrix a₀ (fun ν ↦ (ht.1 ν).ne') (sub_pos.mpr ht.2).ne']
    have hsum_t : 1 - ∑ ρ : EffFactor α a₀, (xe + t • v) ρ =
        1 - ∑ ρ : EffFactor α a₀, xe ρ - t := by
      simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one]
      ring
    have hprod_t : ∏ ν : EffFactor α a₀, (xe + t • v) ν =
        (xe μ + t) * ∏ ν ∈ Finset.univ.erase μ, xe ν := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ μ)]
      congr 1
      · simp [v]
      · refine Finset.prod_congr rfl fun ν hν ↦ ?_
        have hνμ : ν ≠ μ := Finset.ne_of_mem_erase hν
        simp [v, hνμ]
    rw [hsum_t, hprod_t, Real.sqrt_inv]
    have hnn1 : 0 ≤ 1 - ∑ ρ : EffFactor α a₀, xe ρ - t := by
      rw [← hsum_t]
      exact (sub_pos.mpr ht.2).le
    have hnn2 : 0 ≤ xe μ + t := by
      have h := (ht.1 μ).le
      simpa [v] using h
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hnn1 hnn2), Real.sqrt_mul hnn1,
      Real.sqrt_prod _ fun ν _ ↦ (hxe.1 ν).le]
  let c : ℝ := ∏ ν ∈ Finset.univ.erase μ, Real.sqrt (xe ν)
  have hc_pos : 0 < c := Finset.prod_pos fun ν _ ↦ Real.sqrt_pos.mpr (hxe.1 ν)
  have hd_val : HasDerivAt
      (fun t : ℝ ↦ (Real.sqrt (1 - ∑ ρ, xe ρ - t) * Real.sqrt (xe μ + t) * c)⁻¹)
      (-(1 / 2) * (1 / xe μ - 1 / (1 - ∑ ρ, xe ρ)) *
        (Real.sqrt (1 - ∑ ρ, xe ρ) * Real.sqrt (xe μ) * c)⁻¹) 0 := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - ∑ ρ, xe ρ - t))
        (-(1 / (2 * Real.sqrt (1 - ∑ ρ, xe ρ)))) 0 := by
      have hi : HasDerivAt (fun t : ℝ ↦ 1 - ∑ ρ, xe ρ - t) (-1) 0 :=
        (hasDerivAt_id 0).const_sub _
      have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 - ∑ ρ, xe ρ)))
          ((fun t : ℝ ↦ 1 - ∑ ρ, xe ρ - t) 0) := by
        simpa only [sub_zero] using Real.hasDerivAt_sqrt hx0.ne'
      exact (hsq.comp (0 : ℝ) hi).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (xe μ + t))
        (1 / (2 * Real.sqrt (xe μ))) 0 := by
      have hi : HasDerivAt (fun t : ℝ ↦ xe μ + t) 1 0 := (hasDerivAt_id 0).const_add _
      have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (xe μ)))
          ((fun t : ℝ ↦ xe μ + t) 0) := by
        simpa only [add_zero] using Real.hasDerivAt_sqrt (hxe.1 μ).ne'
      exact (hsq.comp (0 : ℝ) hi).congr_deriv (by ring)
    have hden := (hd1.fun_mul hd2).mul_const c
    have hden_ne : Real.sqrt (1 - ∑ ρ, xe ρ) * Real.sqrt (xe μ) * c ≠ 0 := by
      have h1 : Real.sqrt (1 - ∑ ρ, xe ρ) ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
      have h2 : Real.sqrt (xe μ) ≠ 0 := (Real.sqrt_pos.mpr (hxe.1 μ)).ne'
      exact mul_ne_zero (mul_ne_zero h1 h2) hc_pos.ne'
    have hinv := hden.inv (by simpa only [sub_zero, add_zero] using hden_ne)
    simp only [sub_zero, add_zero] at hinv
    refine hinv.congr_deriv ?_
    have hsq0 : Real.sqrt (1 - ∑ ρ, xe ρ) ^ 2 = 1 - ∑ ρ, xe ρ := Real.sq_sqrt hx0.le
    have hsqμ : Real.sqrt (xe μ) ^ 2 = xe μ := Real.sq_sqrt (hxe.1 μ).le
    have h1 : Real.sqrt (1 - ∑ ρ, xe ρ) ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    have h2 : Real.sqrt (xe μ) ≠ 0 := (Real.sqrt_pos.mpr (hxe.1 μ)).ne'
    field_simp [h1, h2, hc_pos.ne', hden_ne, (hxe.1 μ).ne', hx0.ne']
    rw [hsq0, hsqμ]
    ring
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ Real.sqrt (effShahMatrix a₀ (xe + t • v)).det)
      (fderiv ℝ (fun w ↦ Real.sqrt (effShahMatrix a₀ w).det) xe v) 0 := by
    have hdet_diff : DifferentiableAt ℝ (fun w ↦ (effShahMatrix a₀ w).det) xe := by
      have heq : (fun w ↦ (effShahMatrix a₀ w).det) =
          fun w ↦ ∑ σ : Equiv.Perm (EffFactor α a₀),
            (Equiv.Perm.sign σ : ℝ) * ∏ j, effShahMatrix a₀ w (σ j) j := by
        ext w; rw [Matrix.det_apply]; simp [Units.smul_def]
      rw [heq]
      have hG_entry : ∀ b c : EffFactor α a₀,
          DifferentiableAt ℝ (fun w ↦ effShahMatrix a₀ w b c) xe := by
        intro b c
        simp only [effShahMatrix_apply]
        refine DifferentiableAt.add ?_ ?_
        · by_cases hbc : b = c
          · subst hbc
            simp only [ite_true]
            exact (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : EffFactor α a₀ ↦ ℝ) b).differentiableAt.inv (hxe.1 _).ne'
          · simp only [hbc, ite_false]; exact differentiableAt_const 0
        · exact ((differentiableAt_const (1 : ℝ)).sub (DifferentiableAt.fun_sum fun ρ _ ↦
            (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : EffFactor α a₀ ↦ ℝ) ρ).differentiableAt)).inv hx0.ne'
      refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
      exact (HasFDerivAt.finsetProd fun j _ ↦ (hG_entry (σ j) j).hasFDerivAt).differentiableAt
    have hsq : DifferentiableAt ℝ (fun w : EffFactor α a₀ → ℝ ↦
          Real.sqrt (effShahMatrix a₀ w).det) xe :=
      (Real.hasDerivAt_sqrt hdet_pos.ne').differentiableAt.comp xe hdet_diff
    have hpath := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add xe
    rw [one_smul] at hpath
    have hxpt : xe + (0 : ℝ) • v = xe := by simp
    have hsq' : HasFDerivAt (fun w : EffFactor α a₀ → ℝ ↦ Real.sqrt (effShahMatrix a₀ w).det)
        (fderiv ℝ (fun w : EffFactor α a₀ → ℝ ↦ Real.sqrt (effShahMatrix a₀ w).det) xe)
        (xe + (0 : ℝ) • v) := by
      rw [hxpt]; exact hsq.hasFDerivAt
    exact hsq'.comp_hasDerivAt 0 hpath
  have hsq_at : Real.sqrt (effShahMatrix a₀ xe).det =
      (Real.sqrt (1 - ∑ ρ, xe ρ) * Real.sqrt (xe μ) * c)⁻¹ := by
    have h := hev.self_of_nhds
    simpa [c, v] using h
  have heq_d := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_val
  change fderiv ℝ (fun w : EffFactor α a₀ → ℝ ↦ Real.sqrt (effShahMatrix a₀ w).det) xe v /
      Real.sqrt (effShahMatrix a₀ xe).det = _
  rw [heq_d, hsq_at]
  have hden_ne : (Real.sqrt (1 - ∑ ρ, xe ρ) * Real.sqrt (xe μ) * c)⁻¹ ≠ 0 := by
    rw [← hsq_at]; exact hsq_pos.ne'
  have h2 : Real.sqrt (xe μ) ≠ 0 := (Real.sqrt_pos.mpr (hxe.1 μ)).ne'
  field_simp [hden_ne, (hxe.1 μ).ne', hx0.ne', h2]

end ShahshahaniDivergence

end Papers.arxiv_2405_07224
