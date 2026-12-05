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

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.MFDeriv.Det
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic


/-!
# Coordinate Riemannian Divergence, `TauCeti` Bridge, and Product Splitting

This module formalizes the coordinate Riemannian divergence operator (`App-Geometry.tex`), bridges
it to `TauCeti.Manifold.divergence` on `TauCeti.WithMetric`, verifies the Euclidean 2D and sphere
$S^2$ divergence examples, and proves product-manifold divergence splitting
(`lemma:div-does-not-mix`).

## Main declarations

- `Papers.arxiv_2405_07224.coordDivBasis`, `Papers.arxiv_2405_07224.coordDiv`,
  `Papers.arxiv_2405_07224.euclideanDiv`: coordinate Riemannian divergence
  (`eq:riemannian-divergence`) and Euclidean divergence (`eq:euclidean-divergence`).
- `Papers.arxiv_2405_07224.tauCeti_divergence_eq_coordDivBasis`: identification of
  `TauCeti.Manifold.divergence` on `TauCeti.WithMetric g` with the coordinate formula in any
  fixed basis.
- `Papers.arxiv_2405_07224.coordDiv_sphereMatrix`: $S^2$ spherical-coordinate divergence.
- `Papers.arxiv_2405_07224.coordDiv_blockDiagonal'`: product-manifold divergence splitting
  (`lemma:div-does-not-mix`).
-/

@[expose] public section

namespace Papers.arxiv_2405_07224

open Bundle FiberBundle Riemannian.Tensor TauCeti.Manifold
open scoped ContDiff Manifold Matrix RealInnerProductSpace Topology

section CoordinateDivergence

/-- Basis-relative coordinate Riemannian divergence (`eq:riemannian-divergence`):
`(\sqrt{\det G(x)})^{-1} \sum_k \partial_{e_k}(\sqrt{\det G} \, X^k)(x)`. -/
noncomputable def coordDivBasis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (e : Module.Basis κ ℝ F)
    (G : F → Matrix κ κ ℝ) (X : F → F) (x : F) : ℝ :=
  (Real.sqrt (G x).det)⁻¹ *
    ∑ k : κ, fderiv ℝ (fun y ↦ Real.sqrt (G y).det * e.repr (X y) k) x (e k)

theorem coordDivBasis_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (e : Module.Basis κ ℝ F)
    (G : F → Matrix κ κ ℝ) (X : F → F) (x : F) :
    coordDivBasis e G X x =
      (Real.sqrt (G x).det)⁻¹ *
        ∑ k : κ, fderiv ℝ (fun y ↦ Real.sqrt (G y).det * e.repr (X y) k) x (e k) :=
  rfl

/-- Standard-basis coordinate Riemannian divergence (`eq:riemannian-divergence`) on `κ → ℝ`. -/
noncomputable def coordDiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : (κ → ℝ) → Matrix κ κ ℝ) (X : (κ → ℝ) → κ → ℝ) (x : κ → ℝ) : ℝ :=
  (Real.sqrt (G x).det)⁻¹ *
    ∑ k : κ, fderiv ℝ (fun y ↦ Real.sqrt (G y).det * X y k) x (Pi.single k 1)

theorem coordDiv_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : (κ → ℝ) → Matrix κ κ ℝ) (X : (κ → ℝ) → κ → ℝ) (x : κ → ℝ) :
    coordDiv G X x =
      (Real.sqrt (G x).det)⁻¹ *
        ∑ k : κ, fderiv ℝ (fun y ↦ Real.sqrt (G y).det * X y k) x (Pi.single k 1) :=
  rfl

theorem coordDivBasis_piBasisFun_eq_coordDiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : (κ → ℝ) → Matrix κ κ ℝ) (X : (κ → ℝ) → κ → ℝ) (x : κ → ℝ) :
    coordDivBasis (Pi.basisFun ℝ κ) G X x = coordDiv G X x := by
  rw [coordDivBasis_def, coordDiv_def]
  simp [Pi.basisFun_apply, Pi.basisFun_repr]

/-- Euclidean divergence (`eq:euclidean-divergence`): $\sum_k \partial_k X^k(x)$. -/
noncomputable def euclideanDiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : (κ → ℝ) → κ → ℝ) (x : κ → ℝ) : ℝ :=
  ∑ k : κ, fderiv ℝ (fun y ↦ X y k) x (Pi.single k 1)

theorem euclideanDiv_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : (κ → ℝ) → κ → ℝ) (x : κ → ℝ) :
    euclideanDiv X x = ∑ k : κ, fderiv ℝ (fun y ↦ X y k) x (Pi.single k 1) :=
  rfl

theorem coordDiv_const_matrix_eq_euclideanDiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G₀ : Matrix κ κ ℝ} (hdet : 0 < G₀.det) (X : (κ → ℝ) → κ → ℝ) (x : κ → ℝ)
    (hX : DifferentiableAt ℝ X x) :
    coordDiv (fun _ ↦ G₀) X x = euclideanDiv X x := by
  have hsq : Real.sqrt G₀.det ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  simp only [coordDiv, euclideanDiv]
  have hterm (k : κ) :
      fderiv ℝ (fun y ↦ Real.sqrt G₀.det * X y k) x (Pi.single k 1) =
        Real.sqrt G₀.det * fderiv ℝ (fun y ↦ X y k) x (Pi.single k 1) := by
    have hx : DifferentiableAt ℝ (fun y ↦ X y k) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k).differentiableAt).comp x hX
    rw [fderiv_const_mul hx]
    simp [smul_eq_mul]
  simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hsq, one_mul]

/-- Two-term product-rule expansion (`eq:riemannian-divergence-two-terms`) of `coordDiv`. -/
theorem coordDiv_eq_two_terms {κ : Type*} [Fintype κ] [DecidableEq κ]
    {G : (κ → ℝ) → Matrix κ κ ℝ} {X : (κ → ℝ) → κ → ℝ} {x : κ → ℝ}
    (hG : ∀ μ ν, DifferentiableAt ℝ (fun y ↦ G y μ ν) x)
    (hdet : 0 < (G x).det) (hX : DifferentiableAt ℝ X x) :
    coordDiv G X x =
      (∑ k : κ,
        (fderiv ℝ (fun y ↦ Real.sqrt (G y).det) x (Pi.single k 1) / Real.sqrt (G x).det) *
          X x k) +
      euclideanDiv X x := by
  have hdet_diff : DifferentiableAt ℝ (fun y ↦ (G y).det) x := by
    have heq : (fun y ↦ (G y).det) =
        fun y ↦ ∑ σ : Equiv.Perm κ, (Equiv.Perm.sign σ : ℝ) * ∏ j, G y (σ j) j := by
      ext y; rw [Matrix.det_apply]; simp [Units.smul_def]
    rw [heq]
    refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
    exact (HasFDerivAt.finsetProd fun j _ ↦ (hG (σ j) j).hasFDerivAt).differentiableAt
  have hsq_diff : DifferentiableAt ℝ (fun y ↦ Real.sqrt (G y).det) x :=
    (Real.hasDerivAt_sqrt hdet.ne').differentiableAt.comp x hdet_diff
  have hsq_ne : Real.sqrt (G x).det ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  simp only [coordDiv, euclideanDiv]
  have hterm (k : κ) :
      fderiv ℝ (fun y ↦ Real.sqrt (G y).det * X y k) x (Pi.single k 1) =
        Real.sqrt (G x).det * fderiv ℝ (fun y ↦ X y k) x (Pi.single k 1) +
          X x k * fderiv ℝ (fun y ↦ Real.sqrt (G y).det) x (Pi.single k 1) := by
    have hXk : DifferentiableAt ℝ (fun y ↦ X y k) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k).differentiableAt).comp x hX
    rw [fderiv_fun_mul hsq_diff hXk]
    simp [smul_eq_mul]
  simp_rw [hterm, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
  have h1 : (Real.sqrt (G x).det)⁻¹ *
      (Real.sqrt (G x).det * ∑ k : κ, fderiv ℝ (fun y ↦ X y k) x (Pi.single k 1)) =
      ∑ k : κ, fderiv ℝ (fun y ↦ X y k) x (Pi.single k 1) := by
    rw [← mul_assoc, inv_mul_cancel₀ hsq_ne, one_mul]
  have h2 : (Real.sqrt (G x).det)⁻¹ *
      ∑ k : κ, X x k * fderiv ℝ (fun y ↦ Real.sqrt (G y).det) x (Pi.single k 1) =
      ∑ k : κ,
        (fderiv ℝ (fun y ↦ Real.sqrt (G y).det) x (Pi.single k 1) / Real.sqrt (G x).det) *
          X x k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2, add_comm]

end CoordinateDivergence

section TauCetiBridge

/-- Lift a model-space vector field `X_raw : F → F` onto `TauCeti.WithMetric g` over an open
submanifold `U : TopologicalSpace.Opens F`. -/
noncomputable def liftWithMetricField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens F}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x))
    (X_raw : F → F) (z : TauCeti.WithMetric g) : TangentSpace 𝓘(ℝ, F) z :=
  mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (TauCeti.WithMetric.toWithMetric g) z.ofWithMetric
    ((tangentSpaceOpenEquiv z.ofWithMetric).symm
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (z.ofWithMetric : F)).symm (X_raw z.ofWithMetric.1)))

theorem liftWithMetricField_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens F}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x))
    (X_raw : F → F) (z : TauCeti.WithMetric g) :
    liftWithMetricField g X_raw z =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (TauCeti.WithMetric.toWithMetric g) z.ofWithMetric
        ((tangentSpaceOpenEquiv z.ofWithMetric).symm
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (z.ofWithMetric : F)).symm
            (X_raw z.ofWithMetric.1))) :=
  rfl

private theorem eventually_symmL_open_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens F} (x : U) :
    ∀ᶠ y in nhds x, ∀ z : F,
      ((trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) x).symmL ℝ y z : F) = z := by
  filter_upwards [eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := 𝓘(ℝ, F)) x]
    with y hy z
  have hyz := hy z
  rw [tangentSpaceOpenEquiv_apply] at hyz
  rw [hyz, TangentBundle.symmL_trivializationAt_eq_core (by simp)]
  exact DFunLike.congr_fun
    (tangentBundleCore_coordChange_model_space (I := 𝓘(ℝ, F)) (x : F) (y : F) (y : F)) z

private theorem eventually_chartLocalFrame_withMetric {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {U : TopologicalSpace.Opens F}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    (x : TauCeti.WithMetric g) :
    ∀ᶠ z in nhds x, ∀ k : Fin (Module.finrank ℝ F),
      ((chartLocalFrame (I := 𝓘(ℝ, F)) x k z : TangentSpace 𝓘(ℝ, F) z) : F) =
        Module.finBasis ℝ F k := by
  have hcont : Filter.Tendsto (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → U)
      (nhds x) (nhds x.ofWithMetric) :=
    TauCeti.WithMetric.continuous_ofWithMetric.continuousAt
  filter_upwards [hcont.eventually (eventually_symmL_open_eq x.ofWithMetric)] with z hz k
  have h1 := TauCeti.WithMetric.mfderiv_ofWithMetric_chartLocalFrame x z k
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    chartLocalFrame_eq_symmL (I := 𝓘(ℝ, F)) x.ofWithMetric z.ofWithMetric k] at h1
  exact h1.trans (hz (Module.finBasis ℝ F k))

private theorem eventually_localFrameCoeff_liftWithMetricField {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {U : TopologicalSpace.Opens F}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    (X_raw : F → F) (x : TauCeti.WithMetric g) :
    ∀ᶠ z in nhds x, ∀ k : Fin (Module.finrank ℝ F),
      (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x).localFrameCoeff 𝓘(ℝ, F)
          (Module.finBasis ℝ F) k z (liftWithMetricField g X_raw z) =
        (Module.finBasis ℝ F).repr (X_raw z.ofWithMetric.1) k := by
  have hcont : Filter.Tendsto (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → U)
      (nhds x) (nhds x.ofWithMetric) :=
    TauCeti.WithMetric.continuous_ofWithMetric.continuousAt
  have hbase : ∀ᶠ z in nhds x,
      z ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x).baseSet :=
    (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  have hbaseU : ∀ᶠ z in nhds x,
      z.ofWithMetric ∈
        (trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) x.ofWithMetric).baseSet :=
    hcont.eventually
      ((trivializationAt F (TangentSpace 𝓘(ℝ, F)) x.ofWithMetric).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt _ _ _))
  filter_upwards [hbase, hbaseU, hcont.eventually (eventually_symmL_open_eq x.ofWithMetric)]
    with z hz hzU hsymm k
  let eU := trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) x.ofWithMetric
  let vU : TangentSpace 𝓘(ℝ, F) z.ofWithMetric := liftWithMetricField g X_raw z
  have hXeq : vU = eU.symmL ℝ z.ofWithMetric (X_raw z.ofWithMetric.1) := by
    have h1 : (vU : F) = X_raw z.ofWithMetric.1 := by
      dsimp only [vU]
      rw [liftWithMetricField, TauCeti.WithMetric.mfderiv_toWithMetric_apply,
        tangentSpaceOpenEquiv_symm_apply, NormedSpace.fromTangentSpace_symm_apply]
    have h2 : (eU.symmL ℝ z.ofWithMetric (X_raw z.ofWithMetric.1) : F) =
        X_raw z.ofWithMetric.1 :=
      hsymm (X_raw z.ofWithMetric.1)
    exact h1.trans h2.symm
  have hrepr : (eU.continuousLinearMapAt ℝ z.ofWithMetric vU : F) = X_raw z.ofWithMetric.1 := by
    rw [hXeq, eU.continuousLinearMapAt_symmL hzU]
  rw [Trivialization.localFrameCoeff_apply_of_mem_baseSet _ _ hz, Trivialization.basisAt,
    Module.Basis.map_repr, LinearEquiv.symm_symm]
  simp only [LinearEquiv.trans_apply, Trivialization.linearEquivAt_apply]
  have hsnd : ((trivializationAt F (TangentSpace 𝓘(ℝ, F)) x)
      ⟨z, liftWithMetricField g X_raw z⟩).2 = (eU ⟨z.ofWithMetric, vU⟩).2 := by
    rw [TauCeti.WithMetric.trivializationAt_apply_snd x z (liftWithMetricField g X_raw z)]
  rw [hsnd, ← eU.continuousLinearMapAt_apply_of_mem ℝ hzU]
  exact congrArg (fun v ↦ (Module.finBasis ℝ F).repr v k) hrepr

/-- **Coordinate bridge for `TauCeti.Manifold.divergence`**: on `TauCeti.WithMetric g` over an
open submanifold `U : Opens F`, if a metric `g` is represented in a basis `e : Module.Basis κ ℝ F`
by a smooth matrix family `G : F → Matrix κ κ ℝ` with positive determinant, then
`TauCeti.Manifold.divergence 𝓘(ℝ, F) (liftWithMetricField g X_raw) x` agrees with
`coordDivBasis e G X_raw`. -/
theorem tauCeti_divergence_eq_coordDivBasis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Module.Basis κ ℝ F) {U : TopologicalSpace.Opens F}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ⊤ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x)}
    {G : F → Matrix κ κ ℝ}
    (hg : ∀ (y : U) (v w : TangentSpace 𝓘(ℝ, F) y),
      g.inner y v w = ∑ p : κ, ∑ q : κ, G y.1 p q * e.repr v p * e.repr w q)
    (hG_cd : ∀ μ ν, ContDiffOn ℝ 1 (fun y ↦ G y μ ν) U) (hG_pos : ∀ y ∈ U, 0 < (G y).det)
    {X_raw : F → F} (hX_cd : ContDiffOn ℝ 1 X_raw U) (x : TauCeti.WithMetric g) :
    TauCeti.Manifold.divergence 𝓘(ℝ, F) (liftWithMetricField g X_raw) x =
      coordDivBasis e G X_raw x.ofWithMetric.1 := by
  let b := Module.finBasis ℝ F
  let σ : κ ≃ Fin (Module.finrank ℝ F) := e.indexEquiv b
  let eFin : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F := e.reindex σ
  let C : Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ := eFin.toMatrix b
  have hC_det : C.det ≠ 0 := by
    have hmul := congrArg Matrix.det (eFin.toMatrix_mul_toMatrix_flip b)
    rw [Matrix.det_mul, Matrix.det_one] at hmul
    exact left_ne_zero_of_mul_eq_one hmul
  have hrho_ev : ∀ᶠ z in nhds x,
      TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) x z =
        |C.det| * Real.sqrt (G z.ofWithMetric.1).det := by
    filter_upwards [eventually_chartLocalFrame_withMetric x] with z hz
    let Gfin : Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ :=
      (G z.ofWithMetric.1).reindex σ σ
    have hgram : chartGramMatrix (I := 𝓘(ℝ, F)) x z = Cᵀ * Gfin * C := by
      ext i j
      rw [chartGramMatrix_apply, TauCeti.WithMetric.inner_def, hg z.ofWithMetric]
      have hmf (k : Fin (Module.finrank ℝ F)) :
          ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) TauCeti.WithMetric.ofWithMetric z
              (chartLocalFrame (I := 𝓘(ℝ, F)) x k z) : TangentSpace 𝓘(ℝ, F) z.ofWithMetric) :
            F) = b k := by
        rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
        exact hz k
      change (∑ p : κ, ∑ q : κ, G z.ofWithMetric.1 p q *
          e.repr ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) TauCeti.WithMetric.ofWithMetric z
            (chartLocalFrame (I := 𝓘(ℝ, F)) x i z) :
            TangentSpace 𝓘(ℝ, F) z.ofWithMetric) : F) p *
          e.repr ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) TauCeti.WithMetric.ofWithMetric z
            (chartLocalFrame (I := 𝓘(ℝ, F)) x j z) :
            TangentSpace 𝓘(ℝ, F) z.ofWithMetric) : F) q) = _
      rw [hmf i, hmf j]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Gfin,
        Matrix.reindex_apply, Matrix.submatrix_apply, C, Module.Basis.toMatrix, eFin,
        Module.Basis.repr_reindex_apply]
      rw [Fintype.sum_equiv σ (fun p ↦ ∑ q : κ, G z.ofWithMetric.1 p q * e.repr (b i) p *
        e.repr (b j) q) (fun p ↦ ∑ q : Fin (Module.finrank ℝ F),
        (G z.ofWithMetric.1 (σ.symm p) (σ.symm q) *
          e.repr (b i) (σ.symm p) * e.repr (b j) (σ.symm q)))]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        refine Finset.sum_congr rfl fun q _ ↦ by ring
      · intro p
        exact Fintype.sum_equiv σ _ _ fun q ↦ by simp
    have hGfin_det : Gfin.det = (G z.ofWithMetric.1).det := Matrix.det_reindex_self σ _
    rw [TauCeti.chartVolumeDensity_def, hgram, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, hGfin_det]
    have hdet_mul : C.det * (G z.ofWithMetric.1).det * C.det =
        C.det ^ 2 * (G z.ofWithMetric.1).det := by ring
    rw [hdet_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hX_md : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent
      (fun z : TauCeti.WithMetric g ↦
        (⟨z, liftWithMetricField g X_raw z⟩ : TangentBundle 𝓘(ℝ, F) (TauCeti.WithMetric g))) x := by
    let s₀ : (y : U) → TangentSpace 𝓘(ℝ, F) y := fun y ↦ X_raw y.1
    have hs₀ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F).tangent 1
        (fun y : U ↦ (⟨y, s₀ y⟩ : TangentBundle 𝓘(ℝ, F) U)) := by
      intro y
      rw [Bundle.contMDiffAt_totalSpace_iff]
      refine ⟨contMDiffAt_id, ?_⟩
      have hcoord : (fun w : U ↦
            (trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) y ⟨w, s₀ w⟩).2) =ᶠ[𝓝 y]
          fun w : U ↦ X_raw w.1 := by
        have hbaseU :
            (trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) y).baseSet ∈ 𝓝 y :=
          (trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) y).open_baseSet.mem_nhds
            (FiberBundle.mem_baseSet_trivializationAt _ _ _)
        filter_upwards [hbaseU, eventually_symmL_open_eq y] with w hwU hsymm
        let eU := trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) y
        have hsymm_eq : eU.symmL ℝ w (X_raw w.1) = s₀ w := hsymm (X_raw w.1)
        rw [← eU.continuousLinearMapAt_apply_of_mem ℝ hwU, ← hsymm_eq,
          eU.continuousLinearMapAt_symmL hwU]
      exact (((hX_cd.contDiffAt (U.isOpen.mem_nhds y.2)).contMDiffAt).comp y
        (contMDiff_subtype_val y)).congr_of_eventuallyEq hcoord
    have heq : (fun z : TauCeti.WithMetric g ↦
          (⟨z, liftWithMetricField g X_raw z⟩ : TangentBundle 𝓘(ℝ, F) (TauCeti.WithMetric g))) =
        tangentMap 𝓘(ℝ, F) 𝓘(ℝ, F) (TauCeti.WithMetric.toWithMetric g) ∘
          (fun y : U ↦ (⟨y, s₀ y⟩ : TangentBundle 𝓘(ℝ, F) U)) ∘
          TauCeti.WithMetric.ofWithMetric := by
      funext z
      have hfib : (tangentSpaceOpenEquiv z.ofWithMetric).symm
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (z.ofWithMetric : F)).symm
            (X_raw z.ofWithMetric.1)) = s₀ z.ofWithMetric := by
        rw [tangentSpaceOpenEquiv_symm_apply, NormedSpace.fromTangentSpace_symm_apply]
      simp only [Function.comp_apply, tangentMap, liftWithMetricField, hfib]
    rw [heq]
    have htm := ((TauCeti.WithMetric.contMDiff_toWithMetric (g := g)
      (k := (1 + 1 : ℕ∞ω))).contMDiff_tangentMap (m := 1) le_rfl).mdifferentiable
      one_ne_zero ⟨x.ofWithMetric, s₀ x.ofWithMetric⟩
    exact ((htm.comp x.ofWithMetric ((hs₀ x.ofWithMetric).mdifferentiableAt one_ne_zero)).comp x
      ((TauCeti.WithMetric.contMDiff_ofWithMetric (g := g) (k := 1)).mdifferentiableAt
        one_ne_zero))
  have hmul := TauCeti.chartVolumeDensity_mul_divergence (I := 𝓘(ℝ, F)) x
    (FiberBundle.mem_baseSet_trivializationAt _ _ _) hX_md
  have hrho_x : TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) x x =
      |C.det| * Real.sqrt (G x.ofWithMetric.1).det := hrho_ev.self_of_nhds
  let Φ : F → F := fun w ↦ Real.sqrt (G w).det • X_raw w
  have hΦ_diff : DifferentiableAt ℝ Φ x.ofWithMetric.1 := by
    have hdet_diff : DifferentiableAt ℝ (fun w ↦ (G w).det) x.ofWithMetric.1 := by
      have heq : (fun w ↦ (G w).det) =
          fun w ↦ ∑ τ : Equiv.Perm κ, (Equiv.Perm.sign τ : ℝ) * ∏ j, G w (τ j) j := by
        ext w; rw [Matrix.det_apply]; simp [Units.smul_def]
      rw [heq]
      refine DifferentiableAt.fun_sum fun τ _ ↦ DifferentiableAt.const_mul ?_ _
      exact (HasFDerivAt.finsetProd fun j _ ↦
        (((hG_cd (τ j) j).contDiffAt (U.isOpen.mem_nhds x.ofWithMetric.2)).differentiableAt
          one_ne_zero).hasFDerivAt).differentiableAt
    have hsq_at : DifferentiableAt ℝ (fun w ↦ Real.sqrt (G w).det) x.ofWithMetric.1 :=
      (Real.hasDerivAt_sqrt (hG_pos x.ofWithMetric.1 x.ofWithMetric.2).ne').differentiableAt.comp
        x.ofWithMetric.1 hdet_diff
    exact hsq_at.smul ((hX_cd.contDiffAt (U.isOpen.mem_nhds x.ofWithMetric.2)).differentiableAt
      one_ne_zero)
  have hterm (k : Fin (Module.finrank ℝ F)) :
      mvfderiv 𝓘(ℝ, F) (fun z ↦ TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) x z *
          (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x).localFrameCoeff 𝓘(ℝ, F) b k z
            (liftWithMetricField g X_raw z)) x (chartLocalFrame (I := 𝓘(ℝ, F)) x k x) =
        |C.det| * b.repr (fderiv ℝ Φ x.ofWithMetric.1 (b k)) k := by
    have hev : (fun z ↦ TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) x z *
          (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x).localFrameCoeff 𝓘(ℝ, F) b k z
            (liftWithMetricField g X_raw z)) =ᶠ[𝓝 x]
        fun z ↦ |C.det| * b.repr (Φ z.ofWithMetric.1) k := by
      filter_upwards [hrho_ev, eventually_localFrameCoeff_liftWithMetricField X_raw x]
        with z hzρ hzX
      rw [hzρ, hzX k]
      simp only [Φ, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hev.mvfderiv_eq]
    have hcomp : (fun z : TauCeti.WithMetric g ↦ |C.det| * b.repr (Φ z.ofWithMetric.1) k) =
        ((fun w : F ↦ |C.det| * b.repr (Φ w) k) ∘ Subtype.val) ∘ TauCeti.WithMetric.ofWithMetric :=
      rfl
    have hcf : HasFDerivAt (fun w : F ↦ |C.det| * b.repr (Φ w) k)
        (|C.det| • (b.coord k).toContinuousLinearMap.comp (fderiv ℝ Φ x.ofWithMetric.1))
        x.ofWithMetric.1 := by
      have hcoord : HasFDerivAt (fun w : F ↦ b.repr (Φ w) k)
          ((b.coord k).toContinuousLinearMap.comp (fderiv ℝ Φ x.ofWithMetric.1))
          x.ofWithMetric.1 :=
        (b.coord k).toContinuousLinearMap.hasFDerivAt.comp _ hΦ_diff.hasFDerivAt
      exact hcoord.const_mul |C.det|
    have hsub : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x.ofWithMetric :=
      contMDiff_subtype_val.mdifferentiableAt one_ne_zero
    rw [hcomp, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp_apply x.ofWithMetric
      hcf.differentiableAt.mdifferentiableAt hsub _, TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, ← mvfderiv_apply_eq_mfderiv_apply,
      TauCeti.mvfderiv_eq_fderiv_apply, hcf.fderiv,
      TauCeti.WithMetric.mfderiv_ofWithMetric_chartLocalFrame,
      chartLocalFrame_eq_symmL (I := 𝓘(ℝ, F)) x.ofWithMetric x.ofWithMetric k,
      tangentSpaceOpenEquiv_apply,
      ((eventually_symmL_open_eq x.ofWithMetric).self_of_nhds (b k))]
    simp [b]
  have htr : ∑ k : Fin (Module.finrank ℝ F), b.repr (fderiv ℝ Φ x.ofWithMetric.1 (b k)) k =
      ∑ k : κ, e.repr (fderiv ℝ Φ x.ofWithMetric.1 (e k)) k := by
    have h1 : LinearMap.trace ℝ F (fderiv ℝ Φ x.ofWithMetric.1).toLinearMap =
        ∑ k, b.repr (fderiv ℝ Φ x.ofWithMetric.1 (b k)) k := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b]
      simp [Matrix.trace, LinearMap.toMatrix_apply]
    have h2 : LinearMap.trace ℝ F (fderiv ℝ Φ x.ofWithMetric.1).toLinearMap =
        ∑ k, e.repr (fderiv ℝ Φ x.ofWithMetric.1 (e k)) k := by
      rw [LinearMap.trace_eq_matrix_trace ℝ e]
      simp [Matrix.trace, LinearMap.toMatrix_apply]
    exact h1.symm.trans h2
  have he_coord (k : κ) :
      e.repr (fderiv ℝ Φ x.ofWithMetric.1 (e k)) k =
        fderiv ℝ (fun y ↦ Real.sqrt (G y).det * e.repr (X_raw y) k) x.ofWithMetric.1 (e k) := by
    have hfd : HasFDerivAt (fun y ↦ Real.sqrt (G y).det * e.repr (X_raw y) k)
        ((e.coord k).toContinuousLinearMap.comp (fderiv ℝ Φ x.ofWithMetric.1))
        x.ofWithMetric.1 := by
      have heq : (fun y ↦ Real.sqrt (G y).det * e.repr (X_raw y) k) =
          fun y ↦ e.repr (Φ y) k := by
        ext y; simp [Φ, smul_eq_mul]
      rw [heq]
      exact (e.coord k).toContinuousLinearMap.hasFDerivAt.comp _ hΦ_diff.hasFDerivAt
    rw [hfd.fderiv]
    rfl
  have hsum_term :
      (∑ k : Fin (Module.finrank ℝ F),
        mvfderiv 𝓘(ℝ, F) (fun z ↦ TauCeti.chartVolumeDensity (I := 𝓘(ℝ, F)) x z *
            (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x).localFrameCoeff 𝓘(ℝ, F)
              (Module.finBasis ℝ F) k z (liftWithMetricField g X_raw z))
          x (chartLocalFrame (I := 𝓘(ℝ, F)) x k x)) =
        |C.det| * ∑ k : κ, e.repr (fderiv ℝ Φ x.ofWithMetric.1 (e k)) k := by
    rw [← htr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hsum_term, hrho_x] at hmul
  have hC_pos : |C.det| ≠ 0 := abs_ne_zero.mpr hC_det
  have hG_sq : Real.sqrt (G x.ofWithMetric.1).det ≠ 0 :=
    (Real.sqrt_pos.mpr (hG_pos x.ofWithMetric.1 x.ofWithMetric.2)).ne'
  have hsum_eq :
      |C.det| * Real.sqrt (G x.ofWithMetric.1).det *
          TauCeti.Manifold.divergence 𝓘(ℝ, F) (liftWithMetricField g X_raw) x =
        |C.det| *
          ∑ k : κ, fderiv ℝ (fun y ↦ Real.sqrt (G y).det * e.repr (X_raw y) k)
            x.ofWithMetric.1 (e k) := by
    rw [hmul]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ he_coord k
  have hdiv : Real.sqrt (G x.ofWithMetric.1).det *
        TauCeti.Manifold.divergence 𝓘(ℝ, F) (liftWithMetricField g X_raw) x =
      ∑ k : κ, fderiv ℝ (fun y ↦ Real.sqrt (G y).det * e.repr (X_raw y) k)
        x.ofWithMetric.1 (e k) :=
    mul_left_cancel₀ hC_pos (by rw [← mul_assoc]; exact hsum_eq)
  rw [coordDivBasis, ← hdiv]
  field_simp [hG_sq]

end TauCetiBridge

section GeometryExamplesAndProductSplitting

/-- Euclidean 2D divergence illustrations (`App-Geometry.tex:103`). -/
theorem euclideanDiv_2d_examples (x : Fin 2 → ℝ) :
    euclideanDiv (fun y : Fin 2 → ℝ ↦ y) x = 2 ∧
    euclideanDiv (fun y : Fin 2 → ℝ ↦ -y) x = -2 ∧
    euclideanDiv (fun y : Fin 2 → ℝ ↦ ![y 0, -y 1]) x = 0 ∧
    euclideanDiv (fun y : Fin 2 → ℝ ↦ ![y 1, -y 0]) x = 0 := by
  have hp (i j : Fin 2) : fderiv ℝ (fun y : Fin 2 → ℝ ↦ y i) x (Pi.single j 1) =
      if j = i then 1 else 0 := by
    have hfd : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt
    rw [hfd.fderiv]
    simp [Pi.single_apply, eq_comm]
  have hneg (i j : Fin 2) : fderiv ℝ (fun y : Fin 2 → ℝ ↦ -y i) x (Pi.single j 1) =
      if j = i then -1 else 0 := by
    have hfd : HasFDerivAt (fun y : Fin 2 → ℝ ↦ -y i)
        (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.neg
    rw [hfd.fderiv]
    by_cases hji : j = i <;> simp [hji]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [euclideanDiv, Fin.sum_univ_two, hp 0 0, hp 1 1]
    norm_num
  · rw [euclideanDiv, Fin.sum_univ_two]
    have h0 : (fun y : Fin 2 → ℝ ↦ (-y) 0) = fun y ↦ -y 0 := rfl
    have h1 : (fun y : Fin 2 → ℝ ↦ (-y) 1) = fun y ↦ -y 1 := rfl
    rw [h0, h1, hneg 0 0, hneg 1 1]
    norm_num
  · rw [euclideanDiv, Fin.sum_univ_two]
    have h0 : (fun y : Fin 2 → ℝ ↦ (![y 0, -y 1] : Fin 2 → ℝ) 0) = fun y ↦ y 0 := rfl
    have h1 : (fun y : Fin 2 → ℝ ↦ (![y 0, -y 1] : Fin 2 → ℝ) 1) = fun y ↦ -y 1 := rfl
    rw [h0, h1, hp 0 0, hneg 1 1]
    norm_num
  · rw [euclideanDiv, Fin.sum_univ_two]
    have h0 : (fun y : Fin 2 → ℝ ↦ (![y 1, -y 0] : Fin 2 → ℝ) 0) = fun y ↦ y 1 := rfl
    have h1 : (fun y : Fin 2 → ℝ ↦ (![y 1, -y 0] : Fin 2 → ℝ) 1) = fun y ↦ -y 0 := rfl
    rw [h0, h1, hp 1 0, hneg 0 1]
    norm_num

/-- Induced Riemannian metric matrix on $S^2$ in spherical coordinates $(\theta, \phi)$
(`App-Geometry.tex:129-138`): $g = \mathrm{diag}(1, \sin^2\theta)$. -/
noncomputable def sphereMatrix (p : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, Real.sin (p 0) ^ 2]

theorem det_sphereMatrix (p : Fin 2 → ℝ) : (sphereMatrix p).det = Real.sin (p 0) ^ 2 := by
  rw [sphereMatrix, Matrix.det_diagonal, Fin.prod_univ_two]
  simp

/-- Sphere divergence Example (`App-Geometry.tex:129-138`): for $0 < \theta < \pi$,
$\mathrm{div}_{S^2} X = \partial_\theta X^\theta + \partial_\phi X^\phi +
X^\theta / \tan \theta$; longitudinal field `(1, 0)` has divergence `1 / tan θ`, while
latitudinal field `(0, 1)` is divergence-free. -/
theorem coordDiv_sphereMatrix {X : (Fin 2 → ℝ) → Fin 2 → ℝ} {p : Fin 2 → ℝ}
    (hsin : 0 < Real.sin (p 0)) (hX : DifferentiableAt ℝ X p) :
    coordDiv sphereMatrix X p =
      fderiv ℝ (fun q ↦ X q 0) p (Pi.single 0 1) +
        fderiv ℝ (fun q ↦ X q 1) p (Pi.single 1 1) +
        X p 0 / Real.tan (p 0) := by
  have hG : ∀ μ ν, DifferentiableAt ℝ (fun q ↦ sphereMatrix q μ ν) p := fun μ ν ↦ by
    have hdiag : (fun q ↦ sphereMatrix q μ ν) =
        fun q ↦ if μ = ν then ![1, Real.sin (q 0) ^ 2] μ else 0 := by
      ext q; simp [sphereMatrix, Matrix.diagonal_apply]
    rw [hdiag]
    by_cases hμν : μ = ν
    · subst hμν; simp only [ite_true]
      fin_cases μ
      · simp [differentiableAt_const]
      · change DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ Real.sin (q 0) ^ 2) p
        exact (Real.differentiableAt_sin.comp p
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt).pow 2
    · simp only [hμν, ite_false]; exact differentiableAt_const 0
  have hdet_pos : 0 < (sphereMatrix p).det := by rw [det_sphereMatrix]; exact sq_pos_of_pos hsin
  rw [coordDiv_eq_two_terms hG hdet_pos hX, euclideanDiv, Fin.sum_univ_two, Fin.sum_univ_two]
  have hsq_eq : Real.sqrt (sphereMatrix p).det = Real.sin (p 0) := by
    rw [det_sphereMatrix, Real.sqrt_sq hsin.le]
  have hsq_ev : (fun q ↦ Real.sqrt (sphereMatrix q).det) =ᶠ[𝓝 p] fun q ↦ Real.sin (q 0) := by
    have hopen : IsOpen {q : Fin 2 → ℝ | 0 < Real.sin (q 0)} :=
      isOpen_lt continuous_const (Real.continuous_sin.comp (continuous_apply 0))
    filter_upwards [hopen.mem_nhds hsin] with q hq
    rw [det_sphereMatrix, Real.sqrt_sq hq.le]
  have hsin_fd : HasFDerivAt (fun q : Fin 2 → ℝ ↦ Real.sin (q 0))
      (Real.cos (p 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) p := by
    have h0 : HasFDerivAt (fun q : Fin 2 → ℝ ↦ q 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    exact (Real.hasDerivAt_sin (p 0)).comp_hasFDerivAt p h0
  rw [hsq_ev.fderiv_eq, hsin_fd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, Fin.isValue]
  rw [hsq_eq, Real.tan_eq_sin_div_cos, div_eq_mul_inv (X p 0), inv_div]
  simp only [Fin.reduceEq, ite_true, ite_false, mul_one, mul_zero, zero_mul, add_zero, zero_div]
  ring

theorem coordDiv_sphereMatrix_longitudinal {p : Fin 2 → ℝ} (hsin : 0 < Real.sin (p 0)) :
    coordDiv sphereMatrix (fun _ ↦ ![1, 0]) p = (Real.tan (p 0))⁻¹ := by
  rw [coordDiv_sphereMatrix hsin (differentiableAt_const _)]
  simp [one_div]

theorem coordDiv_sphereMatrix_latitudinal {p : Fin 2 → ℝ} (hsin : 0 < Real.sin (p 0)) :
    coordDiv sphereMatrix (fun _ ↦ ![0, 1]) p = 0 := by
  rw [coordDiv_sphereMatrix hsin (differentiableAt_const _)]
  simp

private theorem det_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o] {m' : o → Type*}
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

/-- **Lemma `lemma:div-does-not-mix`** (`App-Geometry.tex:147-169`, block-diagonal product form):
for a product of coordinate metrics `G_i` and product vector field `X_i` depending only on block
`i`, the divergence on the product manifold equals the sum of the factor divergences. -/
theorem coordDiv_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (G : ∀ i, (κ i → ℝ) → Matrix (κ i) (κ i) ℝ)
    (hG_diff : ∀ i (x : κ i → ℝ) μ ν, DifferentiableAt ℝ (fun y ↦ G i y μ ν) x)
    (hG_pos : ∀ i (x : κ i → ℝ), 0 < (G i x).det)
    (X : ∀ i, (κ i → ℝ) → (κ i → ℝ))
    (hX_diff : ∀ i (x : κ i → ℝ), DifferentiableAt ℝ (X i) x)
    (x : (Σ i, κ i) → ℝ) :
    let blockG : ((Σ i, κ i) → ℝ) → Matrix (Σ i, κ i) (Σ i, κ i) ℝ :=
      fun z ↦ Matrix.blockDiagonal' fun i ↦ G i (fun μ ↦ z ⟨i, μ⟩)
    let blockX : ((Σ i, κ i) → ℝ) → (Σ i, κ i) → ℝ :=
      fun z p ↦ X p.1 (fun ν ↦ z ⟨p.1, ν⟩) p.2
    coordDiv blockG blockX x = ∑ i : ι, coordDiv (G i) (X i) (fun μ ↦ x ⟨i, μ⟩) := by
  intro blockG blockX
  have hG_block_diff : ∀ p q, DifferentiableAt ℝ (fun z ↦ blockG z p q) x := by
    rintro ⟨i, μ⟩ ⟨j, ν⟩
    by_cases hji : i = j
    · subst hji
      have heq : (fun z : (Σ k, κ k) → ℝ ↦ blockG z ⟨i, μ⟩ ⟨i, ν⟩) =
          fun z ↦ G i (fun ρ ↦ z ⟨i, ρ⟩) μ ν := by
        ext z; exact Matrix.blockDiagonal'_apply_eq _ i μ ν
      rw [heq]
      have hproj : DifferentiableAt ℝ (fun z : (Σ k, κ k) → ℝ ↦ fun ρ ↦ z ⟨i, ρ⟩) x :=
        differentiableAt_pi.mpr fun ρ ↦
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Σ k, κ k ↦ ℝ) ⟨i, ρ⟩).differentiableAt
      exact (hG_diff i (fun ρ ↦ x ⟨i, ρ⟩) μ ν).comp x hproj
    · have heq : (fun z : (Σ k, κ k) → ℝ ↦ blockG z ⟨i, μ⟩ ⟨j, ν⟩) = fun _ ↦ 0 := by
        ext z; exact Matrix.blockDiagonal'_apply_ne _ μ ν hji
      rw [heq]
      exact differentiableAt_const 0
  have hdet_block (z : (Σ i, κ i) → ℝ) :
      (blockG z).det = ∏ i : ι, (G i (fun μ ↦ z ⟨i, μ⟩)).det :=
    det_blockDiagonal' _
  have hdet_pos : 0 < (blockG x).det := by
    rw [hdet_block]
    exact Finset.prod_pos fun i _ ↦ hG_pos i _
  have hX_block_diff : DifferentiableAt ℝ blockX x := by
    refine differentiableAt_pi.mpr fun ⟨i, μ⟩ ↦ ?_
    have hproj : DifferentiableAt ℝ (fun z : (Σ k, κ k) → ℝ ↦ fun ν ↦ z ⟨i, ν⟩) x :=
      differentiableAt_pi.mpr fun ν ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Σ k, κ k ↦ ℝ) ⟨i, ν⟩).differentiableAt
    have hXᵢμ : DifferentiableAt ℝ (fun w : κ i → ℝ ↦ X i w μ) (fun ν ↦ x ⟨i, ν⟩) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ i ↦ ℝ) μ).differentiableAt).comp _
        (hX_diff i _)
    exact hXᵢμ.comp x hproj
  rw [coordDiv_eq_two_terms hG_block_diff hdet_pos hX_block_diff, euclideanDiv, Fintype.sum_sigma,
    Fintype.sum_sigma]
  have hG_at_x (i : ι) : 0 < (G i (fun μ ↦ x ⟨i, μ⟩)).det := hG_pos i _
  have hsq_pos (i : ι) : 0 < Real.sqrt (G i (fun μ ↦ x ⟨i, μ⟩)).det :=
    Real.sqrt_pos.mpr (hG_at_x i)
  have hdet_i_diff (i : ι) :
      DifferentiableAt ℝ (fun w : κ i → ℝ ↦ (G i w).det) (fun ν ↦ x ⟨i, ν⟩) := by
    have heq : (fun w ↦ (G i w).det) =
        fun w ↦ ∑ σ : Equiv.Perm (κ i), (Equiv.Perm.sign σ : ℝ) * ∏ j, G i w (σ j) j := by
      ext w; rw [Matrix.det_apply]; simp [Units.smul_def]
    rw [heq]
    refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
    exact (HasFDerivAt.finsetProd fun j _ ↦ (hG_diff i _ (σ j) j).hasFDerivAt).differentiableAt
  have hterm1 (i : ι) (μ : κ i) :
      fderiv ℝ (fun z ↦ Real.sqrt (blockG z).det) x (Pi.single ⟨i, μ⟩ 1) /
          Real.sqrt (blockG x).det =
        fderiv ℝ (fun w ↦ Real.sqrt (G i w).det) (fun ν ↦ x ⟨i, ν⟩) (Pi.single μ 1) /
          Real.sqrt (G i (fun ν ↦ x ⟨i, ν⟩)).det := by
    let P_i : ((Σ k, κ k) → ℝ) →L[ℝ] (κ i → ℝ) :=
      ContinuousLinearMap.pi fun ν ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Σ k, κ k ↦ ℝ) ⟨i, ν⟩
    let c : ℝ := ∏ j ∈ Finset.univ.erase i, Real.sqrt (G j (fun ν ↦ x ⟨j, ν⟩)).det
    have hc_pos : 0 < c := Finset.prod_pos fun j _ ↦ hsq_pos j
    have hline :
        (fun t : ℝ ↦ Real.sqrt (blockG (x + t • Pi.single ⟨i, μ⟩ 1)).det) =
          fun t : ℝ ↦ c * Real.sqrt (G i (P_i x + t • Pi.single μ 1)).det := by
      ext t
      let xt : (Σ k, κ k) → ℝ := x + t • Pi.single ⟨i, μ⟩ 1
      rw [hdet_block, Real.sqrt_prod Finset.univ fun j _ ↦ (hG_pos j (fun ν ↦ xt ⟨j, ν⟩)).le]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        have hupd : (fun ν ↦ xt ⟨j, ν⟩) = fun ν ↦ x ⟨j, ν⟩ := by
          ext ν
          have hne : (⟨j, ν⟩ : Σ k, κ k) ≠ ⟨i, μ⟩ := fun h ↦ hji (congrArg Sigma.fst h)
          simp [xt, Pi.single_eq_of_ne hne]
        rw [hupd]
      · have hupd_i : (fun ν ↦ xt ⟨i, ν⟩) = P_i x + t • Pi.single μ (1 : ℝ) := by
          ext ν
          simp only [xt, P_i, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.pi_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply]
          by_cases hν : ν = μ <;> simp [hν]
        rw [hupd_i]
    have hdet_full_diff : DifferentiableAt ℝ (fun z ↦ (blockG z).det) x := by
      have heq : (fun z ↦ (blockG z).det) =
          fun z ↦ ∑ σ : Equiv.Perm (Σ k, κ k),
            (Equiv.Perm.sign σ : ℝ) * ∏ j, blockG z (σ j) j := by
        ext z; rw [Matrix.det_apply]; simp [Units.smul_def]
      rw [heq]
      refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
      exact (HasFDerivAt.finsetProd fun j _ ↦ (hG_block_diff (σ j) j).hasFDerivAt).differentiableAt
    have hd_lhs : HasDerivAt (fun t : ℝ ↦ Real.sqrt (blockG (x + t • Pi.single ⟨i, μ⟩ 1)).det)
        (fderiv ℝ (fun z ↦ Real.sqrt (blockG z).det) x (Pi.single ⟨i, μ⟩ 1)) 0 := by
      have hsq : DifferentiableAt ℝ (fun z ↦ Real.sqrt (blockG z).det) x :=
        (Real.hasDerivAt_sqrt hdet_pos.ne').differentiableAt.comp x hdet_full_diff
      have hpath := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single ⟨i, μ⟩ (1 : ℝ))).const_add x
      rw [one_smul] at hpath
      have hpt : x + (0 : ℝ) • Pi.single ⟨i, μ⟩ (1 : ℝ) = x := by simp
      have hsq' : HasFDerivAt (fun z ↦ Real.sqrt (blockG z).det)
          (fderiv ℝ (fun z ↦ Real.sqrt (blockG z).det) x)
          (x + (0 : ℝ) • Pi.single ⟨i, μ⟩ (1 : ℝ)) := by
        rw [hpt]; exact hsq.hasFDerivAt
      exact hsq'.comp_hasDerivAt 0 hpath
    have hd_rhs : HasDerivAt
        (fun t : ℝ ↦ c * Real.sqrt (G i (P_i x + t • Pi.single μ 1)).det)
        (c * fderiv ℝ (fun w ↦ Real.sqrt (G i w).det) (P_i x) (Pi.single μ 1)) 0 := by
      have hsq : DifferentiableAt ℝ (fun w ↦ Real.sqrt (G i w).det) (P_i x) :=
        (Real.hasDerivAt_sqrt (hG_at_x i).ne').differentiableAt.comp (P_i x) (hdet_i_diff i)
      have hpath := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ (1 : ℝ))).const_add (P_i x)
      rw [one_smul] at hpath
      have hpt : P_i x + (0 : ℝ) • Pi.single μ (1 : ℝ) = P_i x := by simp
      have hsq' : HasFDerivAt (fun w ↦ Real.sqrt (G i w).det)
          (fderiv ℝ (fun w ↦ Real.sqrt (G i w).det) (P_i x))
          (P_i x + (0 : ℝ) • Pi.single μ (1 : ℝ)) := by
        rw [hpt]; exact hsq.hasFDerivAt
      exact (hsq'.comp_hasDerivAt 0 hpath).const_mul c
    rw [hline] at hd_lhs
    have heq_deriv := hd_lhs.unique hd_rhs
    have hsq_full : Real.sqrt (blockG x).det = c * Real.sqrt (G i (P_i x)).det := by
      rw [hdet_block, Real.sqrt_prod Finset.univ fun j _ ↦ (hG_pos j (fun ν ↦ x ⟨j, ν⟩)).le,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
      rfl
    rw [heq_deriv, hsq_full]
    have hsqi : Real.sqrt (G i (P_i x)).det ≠ 0 := (hsq_pos i).ne'
    change c * fderiv ℝ (fun w ↦ Real.sqrt (G i w).det) (fun ν ↦ x ⟨i, ν⟩) (Pi.single μ 1) /
        (c * Real.sqrt (G i (fun ν ↦ x ⟨i, ν⟩)).det) = _
    field_simp [hc_pos.ne', hsqi]
  have hterm2 (i : ι) (μ : κ i) :
      fderiv ℝ (fun z ↦ blockX z ⟨i, μ⟩) x (Pi.single ⟨i, μ⟩ 1) =
        fderiv ℝ (fun w ↦ X i w μ) (fun ν ↦ x ⟨i, ν⟩) (Pi.single μ 1) := by
    let P_i : ((Σ k, κ k) → ℝ) →L[ℝ] (κ i → ℝ) :=
      ContinuousLinearMap.pi fun ν ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Σ k, κ k ↦ ℝ) ⟨i, ν⟩
    have hcomp : (fun z ↦ blockX z ⟨i, μ⟩) = (fun w ↦ X i w μ) ∘ P_i := rfl
    have hXiμ : DifferentiableAt ℝ (fun w ↦ X i w μ) (P_i x) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ i ↦ ℝ) μ).differentiableAt).comp _
        (hX_diff i _)
    rw [hcomp, (hXiμ.hasFDerivAt.comp x P_i.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    congr 1
    ext ν
    simp only [P_i, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.single_apply]
    by_cases hν : ν = μ <;> simp [hν]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordDiv_eq_two_terms (hG_diff i _) (hG_pos i _) (hX_diff i _), euclideanDiv]
  congr 1
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hterm1 i μ]
  · exact Finset.sum_congr rfl fun μ _ ↦ hterm2 i μ

end GeometryExamplesAndProductSplitting

end Papers.arxiv_2405_07224
