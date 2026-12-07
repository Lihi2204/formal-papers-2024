module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Salcedo, "Reduction of unitary
   operators, quantum graphs and quantum channels", arXiv:2407.19536 (v2),
   https://arxiv.org/abs/2407.19536v2, DOI: https://doi.org/10.1088/1751-8121/ada2c8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19536.Defs
public import Papers.arxiv_2407_19536.QuantumChannelNorms
public import Papers.arxiv_2407_19536.UnitaryProperties
public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import TauCeti.Topology.Algebra.Module.Trace

import PaperLib.Analysis.OperatorSpace.CompletelyPositive
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Quantum Channel Reduction, Block Equations, and Convergence

This module formalizes Section 4.2 of the paper using standard Lean axioms: minimal Stinespring
dilation and partial-trace non-uniqueness (`stinespring_reduction_non_unique`), subspace channels
`embedSub`/`projSub`, decoherence `blockDecohereCP`/`decohereChannel` (`T'`) and four-sector
projectors `sector00`..`sector11`, systems `(4.14)`/`(4.19)` and counterexample `(4.20)`,
blocks `(4.21)`, iterates `(4.22)`, ambient step `channelAmbientStep` (`(4.27)` / Lemma 4),
Proposition 10 (`pr:14`), Definition 7 (`df:5`) `channelReduction`, series `(4.29)`, and
resolvents `(4.30)`.

## Source correspondence

* `paper.v2.tex` Section 4.2 (`sec:2.b`, lines 2114-2415): Stinespring non-uniqueness (2114-2120),
  sectors and `T'` (`(4.12)`-`(4.18)`, 2122-2199), `(4.14)`/`(4.19)` (`eq:2.12a`/`eq:2.12c`),
  `(4.20)` (`eq:2.15`), `(4.21)` (`eq:2.58`), `(4.22)` (`eq:2.22`), Prop. 10 (`pr:14`, `(4.27)` /
  `eq:2.18`), Def. 7 (`df:5`), `(4.29)` (`eq:2.23b`), `(4.30)` (`eq:2.23a`), `arXiv:2407.19536v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19536

open scoped CStarAlgebra ComplexOrder InnerProductSpace TensorProduct
open Filter Topology

section StinespringAndPartialTrace

universe u v

/-- Every finite-dimensional `QuantumChannel` admits a minimal Stinespring dilation (`L2114`). -/
theorem quantumChannel_exists_stinespring {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]
    (Φ : QuantumChannel H F) :
    ∃ D : CStarAlgebra.StinespringDilation.{max u v} Φ.toLinearMap, D.IsMinimal := by
  rw [QuantumChannel.toLinearMap_def]
  exact ⟨Φ.toCP.stinespringDilation, Φ.toCP.isMinimal_stinespringDilation⟩

section AppendEnv

variable {E Env : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup Env] [InnerProductSpace ℂ Env]

/-- Continuous linear map `x ↦ x ⊗ₜ e` for `e : Env`. -/
noncomputable def appendEnvCLM (e : Env) : E →L[ℂ] (E ⊗[ℂ] Env) :=
  (TensorProduct.mkL ℂ E Env).flip e

theorem appendEnvCLM_def (e : Env) :
    (appendEnvCLM (E := E) e).toLinearMap = ((TensorProduct.mkL ℂ E Env).flip e).toLinearMap :=
  by rfl
@[simp] theorem appendEnvCLM_apply (e : Env) (x : E) : appendEnvCLM e x = x ⊗ₜ[ℂ] e := by rfl

/-- Isometric state-appending map `x ↦ x ⊗ₜ e` for a unit vector `e : Env`. -/
noncomputable def appendEnvIsometry {e : Env} (he : ‖e‖ = 1) : E →ₗᵢ[ℂ] (E ⊗[ℂ] Env) where
  toLinearMap := (appendEnvCLM (E := E) e).toLinearMap
  norm_map' x := by change ‖x ⊗ₜ[ℂ] e‖ = ‖x‖; rw [TensorProduct.norm_tmul, he, mul_one]

theorem appendEnvIsometry_def {e : Env} (he : ‖e‖ = 1) :
    (appendEnvIsometry (E := E) he).toLinearMap = (appendEnvCLM (E := E) e).toLinearMap :=
  by rfl
@[simp] theorem appendEnvIsometry_apply {e : Env} (he : ‖e‖ = 1) (x : E) :
    appendEnvIsometry he x = x ⊗ₜ[ℂ] e := by rfl
@[simp] theorem appendEnvIsometry_toContinuousLinearMap {e : Env} (he : ‖e‖ = 1) :
    (appendEnvIsometry (E := E) he).toContinuousLinearMap = appendEnvCLM e := by rfl

end AppendEnv

section PartialTrace

variable {E Env : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup Env] [InnerProductSpace ℂ Env]
  [FiniteDimensional ℂ Env]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ Env] in
@[simp]
theorem appendEnvCLM_adjoint_tmul [CompleteSpace (E ⊗[ℂ] Env)] (e : Env) (x : E) (y : Env) :
    (appendEnvCLM (E := E) e).adjoint (x ⊗ₜ[ℂ] y) = ⟪e, y⟫_ℂ • x := by
  refine ext_inner_left ℂ fun x' => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, appendEnvCLM_apply, TensorProduct.inner_tmul,
    inner_smul_right, mul_comm]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ Env] in
private lemma sum_appendEnvCLM_comp_adjoint [CompleteSpace (E ⊗[ℂ] Env)]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ Env) :
    ∑ i : ι, appendEnvCLM (E := E) (b i) ∘L (appendEnvCLM (E := E) (b i)).adjoint =
      ContinuousLinearMap.id ℂ (E ⊗[ℂ] Env) := by
  refine ContinuousLinearMap.coe_inj.mp (TensorProduct.ext' fun x y => ?_)
  change (∑ i : ι, appendEnvCLM (E := E) (b i) ∘L (appendEnvCLM (E := E) (b i)).adjoint)
    (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] y
  rw [sum_apply]
  simp only [ContinuousLinearMap.comp_apply, appendEnvCLM_adjoint_tmul, appendEnvCLM_apply]
  simp_rw [TensorProduct.smul_tmul]
  rw [← TensorProduct.tmul_sum, b.sum_repr' y]

/-- Partial trace over `Env` with orthonormal basis `b`, as a `QuantumChannel`. -/
noncomputable def partialTraceEnv [CompleteSpace (E ⊗[ℂ] Env)] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ Env) : QuantumChannel (E ⊗[ℂ] Env) E where
  toCP := sumCP Finset.univ fun i => superop (appendEnvCLM (E := E) (b i)).adjoint
  trace_preserving' := isTracePreserving_iff.mpr fun X => by
    rw [sumCP_toLinearMap, LinearMap.sum_apply, map_sum]
    have hterm (i : ι) :
        TauCeti.traceCLM ℂ E ((superop (appendEnvCLM (E := E) (b i)).adjoint).toLinearMap X) =
          TauCeti.traceCLM ℂ (E ⊗[ℂ] Env)
            (X ∘L (appendEnvCLM (E := E) (b i) ∘L (appendEnvCLM (E := E) (b i)).adjoint)) := by
      change TauCeti.traceCLM ℂ E (superop (appendEnvCLM (E := E) (b i)).adjoint X) = _
      rw [superop_apply, ContinuousLinearMap.adjoint_adjoint, TauCeti.traceCLM_apply,
        TauCeti.traceCLM_apply, ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
        ← ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.comp_assoc]
    have hsum : (∑ i : ι, X ∘L (appendEnvCLM (E := E) (b i) ∘L
        (appendEnvCLM (E := E) (b i)).adjoint)) =
        X ∘L ∑ i : ι, appendEnvCLM (E := E) (b i) ∘L (appendEnvCLM (E := E) (b i)).adjoint := by
      ext v; simp
    simp_rw [hterm, ← map_sum, hsum, sum_appendEnvCLM_comp_adjoint b, ContinuousLinearMap.comp_id]

theorem partialTraceEnv_toCP [CompleteSpace (E ⊗[ℂ] Env)] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ Env) : (partialTraceEnv (E := E) b).toCP =
      sumCP Finset.univ fun i => superop (appendEnvCLM (E := E) (b i)).adjoint := by rfl

@[simp] theorem partialTraceEnv_apply [CompleteSpace (E ⊗[ℂ] Env)] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ Env) (X : (E ⊗[ℂ] Env) →L[ℂ] (E ⊗[ℂ] Env)) :
    partialTraceEnv b X =
      ∑ i : ι, (appendEnvCLM (E := E) (b i)).adjoint ∘L X ∘L appendEnvCLM (E := E) (b i) := by
  rw [← QuantumChannel.toCP_apply, partialTraceEnv_toCP, sumCP_apply]
  refine Finset.sum_congr rfl fun i _ => ?_; rw [superop_apply, ContinuousLinearMap.adjoint_adjoint]

/-- Tracing out `Env` from `U_sys ⊗ U_env` with unit ancilla `e₀` recovers `U_sys`. -/
theorem partialTraceEnv_congrIsometry {E' Env' ι : Type*} [Fintype ι]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E'] [FiniteDimensional ℂ E']
    [NormedAddCommGroup Env'] [InnerProductSpace ℂ Env']
    [FiniteDimensional ℂ Env'] [CompleteSpace (E ⊗[ℂ] Env)]
    [CompleteSpace (E' ⊗[ℂ] Env')] (b : OrthonormalBasis ι ℂ Env') {e₀ : Env} (he₀ : ‖e₀‖ = 1)
    (U_sys : E ≃ₗᵢ[ℂ] E') (U_env : Env ≃ₗᵢ[ℂ] Env') :
    (partialTraceEnv b).comp ((QuantumChannel.ofLinearIsometryEquiv
        (TensorProduct.congrIsometry U_sys U_env)).comp
        (QuantumChannel.ofLinearIsometry (appendEnvIsometry he₀))) =
      QuantumChannel.ofLinearIsometryEquiv U_sys := by
  ext ρ
  rw [QuantumChannel.comp_apply, QuantumChannel.comp_apply, QuantumChannel.ofLinearIsometry_apply,
    QuantumChannel.ofLinearIsometryEquiv_apply, appendEnvIsometry_toContinuousLinearMap,
    partialTraceEnv_apply]
  simp only [ContinuousLinearMap.comp_assoc]
  have hcomp (i : ι) :
      (appendEnvCLM (b i)).adjoint ∘L ((TensorProduct.congrIsometry U_sys U_env :
          (E ⊗[ℂ] Env) →L[ℂ] (E' ⊗[ℂ] Env')) ∘L appendEnvCLM e₀) =
        ⟪b i, U_env e₀⟫_ℂ • (U_sys : E →L[ℂ] E') := by ext1 x; simp [smul_apply]
  have hsum_term (i : ι) :
      (appendEnvCLM (b i)).adjoint ∘L (TensorProduct.congrIsometry U_sys U_env :
          (E ⊗[ℂ] Env) →L[ℂ] (E' ⊗[ℂ] Env')) ∘L appendEnvCLM e₀ ∘L ρ ∘L
          (appendEnvCLM e₀).adjoint ∘L (TensorProduct.congrIsometry U_sys U_env :
          (E ⊗[ℂ] Env) →L[ℂ] (E' ⊗[ℂ] Env')).adjoint ∘L appendEnvCLM (b i) =
        superop (⟪b i, U_env e₀⟫_ℂ • (U_sys : E →L[ℂ] E')) ρ := by
    rw [superop_apply, ← hcomp i, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    simp only [ContinuousLinearMap.comp_assoc]
  have hsuper (c : ℂ) : superop (c • (U_sys : E →L[ℂ] E')) ρ =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • superop (U_sys : E →L[ℂ] E') ρ := by
    ext x
    simp only [superop_apply, ContinuousLinearMap.comp_apply, smul_apply,
      map_smulₛₗ ContinuousLinearMap.adjoint c _, map_smul, smul_smul]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hsum_term, hsuper, ← Finset.sum_smul]
  have hcast : (∑ i : ι, ((‖⟪b i, U_env e₀⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    exact_mod_cast by simpa [U_env.norm_map, he₀] using b.sum_sq_norm_inner_right (U_env e₀)
  rw [hcast, one_smul, QuantumChannel.ofLinearIsometryEquiv_apply, superop_apply]

end PartialTrace

/-- The subspace `K ⊗ Env` inside `E ⊗ Env`. -/
noncomputable def dilatedSubspace {E : Type*} (Env : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup Env] [InnerProductSpace ℂ Env]
    (K : Submodule ℂ E) : Submodule ℂ (E ⊗[ℂ] Env) :=
  LinearMap.range (K.subtypeₗᵢ.rTensor Env).toLinearMap

/-- Canonical linear isometry equivalence `(↥K ⊗ Env) ≃ₗᵢ[ℂ] dilatedSubspace Env K`. -/
noncomputable def tensorSubEquiv {E Env : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup Env] [InnerProductSpace ℂ Env] (K : Submodule ℂ E) :
    (↥K ⊗[ℂ] Env) ≃ₗᵢ[ℂ] dilatedSubspace Env K :=
  { toLinearEquiv := LinearEquiv.ofInjective (K.subtypeₗᵢ.rTensor Env).toLinearMap
      (K.subtypeₗᵢ.rTensor Env).injective
    norm_map' := fun x => (K.subtypeₗᵢ.rTensor Env).norm_map x }

@[simp]
theorem coe_tensorSubEquiv_tmul {E Env : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup Env] [InnerProductSpace ℂ Env] (K : Submodule ℂ E) (x : K) (y : Env) :
    ((tensorSubEquiv K (x ⊗ₜ[ℂ] y) : dilatedSubspace Env K) : E ⊗[ℂ] Env) = (x : E) ⊗ₜ[ℂ] y := by
  change ((LinearEquiv.ofInjective (K.subtypeₗᵢ.rTensor Env).toLinearMap
    (K.subtypeₗᵢ.rTensor Env).injective (x ⊗ₜ[ℂ] y) : dilatedSubspace Env K) : E ⊗[ℂ] Env) = _
  rw [LinearEquiv.ofInjective_apply]; rfl

private lemma mem_orthogonal_dilatedSubspace {E Env : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup Env] [InnerProductSpace ℂ Env]
    (K : Submodule ℂ E) {x₀ : E} (hx₀ : x₀ ∈ Kᗮ) (y₀ : Env) :
    x₀ ⊗ₜ[ℂ] y₀ ∈ (dilatedSubspace Env K)ᗮ := by
  rw [Submodule.mem_orthogonal]; rintro _ ⟨w, rfl⟩
  induction w using TensorProduct.inductionOn with
  | tmul v y =>
    change ⟪(v : E) ⊗ₜ[ℂ] y, x₀ ⊗ₜ[ℂ] y₀⟫_ℂ = 0
    rw [TensorProduct.inner_tmul, hx₀ (v : E) v.2, zero_mul]
  | add w₁ w₂ h₁ h₂ => rw [map_add, inner_add_left, h₁, h₂, add_zero]

/-- Non-uniqueness of Stinespring unitary dilations for channel reduction (`L2114-2120`). -/
theorem stinespring_reduction_non_unique :
    let E := EuclideanSpace ℂ (Fin 3)
    let Env := EuclideanSpace ℂ (Fin 2)
    ∃ (_ : CompleteSpace (E ⊗[ℂ] Env)) (H₁ : Submodule ℂ E) (_ : CompleteSpace (↥H₁ ⊗[ℂ] Env))
      (_ : CompleteSpace ↥(dilatedSubspace Env H₁)ᗮ) (T : QuantumChannel E E)
      (R : QuantumChannel H₁ H₁) (b : OrthonormalBasis (Fin 2) ℂ Env) (e₀ : Env)
      (he₀ : ‖e₀‖ = 1) (U₁ U₂ : (E ⊗[ℂ] Env) ≃ₗᵢ[ℂ] (E ⊗[ℂ] Env))
      (Ω₁ Ω₂ : dilatedSubspace Env H₁ ≃ₗᵢ[ℂ] dilatedSubspace Env H₁),
      (partialTraceEnv b).comp ((QuantumChannel.ofLinearIsometryEquiv U₁).comp
        (QuantumChannel.ofLinearIsometry (appendEnvIsometry he₀))) = T ∧
      (partialTraceEnv b).comp ((QuantumChannel.ofLinearIsometryEquiv U₂).comp
        (QuantumChannel.ofLinearIsometry (appendEnvIsometry he₀))) = T ∧
      (partialTraceEnv b).comp ((QuantumChannel.ofLinearIsometryEquiv
        ((tensorSubEquiv H₁).trans (Ω₁.trans (tensorSubEquiv H₁).symm))).comp
        (QuantumChannel.ofLinearIsometry (appendEnvIsometry he₀))) = R ∧
      (partialTraceEnv b).comp ((QuantumChannel.ofLinearIsometryEquiv
        ((tensorSubEquiv H₁).trans (Ω₂.trans (tensorSubEquiv H₁).symm))).comp
        (QuantumChannel.ofLinearIsometry (appendEnvIsometry he₀))) = R ∧
      superop (H := ↥(dilatedSubspace Env H₁)ᗮ) (F := ↥(dilatedSubspace Env H₁)ᗮ)
          (unitaryReduction U₁ Ω₁ : ↥(dilatedSubspace Env H₁)ᗮ →L[ℂ]
            ↥(dilatedSubspace Env H₁)ᗮ) ≠
        superop (H := ↥(dilatedSubspace Env H₁)ᗮ) (F := ↥(dilatedSubspace Env H₁)ᗮ)
          (unitaryReduction U₂ Ω₂ : ↥(dilatedSubspace Env H₁)ᗮ →L[ℂ]
            ↥(dilatedSubspace Env H₁)ᗮ) := by
  intro E Env
  have hCE : CompleteSpace (E ⊗[ℂ] Env) := FiniteDimensional.completeSpace ℂ _
  let b : OrthonormalBasis (Fin 2) ℂ Env := EuclideanSpace.basisFun (Fin 2) ℂ
  let e₀ : Env := b 0
  have he₀ : ‖e₀‖ = 1 := b.orthonormal.1 0
  let v₀ : E := EuclideanSpace.single (0 : Fin 3) 1
  let v₁ : E := EuclideanSpace.single (1 : Fin 3) 1
  let v₂ : E := EuclideanSpace.single (2 : Fin 3) 1
  let H₁ : Submodule ℂ E := Submodule.span ℂ {v₂}
  have hCH1 : CompleteSpace (↥H₁ ⊗[ℂ] Env) := FiniteDimensional.completeSpace ℂ _
  have hCD : CompleteSpace ↥(dilatedSubspace Env H₁)ᗮ := FiniteDimensional.completeSpace ℂ _
  let U_sys : E ≃ₗᵢ[ℂ] E := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (1 : Fin 3) 2)
  let Ω_sys : H₁ ≃ₗᵢ[ℂ] H₁ := LinearIsometryEquiv.refl ℂ H₁
  let Ω'_sys : H₁ ≃ₗᵢ[ℂ] H₁ := smulUnitEquiv (by simp : ‖(-1 : ℂ)‖ = 1) Ω_sys
  let I_env := LinearIsometryEquiv.refl ℂ Env
  let Z_env : Env ≃ₗᵢ[ℂ] Env :=
    { toFun := fun x => !₂[x 0, -x 1], invFun := fun x => !₂[x 0, -x 1]
      left_inv := fun _ => by ext i; fin_cases i <;> simp
      right_inv := fun _ => by ext i; fin_cases i <;> simp
      map_add' := fun x y => by
        ext i; fin_cases i <;>
          first | rfl | (change -(x.ofLp 1 + y.ofLp 1) = -x.ofLp 1 + -y.ofLp 1; ring)
      map_smul' := fun c x => by
        ext i; fin_cases i <;> first | rfl | (change -(c * x.ofLp 1) = c * -x.ofLp 1; ring)
      norm_map' := fun x => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        change ‖x 0‖ ^ 2 + ‖-x 1‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2; simp }
  let U₁ := TensorProduct.congrIsometry U_sys I_env
  let U₂ := TensorProduct.congrIsometry U_sys Z_env
  let e_dil := tensorSubEquiv (Env := Env) H₁
  let Ω₁ := e_dil.symm.trans ((TensorProduct.congrIsometry Ω_sys I_env).trans e_dil)
  let Ω₂ := e_dil.symm.trans ((TensorProduct.congrIsometry Ω'_sys I_env).trans e_dil)
  let T := QuantumChannel.ofLinearIsometryEquiv U_sys
  let R := QuantumChannel.ofLinearIsometryEquiv Ω_sys
  refine ⟨hCE, H₁, hCH1, hCD, T, R, b, e₀, he₀, U₁, U₂, Ω₁, Ω₂,
    partialTraceEnv_congrIsometry b he₀ U_sys I_env,
    partialTraceEnv_congrIsometry b he₀ U_sys Z_env, ?_, ?_, ?_⟩
  · have hconj : e_dil.trans (Ω₁.trans e_dil.symm) =
        TensorProduct.congrIsometry Ω_sys I_env := by ext x; simp [Ω₁]
    rw [hconj]; exact partialTraceEnv_congrIsometry b he₀ Ω_sys I_env
  · have hconj : e_dil.trans (Ω₂.trans e_dil.symm) =
        TensorProduct.congrIsometry Ω'_sys I_env := by ext x; simp [Ω₂]
    rw [hconj]
    have hR : QuantumChannel.ofLinearIsometryEquiv Ω'_sys = R := by
      refine QuantumChannel.ext fun ρ => ?_
      dsimp only [Ω'_sys, R]
      rw [← QuantumChannel.toCP_apply, ← QuantumChannel.toCP_apply,
        QuantumChannel.ofLinearIsometryEquiv_toCP, QuantumChannel.ofLinearIsometryEquiv_toCP,
        coe_smulUnitEquiv, superop_smul_circle (by simp : ‖(-1 : ℂ)‖ = 1)]
    exact (partialTraceEnv_congrIsometry b he₀ Ω'_sys I_env).trans hR
  · have hv₂_mem : v₂ ∈ H₁ := Submodule.subset_span (Set.mem_singleton v₂)
    have horth : ∀ k ≠ (2 : Fin 3), EuclideanSpace.single k (1 : ℂ) ∈ H₁ᗮ := fun k hk => by
      rw [Submodule.mem_orthogonal]; rintro u hu
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp [hk.symm]
    let ψ0 : ↥(dilatedSubspace Env H₁)ᗮ := ⟨(v₀ + v₁) ⊗ₜ[ℂ] e₀,
      mem_orthogonal_dilatedSubspace H₁ (H₁ᗮ.add_mem (horth 0 (by decide))
        (horth 1 (by decide))) e₀⟩
    let φm : ↥(dilatedSubspace Env H₁)ᗮ := ⟨(v₀ - v₁) ⊗ₜ[ℂ] e₀,
      mem_orthogonal_dilatedSubspace H₁ (H₁ᗮ.sub_mem (horth 0 (by decide))
        (horth 1 (by decide))) e₀⟩
    let φ1 : ↥(dilatedSubspace Env H₁) := e_dil (⟨v₂, hv₂_mem⟩ ⊗ₜ[ℂ] e₀)
    have hU0 : U_sys v₀ = v₀ := EuclideanSpace.piLpCongrLeft_single _ 0 1
    have hU1 : U_sys v₁ = v₂ := EuclideanSpace.piLpCongrLeft_single _ 1 1
    have hU2 : U_sys v₂ = v₁ := EuclideanSpace.piLpCongrLeft_single _ 2 1
    have hφ1_val : (φ1 : E ⊗[ℂ] Env) = v₂ ⊗ₜ[ℂ] e₀ := by simp [φ1, e_dil]
    have hred1 : unitaryReduction U₁ Ω₁ ψ0 = ψ0 := (eq_unitaryReduction_of_reductionSystem
      (ψ₁ := Ω₁ φ1) (φ₁ := φ1) <| (reductionSystem_def _ _ _ _ _ _).mpr ⟨by
        have hΩ1 : ((Ω₁ φ1 : ↥(dilatedSubspace Env H₁)) : E ⊗[ℂ] Env) = v₂ ⊗ₜ[ℂ] e₀ := by
          simp [Ω₁, Ω_sys, I_env, φ1, e_dil]
        change ((v₀ + v₁) ⊗ₜ[ℂ] e₀) + (φ1 : E ⊗[ℂ] Env) =
          U₁ (((v₀ + v₁) ⊗ₜ[ℂ] e₀) + ((Ω₁ φ1 : ↥(dilatedSubspace Env H₁)) : E ⊗[ℂ] Env))
        rw [hφ1_val, hΩ1, ← TensorProduct.add_tmul]
        change (v₀ + v₁ + v₂) ⊗ₜ[ℂ] e₀ = U_sys (v₀ + v₁ + v₂) ⊗ₜ[ℂ] e₀
        rw [map_add, map_add, hU0, hU1, hU2]; congr 1; abel, rfl⟩).symm
    have hred2 : unitaryReduction U₂ Ω₂ ψ0 = φm := (eq_unitaryReduction_of_reductionSystem
      (ψ₁ := Ω₂ φ1) (φ₁ := φ1) <| (reductionSystem_def _ _ _ _ _ _).mpr ⟨by
        have hΩ2 : ((Ω₂ φ1 : ↥(dilatedSubspace Env H₁)) : E ⊗[ℂ] Env) = (-v₂) ⊗ₜ[ℂ] e₀ := by
          simp [Ω₂, Ω'_sys, Ω_sys, I_env, φ1, e_dil]
        have hZ0 : Z_env e₀ = e₀ := by
          dsimp [e₀, b]; rw [EuclideanSpace.basisFun_apply]; ext i; fin_cases i <;> simp [Z_env]
        change ((v₀ - v₁) ⊗ₜ[ℂ] e₀) + (φ1 : E ⊗[ℂ] Env) =
          U₂ (((v₀ + v₁) ⊗ₜ[ℂ] e₀) + ((Ω₂ φ1 : ↥(dilatedSubspace Env H₁)) : E ⊗[ℂ] Env))
        rw [hφ1_val, hΩ2, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul]
        change (v₀ - v₁ + v₂) ⊗ₜ[ℂ] e₀ = U_sys (v₀ + v₁ + -v₂) ⊗ₜ[ℂ] Z_env e₀
        rw [hZ0, map_add, map_add, map_neg, hU0, hU1, hU2]; congr 1; abel, rfl⟩).symm
    intro heq
    have happ := DFunLike.congr_fun
      (DFunLike.congr_fun heq (InnerProductSpace.rankOne ℂ ψ0 ψ0)) ψ0
    simp only [superop_rankOne, InnerProductSpace.rankOne_apply] at happ
    change ⟪unitaryReduction U₁ Ω₁ ψ0, ψ0⟫_ℂ • unitaryReduction U₁ Ω₁ ψ0 =
      ⟪unitaryReduction U₂ Ω₂ ψ0, ψ0⟫_ℂ • unitaryReduction U₂ Ω₂ ψ0 at happ
    rw [hred1, hred2] at happ
    have hin (i j : Fin 3) : ⟪EuclideanSpace.single i (1 : ℂ),
        EuclideanSpace.single j (1 : ℂ)⟫_ℂ = if i = j then 1 else 0 := by
      rw [EuclideanSpace.inner_single_left]; simp
    have he0_norm : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; norm_num
    have hinner_m : ⟪φm, ψ0⟫_ℂ = 0 := by
      change ⟪(v₀ - v₁) ⊗ₜ[ℂ] e₀, (v₀ + v₁) ⊗ₜ[ℂ] e₀⟫_ℂ = 0
      rw [TensorProduct.inner_tmul, inner_sub_left, inner_add_right, inner_add_right,
        hin 0 0, hin 0 1, hin 1 0, hin 1 1]; simp
    have hinner_p : ⟪ψ0, ψ0⟫_ℂ = 2 := by
      change ⟪(v₀ + v₁) ⊗ₜ[ℂ] e₀, (v₀ + v₁) ⊗ₜ[ℂ] e₀⟫_ℂ = 2
      rw [TensorProduct.inner_tmul, inner_add_left, inner_add_right, inner_add_right,
        hin 0 0, hin 0 1, hin 1 0, hin 1 1, he0_norm]; norm_num
    rw [hinner_p, hinner_m, zero_smul] at happ
    have h0 : ⟪ψ0, (2 : ℂ) • ψ0⟫_ℂ = 0 := by rw [happ, inner_zero_right]
    rw [inner_smul_right, hinner_p] at h0; norm_num at h0

end StinespringAndPartialTrace

section SubspaceChannelsAndSectors

variable {E H F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]

/-- Isometric channel embedding operators on `↥K` into operators on `E`. -/
noncomputable def embedSub (K : Submodule ℂ E) : QuantumChannel ↥K E :=
  QuantumChannel.ofLinearIsometry K.subtypeₗᵢ

theorem embedSub_toCP (K : Submodule ℂ E) : (embedSub K).toCP = superop K.subtypeL := by
  rw [embedSub, QuantumChannel.ofLinearIsometry_toCP]; rfl
theorem embedSub_apply (K : Submodule ℂ E) (ρ : ↥K →L[ℂ] ↥K) :
    embedSub K ρ = K.subtypeL ∘L ρ ∘L K.orthogonalProjectionOnto := by
  rw [← QuantumChannel.toCP_apply, embedSub_toCP, superop_apply, K.adjoint_subtypeL]

/-- Completely positive compression `ρ ↦ K.orthogonalProjectionOnto ∘L ρ ∘L K.subtypeL`. -/
noncomputable def projSub (K : Submodule ℂ E) : (E →L[ℂ] E) →CP (↥K →L[ℂ] ↥K) :=
  superop K.orthogonalProjectionOnto

theorem projSub_def (K : Submodule ℂ E) : projSub K = superop K.orthogonalProjectionOnto := by rfl
theorem projSub_apply (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    projSub K ρ = K.orthogonalProjectionOnto ∘L ρ ∘L K.subtypeL := by
  rw [projSub_def, superop_apply, K.adjoint_orthogonalProjectionOnto]

@[simp] theorem projSub_comp_embedSub (K : Submodule ℂ E) :
    (projSub K).comp (embedSub K).toCP = CompletelyPositiveMap.id (↥K →L[ℂ] ↥K) := by
  ext ρ x
  simp [embedSub_toCP, projSub_def, K.adjoint_subtypeL, K.adjoint_orthogonalProjectionOnto,
    K.orthogonalProjectionOnto_mem_subspace_eq_self]

@[simp] theorem projSub_embedSub (K : Submodule ℂ E) (ρ : ↥K →L[ℂ] ↥K) :
    projSub K (embedSub K ρ) = ρ := by
  rw [← QuantumChannel.toCP_apply, ← CompletelyPositiveMap.comp_apply, projSub_comp_embedSub]; rfl

theorem embedSub_comp_projSub (K : Submodule ℂ E) :
    (embedSub K).toCP.comp (projSub K) = superop K.starProjection := by
  rw [embedSub_toCP, projSub_def, ← superop_comp]; rfl

@[simp] theorem embedSub_projSub (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    embedSub K (projSub K ρ) = K.starProjection ∘L ρ ∘L K.starProjection := by
  rw [← QuantumChannel.toCP_apply, ← CompletelyPositiveMap.comp_apply, embedSub_comp_projSub,
    superop_apply, K.starProjection_isSymmetric.clm_adjoint_eq]

@[simp] theorem projSub_embedSub_orthogonal (K : Submodule ℂ E) (ρ : ↥Kᗮ →L[ℂ] ↥Kᗮ) :
    projSub K (embedSub Kᗮ ρ) = 0 := by
  rw [← QuantumChannel.toCP_apply, ← CompletelyPositiveMap.comp_apply, projSub_def, embedSub_toCP,
    ← superop_comp, K.isOrtho_orthogonal_right.orthogonalProjectionOnto_comp_subtypeL, superop_zero,
    CompletelyPositiveMap.zero_apply]

@[simp] theorem projSub_orthogonal_embedSub (K : Submodule ℂ E) (ρ : ↥K →L[ℂ] ↥K) :
    projSub Kᗮ (embedSub K ρ) = 0 := by
  rw [← QuantumChannel.toCP_apply, ← CompletelyPositiveMap.comp_apply, projSub_def, embedSub_toCP,
    ← superop_comp, (K.isOrtho_orthogonal_right.symm).orthogonalProjectionOnto_comp_subtypeL,
    superop_zero, CompletelyPositiveMap.zero_apply]

theorem traceCLM_projSub (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    TauCeti.traceCLM ℂ ↥K (projSub K ρ) = TauCeti.traceCLM ℂ E (K.starProjection ∘L ρ) := by
  rw [projSub_apply, TauCeti.traceCLM_apply, TauCeti.traceCLM_apply,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
    ← ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.comp_assoc]
  have hstar : K.subtypeL ∘L K.orthogonalProjectionOnto = K.starProjection := rfl
  rw [hstar, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.trace_comp_comm']

theorem traceCLM_projSub_add_orthogonal (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    TauCeti.traceCLM ℂ ↥Kᗮ (projSub Kᗮ ρ) + TauCeti.traceCLM ℂ ↥K (projSub K ρ) =
      TauCeti.traceCLM ℂ E ρ := by
  rw [traceCLM_projSub, traceCLM_projSub, ← map_add, ← ContinuousLinearMap.add_comp, add_comm,
    ← K.id_eq_sum_starProjection_self_orthogonalComplement, ContinuousLinearMap.id_comp]

omit [CompleteSpace E] in
private lemma starProj_comp_self (K : Submodule ℂ E) :
    K.starProjection ∘L K.starProjection = K.starProjection :=
  K.isIdempotentElem_starProjection.eq

/-- Block-diagonal decoherence channel `superop Kᗮ.starProjection + superop K.starProjection`. -/
noncomputable def blockDecohereCP (K : Submodule ℂ E) : QuantumChannel E E where
  toCP := addCP (superop Kᗮ.starProjection) (superop K.starProjection)
  trace_preserving' := isTracePreserving_iff.mpr fun ρ => by
    rw [addCP_toLinearMap, LinearMap.add_apply, map_add]
    change TauCeti.traceCLM ℂ E (superop Kᗮ.starProjection ρ) +
      TauCeti.traceCLM ℂ E (superop K.starProjection ρ) = TauCeti.traceCLM ℂ E ρ
    have hterm (A : Submodule ℂ E) :
        TauCeti.traceCLM ℂ E (A.starProjection ∘L ρ ∘L A.starProjection) =
          TauCeti.traceCLM ℂ E (ρ ∘L A.starProjection) := by
      rw [ContinuousLinearMap.traceCLM_comp_comm, ContinuousLinearMap.comp_assoc,
        starProj_comp_self]
    rw [superop_apply, superop_apply, Kᗮ.starProjection_isSymmetric.clm_adjoint_eq,
      K.starProjection_isSymmetric.clm_adjoint_eq, hterm Kᗮ, hterm K, ← map_add,
      ← ContinuousLinearMap.comp_add, add_comm,
      ← K.id_eq_sum_starProjection_self_orthogonalComplement, ContinuousLinearMap.comp_id]

theorem blockDecohereCP_toCP (K : Submodule ℂ E) : (blockDecohereCP K).toCP =
    addCP (superop Kᗮ.starProjection) (superop K.starProjection) := by rfl

theorem blockDecohereCP_apply (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    blockDecohereCP K ρ =
      Kᗮ.starProjection ∘L ρ ∘L Kᗮ.starProjection + K.starProjection ∘L ρ ∘L K.starProjection := by
  rw [← QuantumChannel.toCP_apply, blockDecohereCP_toCP, addCP_apply, superop_apply, superop_apply,
    Kᗮ.starProjection_isSymmetric.clm_adjoint_eq, K.starProjection_isSymmetric.clm_adjoint_eq]

theorem blockDecohereCP_eq_embedSub_projSub (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    blockDecohereCP K ρ = embedSub Kᗮ (projSub Kᗮ ρ) + embedSub K (projSub K ρ) := by
  rw [blockDecohereCP_apply, embedSub_projSub, embedSub_projSub]

@[simp] theorem blockDecohereCP_embedSub_orthogonal (K : Submodule ℂ E) (ρ₀ : ↥Kᗮ →L[ℂ] ↥Kᗮ) :
    blockDecohereCP K (embedSub Kᗮ ρ₀) = embedSub Kᗮ ρ₀ := by
  rw [blockDecohereCP_eq_embedSub_projSub, projSub_embedSub, projSub_embedSub_orthogonal,
    map_zero, add_zero]

@[simp] theorem blockDecohereCP_embedSub (K : Submodule ℂ E) (ρ₁ : ↥K →L[ℂ] ↥K) :
    blockDecohereCP K (embedSub K ρ₁) = embedSub K ρ₁ := by
  rw [blockDecohereCP_eq_embedSub_projSub, projSub_embedSub, projSub_orthogonal_embedSub,
    map_zero, zero_add]

@[simp] theorem projSub_blockDecohereCP (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    projSub K (blockDecohereCP K ρ) = projSub K ρ := by
  rw [blockDecohereCP_eq_embedSub_projSub, map_add, projSub_embedSub_orthogonal, projSub_embedSub,
    zero_add]

@[simp] theorem projSub_orthogonal_blockDecohereCP (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    projSub Kᗮ (blockDecohereCP K ρ) = projSub Kᗮ ρ := by
  rw [blockDecohereCP_eq_embedSub_projSub, map_add, projSub_embedSub, projSub_orthogonal_embedSub,
    add_zero]

@[simp] theorem blockDecohereCP_comp_self (K : Submodule ℂ E) :
    (blockDecohereCP K).comp (blockDecohereCP K) = blockDecohereCP K := by
  ext ρ; rw [QuantumChannel.comp_apply, blockDecohereCP_eq_embedSub_projSub K
    (blockDecohereCP K ρ), projSub_orthogonal_blockDecohereCP, projSub_blockDecohereCP,
    ← blockDecohereCP_eq_embedSub_projSub]

/-- The decohered channel `T' = (F₀ + F₁) ∘ T ∘ (H₀ + H₁)` (`(4.15)`, `L2168`). -/
noncomputable def decohereChannel (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) : QuantumChannel H F :=
  (blockDecohereCP F₁).comp (T.comp (blockDecohereCP H₁))

theorem decohereChannel_toCP (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) : (decohereChannel H₁ F₁ T).toCP =
      (blockDecohereCP F₁).toCP.comp (T.toCP.comp (blockDecohereCP H₁).toCP) := by
  rw [decohereChannel, QuantumChannel.comp_toCP, QuantumChannel.comp_toCP]

@[simp] theorem decohereChannel_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (ρ : H →L[ℂ] H) :
    decohereChannel H₁ F₁ T ρ = blockDecohereCP F₁ (T (blockDecohereCP H₁ ρ)) := by
  rw [decohereChannel, QuantumChannel.comp_apply, QuantumChannel.comp_apply]

@[simp] theorem decohereChannel_decohereChannel (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) :
    decohereChannel H₁ F₁ (decohereChannel H₁ F₁ T) = decohereChannel H₁ F₁ T := by
  refine QuantumChannel.ext fun ρ => ?_
  have h1 := DFunLike.congr_fun (blockDecohereCP_comp_self H₁) ρ
  have h2 := DFunLike.congr_fun (blockDecohereCP_comp_self F₁)
    (T (blockDecohereCP H₁ (blockDecohereCP H₁ ρ)))
  simp only [QuantumChannel.comp_apply] at h1 h2
  rw [decohereChannel_apply, decohereChannel_apply, decohereChannel_apply, h2, h1]

section Sectors

omit [CompleteSpace E]

private noncomputable def sectorProj (P Q : E →L[ℂ] E) : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E) where
  toFun ρ := P ∘L ρ ∘L Q
  map_add' _ _ := by simp [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
  map_smul' _ _ := by simp [ContinuousLinearMap.smul_comp]

/-- The `00`-sector projector `ρ ↦ P₀ ∘L ρ ∘L P₀` (`(4.13)`, `L2136`). -/
noncomputable def sector00 (K : Submodule ℂ E) : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E) :=
  sectorProj Kᗮ.starProjection Kᗮ.starProjection
/-- The `01`-sector projector `ρ ↦ P₀ ∘L ρ ∘L P₁` (`(4.13)`, `L2136`). -/
noncomputable def sector01 (K : Submodule ℂ E) : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E) :=
  sectorProj Kᗮ.starProjection K.starProjection
/-- The `10`-sector projector `ρ ↦ P₁ ∘L ρ ∘L P₀` (`(4.13)`, `L2136`). -/
noncomputable def sector10 (K : Submodule ℂ E) : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E) :=
  sectorProj K.starProjection Kᗮ.starProjection
/-- The `11`-sector projector `ρ ↦ P₁ ∘L ρ ∘L P₁` (`(4.13)`, `L2136`). -/
noncomputable def sector11 (K : Submodule ℂ E) : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E) :=
  sectorProj K.starProjection K.starProjection

theorem sector00_def (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    sector00 K ρ = Kᗮ.starProjection ∘L ρ ∘L Kᗮ.starProjection := by rfl
theorem sector01_def (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    sector01 K ρ = Kᗮ.starProjection ∘L ρ ∘L K.starProjection := by rfl
theorem sector10_def (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    sector10 K ρ = K.starProjection ∘L ρ ∘L Kᗮ.starProjection := by rfl
theorem sector11_def (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    sector11 K ρ = K.starProjection ∘L ρ ∘L K.starProjection := by rfl
theorem sector00_apply (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    sector00 K ρ = Kᗮ.starProjection ∘L ρ ∘L Kᗮ.starProjection := by rfl
theorem sector01_apply (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    sector01 K ρ = Kᗮ.starProjection ∘L ρ ∘L K.starProjection := by rfl
theorem sector10_apply (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    sector10 K ρ = K.starProjection ∘L ρ ∘L Kᗮ.starProjection := by rfl
theorem sector11_apply (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    sector11 K ρ = K.starProjection ∘L ρ ∘L K.starProjection := by rfl

/-- Four-sector decomposition `ρ = ρ₀₀ + ρ₀₁ + ρ₁₀ + ρ₁₁` (`(4.13)`, `L2136`). -/
theorem sector_decomposition (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    ρ = sector00 K ρ + sector01 K ρ + sector10 K ρ + sector11 K ρ := by
  have hid : ContinuousLinearMap.id ℂ E = Kᗮ.starProjection + K.starProjection := by
    rw [add_comm]; exact K.id_eq_sum_starProjection_self_orthogonalComplement
  conv_lhs => rw [← ContinuousLinearMap.id_comp ρ,
    ← ContinuousLinearMap.comp_id (ContinuousLinearMap.id ℂ E ∘L ρ)]
  rw [hid]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, sector00_apply,
    sector01_apply, sector10_apply, sector11_apply, ContinuousLinearMap.comp_assoc]
  abel

end Sectors

omit [CompleteSpace E] in
private lemma starProjection_comp_orthogonal (K : Submodule ℂ E) :
    K.starProjection ∘L Kᗮ.starProjection = 0 :=
  K.isOrtho_orthogonal_right.starProjection_comp_starProjection

omit [CompleteSpace E] in
private lemma orthogonal_comp_starProjection (K : Submodule ℂ E) :
    Kᗮ.starProjection ∘L K.starProjection = 0 :=
  (K.isOrtho_orthogonal_right.symm).starProjection_comp_starProjection

private lemma blockDecohereCP_sector01 (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    blockDecohereCP K (sector01 K ρ) = 0 := by
  rw [blockDecohereCP_apply, sector01_apply]
  have h1 : Kᗮ.starProjection ∘L (Kᗮ.starProjection ∘L ρ ∘L K.starProjection) ∘L
      Kᗮ.starProjection = 0 := by
    simp only [ContinuousLinearMap.comp_assoc, starProjection_comp_orthogonal K,
      ContinuousLinearMap.comp_zero]
  have h2 : K.starProjection ∘L (Kᗮ.starProjection ∘L ρ ∘L K.starProjection) ∘L
      K.starProjection = 0 := by
    simp only [← ContinuousLinearMap.comp_assoc, starProjection_comp_orthogonal K,
      ContinuousLinearMap.zero_comp]
  rw [h1, h2, add_zero]

private lemma blockDecohereCP_sector10 (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    blockDecohereCP K (sector10 K ρ) = 0 := by
  rw [blockDecohereCP_apply, sector10_apply]
  have h1 : Kᗮ.starProjection ∘L (K.starProjection ∘L ρ ∘L Kᗮ.starProjection) ∘L
      Kᗮ.starProjection = 0 := by
    simp only [← ContinuousLinearMap.comp_assoc, orthogonal_comp_starProjection K,
      ContinuousLinearMap.zero_comp]
  have h2 : K.starProjection ∘L (K.starProjection ∘L ρ ∘L Kᗮ.starProjection) ∘L
      K.starProjection = 0 := by
    simp only [ContinuousLinearMap.comp_assoc, orthogonal_comp_starProjection K,
      ContinuousLinearMap.comp_zero]
  rw [h1, h2, add_zero]

/-- `blockDecohereCP` annihilates the off-diagonal sectors (`(4.16)`, `L2177`). -/
@[simp] theorem blockDecohereCP_off_diag (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    blockDecohereCP K (sector01 K ρ + sector10 K ρ) = 0 := by
  rw [map_add, blockDecohereCP_sector01, blockDecohereCP_sector10, add_zero]

@[simp] theorem blockDecohereCP_diag (K : Submodule ℂ E) (ρ : E →L[ℂ] E) :
    blockDecohereCP K (sector00 K ρ + sector11 K ρ) = sector00 K ρ + sector11 K ρ := by
  rw [sector00_apply, sector11_apply, ← embedSub_projSub Kᗮ ρ, ← embedSub_projSub K ρ,
    map_add, blockDecohereCP_embedSub_orthogonal, blockDecohereCP_embedSub]

/-- Off-diagonal annihilation of `decohereChannel` (`(4.16)`, `L2177`). -/
theorem decohereChannel_off_diag (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (ρ : H →L[ℂ] H) :
    decohereChannel H₁ F₁ T (sector01 H₁ ρ + sector10 H₁ ρ) = 0 := by
  rw [decohereChannel_apply, blockDecohereCP_off_diag, map_zero, map_zero]

/-- Diagonal-sector action of `decohereChannel` (`(4.17)`, `L2183-2192`). -/
theorem decohereChannel_diag (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (ρ : H →L[ℂ] H) :
    decohereChannel H₁ F₁ T (sector00 H₁ ρ + sector11 H₁ ρ) =
      sector00 F₁ (T (sector00 H₁ ρ + sector11 H₁ ρ)) +
        sector11 F₁ (T (sector00 H₁ ρ + sector11 H₁ ρ)) := by
  rw [decohereChannel_apply, blockDecohereCP_diag, blockDecohereCP_apply]; rfl

end SubspaceChannelsAndSectors

section ChannelEquationsAndCounterexample

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]

/-- Full channel reduction equation `(4.14)` (`eq:2.12a`, `L2145-2155`). -/
def ChannelSystemFull {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁)
    (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) (ρ₁ : H₁ →L[ℂ] H₁) (σ : F →L[ℂ] F) : Prop :=
  σ = T (embedSub H₁ᗮ ρ₀ + embedSub H₁ ρ₁) ∧ R (projSub F₁ σ) = ρ₁

theorem channelSystemFull_def {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁)
    (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) (ρ₁ : H₁ →L[ℂ] H₁) (σ : F →L[ℂ] F) :
    ChannelSystemFull T R ρ₀ ρ₁ σ ↔
      (σ = T (embedSub H₁ᗮ ρ₀ + embedSub H₁ ρ₁) ∧ R (projSub F₁ σ) = ρ₁) := by exact Iff.rfl

/-- Block-diagonal channel reduction equation `(4.19)` (`eq:2.12c`, `L2206-2218`). -/
def ChannelSystem {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ)
    (ρ₁ : H₁ →L[ℂ] H₁) (σ₀ : ↥F₁ᗮ →L[ℂ] ↥F₁ᗮ) (σ₁ : F₁ →L[ℂ] F₁) : Prop :=
  embedSub F₁ᗮ σ₀ + embedSub F₁ σ₁ =
    decohereChannel H₁ F₁ T (embedSub H₁ᗮ ρ₀ + embedSub H₁ ρ₁) ∧ R σ₁ = ρ₁

theorem channelSystem_def {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ)
    (ρ₁ : H₁ →L[ℂ] H₁) (σ₀ : ↥F₁ᗮ →L[ℂ] ↥F₁ᗮ) (σ₁ : F₁ →L[ℂ] F₁) :
    ChannelSystem T R ρ₀ ρ₁ σ₀ σ₁ ↔
      (embedSub F₁ᗮ σ₀ + embedSub F₁ σ₁ =
        decohereChannel H₁ F₁ T (embedSub H₁ᗮ ρ₀ + embedSub H₁ ρ₁) ∧ R σ₁ = ρ₁) := by exact Iff.rfl

private lemma projSub_sector01 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] (K : Submodule ℂ E) (σ : E →L[ℂ] E) :
    projSub K (sector01 K σ) = 0 := by
  have hz : K.orthogonalProjectionOnto ∘L Kᗮ.starProjection = 0 := by
    ext1 y; exact K.orthogonalProjectionOnto_apply_of_mem_orthogonal (Kᗮ.starProjection_apply_mem y)
  rw [projSub_apply, sector01_apply, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc, hz, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.zero_comp]

private lemma projSub_sector10 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] (K : Submodule ℂ E) (σ : E →L[ℂ] E) :
    projSub K (sector10 K σ) = 0 := by
  have hz : Kᗮ.starProjection ∘L K.subtypeL = 0 := by
    ext y; exact Kᗮ.starProjection_apply_eq_zero_iff.mpr (K.le_orthogonal_orthogonal y.2)
  rw [projSub_apply, sector10_apply, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, hz, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]

/-- Equivalence between `(4.14)` (`ChannelSystemFull`) and `(4.19)` (`ChannelSystem`). -/
theorem exists_offDiag_channelSystemFull_iff {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ)
    (ρ₁ : H₁ →L[ℂ] H₁) (σ₀ : ↥F₁ᗮ →L[ℂ] ↥F₁ᗮ) (σ₁ : F₁ →L[ℂ] F₁) :
    (∃ σ₀₁ σ₁₀ : F →L[ℂ] F, sector01 F₁ σ₀₁ = σ₀₁ ∧ sector10 F₁ σ₁₀ = σ₁₀ ∧
      ChannelSystemFull T R ρ₀ ρ₁ (embedSub F₁ᗮ σ₀ + σ₀₁ + σ₁₀ + embedSub F₁ σ₁)) ↔
    ChannelSystem T R ρ₀ ρ₁ σ₀ σ₁ := by
  constructor
  · rintro ⟨σ₀₁, σ₁₀, h01, h10, hfull⟩
    rw [channelSystemFull_def] at hfull; rw [channelSystem_def]
    have hproj : projSub F₁ (embedSub F₁ᗮ σ₀ + σ₀₁ + σ₁₀ + embedSub F₁ σ₁) = σ₁ := by
      rw [map_add, map_add, map_add, projSub_embedSub_orthogonal, projSub_embedSub,
        ← h01, projSub_sector01, ← h10, projSub_sector10, zero_add, zero_add, zero_add]
    refine ⟨?_, by rw [← hproj, hfull.2]⟩
    have hdec := congrArg (blockDecohereCP F₁) hfull.1
    rw [map_add, map_add, map_add, blockDecohereCP_embedSub_orthogonal, blockDecohereCP_embedSub,
      ← h01, blockDecohereCP_sector01, ← h10, blockDecohereCP_sector10, add_zero, add_zero] at hdec
    rw [decohereChannel_apply, map_add, blockDecohereCP_embedSub_orthogonal,
      blockDecohereCP_embedSub, hdec]
  · intro hsys
    rw [channelSystem_def] at hsys
    let τ := T (embedSub H₁ᗮ ρ₀ + embedSub H₁ ρ₁)
    refine ⟨sector01 F₁ τ, sector10 F₁ τ, ?_, ?_, ?_⟩
    · simp only [sector01_apply, ← ContinuousLinearMap.comp_assoc, starProj_comp_self]
      simp only [ContinuousLinearMap.comp_assoc, starProj_comp_self]
    · simp only [sector10_apply, ← ContinuousLinearMap.comp_assoc, starProj_comp_self]
      simp only [ContinuousLinearMap.comp_assoc, starProj_comp_self]
    · rw [channelSystemFull_def]
      have hdiag : sector00 F₁ τ + sector11 F₁ τ = embedSub F₁ᗮ σ₀ + embedSub F₁ σ₁ := by
        rw [sector00_apply, sector11_apply, ← blockDecohereCP_apply]
        have hd := hsys.1
        rw [decohereChannel_apply, map_add, blockDecohereCP_embedSub_orthogonal,
          blockDecohereCP_embedSub] at hd; exact hd.symm
      have hτ : embedSub F₁ᗮ σ₀ + sector01 F₁ τ + sector10 F₁ τ + embedSub F₁ σ₁ = τ := by
        have hs := sector_decomposition F₁ τ
        calc embedSub F₁ᗮ σ₀ + sector01 F₁ τ + sector10 F₁ τ + embedSub F₁ σ₁
            = (embedSub F₁ᗮ σ₀ + embedSub F₁ σ₁) + sector01 F₁ τ + sector10 F₁ τ := by abel
          _ = (sector00 F₁ τ + sector11 F₁ τ) + sector01 F₁ τ + sector10 F₁ τ := by rw [hdiag]
          _ = sector00 F₁ τ + sector01 F₁ τ + sector10 F₁ τ + sector11 F₁ τ := by abel
          _ = τ := hs.symm
      refine ⟨hτ, ?_⟩
      have hp : projSub F₁ τ = σ₁ := by
        rw [← hτ, map_add, map_add, map_add, projSub_embedSub_orthogonal, projSub_embedSub,
          projSub_sector01, projSub_sector10, zero_add, zero_add, zero_add]
      rw [hτ, hp, hsys.2]

/-- Invariance of `(4.19)` (`eq:2.12c`) under `T ↦ decohereChannel H₁ F₁ T` (`L2198`). -/
theorem channelSystem_decohere_iff {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ)
    (ρ₁ : H₁ →L[ℂ] H₁) (σ₀ : ↥F₁ᗮ →L[ℂ] ↥F₁ᗮ) (σ₁ : F₁ →L[ℂ] F₁) :
    ChannelSystem (decohereChannel H₁ F₁ T) R ρ₀ ρ₁ σ₀ σ₁ ↔
      ChannelSystem T R ρ₀ ρ₁ σ₀ σ₁ := by
  rw [channelSystem_def, channelSystem_def, decohereChannel_decohereChannel]

private noncomputable def rankOneSumCP {m : ℕ} (u : Fin m → F) : (H →L[ℂ] H) →CP (F →L[ℂ] F) :=
  sumCP (Finset.univ : Finset (Fin (Module.finrank ℂ H) × Fin m)) fun p =>
    superop (InnerProductSpace.rankOne ℂ (u p.2) (stdOrthonormalBasis ℂ H p.1))

omit [FiniteDimensional ℂ F] in
private lemma rankOneSumCP_apply {m : ℕ} (u : Fin m → F) {σ : F →L[ℂ] F}
    (hu : σ = ∑ r : Fin m, InnerProductSpace.rankOne ℂ (u r) (u r)) (ρ : H →L[ℂ] H) :
    rankOneSumCP (H := H) u ρ = TauCeti.traceCLM ℂ H ρ • σ := by
  let b := stdOrthonormalBasis ℂ H
  have hterm (i : Fin (Module.finrank ℂ H)) (r : Fin m) :
      superop (InnerProductSpace.rankOne ℂ (u r) (stdOrthonormalBasis ℂ H i)) ρ =
        ⟪b i, ρ (b i)⟫_ℂ • InnerProductSpace.rankOne ℂ (u r) (u r) := by
    ext z
    simp only [b, superop_apply, InnerProductSpace.adjoint_rankOne, ContinuousLinearMap.comp_apply,
      InnerProductSpace.rankOne_apply, map_smul, smul_apply, smul_smul]
    ring_nf
  rw [rankOneSumCP, sumCP_apply, Fintype.sum_prod_type]
  simp_rw [hterm, ← Finset.smul_sum, ← hu, ← Finset.sum_smul]
  congr 1; rw [TauCeti.traceCLM_apply]
  exact (LinearMap.trace_eq_sum_inner (ρ : H →ₗ[ℂ] H) b).symm

/-- Constant-state preparation channel `ρ ↦ Tr(ρ) • σ` for `0 ≤ σ` with `Tr(σ) = 1`. -/
noncomputable def constStateChannel (σ : F →L[ℂ] F) (hσ : 0 ≤ σ)
    (htr : TauCeti.traceCLM ℂ F σ = 1) : QuantumChannel H F :=
  let h := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hσ)
  { toCP := rankOneSumCP h.choose_spec.choose
    trace_preserving' := isTracePreserving_iff.mpr fun ρ => by
      change TauCeti.traceCLM ℂ F (rankOneSumCP h.choose_spec.choose ρ) = _
      rw [rankOneSumCP_apply h.choose_spec.choose h.choose_spec.choose_spec ρ, map_smul, htr,
        smul_eq_mul, mul_one] }

@[simp] theorem constStateChannel_apply (σ : F →L[ℂ] F) (hσ : 0 ≤ σ)
    (htr : TauCeti.traceCLM ℂ F σ = 1) (ρ : H →L[ℂ] H) :
    constStateChannel (H := H) σ hσ htr ρ = TauCeti.traceCLM ℂ H ρ • σ := by
  let h := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hσ)
  exact rankOneSumCP_apply h.choose_spec.choose h.choose_spec.choose_spec ρ

private lemma ex1Subspace_starProjection_eq :
    ex1Subspace.starProjection = InnerProductSpace.rankOne ℂ
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) (EuclideanSpace.single (1 : Fin 2) 1) := by
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  ext1 x; change ex1Subspace.starProjection x = InnerProductSpace.rankOne ℂ e₁ e₁ x
  refine Submodule.eq_starProjection_of_mem_orthogonal (K := ex1Subspace) ?_ ?_
  · rw [InnerProductSpace.rankOne_apply]
    exact Submodule.smul_mem _ _ ((mem_ex1Subspace_iff _).mpr (by simp [e₁]))
  · rw [mem_ex1Subspace_orthogonal_iff]; simp [e₁, EuclideanSpace.inner_single_left]

/-- Counterexample `(4.20)` (`eq:2.15`, `L2224-2234`): `(4.19)` fails for `T(ρ) = Tr(ρ) H₁`
unless `ρ₀ = 0`. -/
theorem channelSystem_inconsistent_counterexample :
    let E := EuclideanSpace ℂ (Fin 2)
    let T : QuantumChannel E E := constStateChannel ex1Subspace.starProjection
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.IsPositive.of_isStarProjection (by simp)))
      (by have hn : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℂ)‖ = 1 := by simp
          rw [ex1Subspace_starProjection_eq, traceCLM_rankOne, inner_self_eq_norm_sq_to_K, hn]
          norm_num)
    let R : QuantumChannel ex1Subspace ex1Subspace := QuantumChannel.id ex1Subspace
    (∀ ρ₀ ρ₁ σ₀ σ₁, ChannelSystem T R ρ₀ ρ₁ σ₀ σ₁ → ρ₀ = 0) ∧
    (∃ ρ₀ : ↥ex1Subspaceᗮ →L[ℂ] ↥ex1Subspaceᗮ,
      0 ≤ ρ₀ ∧ ρ₀ ≠ 0 ∧ ¬ ∃ ρ₁ σ₀ σ₁, ChannelSystem T R ρ₀ ρ₁ σ₀ σ₁) := by
  intro E T R
  let e₀ : ↥ex1Subspaceᗮ := ⟨EuclideanSpace.single (0 : Fin 2) 1,
    (mem_ex1Subspace_orthogonal_iff _).mpr (by simp)⟩
  have hmem : ∀ (ρ₀ : ↥ex1Subspaceᗮ →L[ℂ] ↥ex1Subspaceᗮ) (ρ₁ : ex1Subspace →L[ℂ] ex1Subspace)
      (σ₀ : ↥ex1Subspaceᗮ →L[ℂ] ↥ex1Subspaceᗮ) (σ₁ : ex1Subspace →L[ℂ] ex1Subspace),
      ChannelSystem T R ρ₀ ρ₁ σ₀ σ₁ → ρ₀ = 0 := by
    intro ρ₀ ρ₁ σ₀ σ₁ hsys
    rw [channelSystem_def] at hsys
    have hR : σ₁ = ρ₁ := by simpa [R] using hsys.2
    have hT_eq : T (blockDecohereCP ex1Subspace
        (embedSub ex1Subspaceᗮ ρ₀ + embedSub ex1Subspace ρ₁)) =
        (TauCeti.traceCLM ℂ ↥ex1Subspaceᗮ ρ₀ + TauCeti.traceCLM ℂ ex1Subspace ρ₁) •
          ex1Subspace.starProjection := by
      rw [map_add, blockDecohereCP_embedSub_orthogonal, blockDecohereCP_embedSub,
        constStateChannel_apply, map_add, (embedSub ex1Subspaceᗮ).trace_eq,
        (embedSub ex1Subspace).trace_eq]
    have heq := hsys.1
    rw [decohereChannel_apply, hT_eq, map_smul, blockDecohereCP_apply,
      starProjection_comp_orthogonal ex1Subspace, ContinuousLinearMap.comp_zero, zero_add,
      starProj_comp_self, starProj_comp_self] at heq
    have hσ0 : σ₀ = 0 := by
      have hp := congrArg (projSub ex1Subspaceᗮ) heq
      have hz : ex1Subspaceᗮ.orthogonalProjectionOnto ∘L ex1Subspace.starProjection = 0 := by
        ext1 y; exact ex1Subspaceᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (ex1Subspace.le_orthogonal_orthogonal (ex1Subspace.starProjection_apply_mem y))
      have hz0 : projSub ex1Subspaceᗮ ex1Subspace.starProjection = 0 := by
        rw [projSub_apply, ← ContinuousLinearMap.comp_assoc, hz, ContinuousLinearMap.zero_comp]
      rw [map_add, projSub_embedSub, projSub_orthogonal_embedSub, add_zero, map_smul, hz0,
        smul_zero] at hp; exact hp
    have htr0 : TauCeti.traceCLM ℂ ↥ex1Subspaceᗮ ρ₀ = 0 := by
      have htr := congrArg (TauCeti.traceCLM ℂ E) heq
      rw [hσ0, map_zero, zero_add, (embedSub ex1Subspace).trace_eq, hR, map_smul, smul_eq_mul,
        ex1Subspace_starProjection_eq, traceCLM_rankOne, inner_self_eq_norm_sq_to_K] at htr
      have hn : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℂ)‖ = 1 := by simp
      simp only [hn, Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one] at htr
      exact add_eq_right.mp htr.symm
    have h1dim : ∀ x : ↥ex1Subspaceᗮ, x = (⟪e₀, x⟫_ℂ) • e₀ := fun x => by
      ext1; ext i; fin_cases i
      · simp [e₀, EuclideanSpace.inner_single_left]
      · simp [e₀, (mem_ex1Subspace_orthogonal_iff _).mp x.2]
    have htr_val : TauCeti.traceCLM ℂ ↥ex1Subspaceᗮ ρ₀ = ⟪e₀, ρ₀ e₀⟫_ℂ := by
      have he0_norm : ‖e₀‖ = 1 := by change ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1; simp
      let b : OrthonormalBasis (Fin 1) ℂ ↥ex1Subspaceᗮ := OrthonormalBasis.mk (v := fun _ => e₀)
        (by rw [orthonormal_iff_ite]; intro i j
            simp [Subsingleton.elim i j, inner_self_eq_norm_sq_to_K, he0_norm])
        (fun x _ => by
          rw [h1dim x]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      rw [TauCeti.traceCLM_apply, LinearMap.trace_eq_sum_inner (ρ₀ : ↥ex1Subspaceᗮ →ₗ[ℂ] _) b]
      simp [b]
    rw [htr_val] at htr0
    ext x; rw [h1dim x, map_smul, zero_apply, h1dim (ρ₀ e₀), htr0, zero_smul, smul_zero]
  refine ⟨hmem, ContinuousLinearMap.id ℂ ↥ex1Subspaceᗮ,
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_id, ?_, ?_⟩
  · intro h; have h0 := congrArg (fun f : ↥ex1Subspaceᗮ →L[ℂ] ↥ex1Subspaceᗮ => (f e₀ : E) 0) h
    simp [e₀] at h0
  · rintro ⟨ρ₁, σ₀, σ₁, hsys⟩
    have hval := congrArg (fun f : ↥ex1Subspaceᗮ →L[ℂ] ↥ex1Subspaceᗮ => (f e₀ : E) 0)
      (hmem _ ρ₁ σ₀ σ₁ hsys)
    simp [e₀] at hval

end ChannelEquationsAndCounterexample

section BlockSuperoperatorsAndIterates

section PowCombinators

/-- Iterate a completely positive endomorphism `n` times. -/
noncomputable def powCP {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (Φ : A →CP A) : ℕ → A →CP A
  | 0 => CompletelyPositiveMap.id A
  | n + 1 => Φ.comp (powCP Φ n)

@[simp] theorem powCP_zero {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (Φ : A →CP A) : powCP Φ 0 = CompletelyPositiveMap.id A := by rfl
@[simp] theorem powCP_succ {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (Φ : A →CP A) (n : ℕ) : powCP Φ (n + 1) = Φ.comp (powCP Φ n) := by rfl

theorem powCP_toLinearMap {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (Φ : A →CP A) (n : ℕ) : (powCP Φ n).toLinearMap = Φ.toLinearMap ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powCP_succ, pow_succ', Module.End.mul_eq_comp]
    ext a; change Φ (powCP Φ n a) = Φ.toLinearMap ((Φ.toLinearMap ^ n) a); rw [← ih]; rfl

@[simp] theorem powCP_apply {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (Φ : A →CP A) (n : ℕ) (a : A) : powCP Φ n a = (Φ.toLinearMap ^ n) a := by
  rw [← powCP_toLinearMap Φ n]; rfl

/-- Iterate a `QuantumChannel H H` `n` times. -/
noncomputable instance instPowQuantumChannel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] :
    Pow (QuantumChannel H H) ℕ where
  pow Φ n := Nat.rec (QuantumChannel.id H) (fun _ ih => Φ.comp ih) n

@[simp] theorem quantumChannel_pow_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] (Φ : QuantumChannel H H) :
    Φ ^ 0 = QuantumChannel.id H := by rfl
@[simp] theorem quantumChannel_pow_succ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] (Φ : QuantumChannel H H)
    (n : ℕ) : Φ ^ (n + 1) = Φ.comp (Φ ^ n) := by rfl

theorem quantumChannel_pow_toLinearMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] (Φ : QuantumChannel H H)
    (n : ℕ) : (Φ ^ n).toLinearMap = Φ.toLinearMap ^ n := by
  induction n with
  | zero => rw [quantumChannel_pow_zero, pow_zero]; ext ρ; simp [QuantumChannel.id_apply]
  | succ n ih =>
    rw [quantumChannel_pow_succ, pow_succ', Module.End.mul_eq_comp]
    refine LinearMap.ext fun ρ => ?_
    rw [QuantumChannel.toLinearMap_apply, QuantumChannel.comp_apply, LinearMap.comp_apply, ← ih,
      QuantumChannel.toLinearMap_apply, QuantumChannel.toLinearMap_apply]

end PowCombinators

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]

/-- Block CP superoperator `T₀₀ := F₀ ∘ T ∘ H₀` (`(4.21)` / `eq:2.58`). -/
noncomputable def channelBlock00 (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) : (↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) →CP (↥F₁ᗮ →L[ℂ] ↥F₁ᗮ) :=
  (projSub F₁ᗮ).comp (T.toCP.comp (embedSub H₁ᗮ).toCP)

/-- Block CP superoperator `T₁₀ := F₁ ∘ T ∘ H₀` (`(4.21)` / `eq:2.58`). -/
noncomputable def channelBlock10 (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) : (↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) →CP (F₁ →L[ℂ] F₁) :=
  (projSub F₁).comp (T.toCP.comp (embedSub H₁ᗮ).toCP)

/-- Block CP superoperator `T̃₀₁ := F₀ ∘ T ∘ H₁ ∘ R` (`(4.21)` / `eq:2.58`). -/
noncomputable def channelLoop01 (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) :
    (F₁ →L[ℂ] F₁) →CP (↥F₁ᗮ →L[ℂ] ↥F₁ᗮ) :=
  (projSub F₁ᗮ).comp (T.toCP.comp ((embedSub H₁).toCP.comp R.toCP))

/-- Block CP superoperator `T̃₁₁ := F₁ ∘ T ∘ H₁ ∘ R` (`(4.21)` / `eq:2.58`). -/
noncomputable def channelLoop11 (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) : (F₁ →L[ℂ] F₁) →CP (F₁ →L[ℂ] F₁) :=
  (projSub F₁).comp (T.toCP.comp ((embedSub H₁).toCP.comp R.toCP))

theorem channelBlock00_def (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F) (T : QuantumChannel H F) :
    channelBlock00 H₁ F₁ T = (projSub F₁ᗮ).comp (T.toCP.comp (embedSub H₁ᗮ).toCP) := by rfl
theorem channelBlock10_def (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F) (T : QuantumChannel H F) :
    channelBlock10 H₁ F₁ T = (projSub F₁).comp (T.toCP.comp (embedSub H₁ᗮ).toCP) := by rfl
theorem channelLoop01_def (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F) (T : QuantumChannel H F)
    (R : QuantumChannel F₁ H₁) : channelLoop01 H₁ F₁ T R =
      (projSub F₁ᗮ).comp (T.toCP.comp ((embedSub H₁).toCP.comp R.toCP)) := by rfl
theorem channelLoop11_def (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F) (T : QuantumChannel H F)
    (R : QuantumChannel F₁ H₁) : channelLoop11 H₁ F₁ T R =
      (projSub F₁).comp (T.toCP.comp ((embedSub H₁).toCP.comp R.toCP)) := by rfl

@[simp] theorem channelBlock00_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelBlock00 H₁ F₁ T ρ₀ = projSub F₁ᗮ (T (embedSub H₁ᗮ ρ₀)) := by rfl
@[simp] theorem channelBlock10_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelBlock10 H₁ F₁ T ρ₀ = projSub F₁ (T (embedSub H₁ᗮ ρ₀)) := by rfl
@[simp] theorem channelLoop01_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (σ₁ : F₁ →L[ℂ] F₁) :
    channelLoop01 H₁ F₁ T R σ₁ = projSub F₁ᗮ (T (embedSub H₁ (R σ₁))) := by rfl
@[simp] theorem channelLoop11_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (σ₁ : F₁ →L[ℂ] F₁) :
    channelLoop11 H₁ F₁ T R σ₁ = projSub F₁ (T (embedSub H₁ (R σ₁))) := by rfl

/-- Block characterization of `ChannelSystem` `(4.19)` (`eq:2.12c`). -/
theorem channelSystem_iff_block {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ)
    (ρ₁ : H₁ →L[ℂ] H₁) (σ₀ : ↥F₁ᗮ →L[ℂ] ↥F₁ᗮ) (σ₁ : F₁ →L[ℂ] F₁) :
    ChannelSystem T R ρ₀ ρ₁ σ₀ σ₁ ↔
      R σ₁ = ρ₁ ∧ σ₀ = channelBlock00 H₁ F₁ T ρ₀ + channelLoop01 H₁ F₁ T R σ₁ ∧
      (LinearMap.id (R := ℂ) (M := F₁ →L[ℂ] F₁) - (channelLoop11 H₁ F₁ T R).toLinearMap) σ₁ =
        channelBlock10 H₁ F₁ T ρ₀ := by
  rw [channelSystem_def]; constructor
  · rintro ⟨heq, hR⟩; refine ⟨hR, ?_, ?_⟩
    · have hp := congrArg (projSub F₁ᗮ) heq
      rw [map_add, projSub_embedSub, projSub_orthogonal_embedSub, add_zero, decohereChannel_apply,
        map_add, blockDecohereCP_embedSub_orthogonal, blockDecohereCP_embedSub,
        projSub_orthogonal_blockDecohereCP, map_add, map_add, ← hR, ← channelBlock00_apply,
        ← channelLoop01_apply] at hp; exact hp
    · have hp := congrArg (projSub F₁) heq
      rw [map_add, projSub_embedSub_orthogonal, projSub_embedSub, zero_add, decohereChannel_apply,
        map_add, blockDecohereCP_embedSub_orthogonal, blockDecohereCP_embedSub,
        projSub_blockDecohereCP, map_add, map_add, ← hR, ← channelBlock10_apply,
        ← channelLoop11_apply] at hp
      rw [LinearMap.sub_apply, LinearMap.id_apply]; exact sub_eq_of_eq_add hp
  · rintro ⟨hR, h0, h1⟩; refine ⟨?_, hR⟩
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_iff_eq_add] at h1
    rw [decohereChannel_apply, map_add, blockDecohereCP_embedSub_orthogonal,
      blockDecohereCP_embedSub, blockDecohereCP_eq_embedSub_projSub, ← hR]
    rw [show projSub F₁ᗮ (T (embedSub H₁ᗮ ρ₀ + embedSub H₁ (R σ₁))) = σ₀ by
      rw [map_add, map_add, ← channelBlock00_apply, ← channelLoop01_apply, ← h0]]
    rw [show projSub F₁ (T (embedSub H₁ᗮ ρ₀ + embedSub H₁ (R σ₁))) = σ₁ by
      rw [map_add, map_add, ← channelBlock10_apply, ← channelLoop11_apply]; exact h1.symm]

/-- `T₀₀ + T₁₀` as a CPTP `QuantumChannel ↥H₁ᗮ F` (`L2257`). -/
noncomputable def channelBlock00_add_block10 (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) : QuantumChannel ↥H₁ᗮ F where
  toCP := addCP ((embedSub F₁ᗮ).toCP.comp (channelBlock00 H₁ F₁ T))
    ((embedSub F₁).toCP.comp (channelBlock10 H₁ F₁ T))
  trace_preserving' := isTracePreserving_iff.mpr fun ρ₀ => by
    rw [addCP_toLinearMap, LinearMap.add_apply, map_add]
    change TauCeti.traceCLM ℂ F (embedSub F₁ᗮ (channelBlock00 H₁ F₁ T ρ₀)) +
      TauCeti.traceCLM ℂ F (embedSub F₁ (channelBlock10 H₁ F₁ T ρ₀)) = _
    rw [(embedSub F₁ᗮ).trace_eq, (embedSub F₁).trace_eq, channelBlock00_apply,
      channelBlock10_apply, traceCLM_projSub_add_orthogonal, T.trace_eq, (embedSub H₁ᗮ).trace_eq]

@[simp] theorem channelBlock00_add_block10_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelBlock00_add_block10 H₁ F₁ T ρ₀ =
      embedSub F₁ᗮ (channelBlock00 H₁ F₁ T ρ₀) + embedSub F₁ (channelBlock10 H₁ F₁ T ρ₀) := by
  rw [← QuantumChannel.toCP_apply, channelBlock00_add_block10, addCP_apply]; rfl

/-- `T̃₀₁ + T̃₁₁` as a CPTP `QuantumChannel F₁ F` (`L2257`). -/
noncomputable def channelLoop01_add_loop11 (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) : QuantumChannel F₁ F where
  toCP := addCP ((embedSub F₁ᗮ).toCP.comp (channelLoop01 H₁ F₁ T R))
    ((embedSub F₁).toCP.comp (channelLoop11 H₁ F₁ T R))
  trace_preserving' := isTracePreserving_iff.mpr fun σ₁ => by
    rw [addCP_toLinearMap, LinearMap.add_apply, map_add]
    change TauCeti.traceCLM ℂ F (embedSub F₁ᗮ (channelLoop01 H₁ F₁ T R σ₁)) +
      TauCeti.traceCLM ℂ F (embedSub F₁ (channelLoop11 H₁ F₁ T R σ₁)) = _
    rw [(embedSub F₁ᗮ).trace_eq, (embedSub F₁).trace_eq, channelLoop01_apply,
      channelLoop11_apply, traceCLM_projSub_add_orthogonal, T.trace_eq, (embedSub H₁).trace_eq,
      R.trace_eq]

@[simp] theorem channelLoop01_add_loop11_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (σ₁ : F₁ →L[ℂ] F₁) :
    channelLoop01_add_loop11 H₁ F₁ T R σ₁ =
      embedSub F₁ᗮ (channelLoop01 H₁ F₁ T R σ₁) + embedSub F₁ (channelLoop11 H₁ F₁ T R σ₁) := by
  rw [← QuantumChannel.toCP_apply, channelLoop01_add_loop11, addCP_apply]; rfl

@[simp] theorem channelBlock00_decohere (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) :
    channelBlock00 H₁ F₁ (decohereChannel H₁ F₁ T) = channelBlock00 H₁ F₁ T := by
  ext ρ₀; rw [channelBlock00_apply, decohereChannel_apply, blockDecohereCP_embedSub_orthogonal,
    projSub_orthogonal_blockDecohereCP, channelBlock00_apply]

@[simp] theorem channelBlock10_decohere (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) :
    channelBlock10 H₁ F₁ (decohereChannel H₁ F₁ T) = channelBlock10 H₁ F₁ T := by
  ext ρ₀; rw [channelBlock10_apply, decohereChannel_apply, blockDecohereCP_embedSub_orthogonal,
    projSub_blockDecohereCP, channelBlock10_apply]

@[simp] theorem channelLoop01_decohere (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) :
    channelLoop01 H₁ F₁ (decohereChannel H₁ F₁ T) R = channelLoop01 H₁ F₁ T R := by
  ext σ₁; rw [channelLoop01_apply, decohereChannel_apply, blockDecohereCP_embedSub,
    projSub_orthogonal_blockDecohereCP, channelLoop01_apply]

@[simp] theorem channelLoop11_decohere (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) :
    channelLoop11 H₁ F₁ (decohereChannel H₁ F₁ T) R = channelLoop11 H₁ F₁ T R := by
  ext σ₁; rw [channelLoop11_apply, decohereChannel_apply, blockDecohereCP_embedSub,
    projSub_blockDecohereCP, channelLoop11_apply]

/-- Iterative `F₁`-sequence `σ₁^{(n+1)} = T̃₁₁^n (T₁₀ ρ₀)` of `(4.22)` (`eq:2.22`). -/
noncomputable def channelIter1 (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (n : ℕ) :
    (↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) →CP (F₁ →L[ℂ] F₁) :=
  (powCP (channelLoop11 H₁ F₁ T R) n).comp (channelBlock10 H₁ F₁ T)

/-- Iterative `F₀`-sequence `σ₀^{(n+1)}` of `(4.22)` (`eq:2.22`). -/
noncomputable def channelIter0 (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) :
    ℕ → (↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) →CP (↥F₁ᗮ →L[ℂ] ↥F₁ᗮ)
  | 0 => channelBlock00 H₁ F₁ T
  | n + 1 => (channelLoop01 H₁ F₁ T R).comp (channelIter1 H₁ F₁ T R n)

@[simp] theorem channelIter1_zero (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) :
    channelIter1 H₁ F₁ T R 0 = channelBlock10 H₁ F₁ T := by ext ρ₀; rfl
@[simp] theorem channelIter1_succ (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (n : ℕ) :
    channelIter1 H₁ F₁ T R (n + 1) =
      (channelLoop11 H₁ F₁ T R).comp (channelIter1 H₁ F₁ T R n) := by ext ρ₀; rfl
@[simp] theorem channelIter0_zero (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) :
    channelIter0 H₁ F₁ T R 0 = channelBlock00 H₁ F₁ T := by rfl
@[simp] theorem channelIter0_succ (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (n : ℕ) :
    channelIter0 H₁ F₁ T R (n + 1) =
      (channelLoop01 H₁ F₁ T R).comp (channelIter1 H₁ F₁ T R n) := by rfl
@[simp] theorem channelIter1_decohere (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (n : ℕ) :
    channelIter1 H₁ F₁ (decohereChannel H₁ F₁ T) R n = channelIter1 H₁ F₁ T R n := by
  simp [channelIter1]
@[simp] theorem channelIter0_decohere (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (n : ℕ) :
    channelIter0 H₁ F₁ (decohereChannel H₁ F₁ T) R n = channelIter0 H₁ F₁ T R n := by
  cases n <;> simp

theorem channelIter1_nonneg (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F) (T : QuantumChannel H F)
    (R : QuantumChannel F₁ H₁) (n : ℕ) {ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ} (hρ₀ : 0 ≤ ρ₀) :
    0 ≤ channelIter1 H₁ F₁ T R n ρ₀ := map_nonneg (channelIter1 H₁ F₁ T R n) hρ₀
theorem channelIter0_nonneg (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F) (T : QuantumChannel H F)
    (R : QuantumChannel F₁ H₁) (n : ℕ) {ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ} (hρ₀ : 0 ≤ ρ₀) :
    0 ≤ channelIter0 H₁ F₁ T R n ρ₀ := map_nonneg (channelIter0 H₁ F₁ T R n) hρ₀

end BlockSuperoperatorsAndIterates

section PropositionEightAndReduction

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [FiniteDimensional ℂ F]

/-- Ambient CPTP step `T̃ := superop F₀ + T' ∘ R ∘ superop F₁` (`(4.27)` / `eq:2.18`, `lm:4`). -/
noncomputable def channelAmbientStep (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) : QuantumChannel F F :=
  let E : Fin 2 → (F →L[ℂ] F) →CP (F →L[ℂ] F) := ![superop F₁ᗮ.starProjection,
    superop F₁.starProjection]
  let hE : IsTracePreserving (∑ i : Fin 2, (E i).toLinearMap) := isTracePreserving_iff.mpr
    fun ρ => by
      rw [Fin.sum_univ_two, LinearMap.add_apply]
      change TauCeti.traceCLM ℂ F (superop F₁ᗮ.starProjection ρ + superop F₁.starProjection ρ) = _
      rw [← addCP_apply, ← blockDecohereCP_toCP, QuantumChannel.toCP_apply]
      exact (blockDecohereCP F₁).trace_eq ρ
  let S1 : QuantumChannel F F :=
    { toCP := addCP (superop F₁ᗮ.starProjection)
        ((decohereChannel H₁ F₁ T).toCP.comp ((embedSub H₁).toCP.comp (R.toCP.comp (projSub F₁))))
      trace_preserving' := isTracePreserving_iff.mpr fun ρ => by
        rw [addCP_toLinearMap, LinearMap.add_apply, map_add]
        change TauCeti.traceCLM ℂ F (superop F₁ᗮ.starProjection ρ) + TauCeti.traceCLM ℂ F
          (decohereChannel H₁ F₁ T (embedSub H₁ (R (projSub F₁ ρ)))) = TauCeti.traceCLM ℂ F ρ
        rw [superop_apply, F₁ᗮ.starProjection_isSymmetric.clm_adjoint_eq,
          ContinuousLinearMap.traceCLM_comp_comm, ContinuousLinearMap.comp_assoc,
          starProj_comp_self F₁ᗮ, ContinuousLinearMap.traceCLM_comp_comm ρ F₁ᗮ.starProjection,
          (decohereChannel H₁ F₁ T).trace_eq, (embedSub H₁).trace_eq, R.trace_eq, traceCLM_projSub,
          ← map_add, ← ContinuousLinearMap.add_comp, add_comm,
          ← F₁.id_eq_sum_starProjection_self_orthogonalComplement, ContinuousLinearMap.id_comp] }
  quantumChannel_sum_comp E hE ![QuantumChannel.id F, S1]

@[simp] theorem channelAmbientStep_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (ρ : F →L[ℂ] F) :
    channelAmbientStep H₁ F₁ T R ρ = embedSub F₁ᗮ (projSub F₁ᗮ ρ) +
      decohereChannel H₁ F₁ T (embedSub H₁ (R (projSub F₁ ρ))) := by
  rw [channelAmbientStep, quantumChannel_sum_comp_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, QuantumChannel.id_apply, superop_apply,
    F₁ᗮ.starProjection_isSymmetric.clm_adjoint_eq, F₁.starProjection_isSymmetric.clm_adjoint_eq,
    embedSub_projSub]
  congr 1; rw [← QuantumChannel.toCP_apply]; dsimp only
  rw [addCP_apply, superop_apply, F₁ᗮ.starProjection_isSymmetric.clm_adjoint_eq]
  simp only [← ContinuousLinearMap.comp_assoc, orthogonal_comp_starProjection F₁,
    ContinuousLinearMap.zero_comp, zero_add, CompletelyPositiveMap.comp_apply,
    QuantumChannel.toCP_apply]
  rw [ContinuousLinearMap.comp_assoc, ← embedSub_projSub F₁ ρ, projSub_embedSub]

/-- Finite-step iteration formula `(4.28)` (`pr:14`, `L2368`). -/
theorem channelAmbientStep_pow_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (n : ℕ) (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    (channelAmbientStep H₁ F₁ T R ^ n) (decohereChannel H₁ F₁ T (embedSub H₁ᗮ ρ₀)) =
      (∑ k ∈ Finset.range (n + 1), embedSub F₁ᗮ (channelIter0 H₁ F₁ T R k ρ₀)) +
        embedSub F₁ (channelIter1 H₁ F₁ T R n ρ₀) := by
  induction n with
  | zero =>
    rw [quantumChannel_pow_zero, QuantumChannel.id_apply, Finset.range_one, Finset.sum_singleton,
      channelIter0_zero, channelIter1_zero, decohereChannel_apply,
      blockDecohereCP_embedSub_orthogonal, blockDecohereCP_eq_embedSub_projSub,
      channelBlock00_apply, channelBlock10_apply]
  | succ n ih =>
    rw [quantumChannel_pow_succ, QuantumChannel.comp_apply, ih, map_add, map_sum]
    have hfix (k : ℕ) : channelAmbientStep H₁ F₁ T R
        (embedSub F₁ᗮ (channelIter0 H₁ F₁ T R k ρ₀)) =
        embedSub F₁ᗮ (channelIter0 H₁ F₁ T R k ρ₀) := by
      rw [channelAmbientStep_apply, projSub_embedSub, projSub_embedSub_orthogonal, map_zero,
        map_zero, map_zero, add_zero]
    have hstep : channelAmbientStep H₁ F₁ T R (embedSub F₁ (channelIter1 H₁ F₁ T R n ρ₀)) =
        embedSub F₁ᗮ (channelIter0 H₁ F₁ T R (n + 1) ρ₀) +
          embedSub F₁ (channelIter1 H₁ F₁ T R (n + 1) ρ₀) := by
      rw [channelAmbientStep_apply, projSub_orthogonal_embedSub, projSub_embedSub, map_zero,
        zero_add, decohereChannel_apply, blockDecohereCP_embedSub,
        blockDecohereCP_eq_embedSub_projSub, channelIter0_succ, channelIter1_succ,
        CompletelyPositiveMap.comp_apply, CompletelyPositiveMap.comp_apply,
        channelLoop01_apply, channelLoop11_apply]
    simp_rw [hfix, hstep, Finset.sum_range_succ]; abel

/-- Trace-norm convergence (Prop. 10 / `pr:14`, Def. 7 / `df:5`): `∑ ‖σ₁^{(n+1)}‖_t < ∞`. -/
def ChannelConverges (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F) (T : QuantumChannel H F)
    (R : QuantumChannel F₁ H₁) : Prop :=
  ∀ ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ, 0 ≤ ρ₀ → Summable fun n : ℕ => posTraceNorm (channelIter1 H₁ F₁ T R n ρ₀)

theorem channelConverges_def (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) : ChannelConverges H₁ F₁ T R =
      ∀ ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ, 0 ≤ ρ₀ →
        Summable fun n : ℕ => posTraceNorm (channelIter1 H₁ F₁ T R n ρ₀) := by rfl
theorem channelConverges_iff (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) : ChannelConverges H₁ F₁ T R ↔
      ∀ ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ, 0 ≤ ρ₀ →
        Summable fun n : ℕ => posTraceNorm (channelIter1 H₁ F₁ T R n ρ₀) := by exact Iff.rfl
@[simp] theorem channelConverges_decohere_iff (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) :
    ChannelConverges H₁ F₁ (decohereChannel H₁ F₁ T) R ↔ ChannelConverges H₁ F₁ T R := by
  simp [channelConverges_iff]

/-- Proposition 10(i) (`pr:14`): `posTraceNorm`-summability of `σ₀^{(n)}` for `0 ≤ ρ₀`. -/
theorem summable_posTraceNorm_channelIter0 {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁} (hconv : ChannelConverges H₁ F₁ T R)
    {ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ} (hρ₀ : 0 ≤ ρ₀) :
    Summable fun n : ℕ => posTraceNorm (channelIter0 H₁ F₁ T R n ρ₀) := by
  rw [← summable_nat_add_iff 1]; simp only [channelIter0_succ, CompletelyPositiveMap.comp_apply]
  exact summable_posTraceNorm_map (isPositivePreserving_of_cp (channelLoop01 H₁ F₁ T R))
    (fun n => channelIter1_nonneg H₁ F₁ T R n hρ₀) (hconv ρ₀ hρ₀)

private lemma summable_norm_of_seq {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂] [FiniteDimensional ℂ E₂]
    (Φ : ℕ → (E₁ →L[ℂ] E₁) →CP (E₂ →L[ℂ] E₂))
    (hpos : ∀ σ : E₁ →L[ℂ] E₁, 0 ≤ σ → Summable fun n => posTraceNorm (Φ n σ))
    (ρ : E₁ →L[ℂ] E₁) : Summable fun n => ‖Φ n ρ‖ := by
  rcases exists_sum_smul_rankOne ρ with ⟨m, c, u, rfl⟩
  have hterm (k : Fin m) : Summable fun n : ℕ =>
      ‖c k‖ * ‖Φ n (InnerProductSpace.rankOne ℂ (u k) (u k))‖ :=
    (summable_norm_of_summable_posTraceNorm (fun n => map_nonneg (Φ n)
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self _)))
      (hpos _ (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (InnerProductSpace.isPositive_rankOne_self _)))).mul_left ‖c k‖
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_sum (s := Finset.univ) fun k _ => hterm k)
  rw [map_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [map_smul, norm_smul]

theorem summable_norm_channelIter1 {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁} (hconv : ChannelConverges H₁ F₁ T R)
    (ρ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) : Summable fun n : ℕ => ‖channelIter1 H₁ F₁ T R n ρ‖ :=
  summable_norm_of_seq (channelIter1 H₁ F₁ T R) (fun _ hσ => hconv _ hσ) ρ
theorem summable_channelIter1 {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁} (hconv : ChannelConverges H₁ F₁ T R)
    (ρ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) : Summable fun n : ℕ => channelIter1 H₁ F₁ T R n ρ :=
  (summable_norm_channelIter1 hconv ρ).of_norm
theorem summable_norm_channelIter0 {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁} (hconv : ChannelConverges H₁ F₁ T R)
    (ρ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) : Summable fun n : ℕ => ‖channelIter0 H₁ F₁ T R n ρ‖ :=
  summable_norm_of_seq (channelIter0 H₁ F₁ T R)
    (fun _ hσ => summable_posTraceNorm_channelIter0 hconv hσ) ρ
theorem summable_channelIter0 {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    {T : QuantumChannel H F} {R : QuantumChannel F₁ H₁} (hconv : ChannelConverges H₁ F₁ T R)
    (ρ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) : Summable fun n : ℕ => channelIter0 H₁ F₁ T R n ρ :=
  (summable_norm_channelIter0 hconv ρ).of_norm

/-- Definition 7 (`df:5`) & Proposition 10(ii) (`pr:14`): reduced channel `R · T`. -/
noncomputable def channelReduction {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (hconv : ChannelConverges H₁ F₁ T R) :
    QuantumChannel ↥H₁ᗮ ↥F₁ᗮ where
  toCP :=
    let L : (↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) →ₗ[ℂ] (↥F₁ᗮ →L[ℂ] ↥F₁ᗮ) :=
      { toFun := fun ρ₀ => ∑' n : ℕ, channelIter0 H₁ F₁ T R n ρ₀
        map_add' := fun ρ σ => by
          simp only [map_add]; exact (summable_channelIter0 hconv ρ).tsum_add
            (summable_channelIter0 hconv σ)
        map_smul' := fun c ρ => by
          simp only [map_smul, RingHom.id_apply]
          exact (summable_channelIter0 hconv ρ).tsum_const_smul c }
    { toLinearMap := L
      map_cstarMatrix_nonneg' := fun k M hM => by
        rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
        let S (N : ℕ) := sumCP (Finset.range N) (channelIter0 H₁ F₁ T R)
        have hg (N : ℕ) :
            0 ≤ ∑ i : Fin k, ∑ j : Fin k, star (x i) * ((M.map (S N)) i j) * x j :=
          (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp ((S N).map_cstarMatrix_nonneg M hM)) x
        have htend_entry (i j : Fin k) :
            Tendsto (fun N : ℕ => (M.map (S N)) i j) atTop (𝓝 (M.map L i j)) := by
          simp only [CStarMatrix.map_apply, S, sumCP_apply]
          exact (summable_channelIter0 hconv (M i j)).hasSum.tendsto_sum_nat
        exact ge_of_tendsto (tendsto_finsetSum Finset.univ fun i _ =>
          tendsto_finsetSum Finset.univ fun j _ =>
            (tendsto_const_nhds.mul (htend_entry i j)).mul tendsto_const_nhds)
          (Eventually.of_forall hg) }
  trace_preserving' := isTracePreserving_iff.mpr fun ρ₀ => by
    change TauCeti.traceCLM ℂ ↥F₁ᗮ (∑' n : ℕ, channelIter0 H₁ F₁ T R n ρ₀) =
      TauCeti.traceCLM ℂ ↥H₁ᗮ ρ₀
    have hsum_eq (n : ℕ) :
        TauCeti.traceCLM ℂ F
            ((channelAmbientStep H₁ F₁ T R ^ n) (decohereChannel H₁ F₁ T (embedSub H₁ᗮ ρ₀))) =
          (∑ k ∈ Finset.range (n + 1), TauCeti.traceCLM ℂ ↥F₁ᗮ (channelIter0 H₁ F₁ T R k ρ₀)) +
            TauCeti.traceCLM ℂ F₁ (channelIter1 H₁ F₁ T R n ρ₀) := by
      rw [channelAmbientStep_pow_apply, map_add, map_sum, (embedSub F₁).trace_eq]
      congr 1; exact Finset.sum_congr rfl fun k _ => (embedSub F₁ᗮ).trace_eq _
    have ht0 : Tendsto
        (fun n : ℕ => ∑ k ∈ Finset.range (n + 1),
          TauCeti.traceCLM ℂ ↥F₁ᗮ (channelIter0 H₁ F₁ T R k ρ₀))
        atTop (𝓝 (TauCeti.traceCLM ℂ ↥F₁ᗮ (∑' k : ℕ, channelIter0 H₁ F₁ T R k ρ₀))) := by
      have hc := ((TauCeti.traceCLM ℂ ↥F₁ᗮ).continuous.tendsto _).comp
        (((summable_channelIter0 hconv ρ₀).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
      simpa only [Function.comp_def, map_sum] using hc
    have ht1 : Tendsto (fun n : ℕ => TauCeti.traceCLM ℂ F₁ (channelIter1 H₁ F₁ T R n ρ₀))
        atTop (𝓝 0) := by
      have hz : Tendsto (fun n : ℕ => channelIter1 H₁ F₁ T R n ρ₀) atTop (𝓝 0) := by
        simpa [Nat.cofinite_eq_atTop] using (summable_channelIter1 hconv ρ₀).tendsto_cofinite_zero
      have hc := ((TauCeti.traceCLM ℂ F₁).continuous.tendsto 0).comp hz
      simpa only [Function.comp_def, map_zero] using hc
    have hconst_tend : Tendsto (fun n : ℕ =>
        (∑ k ∈ Finset.range (n + 1), TauCeti.traceCLM ℂ ↥F₁ᗮ (channelIter0 H₁ F₁ T R k ρ₀)) +
          TauCeti.traceCLM ℂ F₁ (channelIter1 H₁ F₁ T R n ρ₀))
        atTop (𝓝 (TauCeti.traceCLM ℂ ↥H₁ᗮ ρ₀)) := by
      have hc (n : ℕ) : TauCeti.traceCLM ℂ F ((channelAmbientStep H₁ F₁ T R ^ n)
          (decohereChannel H₁ F₁ T (embedSub H₁ᗮ ρ₀))) = TauCeti.traceCLM ℂ ↥H₁ᗮ ρ₀ := by
        rw [(channelAmbientStep H₁ F₁ T R ^ n).trace_eq, (decohereChannel H₁ F₁ T).trace_eq,
          (embedSub H₁ᗮ).trace_eq]
      simp_rw [← hsum_eq, hc]; exact tendsto_const_nhds
    simpa only [add_zero] using tendsto_nhds_unique (ht0.add ht1) hconst_tend

@[simp] theorem channelReduction_apply {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (hconv : ChannelConverges H₁ F₁ T R)
    (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelReduction T R hconv ρ₀ = ∑' n : ℕ, channelIter0 H₁ F₁ T R n ρ₀ := by rfl

/-- Proposition 10(ii) (`pr:14`, `(4.27)` / `eq:2.18`):
`T̃^n (T' (H₀ ρ₀ H₀)) → F₀ (R · T)(ρ₀) F₀` as `n → ∞`. -/
theorem tendsto_channelAmbientStep_pow {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (hconv : ChannelConverges H₁ F₁ T R)
    (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    Tendsto (fun n : ℕ =>
        (channelAmbientStep H₁ F₁ T R ^ n) (decohereChannel H₁ F₁ T (embedSub H₁ᗮ ρ₀)))
      atTop (𝓝 (embedSub F₁ᗮ (channelReduction T R hconv ρ₀))) := by
  simp_rw [channelAmbientStep_pow_apply]
  have ht0 : Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), embedSub F₁ᗮ (channelIter0 H₁ F₁ T R k ρ₀))
      atTop (𝓝 (embedSub F₁ᗮ (channelReduction T R hconv ρ₀))) := by
    have hc := ((embedSub F₁ᗮ).toContinuousLinearMap.continuous.tendsto _).comp
      (((summable_channelIter0 hconv ρ₀).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, QuantumChannel.toContinuousLinearMap_apply, map_sum,
      channelReduction_apply] using hc
  have ht1 : Tendsto (fun n : ℕ => embedSub F₁ (channelIter1 H₁ F₁ T R n ρ₀)) atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ => channelIter1 H₁ F₁ T R n ρ₀) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using (summable_channelIter1 hconv ρ₀).tendsto_cofinite_zero
    have hc := ((embedSub F₁).toContinuousLinearMap.continuous.tendsto 0).comp hz
    simpa only [Function.comp_def, QuantumChannel.toContinuousLinearMap_apply, map_zero] using hc
  simpa using ht0.add ht1

/-- Decoherence invariance `R · T' = R · T` (Definition 7 / `df:5`). -/
theorem channelReduction_decohere {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (hconv : ChannelConverges H₁ F₁ T R) :
    channelReduction (decohereChannel H₁ F₁ T) R ((channelConverges_decohere_iff H₁ F₁ T R).mpr
      hconv) = channelReduction T R hconv := by ext ρ₀; simp [channelReduction_apply]

/-- Series expansion `(4.29)` (`eq:2.23b`): `R · T = T₀₀ + T̃₀₁ ∘ (∑' n, T̃₁₁^n) ∘ T₁₀`. -/
theorem channelReduction_apply_eq_tsum {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (hconv : ChannelConverges H₁ F₁ T R)
    (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelReduction T R hconv ρ₀ = channelBlock00 H₁ F₁ T ρ₀ +
      channelLoop01 H₁ F₁ T R (∑' n : ℕ, channelIter1 H₁ F₁ T R n ρ₀) := by
  rw [channelReduction_apply, (summable_channelIter0 hconv ρ₀).tsum_eq_zero_add, channelIter0_zero]
  congr 1; simp only [channelIter0_succ, CompletelyPositiveMap.comp_apply]
  exact ((channelLoop01 H₁ F₁ T R).toContinuousLinearMap.map_tsum
    (summable_channelIter1 hconv ρ₀)).symm

/-- The series solution solves the channel reduction system `(4.19)` (`eq:2.12c`, `df:5`). -/
theorem channelReduction_spec {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (hconv : ChannelConverges H₁ F₁ T R)
    (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    ChannelSystem T R ρ₀ (R (∑' n : ℕ, channelIter1 H₁ F₁ T R n ρ₀))
      (channelReduction T R hconv ρ₀) (∑' n : ℕ, channelIter1 H₁ F₁ T R n ρ₀) := by
  rw [channelSystem_iff_block]; refine ⟨rfl, channelReduction_apply_eq_tsum T R hconv ρ₀, ?_⟩
  have hsum1 := summable_channelIter1 hconv ρ₀
  have hsplit := hsum1.tsum_eq_zero_add; rw [channelIter1_zero] at hsplit
  have hloop : (∑' n : ℕ, channelIter1 H₁ F₁ T R (n + 1) ρ₀) =
      channelLoop11 H₁ F₁ T R (∑' n : ℕ, channelIter1 H₁ F₁ T R n ρ₀) := by
    simp only [channelIter1_succ, CompletelyPositiveMap.comp_apply]
    exact ((channelLoop11 H₁ F₁ T R).toContinuousLinearMap.map_tsum hsum1).symm
  rw [hloop] at hsplit; rw [LinearMap.sub_apply, LinearMap.id_apply]
  exact sub_eq_of_eq_add hsplit

/-- Resolvent `(4.30)` (`eq:2.23a`) part 1: `(R · T) ρ₀ = T₀₀ ρ₀ + T̃₀₁ (I - T̃₁₁)⁻¹ (T₁₀ ρ₀)`. -/
theorem channelReduction_eq_resolvent {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (hconv : ChannelConverges H₁ F₁ T R)
    (u : ((F₁ →L[ℂ] F₁) →ₗ[ℂ] (F₁ →L[ℂ] F₁))ˣ)
    (hu : (u : (F₁ →L[ℂ] F₁) →ₗ[ℂ] (F₁ →L[ℂ] F₁)) =
      LinearMap.id - (channelLoop11 H₁ F₁ T R).toLinearMap)
    (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelReduction T R hconv ρ₀ = channelBlock00 H₁ F₁ T ρ₀ +
      channelLoop01 H₁ F₁ T R ((u⁻¹ : _ˣ).val (channelBlock10 H₁ F₁ T ρ₀)) := by
  rcases (channelSystem_iff_block T R ρ₀ _ _ _).mp (channelReduction_spec T R hconv ρ₀) with
    ⟨_, h0, h1⟩
  have hu1 : (u⁻¹ : _ˣ).val ((u : (F₁ →L[ℂ] F₁) →ₗ[ℂ] (F₁ →L[ℂ] F₁))
      (∑' n : ℕ, channelIter1 H₁ F₁ T R n ρ₀)) = ∑' n : ℕ, channelIter1 H₁ F₁ T R n ρ₀ := by
    change ((u⁻¹ * u : _ˣ).val) _ = _; rw [inv_mul_cancel, Units.val_one, one_apply_eq_self]
  rw [← hu1, hu, h1] at h0; exact h0

/-- Ambient loop superoperator `T ∘ H₁ ∘ R ∘ F₁` on `F →L[ℂ] F` of `(4.30)` (`eq:2.23a`). -/
noncomputable def channelExtLoopOp (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) : (F →L[ℂ] F) →CP (F →L[ℂ] F) :=
  T.toCP.comp ((embedSub H₁).toCP.comp (R.toCP.comp (projSub F₁)))

@[simp] theorem channelExtLoopOp_apply (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (σ : F →L[ℂ] F) :
    channelExtLoopOp H₁ F₁ T R σ = T (embedSub H₁ (R (projSub F₁ σ))) := by rfl

/-- If `I - T̃₁₁` is a unit, then `I - T ∘ H₁ ∘ R ∘ F₁` is a unit on `F →L[ℂ] F`. -/
theorem isUnit_id_sub_channelExtLoopOp_of_loop11 (H₁ : Submodule ℂ H) (F₁ : Submodule ℂ F)
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁)
    (hu : IsUnit (LinearMap.id - (channelLoop11 H₁ F₁ T R).toLinearMap)) :
    IsUnit (LinearMap.id - (channelExtLoopOp H₁ F₁ T R).toLinearMap) := by
  rcases hu with ⟨u, hu⟩
  let R₁ : (F₁ →L[ℂ] F₁) →ₗ[ℂ] (F₁ →L[ℂ] F₁) := (u⁻¹ : _ˣ).val
  let S : (F →L[ℂ] F) →ₗ[ℂ] (F →L[ℂ] F) :=
    LinearMap.id + T.toLinearMap.comp ((embedSub H₁).toLinearMap.comp
      (R.toLinearMap.comp (R₁.comp (projSub F₁).toLinearMap)))
  have hSR : R₁.comp (LinearMap.id - (channelLoop11 H₁ F₁ T R).toLinearMap) = LinearMap.id := by
    simpa [R₁, hu, Module.End.mul_eq_comp, Module.End.one_eq_id] using Units.inv_mul u
  have hRS : (LinearMap.id - (channelLoop11 H₁ F₁ T R).toLinearMap).comp R₁ = LinearMap.id := by
    simpa [R₁, hu, Module.End.mul_eq_comp, Module.End.one_eq_id] using Units.mul_inv u
  refine isUnit_iff_exists.mpr ⟨S, ?_, ?_⟩
  · refine LinearMap.ext fun y => ?_
    set z : F₁ →L[ℂ] F₁ := R₁ (projSub F₁ y)
    have hz : projSub F₁ (y + T (embedSub H₁ (R z))) = z := by
      have heq := LinearMap.congr_fun hRS (projSub F₁ y)
      rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at heq
      change z - channelLoop11 H₁ F₁ T R z = projSub F₁ y at heq
      rw [map_add, ← channelLoop11_apply H₁ F₁ T R z]; exact (sub_eq_iff_eq_add.mp heq).symm
    rw [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.id_apply]
    have hSy : S y = y + T (embedSub H₁ (R z)) := by
      simp only [S, z, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
        QuantumChannel.toLinearMap_apply]; rfl
    change S y - T (embedSub H₁ (R (projSub F₁ (S y)))) = y
    rw [hSy, hz, add_sub_cancel_right]
  · refine LinearMap.ext fun x => ?_
    have h1 := LinearMap.congr_fun hSR (projSub F₁ x)
    rw [LinearMap.comp_apply, LinearMap.id_apply] at h1
    have hproj : projSub F₁ ((LinearMap.id (R := ℂ) (M := F →L[ℂ] F) -
        (channelExtLoopOp H₁ F₁ T R).toLinearMap) x) =
        (LinearMap.id (R := ℂ) (M := F₁ →L[ℂ] F₁) -
          (channelLoop11 H₁ F₁ T R).toLinearMap) (projSub F₁ x) := by
      rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, LinearMap.sub_apply, LinearMap.id_apply]
      change projSub F₁ x - projSub F₁ (channelExtLoopOp H₁ F₁ T R x) =
        projSub F₁ x - channelLoop11 H₁ F₁ T R (projSub F₁ x)
      rw [channelExtLoopOp_apply, channelLoop11_apply]
    rw [mul_apply_eq_comp, one_apply_eq_self]
    simp only [S, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      QuantumChannel.toLinearMap_apply]
    change (LinearMap.id (R := ℂ) (M := F →L[ℂ] F) - (channelExtLoopOp H₁ F₁ T R).toLinearMap) x +
      T (embedSub H₁ (R (R₁ (projSub F₁ ((LinearMap.id (R := ℂ) (M := F →L[ℂ] F) -
        (channelExtLoopOp H₁ F₁ T R).toLinearMap) x))))) = x
    rw [hproj, h1, LinearMap.sub_apply, LinearMap.id_apply]
    change x - channelExtLoopOp H₁ F₁ T R x + T (embedSub H₁ (R (projSub F₁ x))) = x
    rw [channelExtLoopOp_apply, sub_add_cancel]

/-- Resolvent `(4.30)` (`eq:2.23a`) part 2: `(R · T) ρ₀ = F₀ (I - T ∘ R ∘ F₁)⁻¹ T (H₀ ρ₀ H₀)`. -/
theorem channelReduction_eq_extResolvent {H₁ : Submodule ℂ H} {F₁ : Submodule ℂ F}
    (T : QuantumChannel H F) (R : QuantumChannel F₁ H₁) (hconv : ChannelConverges H₁ F₁ T R)
    (u : ((F →L[ℂ] F) →ₗ[ℂ] (F →L[ℂ] F))ˣ)
    (hu : (u : (F →L[ℂ] F) →ₗ[ℂ] (F →L[ℂ] F)) =
      LinearMap.id - (channelExtLoopOp H₁ F₁ T R).toLinearMap)
    (ρ₀ : ↥H₁ᗮ →L[ℂ] ↥H₁ᗮ) :
    channelReduction T R hconv ρ₀ =
      projSub F₁ᗮ ((u⁻¹ : _ˣ).val (T (embedSub H₁ᗮ ρ₀))) := by
  have hsys := (channelSystem_def T R ρ₀ _ _ _).mp (channelReduction_spec T R hconv ρ₀)
  set σ₁ := ∑' n : ℕ, channelIter1 H₁ F₁ T R n ρ₀
  let τ : F →L[ℂ] F := T (embedSub H₁ᗮ ρ₀ + embedSub H₁ (R σ₁))
  have hdec : blockDecohereCP F₁ τ =
      embedSub F₁ᗮ (channelReduction T R hconv ρ₀) + embedSub F₁ σ₁ := by
    have h1 := hsys.1.symm
    rw [decohereChannel_apply, map_add, blockDecohereCP_embedSub_orthogonal,
      blockDecohereCP_embedSub] at h1; exact h1
  have hp1 : projSub F₁ τ = σ₁ := by
    have hp := congrArg (projSub F₁) hdec
    rw [projSub_blockDecohereCP, map_add, projSub_embedSub_orthogonal, projSub_embedSub,
      zero_add] at hp; exact hp
  have hp0 : projSub F₁ᗮ τ = channelReduction T R hconv ρ₀ := by
    have hp := congrArg (projSub F₁ᗮ) hdec
    rw [projSub_orthogonal_blockDecohereCP, map_add, projSub_embedSub,
      projSub_orthogonal_embedSub, add_zero] at hp; exact hp
  have huτ : (u : (F →L[ℂ] F) →ₗ[ℂ] (F →L[ℂ] F)) τ = T (embedSub H₁ᗮ ρ₀) := by
    rw [hu, LinearMap.sub_apply, LinearMap.id_apply]
    change τ - T (embedSub H₁ (R (projSub F₁ τ))) = T (embedSub H₁ᗮ ρ₀)
    rw [hp1]; simp only [τ, map_add, add_sub_cancel_right]
  have hinv := congrArg (u⁻¹ : _ˣ).val huτ
  change ((u⁻¹ * u : _ˣ).val) τ = (u⁻¹ : _ˣ).val (T (embedSub H₁ᗮ ρ₀)) at hinv
  rw [inv_mul_cancel, Units.val_one, one_apply_eq_self] at hinv; rw [← hinv, hp0]

end PropositionEightAndReduction

end Papers.arxiv_2407_19536
