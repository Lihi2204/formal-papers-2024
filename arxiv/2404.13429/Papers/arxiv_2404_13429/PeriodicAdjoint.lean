module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import Papers.arxiv_2404_13429.PeriodicDefs

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Adjoint Boundary-Value Problem, Spectral Containment, and Local Phase Projection

Adjoint boundary-value problem uniqueness, algebraic-simplicity converse with planar Jordan-block
counterexample, variational invariance uniqueness, real and complexified Floquet generalized
eigenspace containment, local $C^1$ phase-transversal decomposition, and first-order transversal
differential projection along hyperbolic periodic orbits (Ahsan, Dankowicz, and Kuehn,
`arXiv:2404.13429v1`, Section 2.1.1) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.13429».PeriodicOrbit.toHyperbolicPeriodicOrbitOfKerGammaOpSq`,
  `Papers.«arxiv-2404.13429».shearLimitCycleOrbit`,
  `Papers.«arxiv-2404.13429».not_exists_leftNullvector_shearLimitCycleOrbit`: converse under
  $\ker(\Gamma(0)^2) = \mathrm{span}\{f(\gamma(0))\}$ and planar polynomial counterexample under
  geometric simplicity alone.
* `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.existsUnique_adjointBVP`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.eq_proj_of_periodic_invariance_bijOn`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.mem_range_proj_of_mem_ker_pow`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.ker_pow_complex_gammaOp_le_range_proj`:
  adjoint BVP uniqueness, invariance uniqueness, and real/complexified generalized eigenspace
  containment.
* `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.exists_local_phase_decomposition`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.hasDerivAt_proj`,
  `Papers.«arxiv-2404.13429».HyperbolicPeriodicOrbit.hasDerivAt_transversal_and_proj_eq`: local
  $C^1$ phase decomposition via the implicit function theorem and exact transversal differential
  projection identity.

## Source correspondence

- `arXiv:2404.13429v1`, Section 2.1.1 (lines 294–401 of `AhsanDankowiczKuehn.tex`):
  converse remark (lines 294–299), `\label{lem:adjbvpper}`, `\label{eq:adjtbvpper}`,
  outer-product corollary (lines 313–319), `\label{eq:QXinvariance}`, spectral corollary
  (lines 338–340), `\label{eq:decompper}`, `\label{cor:transdynper}`, `\label{eq:x+dx}`,
  `\label{eq:Q(tau+dtau)}`, `\label{eq:dx_tr in Q}`.

## Formalization notes

- **Section 2.1.1, lines 294–299 (`arXiv:2404.13429v1`)**: Geometric simplicity
  $\ker \Gamma(0) = \mathrm{span}\{f(\gamma(0))\}$ alone does not guarantee a normalized left
  nullvector when eigenvalue $1$ of $X(1)$ has algebraic multiplicity $\ge 2$
  (`shearLimitCycleOrbit`, `not_exists_leftNullvector_shearLimitCycleOrbit`). Algebraic simplicity
  $\ker(\Gamma(0)^2) = \mathrm{span}\{f(\gamma(0))\}$ suffices
  (`PeriodicOrbit.toHyperbolicPeriodicOrbitOfKerGammaOpSq`).
-/

public section

open Filter Set intervalIntegral
open scoped Matrix Matrix.Norms.Operator RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2404_13429

section ImplicitHelper

private noncomputable def toEuclideanCLE' (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

private noncomputable def transposeCLE' (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toContinuousLinearEquiv

/-- Open-neighborhood $C^1$ implicit-function wrapper with bilateral uniqueness on $U \times V$. -/
theorem exists_isOpen_contDiffOn_implicit_eq
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {H : E₁ × E₂ → F} {u₁ : E₁} {u₂ : E₂} (hH : ContDiff ℝ 1 H) (hHu : H (u₁, u₂) = 0)
    (hi : (fderiv ℝ H (u₁, u₂) ∘L ContinuousLinearMap.inr ℝ E₁ E₂).IsInvertible) :
    ∃ (U : Set E₁) (V : Set E₂) (τ : E₁ → E₂),
      IsOpen U ∧ u₁ ∈ U ∧ IsOpen V ∧ u₂ ∈ V ∧ ContDiffOn ℝ 1 τ U ∧ τ u₁ = u₂ ∧
        ∀ x ∈ U, τ x ∈ V ∧ H (x, τ x) = 0 ∧ ∀ s ∈ V, H (x, s) = 0 ↔ s = τ x := by
  have hH_on : ContDiffOn ℝ 1 H Set.univ := hH.contDiffOn
  obtain ⟨U₀, hU₀_open, hu_U₀, hτ_smooth⟩ := hH_on.exists_isOpen_contDiffOn_implicitFunction
    isOpen_univ (Set.mem_univ (u₁, u₂)) one_ne_zero hi
  let cdf := hH_on.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ (u₁, u₂)))
  let τ : E₁ → E₂ := cdf.implicitFunction one_ne_zero hi
  have hτ_smooth' : ContDiffOn ℝ 1 τ U₀ := hτ_smooth
  have hτ_self : τ u₁ = u₂ := cdf.implicitFunction_apply_self one_ne_zero hi
  have hev_eq : ∀ᶠ x in 𝓝 u₁, H (x, τ x) = 0 :=
    (cdf.eventually_apply_implicitFunction one_ne_zero hi).mono fun _ hx ↦ hx.trans hHu
  have hev_iff : ∀ᶠ v in 𝓝 (u₁, u₂), H v = 0 ↔ τ v.1 = v.2 :=
    (cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero hi).mono fun _ hv ↦ hHu ▸ hv
  rw [nhds_prod_eq, Filter.Eventually, Filter.mem_prod_iff] at hev_iff
  obtain ⟨S₁, hS₁_nhds, S₂, hS₂_nhds, hS_sub⟩ := hev_iff
  obtain ⟨U₁, hU₁_sub, hU₁_open, hu_U₁⟩ := mem_nhds_iff.mp hS₁_nhds
  obtain ⟨V, hV_sub, hV_open, hu_V⟩ := mem_nhds_iff.mp hS₂_nhds
  obtain ⟨U₂, hU₂_sub, hU₂_open, hu_U₂⟩ := mem_nhds_iff.mp hev_eq
  let U' : Set E₁ := U₀ ∩ (U₁ ∩ U₂)
  have hτ_cont : ContinuousOn τ U' := (hτ_smooth'.mono Set.inter_subset_left).continuousOn
  refine ⟨U' ∩ τ ⁻¹' V, V, τ,
    hτ_cont.isOpen_inter_preimage (hU₀_open.inter (hU₁_open.inter hU₂_open)) hV_open,
    ⟨⟨hu_U₀, hu_U₁, hu_U₂⟩, by rw [Set.mem_preimage, hτ_self]; exact hu_V⟩, hV_open, hu_V,
    hτ_smooth'.mono (Set.inter_subset_left.trans Set.inter_subset_left), hτ_self, ?_⟩
  rintro x ⟨⟨_, hxU₁, hxU₂⟩, hxV⟩
  exact ⟨hxV, hU₂_sub hxU₂, fun s hsV ↦ (hS_sub ⟨hU₁_sub hxU₁, hV_sub hsV⟩).trans eq_comm⟩

end ImplicitHelper

/-! ### Part 4: Repaired Converse & Planar Jordan-Block Counterexample -/

namespace PeriodicOrbit

variable {n : ℕ} (o : PeriodicOrbit n)

/-- Under algebraic simplicity $\ker(\Gamma(0)^2) = \mathrm{span}\{f(\gamma(0))\}$, there exists a
unique normalized left nullvector $w$ with $\Gamma(0)^{\mathsf{T}} w = 0$ and
$\langle w, f(\gamma(0))\rangle = 1$. -/
theorem existsUnique_leftNullvector_of_ker_gammaOp_sq
    (hker2 : LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0 ^ 2)).toLinearMap =
      Submodule.span ℝ {o.f (o.γ 0)}) :
    ∃! w : EuclideanSpace ℝ (Fin n),
      (o.gammaOp 0)ᵀ *ᵥ w.ofLp = 0 ∧ ⟪w, o.f (o.γ 0)⟫ = 1 := by
  set L := Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0)
  set Lt := Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0)ᵀ
  set u := o.f (o.γ 0)
  have hu_ker : u ∈ LinearMap.ker L.toLinearMap := o.toEuclideanCLM_gammaOp_f 0
  have hker_le : LinearMap.ker L.toLinearMap ≤
      LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0 ^ 2)).toLinearMap := fun x hx ↦ by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0 ^ 2) x = 0
    change L x = 0 at hx; rw [sq, map_mul, mul_apply_eq_comp, hx, map_zero]
  have hspan_le : Submodule.span ℝ {u} ≤ LinearMap.ker L.toLinearMap := by
    rw [Submodule.span_singleton_le_iff_mem]; exact hu_ker
  have hker1 : LinearMap.ker L.toLinearMap = Submodule.span ℝ {u} :=
    le_antisymm (hker2 ▸ hker_le) hspan_le
  set S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range L.toLinearMap
  have hdisj : Disjoint (LinearMap.ker L.toLinearMap) S := by
    rw [Submodule.disjoint_def]
    rintro x hx_ker ⟨y, rfl⟩
    have hy2 : y ∈
        LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0 ^ 2)).toLinearMap := by
      change Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0 ^ 2) y = 0
      rw [sq, map_mul, mul_apply_eq_comp]; exact hx_ker
    rwa [hker2, ← hker1] at hy2
  have hS_ortho : ∀ v, v ∈ Sᗮ ↔ Lt v = 0 := fun v ↦ by
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hv
      refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
      rw [inner_toEuclideanCLM_transpose]
      exact inner_eq_zero_symm.mp (hv (L (Lt v)) ⟨Lt v, rfl⟩)
    · rintro hv _ ⟨z, rfl⟩
      change ⟪L z, v⟫ = 0
      rw [real_inner_comm, ← inner_toEuclideanCLM_transpose, hv, inner_zero_left]
  have hfin_ortho : Module.finrank ℝ Sᗮ = 1 := by
    have h0 : Module.finrank ℝ (LinearMap.ker L.toLinearMap) = 1 := by
      rw [hker1, finrank_span_singleton o.hf_ne]
    have h1 : Module.finrank ℝ S + Module.finrank ℝ (LinearMap.ker L.toLinearMap) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
      LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    have h2 := Submodule.finrank_add_finrank_orthogonal S
    omega
  obtain ⟨w₀, hw₀_ne, hw₀_span⟩ := finrank_eq_one_iff'.mp hfin_ortho
  set v₀ : EuclideanSpace ℝ (Fin n) := w₀.1
  have hu_not_S : u ∉ S := fun huS ↦ o.hf_ne (Submodule.disjoint_def.mp hdisj u hu_ker huS)
  have hinner_ne : ⟪v₀, u⟫ ≠ 0 := by
    intro h0; apply hu_not_S
    rw [← S.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro z hz
    obtain ⟨c, hc⟩ := hw₀_span ⟨z, hz⟩
    have hz_eq : z = c • v₀ := (congrArg Subtype.val hc).symm
    rw [hz_eq, inner_smul_left, RCLike.conj_to_real, h0, mul_zero]
  have hLt_iff : ∀ v : EuclideanSpace ℝ (Fin n), (o.gammaOp 0)ᵀ *ᵥ v.ofLp = 0 ↔ Lt v = 0 :=
    fun v ↦ ⟨fun hv ↦ WithLp.ofLp_injective 2 hv, fun hv ↦ congrArg WithLp.ofLp hv⟩
  refine ⟨(⟪v₀, u⟫)⁻¹ • v₀, ⟨?_, ?_⟩, ?_⟩
  · rw [hLt_iff, map_smul, (hS_ortho v₀).mp w₀.2, smul_zero]
  · rw [inner_smul_left, RCLike.conj_to_real, inv_mul_cancel₀ hinner_ne]
  · rintro w' ⟨hw'0, hw'1⟩
    obtain ⟨c, hc⟩ := hw₀_span ⟨w', (hS_ortho w').mpr ((hLt_iff w').mp hw'0)⟩
    have hw'eq : w' = c • v₀ := (congrArg Subtype.val hc).symm
    rw [hw'eq, inner_smul_left, RCLike.conj_to_real] at hw'1
    rw [hw'eq, eq_inv_of_mul_eq_one_left hw'1]

/-- Upgrade of a `PeriodicOrbit` satisfying $\ker(\Gamma(0)^2) = \mathrm{span}\{f(\gamma(0))\}$ to
a `HyperbolicPeriodicOrbit`. -/
noncomputable def toHyperbolicPeriodicOrbitOfKerGammaOpSq
    (hker2 : LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0 ^ 2)).toLinearMap =
      Submodule.span ℝ {o.f (o.γ 0)}) :
    HyperbolicPeriodicOrbit n := by
  classical
  let hex := (o.existsUnique_leftNullvector_of_ker_gammaOp_sq hker2).exists
  let w := Classical.choose hex
  have hw : (o.gammaOp 0)ᵀ *ᵥ w.ofLp = 0 ∧ ⟪w, o.f (o.γ 0)⟫ = 1 := Classical.choose_spec hex
  have hLt : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0)ᵀ w = 0 := WithLp.ofLp_injective 2 hw.1
  have hX1t : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat 1)ᵀ w = w := by
    have h := hLt
    rwa [o.gammaOp_zero, Matrix.transpose_sub, Matrix.transpose_one, map_sub, map_one, sub_apply,
      one_apply_eq_self, sub_eq_zero] at h
  set u := o.f (o.γ 0)
  set P₀ : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.vecMulVec u.ofLp w.ofLp
  have hP₀_apply : ∀ x, Matrix.toEuclideanCLM (𝕜 := ℝ) P₀ x = x - ⟪w, x⟫ • u := fun x ↦ by
    simp [P₀, toEuclideanCLM_vecMulVec]
  have hP₀_idemp : P₀ * P₀ = P₀ := eq_of_toEuclideanCLM fun x ↦ by
    rw [map_mul, mul_apply_eq_comp, hP₀_apply, hP₀_apply, inner_sub_right, inner_smul_right, hw.2,
      mul_one, sub_self, zero_smul, sub_zero]
  have hX1_conj : o.fundMat 1 * P₀ * o.fundMatInv 1 = P₀ := by
    have hcomm : o.fundMat 1 * P₀ = P₀ * o.fundMat 1 := eq_of_toEuclideanCLM fun x ↦ by
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hP₀_apply, hP₀_apply, map_sub,
        map_smul, o.toEuclideanCLM_monodromy_f, ← inner_toEuclideanCLM_transpose, hX1t]
    rw [hcomm, mul_assoc, o.fundMat_mul_inv, mul_one]
  have hper : Function.Periodic (fun t ↦ o.fundMat t * P₀ * o.fundMatInv t) 1 := fun t ↦ by
    dsimp only
    rw [o.fundMat_add_one, o.fundMatInv_add_one]
    calc
      (o.fundMat t * o.fundMat 1) * P₀ * (o.fundMatInv 1 * o.fundMatInv t)
          = o.fundMat t * (o.fundMat 1 * P₀ * o.fundMatInv 1) * o.fundMatInv t := by
            simp only [mul_assoc]
      _ = o.fundMat t * P₀ * o.fundMatInv t := by rw [hX1_conj]
  set L := Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0)
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) P₀).toLinearMap
  have hmem_W : ∀ x, x ∈ W ↔ ⟪w, x⟫ = 0 := fun x ↦
    ⟨fun ⟨y, hy⟩ ↦ by
      rw [← hy]; change ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) P₀ y⟫ = 0
      rw [hP₀_apply, inner_sub_right, inner_smul_right, hw.2, mul_one, sub_self],
      fun hx ↦ ⟨x, by change Matrix.toEuclideanCLM (𝕜 := ℝ) P₀ x = x; simp [hP₀_apply, hx]⟩⟩
  have hmaps : ∀ x ∈ W, L x ∈ W := fun x _ ↦ by
    rw [hmem_W, ← inner_toEuclideanCLM_transpose, hLt, inner_zero_left]
  have hker_le : LinearMap.ker L.toLinearMap ≤ Submodule.span ℝ {u} := fun x hx ↦ by
    rw [← hker2, LinearMap.mem_ker]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0 ^ 2) x = 0
    change L x = 0 at hx; rw [sq, map_mul, mul_apply_eq_comp, hx, map_zero]
  have hinjOn : Set.InjOn L (W : Set (EuclideanSpace ℝ (Fin n))) := fun x hx y hy hxy ↦ by
    have hsub_ker : x - y ∈ LinearMap.ker L.toLinearMap := by
      rw [LinearMap.mem_ker]; change L (x - y) = 0; rw [map_sub, sub_eq_zero]; exact hxy
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hker_le hsub_ker)
    have hsub_W : ⟪w, x - y⟫ = 0 := (hmem_W (x - y)).mp (W.sub_mem hx hy)
    rw [← hc, inner_smul_right, hw.2, mul_one] at hsub_W
    rw [hsub_W, zero_smul] at hc; exact sub_eq_zero.mp hc.symm
  let L_sub : W →ₗ[ℝ] W := L.toLinearMap.restrict hmaps
  have hsurj_sub : Function.Surjective L_sub := LinearMap.surjective_of_injective
    fun a b hab ↦ Subtype.ext (hinjOn a.2 b.2 (congrArg Subtype.val hab))
  refine ⟨o, w, hP₀_idemp, hper, ⟨fun x hx ↦ hmaps x hx, hinjOn, fun y hy ↦ ?_⟩⟩
  obtain ⟨⟨x, hx⟩, hxy⟩ := hsurj_sub ⟨y, hy⟩
  exact ⟨x, hx, congrArg Subtype.val hxy⟩

/-- Underlying `PeriodicOrbit` of `PeriodicOrbit.toHyperbolicPeriodicOrbitOfKerGammaOpSq`. -/
@[simp] theorem toPeriodicOrbit_toHyperbolicPeriodicOrbitOfKerGammaOpSq
    (hker2 : LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0 ^ 2)).toLinearMap =
      Submodule.span ℝ {o.f (o.γ 0)}) :
    (o.toHyperbolicPeriodicOrbitOfKerGammaOpSq hker2).toPeriodicOrbit = o := by
  simp [toHyperbolicPeriodicOrbitOfKerGammaOpSq]

end PeriodicOrbit

section PlanarCounterexample

private noncomputable def e2₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private noncomputable def e2₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
private def p2₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
private def p2₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
private noncomputable def E₀₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
private noncomputable def E₀₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
private noncomputable def E₁₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
private noncomputable def E₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]

/-- Unit-circle `1`-periodic trajectory $\gamma(t) = (\cos 2\pi t, \sin 2\pi t)$. -/
noncomputable def unitCircleLoop (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos (2 * Real.pi * t) • e2₀ + Real.sin (2 * Real.pi * t) • e2₁

/-- Explicit definition of `unitCircleLoop`. -/
theorem unitCircleLoop_def (t : ℝ) :
    unitCircleLoop t =
      Real.cos (2 * Real.pi * t) • WithLp.toLp 2 ![1, 0] +
        Real.sin (2 * Real.pi * t) • WithLp.toLp 2 ![0, 1] := by rfl

private theorem hasDerivAt_cos_two_pi (t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (2 * Real.pi * s))
      (-2 * Real.pi * Real.sin (2 * Real.pi * t)) t := by
  have hlin : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (2 * Real.pi)
  exact ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hlin).congr_deriv (by ring)

private theorem hasDerivAt_sin_two_pi (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (2 * Real.pi * s))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t := by
  have hlin : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul (2 * Real.pi)
  exact ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin).congr_deriv (by ring)

/-- Planar cubic shear vector field $f(x, y) = (-2\pi y(x^2 + y^2),\, 2\pi x(x^2 + y^2))$. -/
noncomputable def shearVecField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((-2 * Real.pi * p2₁ x) * (p2₀ x * p2₀ x + p2₁ x * p2₁ x)) • e2₀ +
    ((2 * Real.pi * p2₀ x) * (p2₀ x * p2₀ x + p2₁ x * p2₁ x)) • e2₁

/-- Planar polynomial `PeriodicOrbit 2` with monodromy matrix
$\begin{pmatrix} 1 & 0 \\ 4\pi & 1 \end{pmatrix}$. -/
noncomputable def shearLimitCycleOrbit : PeriodicOrbit 2 where
  f := shearVecField
  T := 1
  γ := unitCircleLoop
  hT := zero_lt_one
  hf := by unfold shearVecField; fun_prop
  hγ_per t := by
    rw [unitCircleLoop, show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi, ← unitCircleLoop]
  hγ_ode t := by
    refine (((hasDerivAt_cos_two_pi t).smul_const e2₀).add
      ((hasDerivAt_sin_two_pi t).smul_const e2₁)).congr_deriv ?_
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, shearVecField, unitCircleLoop, e2₀, e2₁, p2₀, p2₁,
        one_smul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (2 * Real.pi * Real.sin (2 * Real.pi * t)) * hcs
    · simp only [Fin.mk_one, Fin.isValue, shearVecField, unitCircleLoop, e2₀, e2₁, p2₀, p2₁,
        one_smul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (-2 * Real.pi * Real.cos (2 * Real.pi * t)) * hcs
  hf_ne h0 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h0
    simp [shearVecField, unitCircleLoop, e2₀, e2₁, p2₀, p2₁] at h1

private theorem varCoeff_shearLimitCycleOrbit (t : ℝ) :
    shearLimitCycleOrbit.varCoeff t =
      Matrix.of ![![-4 * Real.pi * Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * t),
          -2 * Real.pi * (1 + 2 * Real.sin (2 * Real.pi * t) ^ 2)],
        ![2 * Real.pi * (1 + 2 * Real.cos (2 * Real.pi * t) ^ 2),
          4 * Real.pi * Real.cos (2 * Real.pi * t) * Real.sin (2 * Real.pi * t)]] := by
  have hr2 : ∀ x, HasFDerivAt (fun z ↦ p2₀ z * p2₀ z + p2₁ z * p2₁ z)
      ((p2₀ x • p2₀ + p2₀ x • p2₀) + (p2₁ x • p2₁ + p2₁ x • p2₁)) x := fun x ↦
    (p2₀.hasFDerivAt.mul p2₀.hasFDerivAt).add (p2₁.hasFDerivAt.mul p2₁.hasFDerivAt)
  have hdf : ∀ x, HasFDerivAt shearVecField
      (((-2 * Real.pi * p2₁ x) • ((p2₀ x • p2₀ + p2₀ x • p2₀) + (p2₁ x • p2₁ + p2₁ x • p2₁)) +
        (p2₀ x * p2₀ x + p2₁ x * p2₁ x) • ((-2 * Real.pi) • p2₁)).smulRight e2₀ +
      ((2 * Real.pi * p2₀ x) • ((p2₀ x • p2₀ + p2₀ x • p2₀) + (p2₁ x • p2₁ + p2₁ x • p2₁)) +
        (p2₀ x * p2₀ x + p2₁ x * p2₁ x) • ((2 * Real.pi) • p2₀)).smulRight e2₁) x := fun x ↦
    (((((-2 * Real.pi) • p2₁).hasFDerivAt).mul (hr2 x)).smul_const e2₀).add
      (((((2 * Real.pi) • p2₀).hasFDerivAt).mul (hr2 x)).smul_const e2₁)
  refine eq_of_toEuclideanCLM fun h ↦ ?_
  rw [shearLimitCycleOrbit.toEuclideanCLM_varCoeff]
  have hf_eq : shearLimitCycleOrbit.f = shearVecField := rfl
  have hT_eq : shearLimitCycleOrbit.T = 1 := rfl
  have hγ_eq : shearLimitCycleOrbit.γ t = unitCircleLoop t := rfl
  rw [hT_eq, one_smul, hf_eq, hγ_eq, (hdf (unitCircleLoop t)).fderiv]
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, unitCircleLoop, e2₀, e2₁, p2₀, p2₁, PiLp.proj_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination (-2 * Real.pi * h.ofLp 1) * hcs
  · simp only [Fin.mk_one, Fin.isValue, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, unitCircleLoop, e2₀, e2₁, p2₀, p2₁, PiLp.proj_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination (2 * Real.pi * h.ofLp 0) * hcs

/-- Monodromy matrix $X(1) = \begin{pmatrix} 1 & 0 \\ 4\pi & 1 \end{pmatrix}$ of
`shearLimitCycleOrbit`. -/
theorem fundMat_one_shearLimitCycleOrbit :
    shearLimitCycleOrbit.fundMat 1 = Matrix.of ![![1, 0], ![4 * Real.pi, 1]] := by
  set Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    (Real.cos (2 * Real.pi * t) - 4 * Real.pi * t * Real.sin (2 * Real.pi * t)) • E₀₀ +
      (-Real.sin (2 * Real.pi * t)) • E₀₁ +
      (Real.sin (2 * Real.pi * t) + 4 * Real.pi * t * Real.cos (2 * Real.pi * t)) • E₁₀ +
      Real.cos (2 * Real.pi * t) • E₁₁
  have hY : ∀ t, HasDerivAt Y (shearLimitCycleOrbit.varCoeff t * Y t) t := fun t ↦ by
    have ht4 : HasDerivAt (fun s ↦ 4 * Real.pi * s) (4 * Real.pi) t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul (4 * Real.pi)
    have hcos := hasDerivAt_cos_two_pi t
    have hsin := hasDerivAt_sin_two_pi t
    refine (((((hcos.sub (ht4.mul hsin)).smul_const E₀₀).add (hsin.neg.smul_const E₀₁)).add
      ((hsin.add (ht4.mul hcos)).smul_const E₁₀)).add (hcos.smul_const E₁₁)).congr_deriv ?_
    rw [varCoeff_shearLimitCycleOrbit t]
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Y, E₀₀, E₀₁, E₁₀, E₁₁, Matrix.add_apply,
        Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    · linear_combination (4 * Real.pi * Real.sin (2 * Real.pi * t)) * hcs
    · ring
    · linear_combination (-4 * Real.pi * Real.cos (2 * Real.pi * t)) * hcs
    · ring
  have hY0 : Y 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Y, E₀₀, E₀₁, E₁₀, E₁₁]
  have hEq := TauCeti.eq_dysonSeriesLeft_mul shearLimitCycleOrbit.continuous_varCoeff hY 1
  rw [hY0, mul_one, ← shearLimitCycleOrbit.fundMat_def] at hEq
  rw [← hEq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Y, E₀₀, E₀₁, E₁₀, E₁₁, Real.cos_two_pi, Real.sin_two_pi]

/-- Geometric simplicity $\ker \Gamma(0) = \mathrm{span}\{f(\gamma(0))\}$ holds for
`shearLimitCycleOrbit`. -/
theorem ker_gammaOp_zero_shearLimitCycleOrbit :
    LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℝ) (shearLimitCycleOrbit.gammaOp 0)).toLinearMap =
      Submodule.span ℝ {shearLimitCycleOrbit.f (shearLimitCycleOrbit.γ 0)} := by
  have hΓ0 : shearLimitCycleOrbit.gammaOp 0 = Matrix.of ![![0, 0], ![4 * Real.pi, 0]] := by
    rw [shearLimitCycleOrbit.gammaOp_zero, fundMat_one_shearLimitCycleOrbit]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hf0 : shearLimitCycleOrbit.f (shearLimitCycleOrbit.γ 0) = (2 * Real.pi) • e2₁ := by
    ext i; fin_cases i <;>
      simp [shearLimitCycleOrbit, shearVecField, unitCircleLoop, e2₀, e2₁, p2₀, p2₁]
  ext v; rw [LinearMap.mem_ker, Submodule.mem_span_singleton, hΓ0, hf0]
  constructor
  · intro hv
    have hv0 : v.ofLp 0 = 0 := by
      have hv1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hv
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.pi_ne_zero] using hv1
    refine ⟨v.ofLp 1 / (2 * Real.pi), ?_⟩
    ext i; fin_cases i
    · simp [e2₁, hv0]
    · simp [e2₁]
  · rintro ⟨c, rfl⟩
    ext i; fin_cases i <;> simp [e2₁]

/-- No normalized left nullvector $w$ of $\Gamma(0)$ exists for `shearLimitCycleOrbit`, despite
$\ker \Gamma(0) = \mathrm{span}\{f(\gamma(0))\}$. -/
theorem not_exists_leftNullvector_shearLimitCycleOrbit :
    ¬ ∃ w : EuclideanSpace ℝ (Fin 2),
      (shearLimitCycleOrbit.gammaOp 0)ᵀ *ᵥ w.ofLp = 0 ∧
        ⟪w, shearLimitCycleOrbit.f (shearLimitCycleOrbit.γ 0)⟫ = 1 := by
  have hΓ0 : shearLimitCycleOrbit.gammaOp 0 = Matrix.of ![![0, 0], ![4 * Real.pi, 0]] := by
    rw [shearLimitCycleOrbit.gammaOp_zero, fundMat_one_shearLimitCycleOrbit]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rintro ⟨w, hw0, hw1⟩
  rw [hΓ0] at hw0
  have hw1_zero : w.ofLp 1 = 0 := by
    have hw_fst := congrFun hw0 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.pi_ne_zero] using hw_fst
  have hinner : ⟪w, shearLimitCycleOrbit.f (shearLimitCycleOrbit.γ 0)⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [shearLimitCycleOrbit, shearVecField, unitCircleLoop, e2₀, e2₁, p2₀, p2₁, hw1_zero]
  linarith

end PlanarCounterexample

/-! ### Part 5: Adjoint BVP, Projection Uniqueness, and Spectral Containment -/

namespace HyperbolicPeriodicOrbit

variable {n : ℕ} (o : HyperbolicPeriodicOrbit n)

/-- Adjoint differential equation $\dot{\lambda}(t) = -T\,\mathrm{D}f(\gamma(t))^{\mathsf{T}}
\lambda(t)$. -/
theorem hasDerivAt_adjointSol (t : ℝ) :
    HasDerivAt o.adjointSol
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t)ᵀ (o.adjointSol t))) t := by
  rw [show o.adjointSol = fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv s)ᵀ o.w from
    funext o.adjointSol_eq_toEuclideanCLM]
  refine (hasDerivAt_toEuclideanCLM_apply (hasDerivAt_transpose_mat (o.hasDerivAt_fundMatInv t))
    (hasDerivAt_const t o.w)).congr_deriv ?_
  dsimp only
  rw [map_zero, add_zero, Matrix.transpose_neg, Matrix.transpose_mul, map_neg, map_mul,
    neg_apply, mul_apply_eq_comp]

/-- `C¹` regularity of `o.adjointSol`. -/
theorem contDiff_adjointSol : ContDiff ℝ 1 o.adjointSol := by
  have hM : ContDiff ℝ 1 (fun t ↦ toEuclideanCLE' n (transposeCLE' n (o.fundMatInv t))) :=
    ((toEuclideanCLE' n).contDiff.comp
      ((transposeCLE' n).contDiff.comp o.contDiff_fundMatInv)).of_le (by norm_num)
  rw [show o.adjointSol = fun t ↦ toEuclideanCLE' n (transposeCLE' n (o.fundMatInv t)) o.w from
    funext o.adjointSol_eq_toEuclideanCLM]
  exact hM.clm_apply contDiff_const

/-- Unit periodicity of `o.adjointSol`. -/
theorem adjointSol_periodic : Function.Periodic o.adjointSol 1 := fun t ↦ by
  have hX1i : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv 1)ᵀ o.w = o.w := by
    calc
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv 1)ᵀ o.w
          = Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv 1)ᵀ
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat 1)ᵀ o.w) := by rw [o.monodromy_transpose_w]
      _ = o.w := by
          rw [← mul_apply_eq_comp, ← map_mul, ← Matrix.transpose_mul, o.fundMat_mul_inv,
            Matrix.transpose_one, map_one, one_apply_eq_self]
  rw [o.adjointSol_eq_toEuclideanCLM, o.fundMatInv_add_one, Matrix.transpose_mul, map_mul,
    mul_apply_eq_comp, hX1i, ← o.adjointSol_eq_toEuclideanCLM]

/-- Integral normalization $\int_0^1 \langle \lambda(t), f(\gamma(t))\rangle\,\mathrm{d}t = 1$. -/
theorem integral_inner_adjointSol_f :
    (∫ t in (0 : ℝ)..1, ⟪o.adjointSol t, o.f (o.γ t)⟫) = 1 := by simp

/-- Existence and uniqueness of the solution $\mu = \lambda$ to the periodic adjoint BVP. -/
theorem existsUnique_adjointBVP :
    ∃! μ : ℝ → EuclideanSpace ℝ (Fin n),
      (∀ t, HasDerivAt μ (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t)ᵀ (μ t))) t) ∧
        μ 0 = μ 1 ∧ (∫ t in (0 : ℝ)..1, ⟪μ t, o.f (o.γ t)⟫) = 1 := by
  refine ⟨o.adjointSol, ⟨o.hasDerivAt_adjointSol, by simpa using (o.adjointSol_periodic 0).symm,
    o.integral_inner_adjointSol_f⟩, ?_⟩
  rintro μ ⟨hμ_ode, hμ_per, hμ_int⟩
  have hg_deriv : ∀ t, HasDerivAt
      (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat s)ᵀ (μ s)) 0 t := fun t ↦
    (hasDerivAt_toEuclideanCLM_apply (hasDerivAt_transpose_mat (o.hasDerivAt_fundMat t))
      (hμ_ode t)).congr_deriv
      (by rw [Matrix.transpose_mul, map_mul, mul_apply_eq_comp, map_neg, add_neg_cancel])
  have hg_const : ∀ t, Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat t)ᵀ (μ t) = μ 0 := fun t ↦ by
    simpa using is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hμ_rep : ∀ t, μ t = Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv t)ᵀ (μ 0) := fun t ↦ by
    rw [← hg_const t, ← mul_apply_eq_comp, ← map_mul, ← Matrix.transpose_mul, o.fundMat_mul_inv,
      Matrix.transpose_one, map_one, one_apply_eq_self]
  have hinner_const : ∀ t, ⟪μ t, o.f (o.γ t)⟫ = ⟪μ 0, o.f (o.γ 0)⟫ := fun t ↦ by
    rw [hμ_rep t, inner_toEuclideanCLM_transpose, o.toEuclideanCLM_fundMatInv_f]
  have hnorm0 : ⟪μ 0, o.f (o.γ 0)⟫ = 1 := by
    simpa [hinner_const] using hμ_int
  have hnull0 : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0)ᵀ (μ 0) = 0 := by
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat 1)ᵀ (μ 0) = μ 0 := by
      simpa only [← hμ_per] using hg_const 1
    rw [o.gammaOp_zero, Matrix.transpose_sub, Matrix.transpose_one, map_sub, map_one, sub_apply,
      one_apply_eq_self, h1, sub_self]
  have hμ0 : μ 0 = o.w := by
    have hu := (o.existsUnique_leftNullvector_gammaOp 0).unique ⟨hnull0, hnorm0⟩
      ⟨o.gammaOp_transpose_adjointSol 0, o.inner_adjointSol_f 0⟩
    rwa [o.adjointSol_zero] at hu
  funext t; rw [hμ_rep t, hμ0, ← o.adjointSol_eq_toEuclideanCLM]

/-- Uniqueness of a `1`-periodic family of rank-$(n-1)$ projections satisfying variational
invariance $X(t) P(0) = P(t) X(t)$ and bijectivity of $\Gamma(0)$ on $\mathrm{Im}\,P(0)$. -/
theorem eq_proj_of_periodic_invariance_bijOn {P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hP_per : Function.Periodic P 1) (hP_idemp : ∀ t, P t * P t = P t)
    (hP_ker : Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℝ) (P 0)).toLinearMap) =
      1)
    (hP_inv : ∀ t, o.fundMat t * P 0 = P t * o.fundMat t)
    (hP_bij : Set.BijOn (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0))
      (LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) (P 0)).toLinearMap :
        Set (EuclideanSpace ℝ (Fin n)))
      (LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) (P 0)).toLinearMap :
        Set (EuclideanSpace ℝ (Fin n)))) :
    ∀ t, P t = o.proj t := by
  set L₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) (P 0)
  set Q₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) o.proj0
  have hcomm1 : o.gammaOp 0 * P 0 = P 0 * o.gammaOp 0 := by
    have h1 := hP_inv 1
    rw [show P 1 = P 0 by simpa using hP_per 0] at h1
    rw [o.gammaOp_zero, sub_mul, mul_sub, one_mul, mul_one, h1]
  have hP0_f : L₀ (o.f (o.γ 0)) = 0 := by
    have hΓP : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0) (L₀ (o.f (o.γ 0))) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (o.gammaOp 0) 0 := by
      rw [← mul_apply_eq_comp, ← map_mul, hcomm1, map_mul, mul_apply_eq_comp,
        o.toEuclideanCLM_gammaOp_f 0, map_zero, map_zero]
    exact hP_bij.injOn ⟨o.f (o.γ 0), rfl⟩ ⟨0, map_zero _⟩ hΓP
  have hker_Q₀ : LinearMap.ker Q₀.toLinearMap = Submodule.span ℝ {o.f (o.γ 0)} := by
    have h := o.ker_proj_eq_span 0; rwa [o.proj_zero] at h
  have hrange_Q₀ : LinearMap.range Q₀.toLinearMap = (Submodule.span ℝ {o.w})ᗮ := by
    have h := o.range_proj_eq_ortho 0; rwa [o.proj_zero, o.adjointSol_zero] at h
  have hker_eq : LinearMap.ker L₀.toLinearMap = LinearMap.ker Q₀.toLinearMap := by
    have hle : Submodule.span ℝ {o.f (o.γ 0)} ≤ LinearMap.ker L₀.toLinearMap := by
      rw [Submodule.span_singleton_le_iff_mem]; exact hP0_f
    have hspan := Submodule.eq_of_le_of_finrank_eq hle
      ((finrank_span_singleton o.hf_ne).trans hP_ker.symm)
    rw [← hspan, hker_Q₀]
  have hrange_le : LinearMap.range L₀.toLinearMap ≤ LinearMap.range Q₀.toLinearMap := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := hP_bij.surjOn hy
    rw [hrange_Q₀, Submodule.mem_orthogonal_singleton_iff_inner_right,
      ← inner_toEuclideanCLM_transpose, ← o.adjointSol_zero, o.gammaOp_transpose_adjointSol 0,
      inner_zero_left]
  have hrange_eq : LinearMap.range L₀.toLinearMap = LinearMap.range Q₀.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_eq hrange_le
    have hr1 := LinearMap.finrank_range_add_finrank_ker L₀.toLinearMap
    have hr2 := LinearMap.finrank_range_add_finrank_ker Q₀.toLinearMap
    rw [hker_eq] at hr1; omega
  have hP0_eq : P 0 = o.proj0 := eq_of_toEuclideanCLM fun x ↦ by
    change L₀ x = Q₀ x
    have hidL : L₀ (L₀ x) = L₀ x := by rw [← mul_apply_eq_comp, ← map_mul, hP_idemp 0]
    have hidQ : ∀ z, Q₀ (Q₀ z) = Q₀ z := fun z ↦ by
      rw [← mul_apply_eq_comp, ← map_mul, o.proj0_mul_self]
    have hdiff : x - L₀ x ∈ LinearMap.ker Q₀.toLinearMap := by
      rw [← hker_eq, LinearMap.mem_ker]; change L₀ (x - L₀ x) = 0; rw [map_sub, hidL, sub_self]
    have hQx : Q₀ x = Q₀ (L₀ x) := sub_eq_zero.mp (by rw [← map_sub]; exact hdiff)
    have hLx_mem : L₀ x ∈ LinearMap.range Q₀.toLinearMap := hrange_eq ▸ ⟨x, rfl⟩
    rcases hLx_mem with ⟨z, hz⟩
    change Q₀ z = L₀ x at hz
    rw [hQx, ← hz, hidQ z]
  intro t
  calc
    P t = (P t * o.fundMat t) * o.fundMatInv t := by rw [mul_assoc, o.fundMat_mul_inv, mul_one]
    _ = o.fundMat t * P 0 * o.fundMatInv t := by rw [← hP_inv t]
    _ = o.proj t := by rw [hP0_eq, ← o.proj_def]

/-- Containment of every generalized eigenspace $\ker((\Gamma(t) + I_n - \mu I_n)^k)$ for
$\mu \neq 1$ inside $\mathrm{Im}\,Q(t)$. -/
theorem ker_pow_gammaOp_add_one_sub_smul_le_range_proj (t : ℝ) {μ : ℝ} (hμ : μ ≠ 1) (k : ℕ) :
    LinearMap.ker
        (Matrix.toEuclideanCLM (𝕜 := ℝ) ((o.gammaOp t + 1 - μ • 1) ^ k)).toLinearMap ≤
      LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t)).toLinearMap := by
  set M : Matrix (Fin n) (Fin n) ℝ := o.gammaOp t + 1 - μ • 1
  have hMt : Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ (o.adjointSol t) = (1 - μ) • o.adjointSol t := by
    simp only [M, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, map_sub, map_add, map_smul, map_one, sub_apply, add_apply,
      smul_apply, one_apply_eq_self, o.gammaOp_transpose_adjointSol t, zero_add, sub_smul, one_smul]
  induction k with
  | zero =>
    intro v hv
    rw [pow_zero, map_one, LinearMap.mem_ker] at hv
    change (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) v = 0 at hv
    rw [one_apply_eq_self] at hv; rw [hv]; exact Submodule.zero_mem _
  | succ m ih =>
    intro v hv
    rw [LinearMap.mem_ker, pow_succ, map_mul] at hv
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (M ^ m) (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) = 0 at hv
    have hu : Matrix.toEuclideanCLM (𝕜 := ℝ) M v ∈
        LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t)).toLinearMap := ih hv
    rw [o.range_proj_eq_ortho t, Submodule.mem_orthogonal_singleton_iff_inner_right] at hu ⊢
    rw [← inner_toEuclideanCLM_transpose, hMt, inner_smul_left, RCLike.conj_to_real] at hu
    exact (mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr hμ.symm)

/-- Elementwise form: for $\mu \neq 1$, every vector in
$\ker((\Gamma(t) + I_n - \mu I_n)^k)$ lies in $\mathrm{Im}\,Q(t)$ (including all stable $|\mu| < 1$
and unstable $|\mu| > 1$ generalized eigenspaces). -/
theorem mem_range_proj_of_mem_ker_pow {t μ : ℝ} (hμ : μ ≠ 1) {k : ℕ}
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ LinearMap.ker
      (Matrix.toEuclideanCLM (𝕜 := ℝ) ((o.gammaOp t + 1 - μ • 1) ^ k)).toLinearMap) :
    v ∈ LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t)).toLinearMap :=
  o.ker_pow_gammaOp_add_one_sub_smul_le_range_proj t hμ k hv

/-- Containment of every complexified generalized eigenspace
$\ker((\Gamma_{\mathbb{C}}(t) + I_n - \mu I_n)^k)$ for $\mu \in \mathbb{C} \setminus \{1\}$
(including complex-conjugate stable $|\mu| < 1$ and unstable $|\mu| > 1$ Floquet multipliers)
inside $\mathrm{Im}\,Q_{\mathbb{C}}(t)$. -/
theorem ker_pow_complex_gammaOp_le_range_proj (t : ℝ) {μ : ℂ}
    (hμ : μ ≠ 1) (k : ℕ) :
    LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℂ)
        (((o.gammaOp t).map Complex.ofReal + 1 - μ • 1) ^ k)).toLinearMap ≤
      LinearMap.range
        (Matrix.toEuclideanCLM (𝕜 := ℂ) ((o.proj t).map Complex.ofReal)).toLinearMap := by
  set M : Matrix (Fin n) (Fin n) ℂ := (o.gammaOp t).map Complex.ofReal + 1 - μ • 1
  set lamC : Fin n → ℂ := fun i ↦ ((o.adjointSol t).ofLp i : ℂ)
  have hlamG : lamC ᵥ* (o.gammaOp t).map Complex.ofReal = 0 := by
    have hr : (o.adjointSol t).ofLp ᵥ* o.gammaOp t = 0 := by
      rw [← Matrix.mulVec_transpose]
      exact congrArg WithLp.ofLp (o.gammaOp_transpose_adjointSol t)
    ext j; have hj := congrFun hr j
    simp only [lamC, Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at hj ⊢
    exact_mod_cast hj
  have hlamM : lamC ᵥ* M = (1 - μ) • lamC := by
    ext j; have hj := congrFun hlamG j
    simp only [M, Matrix.vecMul_sub, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, hj, zero_add, sub_smul, one_smul]
  have horth : ∀ (m : ℕ) (z : Fin n → ℂ), (M ^ m) *ᵥ z = 0 → lamC ⬝ᵥ z = 0 := fun m ↦ by
    induction m with
    | zero => intro z hz; rw [pow_zero, Matrix.one_mulVec] at hz; rw [hz, dotProduct_zero]
    | succ m ih =>
      intro z hz; rw [pow_succ, ← Matrix.mulVec_mulVec] at hz
      have hm := ih (M *ᵥ z) hz
      rw [Matrix.dotProduct_mulVec, hlamM, smul_dotProduct, smul_eq_mul] at hm
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hμ.symm)
  intro v hv
  have hv_mul : (M ^ k) *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp hv
  have hdot_eq : (∑ j : Fin n, ((o.adjointSol t).ofLp j : ℂ) * v.ofLp j) = 0 :=
    horth k v.ofLp hv_mul
  refine ⟨v, WithLp.ofLp_injective 2 ?_⟩
  change (o.proj t).map Complex.ofReal *ᵥ v.ofLp = v.ofLp
  have hprojC : (o.proj t).map Complex.ofReal =
      1 - (Matrix.vecMulVec (o.f (o.γ t)).ofLp (o.adjointSol t).ofLp).map Complex.ofReal := by
    rw [o.proj_eq_sub_outer t]; ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hprojC, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_self]; ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.vecMulVec_apply,
    Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum, hdot_eq, mul_zero, Pi.zero_apply]

/-! ### Part 6: Local Phase-Transversal Decomposition & Differential Projection -/

/-- Local $C^1$ phase-transversal decomposition near $\gamma(t_0)$ via the implicit function
theorem. -/
theorem exists_local_phase_decomposition (t₀ : ℝ) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (V : Set ℝ) (τ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U ∧ o.γ t₀ ∈ U ∧ IsOpen V ∧ t₀ ∈ V ∧ ContDiffOn ℝ 1 τ U ∧ τ (o.γ t₀) = t₀ ∧
        ∀ x ∈ U, τ x ∈ V ∧ ⟪o.adjointSol (τ x), x - o.γ (τ x)⟫ = 0 ∧
          Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj (τ x)) (x - o.γ (τ x)) = x - o.γ (τ x) ∧
          ∀ s ∈ V, ⟪o.adjointSol s, x - o.γ s⟫ = 0 ↔ s = τ x := by
  let H : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ ⟪o.adjointSol p.2, p.1 - o.γ p.2⟫
  have hH : ContDiff ℝ 1 H := ContDiff.inner ℝ
    (o.contDiff_adjointSol.comp contDiff_snd) (contDiff_fst.sub (o.contDiff_γ.comp contDiff_snd))
  have hHu : H (o.γ t₀, t₀) = 0 := by simp [H]
  let L₂ : ℝ →L[ℝ] ℝ :=
    fderiv ℝ H (o.γ t₀, t₀) ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have hL₂_one : L₂ 1 = -o.T := by
    have hp : HasDerivAt (fun s ↦ (o.γ t₀, s)) (0, 1) t₀ :=
      ((hasFDerivAt_const (o.γ t₀) t₀).prodMk (hasFDerivAt_id t₀)).hasDerivAt
    have hg₁ := (hH.differentiable one_ne_zero (o.γ t₀, t₀)).hasFDerivAt.comp_hasDerivAt t₀ hp
    have hsub := ((hasDerivAt_const t₀ (o.γ t₀)).sub (o.hγ_ode t₀)).congr_deriv
      (zero_sub (o.T • o.f (o.γ t₀)))
    have hg₂ : HasDerivAt (fun s ↦ H (o.γ t₀, s)) (-o.T) t₀ :=
      (HasDerivAt.inner ℝ (o.hasDerivAt_adjointSol t₀) hsub).congr_deriv
        (by simp [sub_self, inner_neg_right, inner_smul_right, o.inner_adjointSol_f t₀])
    exact hg₁.unique hg₂
  have hi : L₂.IsInvertible := by
    let e : ℝ ≃L[ℝ] ℝ :=
      Units.mk0 (-o.T) (neg_ne_zero.mpr o.hT.ne') • ContinuousLinearEquiv.refl ℝ ℝ
    refine ⟨e, ContinuousLinearMap.ext fun c ↦ ?_⟩
    calc (e : ℝ →L[ℝ] ℝ) c = (-o.T) * c := by simp [e]
      _ = c • L₂ 1 := by rw [hL₂_one, smul_eq_mul]; ring
      _ = L₂ c := by rw [← map_smul, smul_eq_mul, mul_one]
  obtain ⟨U, V, τ, hU, hγU, hV, ht₀V, hτ_diff, hτ_self, hU_spec⟩ :=
    exists_isOpen_contDiffOn_implicit_eq hH hHu hi
  refine ⟨U, V, τ, hU, hγU, hV, ht₀V, hτ_diff, hτ_self, fun x hx ↦ ?_⟩
  obtain ⟨hxV, horth, huniq⟩ := hU_spec x hx
  exact ⟨hxV, horth, (o.toEuclideanCLM_proj_eq_self_iff (τ x) _).mpr horth, huniq⟩

/-- Commutator differential equation $\dot{Q}(t) = A(t) Q(t) - Q(t) A(t)$ for `o.proj`. -/
theorem hasDerivAt_proj (t : ℝ) :
    HasDerivAt o.proj (o.varCoeff t * o.proj t - o.proj t * o.varCoeff t) t := by
  have hd : HasDerivAt (fun s ↦ (o.fundMat s * o.proj0) * o.fundMatInv s)
      (o.varCoeff t * o.proj t - o.proj t * o.varCoeff t) t :=
    (((o.hasDerivAt_fundMat t).mul_const o.proj0).mul (o.hasDerivAt_fundMatInv t)).congr_deriv
      (by simp only [o.proj_def, mul_neg, sub_eq_add_neg, mul_assoc])
  rwa [← funext o.proj_def] at hd

/-- Action of $\dot{Q}(t)$ on a transversal vector $x_{\mathrm{tr}} \in \{\lambda(t)\}^{\perp}$:
$\dot{Q}(t) x_{\mathrm{tr}} = (I_n - Q(t)) A(t) x_{\mathrm{tr}}$. -/
theorem hasDerivAt_proj_apply_transversal {t : ℝ} {x_tr : EuclideanSpace ℝ (Fin n)}
    (horth : ⟪o.adjointSol t, x_tr⟫ = 0) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff t * o.proj t - o.proj t * o.varCoeff t) x_tr =
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - o.proj t) * o.varCoeff t) x_tr := by
  have hfix := (o.toEuclideanCLM_proj_eq_self_iff t x_tr).mpr horth
  rw [map_sub, map_mul, map_mul, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hfix, sub_mul,
    one_mul, map_sub, map_mul, sub_apply, mul_apply_eq_comp]

/-- Exact transversal differential projection identity along a curve $x(s)$ with phase curve
$\tau_s(s)$ satisfying $\langle \lambda(\tau_s(s)), x(s) - \gamma(\tau_s(s))\rangle = 0$ near
$s_0$. -/
theorem hasDerivAt_transversal_and_proj_eq {x : ℝ → EuclideanSpace ℝ (Fin n)} {τ_s : ℝ → ℝ}
    {dx : EuclideanSpace ℝ (Fin n)} {dτ s₀ : ℝ}
    (hx : HasDerivAt x dx s₀) (hτ : HasDerivAt τ_s dτ s₀)
    (horth : ∀ᶠ s in 𝓝 s₀, ⟪o.adjointSol (τ_s s), x s - o.γ (τ_s s)⟫ = 0) :
    HasDerivAt (fun s ↦ x s - o.γ (τ_s s)) (dx - (dτ * o.T) • o.f (o.γ (τ_s s₀))) s₀ ∧
      (dx - (dτ * o.T) • o.f (o.γ (τ_s s₀))) -
          dτ • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff (τ_s s₀)) (x s₀ - o.γ (τ_s s₀)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj (τ_s s₀))
          (dx - dτ • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff (τ_s s₀))
            (x s₀ - o.γ (τ_s s₀))) := by
  set t₀ := τ_s s₀
  set x_tr : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x s - o.γ (τ_s s)
  set dx_tr : EuclideanSpace ℝ (Fin n) := dx - (dτ * o.T) • o.f (o.γ t₀)
  have hγτ : HasDerivAt (fun s ↦ o.γ (τ_s s)) ((dτ * o.T) • o.f (o.γ t₀)) s₀ :=
    ((o.hγ_ode t₀).scomp s₀ hτ).congr_deriv (smul_smul dτ o.T (o.f (o.γ t₀)))
  have hx_tr : HasDerivAt x_tr dx_tr s₀ := hx.sub hγτ
  refine ⟨hx_tr, ?_⟩
  have horth₀ : ⟪o.adjointSol t₀, x_tr s₀⟫ = 0 := horth.self_of_nhds
  have hev_fix : (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj (τ_s s)) (x_tr s)) =ᶠ[𝓝 s₀]
      x_tr := horth.mono fun s hs ↦ (o.toEuclideanCLM_proj_eq_self_iff (τ_s s) (x_tr s)).mpr hs
  have hQτ : HasDerivAt (fun s ↦ o.proj (τ_s s))
      (dτ • (o.varCoeff t₀ * o.proj t₀ - o.proj t₀ * o.varCoeff t₀)) s₀ :=
    (o.hasDerivAt_proj t₀).scomp s₀ hτ
  have hlhs := hasDerivAt_toEuclideanCLM_apply hQτ hx_tr
  have hEq := (hlhs.congr_of_eventuallyEq hev_fix.symm).unique hx_tr
  rw [map_smul, smul_apply, o.hasDerivAt_proj_apply_transversal horth₀] at hEq
  have hQ_dxtr : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t₀) dx_tr =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj t₀) dx := by
    simp [dx_tr, map_sub, map_smul, o.proj_apply_f t₀]
  rw [hQ_dxtr, sub_mul, one_mul, map_sub (Matrix.toEuclideanCLM (𝕜 := ℝ)), sub_apply, map_mul,
    mul_apply_eq_comp, smul_sub] at hEq
  rw [← hEq]; simp only [x_tr, t₀, map_sub, map_smul]; abel

end HyperbolicPeriodicOrbit

end Papers.arxiv_2404_13429
