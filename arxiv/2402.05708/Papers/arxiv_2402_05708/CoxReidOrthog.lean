module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.FisherInfo

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Cox–Reid Interest-Respecting Orthogonalization PDE

This module formalizes interest-respecting reparametrizations `(ψ, lam) ↦ (ψ, φ_nuis ψ lam)`
and the Cox–Reid orthogonalization partial differential equation from Battey and Reid
(`arXiv:2402.05708`, §1.2, `main.tex:244-258`).

## Main declarations

- `reparamLogLik`, `reparamNuisDerivPsi`, `reparamNuisJac`, `reparamJacobian`: reparametrized
  log-likelihood and block-lower-triangular Jacobian `Dφ`.
- `fisherInfoPsiLam_reparamLogLik_eq`: congruence transformation
  `fisherInfoPsiLam ν (reparamLogLik ℓ_phi φ_nuis) ψ lam = (Dφᵀ * i^{(φ)} * Dφ).toBlocks₁₂`
  under `C²` regularity and vanishing nuisance score expectation.
- `coxReid_orthogonalization_iff`, `coxReid_orthogonalization_scalar_psi`: equivalence between
  local `m`-orthogonality of `reparamLogLik`, vanishing of the transformed `(ψ, λ)` block, the
  coordinate PDE system `∑ a, i_ll a b * ∂φ^a/∂ψ_j + i_pl j b = 0`, and
  `reparamNuisDerivPsi = -(i_ll⁻¹ * i_plᵀ)`.

## Source correspondence

- `main.tex:244-258`: `reparamLogLik`, `reparamNuisDerivPsi`, `reparamNuisJac`,
  `reparamJacobian`, `fisherInfoPsiLam_reparamLogLik_eq`, `coxReid_orthogonalization_iff`,
  `coxReid_orthogonalization_scalar_psi`.
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory Set Filter
open scoped Topology Matrix

public section

private lemma clm_eq_zero_of_apply_single {p : Type*} [Finite p] [DecidableEq p]
    {g : EuclideanSpace ℝ p →L[ℝ] ℝ} (hg : ∀ j : p, g (EuclideanSpace.single j 1) = 0) :
    g = 0 := by
  have := Fintype.ofFinite p
  apply ContinuousLinearMap.coe_inj.mp
  apply (EuclideanSpace.basisFun p ℝ).toBasis.ext
  intro j
  simp [EuclideanSpace.basisFun_apply, hg j]

private lemma bilinear_clm_eq_zero_of_apply_single {p q : Type*} [Finite p] [DecidableEq p]
    [Finite q] [DecidableEq q] {T : EuclideanSpace ℝ q →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ)}
    (hT : ∀ (k : q) (j : p),
      T (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) = 0) :
    T = 0 := by
  have := Fintype.ofFinite q
  apply ContinuousLinearMap.coe_inj.mp
  apply (EuclideanSpace.basisFun q ℝ).toBasis.ext
  intro k
  simpa [EuclideanSpace.basisFun_apply] using
    clm_eq_zero_of_apply_single fun j ↦ hT k j

private noncomputable def coordCLM {ι : Type*} (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ i

private lemma coordCLM_apply {ι : Type*} (i : ι) (v : EuclideanSpace ℝ ι) :
    coordCLM i v = v i := rfl

private lemma integrable_clm_of_apply_single {p q 𝒴 : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [MeasurableSpace 𝒴] {μ : Measure 𝒴}
    {T : 𝒴 → EuclideanSpace ℝ q →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ)}
    (hcomp : ∀ k j, Integrable (fun y ↦ T y (EuclideanSpace.single k 1)
      (EuclideanSpace.single j 1)) μ) :
    Integrable T μ := by
  let B : q → p → (EuclideanSpace ℝ q →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ)) := fun k j ↦
    (coordCLM k).smulRight (coordCLM j)
  have hdecomp : ∀ y : 𝒴, T y = ∑ k : q, ∑ j : p,
      (T y (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) • B k j := by
    intro y
    rw [← sub_eq_zero]
    apply bilinear_clm_eq_zero_of_apply_single
    intro k' j'
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    have hB : ∀ k j, B k j (EuclideanSpace.single k' (1 : ℝ)) (EuclideanSpace.single j' (1 : ℝ)) =
        (if k = k' then (1 : ℝ) else 0) * (if j = j' then 1 else 0) := fun k j ↦ by
      dsimp only [B]
      rw [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, coordCLM_apply,
        coordCLM_apply]
      simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]
    simp [hB, sub_self]
  rw [show T = fun y ↦ ∑ k : q, ∑ j : p,
      (T y (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) • B k j from
    funext hdecomp]
  exact integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (hcomp k j).smul_const (B k j)

private noncomputable def clmPairPrecomp {E₁ E₂ E : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E₁ →L[ℝ] E) (B : E₂ →L[ℝ] E) :
    (E →L[ℝ] (E →L[ℝ] ℝ)) →L[ℝ] (E₂ →L[ℝ] (E₁ →L[ℝ] ℝ)) :=
  ((ContinuousLinearMap.compL ℝ E₂ E (E₁ →L[ℝ] ℝ)).flip B).comp
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E₁ →L[ℝ] ℝ)
      ((ContinuousLinearMap.compL ℝ E₁ E ℝ).flip A))

private lemma clmPairPrecomp_apply {E₁ E₂ E : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E₁ →L[ℝ] E) (B : E₂ →L[ℝ] E)
    (T : E →L[ℝ] (E →L[ℝ] ℝ)) (v : E₂) (w : E₁) :
    clmPairPrecomp A B T v w = T (B v) (A w) := rfl

private lemma sndFDeriv_slice_same {E₁ E : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {c₀ : E} {a : E₁ →L[ℝ] E} {u₀ : E₁}
    (hf : ContDiffAt ℝ 2 f (c₀ + a u₀)) (v w : E₁) :
    fderiv ℝ (fun u' ↦ fderiv ℝ (fun u'' ↦ f (c₀ + a u'')) u') u₀ v w =
      fderiv ℝ (fderiv ℝ f) (c₀ + a u₀) (a v) (a w) := by
  let pre : (E →L[ℝ] ℝ) →L[ℝ] (E₁ →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E₁ E ℝ).flip a
  have haff : ∀ u : E₁, HasFDerivAt (fun u' ↦ c₀ + a u') a u := fun u ↦
    a.hasFDerivAt.const_add c₀
  have hev_cont : ∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ 2 f (c₀ + a u) :=
    (continuous_const.add a.continuous).continuousAt.eventually (hf.eventually (by norm_num))
  have hev_fd : (fun u' ↦ fderiv ℝ (fun u'' ↦ f (c₀ + a u'')) u') =ᶠ[𝓝 u₀]
      fun u' ↦ pre (fderiv ℝ f (c₀ + a u')) := by
    filter_upwards [hev_cont] with u' hu'
    exact ((hu'.differentiableAt (by norm_num)).hasFDerivAt.comp u' (haff u')).fderiv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) (c₀ + a u₀) :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun u' ↦ pre (fderiv ℝ f (c₀ + a u')))
      (pre.comp ((fderiv ℝ (fderiv ℝ f) (c₀ + a u₀)).comp a)) u₀ :=
    pre.hasFDerivAt.comp u₀ (hfd_diff.hasFDerivAt.comp u₀ (haff u₀))
  rw [hev_fd.fderiv_eq, hcomp.fderiv]; rfl

private lemma sndFDeriv_slice_cross {E₁ E₂ E : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {c₀ : E} {a₁ : E₁ →L[ℝ] E} {a₂ : E₂ →L[ℝ] E}
    {u₀ : E₁} {v₀ : E₂} (hf : ContDiffAt ℝ 2 f (c₀ + a₁ u₀ + a₂ v₀)) :
    fderiv ℝ (fun v' ↦ fderiv ℝ (fun u' ↦ f (c₀ + a₁ u' + a₂ v')) u₀) v₀ =
      clmPairPrecomp a₁ a₂ (fderiv ℝ (fderiv ℝ f) (c₀ + a₁ u₀ + a₂ v₀)) := by
  let pre : (E →L[ℝ] ℝ) →L[ℝ] (E₁ →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E₁ E ℝ).flip a₁
  have hcont : Continuous fun v' : E₂ ↦ c₀ + a₁ u₀ + a₂ v' :=
    continuous_const.add a₂.continuous
  have hev_cont : ∀ᶠ v' in 𝓝 v₀, ContDiffAt ℝ 2 f (c₀ + a₁ u₀ + a₂ v') :=
    hcont.continuousAt.eventually (hf.eventually (by norm_num))
  have haff₁ : ∀ v' : E₂, HasFDerivAt (fun u' ↦ c₀ + a₁ u' + a₂ v') a₁ u₀ := fun v' ↦
    (a₁.hasFDerivAt.const_add c₀).add_const (a₂ v')
  have hev_fd : (fun v' ↦ fderiv ℝ (fun u' ↦ f (c₀ + a₁ u' + a₂ v')) u₀) =ᶠ[𝓝 v₀]
      fun v' ↦ pre (fderiv ℝ f (c₀ + a₁ u₀ + a₂ v')) := by
    filter_upwards [hev_cont] with v' hv'
    exact ((hv'.differentiableAt (by norm_num)).hasFDerivAt.comp u₀ (haff₁ v')).fderiv
  have haff₂ : HasFDerivAt (fun v' ↦ c₀ + a₁ u₀ + a₂ v') a₂ v₀ :=
    a₂.hasFDerivAt.const_add (c₀ + a₁ u₀)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) (c₀ + a₁ u₀ + a₂ v₀) :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun v' ↦ pre (fderiv ℝ f (c₀ + a₁ u₀ + a₂ v')))
      (pre.comp ((fderiv ℝ (fderiv ℝ f) (c₀ + a₁ u₀ + a₂ v₀)).comp a₂)) v₀ :=
    pre.hasFDerivAt.comp v₀ (hfd_diff.hasFDerivAt.comp v₀ haff₂)
  rw [hev_fd.fderiv_eq, hcomp.fderiv]
  ext v w; rfl

private noncomputable def sumInlCLM {p q : Type*} [Fintype p] [Fintype q] :
    EuclideanSpace ℝ p →L[ℝ] EuclideanSpace ℝ (p ⊕ q) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ p) (EuclideanSpace ℝ q))

private noncomputable def sumInrCLM {p q : Type*} [Fintype p] [Fintype q] :
    EuclideanSpace ℝ q →L[ℝ] EuclideanSpace ℝ (p ⊕ q) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ p) (EuclideanSpace ℝ q))

private lemma sumEquivProd_symm_eq_add {p q : Type*} [Fintype p] [Fintype q]
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)).symm (ψ, lam) =
      sumInlCLM ψ + sumInrCLM lam := by
  simp only [sumInlCLM, sumInrCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private lemma sumPair_eval {p q : Type*} [Fintype p] [Fintype q] {α : Type*}
    (f : EuclideanSpace ℝ p → EuclideanSpace ℝ q → α)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    f (EuclideanSpace.sumEquivProd (sumInlCLM ψ + sumInrCLM lam)).1
      (EuclideanSpace.sumEquivProd (sumInlCLM ψ + sumInrCLM lam)).2 = f ψ lam := by
  rw [← sumEquivProd_symm_eq_add, ContinuousLinearEquiv.apply_symm_apply]

private lemma sumInlCLM_single {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (j : p) :
    (sumInlCLM (p := p) (q := q)) (EuclideanSpace.single j 1) =
      EuclideanSpace.single (Sum.inl j) 1 := by
  ext a
  rcases a with j' | k' <;>
    simp [sumInlCLM, EuclideanSpace.sumEquivProd, EuclideanSpace.single, PiLp.single_apply]

private lemma sumInrCLM_single {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (k : q) :
    (sumInrCLM (p := p) (q := q)) (EuclideanSpace.single k 1) =
      EuclideanSpace.single (Sum.inr k) 1 := by
  ext a
  rcases a with j' | k' <;>
    simp [sumInrCLM, EuclideanSpace.sumEquivProd, EuclideanSpace.single, PiLp.single_apply]

private lemma euclideanSpace_eq_sum_single {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (w : EuclideanSpace ℝ ι') :
    w = ∑ a : ι', w a • EuclideanSpace.single a (1 : ℝ) := by
  ext b
  simp [EuclideanSpace.single, Pi.single_apply]

section CoxReidReparam

variable {p q 𝒴 : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [MeasurableSpace 𝒴]

/-- Interest-respecting reparametrization of a log-likelihood `ℓ_phi` along
`(ψ, lam) ↦ (ψ, φ_nuis ψ lam)`. -/
noncomputable def reparamLogLik
    (ℓ_phi : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (φ_nuis : EuclideanSpace ℝ p → EuclideanSpace ℝ q → EuclideanSpace ℝ q) :
    EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ :=
  fun ψ lam y ↦ ℓ_phi ψ (φ_nuis ψ lam) y

omit [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [MeasurableSpace 𝒴] in
/-- Definition lemma for `reparamLogLik`. -/
theorem reparamLogLik_def
    (ℓ_phi : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (φ_nuis : EuclideanSpace ℝ p → EuclideanSpace ℝ q → EuclideanSpace ℝ q) :
    reparamLogLik ℓ_phi φ_nuis = fun ψ lam y ↦ ℓ_phi ψ (φ_nuis ψ lam) y := by rfl

omit [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [MeasurableSpace 𝒴] in
/-- Evaluation lemma for `reparamLogLik`. -/
@[simp]
theorem reparamLogLik_apply
    (ℓ_phi : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (φ_nuis : EuclideanSpace ℝ p → EuclideanSpace ℝ q → EuclideanSpace ℝ q)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : 𝒴) :
    reparamLogLik ℓ_phi φ_nuis ψ lam y = ℓ_phi ψ (φ_nuis ψ lam) y := by rfl

/-- Nuisance-by-interest Jacobian block `∂φ_nuis / ∂ψ` with `(a, j)` entry
`fderiv ℝ (fun ψ' ↦ φ_nuis ψ' lam) ψ (EuclideanSpace.single j 1) a`. -/
noncomputable def reparamNuisDerivPsi
    (φ_nuis : EuclideanSpace ℝ p → EuclideanSpace ℝ q → EuclideanSpace ℝ q)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) : Matrix q p ℝ :=
  Matrix.of fun a j ↦ fderiv ℝ (fun ψ' ↦ φ_nuis ψ' lam) ψ (EuclideanSpace.single j 1) a

omit [Fintype p] [Fintype q] [DecidableEq q] in
/-- Definition lemma for `reparamNuisDerivPsi`. -/
theorem reparamNuisDerivPsi_def
    (φ_nuis : EuclideanSpace ℝ p → EuclideanSpace ℝ q → EuclideanSpace ℝ q)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    reparamNuisDerivPsi φ_nuis ψ lam =
      Matrix.of fun a j ↦
        fderiv ℝ (fun ψ' ↦ φ_nuis ψ' lam) ψ (EuclideanSpace.single j 1) a := by rfl

omit [Fintype p] [Fintype q] [DecidableEq q] in
/-- Entrywise evaluation lemma for `reparamNuisDerivPsi`. -/
@[simp]
theorem reparamNuisDerivPsi_apply
    (φ_nuis : EuclideanSpace ℝ p → EuclideanSpace ℝ q → EuclideanSpace ℝ q)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (a : q) (j : p) :
    reparamNuisDerivPsi φ_nuis ψ lam a j =
      fderiv ℝ (fun ψ' ↦ φ_nuis ψ' lam) ψ (EuclideanSpace.single j 1) a := by rfl

/-- Nuisance-by-nuisance Jacobian block `∂φ_nuis / ∂lam` with `(a, k)` entry
`fderiv ℝ (fun lam' ↦ φ_nuis ψ lam') lam (EuclideanSpace.single k 1) a`. -/
noncomputable def reparamNuisJac
    (φ_nuis : EuclideanSpace ℝ p → EuclideanSpace ℝ q → EuclideanSpace ℝ q)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) : Matrix q q ℝ :=
  Matrix.of fun a k ↦ fderiv ℝ (fun lam' ↦ φ_nuis ψ lam') lam (EuclideanSpace.single k 1) a

omit [Fintype p] [DecidableEq p] [Fintype q] in
/-- Definition lemma for `reparamNuisJac`. -/
theorem reparamNuisJac_def
    (φ_nuis : EuclideanSpace ℝ p → EuclideanSpace ℝ q → EuclideanSpace ℝ q)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    reparamNuisJac φ_nuis ψ lam =
      Matrix.of fun a k ↦
        fderiv ℝ (fun lam' ↦ φ_nuis ψ lam') lam (EuclideanSpace.single k 1) a := by rfl

omit [Fintype p] [DecidableEq p] [Fintype q] in
/-- Entrywise evaluation lemma for `reparamNuisJac`. -/
@[simp]
theorem reparamNuisJac_apply
    (φ_nuis : EuclideanSpace ℝ p → EuclideanSpace ℝ q → EuclideanSpace ℝ q)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (a k : q) :
    reparamNuisJac φ_nuis ψ lam a k =
      fderiv ℝ (fun lam' ↦ φ_nuis ψ lam') lam (EuclideanSpace.single k 1) a := by rfl

/-- Block-lower-triangular Jacobian matrix `Dφ` of the interest-respecting reparametrization
`(ψ, lam) ↦ (ψ, φ_nuis ψ lam)`. -/
noncomputable def reparamJacobian
    (φ_nuis : EuclideanSpace ℝ p → EuclideanSpace ℝ q → EuclideanSpace ℝ q)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  Matrix.fromBlocks (1 : Matrix p p ℝ) 0 (reparamNuisDerivPsi φ_nuis ψ lam)
    (reparamNuisJac φ_nuis ψ lam)

omit [Fintype p] [Fintype q] in
/-- Definition lemma for `reparamJacobian`. -/
theorem reparamJacobian_def
    (φ_nuis : EuclideanSpace ℝ p → EuclideanSpace ℝ q → EuclideanSpace ℝ q)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    reparamJacobian φ_nuis ψ lam =
      Matrix.fromBlocks (1 : Matrix p p ℝ) 0 (reparamNuisDerivPsi φ_nuis ψ lam)
        (reparamNuisJac φ_nuis ψ lam) := by rfl

/-- **Congruence transformation of `(ψ, λ)` Fisher information under interest-respecting
reparametrization (`main.tex:250-258`)**: when `φ_nuis` and `ℓ_phi` are `C²` and the nuisance
score expectation `expectedScoreLambda ν ℓ_phi ψ (φ_nuis ψ lam)` vanishes, the cross-information
in the `(ψ, lam)` parametrization equals `(Dφᵀ * fisherInfoMatrix ν ℓ_phi ψ η * Dφ).toBlocks₁₂`. -/
theorem fisherInfoPsiLam_reparamLogLik_eq {ν : Measure 𝒴}
    (ℓ_phi : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (φ_nuis : EuclideanSpace ℝ p → EuclideanSpace ℝ q → EuclideanSpace ℝ q)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q)
    (hφ_c2 : ContDiffAt ℝ 2 (fun θ : EuclideanSpace ℝ (p ⊕ q) ↦
      φ_nuis (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2)
      (EuclideanSpace.sumEquivProd.symm (ψ, lam)))
    (hℓ_c2 : ∀ᵐ y ∂ν, ContDiffAt ℝ 2 (fun θ : EuclideanSpace ℝ (p ⊕ q) ↦
      ℓ_phi (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y)
      (EuclideanSpace.sumEquivProd.symm (ψ, φ_nuis ψ lam)))
    (hy_eta : Integrable
      (fun y ↦ fderiv ℝ (fun η' ↦ ℓ_phi ψ η' y) (φ_nuis ψ lam)) ν)
    (hy_pl : Integrable
      (fun y ↦ fderiv ℝ (fun η' ↦ fderiv ℝ (fun ψ' ↦ ℓ_phi ψ' η' y) ψ) (φ_nuis ψ lam)) ν)
    (hy_ll : Integrable
      (fun y ↦ fderiv ℝ (fun η' ↦ fderiv ℝ (fun η'' ↦ ℓ_phi ψ η'' y) η') (φ_nuis ψ lam)) ν)
    (hscore_eta : expectedScoreLambda ν ℓ_phi ψ (φ_nuis ψ lam) = 0) :
    let η := φ_nuis ψ lam
    let Dφ := reparamJacobian φ_nuis ψ lam
    fisherInfoPsiLam ν (reparamLogLik ℓ_phi φ_nuis) ψ lam =
      (Dφᵀ * fisherInfoMatrix ν ℓ_phi ψ η * Dφ).toBlocks₁₂ := by
  intro η Dφ
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)
  let θ₀ := e.symm (ψ, lam)
  let θ_eta := e.symm (ψ, η)
  let G : EuclideanSpace ℝ (p ⊕ q) → EuclideanSpace ℝ q := fun θ ↦ φ_nuis (e θ).1 (e θ).2
  let π₁ : EuclideanSpace ℝ (p ⊕ q) →L[ℝ] EuclideanSpace ℝ (p ⊕ q) :=
    (sumInlCLM (p := p) (q := q)).comp
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ p) (EuclideanSpace ℝ q)).comp
        e.toContinuousLinearMap)
  let Φ : EuclideanSpace ℝ (p ⊕ q) → EuclideanSpace ℝ (p ⊕ q) :=
    fun θ ↦ π₁ θ + sumInrCLM (G θ)
  let L_phi : 𝒴 → EuclideanSpace ℝ (p ⊕ q) → ℝ := fun y θ ↦ ℓ_phi (e θ).1 (e θ).2 y
  have hΦ_eq : ∀ θ, Φ θ = e.symm ((e θ).1, G θ) := fun θ ↦ by
    dsimp [Φ, π₁]; rw [sumEquivProd_symm_eq_add]
  have hΦ0 : Φ θ₀ = θ_eta := by simp [hΦ_eq, θ₀, θ_eta, G, η, e]
  have hΦ_c2 : ContDiffAt ℝ 2 Φ θ₀ := π₁.contDiff.contDiffAt.add
    ((sumInrCLM (p := p) (q := q)).contDiff.contDiffAt.comp θ₀ hφ_c2)
  have hΦ_fderiv : ∀ θ, DifferentiableAt ℝ G θ →
      fderiv ℝ Φ θ = π₁ + (sumInrCLM (p := p) (q := q)).comp (fderiv ℝ G θ) := fun θ hG ↦
    (π₁.hasFDerivAt.add ((sumInrCLM (p := p) (q := q)).hasFDerivAt.comp θ hG.hasFDerivAt)).fderiv
  have hG_diff_nhds : ∀ᶠ θ in 𝓝 θ₀, DifferentiableAt ℝ G θ :=
    (hφ_c2.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hΦ_fderiv_ev : fderiv ℝ Φ =ᶠ[𝓝 θ₀]
      fun θ ↦ π₁ + (sumInrCLM (p := p) (q := q)).comp (fderiv ℝ G θ) :=
    hG_diff_nhds.mono fun θ hG ↦ hΦ_fderiv θ hG
  have hG_fd_diff : DifferentiableAt ℝ (fderiv ℝ G) θ₀ :=
    (hφ_c2.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hΦ_snd : fderiv ℝ (fderiv ℝ Φ) θ₀ =
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (p ⊕ q)) (EuclideanSpace ℝ q)
        (EuclideanSpace ℝ (p ⊕ q)) (sumInrCLM (p := p) (q := q))).comp
        (fderiv ℝ (fderiv ℝ G) θ₀) := by
    rw [hΦ_fderiv_ev.fderiv_eq]
    exact (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (p ⊕ q)) (EuclideanSpace ℝ q)
      (EuclideanSpace ℝ (p ⊕ q)) (sumInrCLM (p := p) (q := q))).hasFDerivAt.comp θ₀
        hG_fd_diff.hasFDerivAt).const_add π₁).fderiv
  have hchain_ae : ∀ᵐ y ∂ν, ∀ (k : q) (j : p),
      fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ reparamLogLik ℓ_phi φ_nuis ψ' lam' y) ψ) lam
        (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
        (fderiv ℝ Φ θ₀ (sumInrCLM (EuclideanSpace.single k 1)))
        (fderiv ℝ Φ θ₀ (sumInlCLM (EuclideanSpace.single j 1))) +
      fderiv ℝ (fun η' ↦ ℓ_phi ψ η' y) η
        (fderiv ℝ (fderiv ℝ G) θ₀ (sumInrCLM (EuclideanSpace.single k 1))
          (sumInlCLM (EuclideanSpace.single j 1))) := by
    filter_upwards [hℓ_c2] with y hy
    intro k j
    have hy_eta : ContDiffAt ℝ 2 (L_phi y) θ_eta := hy
    have hy_phi : ContDiffAt ℝ 2 (L_phi y) (Φ θ₀) := by rw [hΦ0]; exact hy_eta
    have hy_ev : ∀ᶠ θ in 𝓝 θ₀, ContDiffAt ℝ 2 (L_phi y) (Φ θ) :=
      (hΦ_c2.continuousAt).eventually (hy_phi.eventually (by norm_num))
    have hΦ_ev : ∀ᶠ θ in 𝓝 θ₀, ContDiffAt ℝ 2 Φ θ := hΦ_c2.eventually (by norm_num)
    have hev_fd : fderiv ℝ ((L_phi y) ∘ Φ) =ᶠ[𝓝 θ₀]
        fun θ ↦ (fderiv ℝ (L_phi y) (Φ θ)).comp (fderiv ℝ Φ θ) := by
      filter_upwards [hy_ev, hΦ_ev] with θ hLθ hΦθ
      exact ((hLθ.differentiableAt (by norm_num)).hasFDerivAt.comp θ
        (hΦθ.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have hL_fd_diff : DifferentiableAt ℝ (fderiv ℝ (L_phi y)) θ_eta :=
      (hy_eta.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hL_fd' : HasFDerivAt (fderiv ℝ (L_phi y))
        (fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta) (Φ θ₀) := by
      rw [hΦ0]; exact hL_fd_diff.hasFDerivAt
    have hc : HasFDerivAt (fun θ ↦ fderiv ℝ (L_phi y) (Φ θ))
        ((fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta).comp (fderiv ℝ Φ θ₀)) θ₀ :=
      hL_fd'.comp θ₀ (hΦ_c2.differentiableAt (by norm_num)).hasFDerivAt
    have hd : HasFDerivAt (fun θ ↦ fderiv ℝ Φ θ) (fderiv ℝ (fderiv ℝ Φ) θ₀) θ₀ :=
      ((hΦ_c2.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp2 : fderiv ℝ (fderiv ℝ ((L_phi y) ∘ Φ)) θ₀ =
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (p ⊕ q)) (EuclideanSpace ℝ (p ⊕ q)) ℝ
          (fderiv ℝ (L_phi y) (Φ θ₀))).comp (fderiv ℝ (fderiv ℝ Φ) θ₀) +
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (p ⊕ q)) (EuclideanSpace ℝ (p ⊕ q)) ℝ).flip
          (fderiv ℝ Φ θ₀)).comp ((fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta).comp (fderiv ℝ Φ θ₀))) := by
      rw [hev_fd.fderiv_eq]
      exact (hc.clm_comp hd).fderiv
    have hcomp_c2 : ContDiffAt ℝ 2 ((L_phi y) ∘ Φ) (0 + sumInlCLM ψ + sumInrCLM lam) := by
      have h0 : 0 + sumInlCLM ψ + sumInrCLM lam = θ₀ := by
        rw [zero_add, ← sumEquivProd_symm_eq_add]
      rw [h0]
      exact hy_phi.comp θ₀ hΦ_c2
    have hfn_rep (lam' : EuclideanSpace ℝ q) :
        (fun ψ' ↦ ((L_phi y) ∘ Φ) (0 + sumInlCLM ψ' + sumInrCLM lam')) =
          fun ψ' ↦ reparamLogLik ℓ_phi φ_nuis ψ' lam' y :=
      funext fun ψ' ↦ by
        dsimp [Function.comp, L_phi, reparamLogLik]
        rw [zero_add, hΦ_eq, e.apply_symm_apply]
        have he_eval : e (sumInlCLM ψ' + sumInrCLM lam') = (ψ', lam') := by
          rw [← sumEquivProd_symm_eq_add, e.apply_symm_apply]
        dsimp only [G]
        rw [he_eval]
    have hslice := congrArg (fun T : EuclideanSpace ℝ q →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ) ↦
      T (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) (sndFDeriv_slice_cross hcomp_c2)
    simp_rw [hfn_rep] at hslice
    rw [clmPairPrecomp_apply, show 0 + sumInlCLM ψ + sumInrCLM lam = θ₀ by
      rw [zero_add, ← sumEquivProd_symm_eq_add], hcomp2] at hslice
    have heta_deriv : ∀ w : EuclideanSpace ℝ q,
        fderiv ℝ (L_phi y) (Φ θ₀) (sumInrCLM w) = fderiv ℝ (fun η' ↦ ℓ_phi ψ η' y) η w := by
      intro w
      have hpre : (fun η' ↦ ℓ_phi ψ η' y) = fun η' ↦ L_phi y (sumInlCLM ψ + sumInrCLM η') :=
        funext fun η' ↦ (sumPair_eval (fun a b ↦ ℓ_phi a b y) ψ η').symm
      have haff : HasFDerivAt (fun η' ↦ sumInlCLM ψ + sumInrCLM η') sumInrCLM η :=
        (sumInrCLM (p := p) (q := q)).hasFDerivAt.const_add (sumInlCLM ψ)
      have hy_diff : DifferentiableAt ℝ (L_phi y) (sumInlCLM ψ + sumInrCLM η) := by
        rw [← sumEquivProd_symm_eq_add]; exact hy_eta.differentiableAt (by norm_num)
      have hcomp_eta : HasFDerivAt (fun η' ↦ L_phi y (sumInlCLM ψ + sumInrCLM η'))
          ((fderiv ℝ (L_phi y) (sumInlCLM ψ + sumInrCLM η)).comp sumInrCLM) η := by
        simpa only [Function.comp_def] using hy_diff.hasFDerivAt.comp η haff
      rw [hpre, hcomp_eta.fderiv, hΦ0]
      change fderiv ℝ (L_phi y) θ_eta (sumInrCLM w) =
        fderiv ℝ (L_phi y) (sumInlCLM ψ + sumInrCLM η) (sumInrCLM w)
      rw [← sumEquivProd_symm_eq_add]
    rw [hslice]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, hΦ_snd]
    rw [add_comm, heta_deriv]
  have hDΦ_inl : ∀ j : p, fderiv ℝ Φ θ₀ (sumInlCLM (EuclideanSpace.single j 1)) =
      sumInlCLM (EuclideanSpace.single j 1) +
        ∑ a : q, reparamNuisDerivPsi φ_nuis ψ lam a j • sumInrCLM (EuclideanSpace.single a 1) := by
    intro j
    rw [hΦ_fderiv θ₀ (hφ_c2.differentiableAt (by norm_num))]
    have hπ : π₁ (sumInlCLM (EuclideanSpace.single j 1)) =
        sumInlCLM (EuclideanSpace.single j 1) := by
      change sumInlCLM (e (e.symm (EuclideanSpace.single j 1, 0))).1 = _
      rw [e.apply_symm_apply]
    have hG_psi : fderiv ℝ G θ₀ (sumInlCLM (EuclideanSpace.single j 1)) =
        fderiv ℝ (fun ψ' ↦ φ_nuis ψ' lam) ψ (EuclideanSpace.single j 1) := by
      have hpre : (fun ψ' ↦ φ_nuis ψ' lam) = fun ψ' ↦ G (sumInrCLM lam + sumInlCLM ψ') :=
        funext fun ψ' ↦ by
          rw [add_comm]; exact (sumPair_eval (fun a b ↦ φ_nuis a b) ψ' lam).symm
      have haff : HasFDerivAt (fun ψ' ↦ sumInrCLM lam + sumInlCLM ψ') sumInlCLM ψ :=
        (sumInlCLM (p := p) (q := q)).hasFDerivAt.const_add (sumInrCLM lam)
      have hG_diff : DifferentiableAt ℝ G (sumInrCLM lam + sumInlCLM ψ) := by
        rw [add_comm, ← sumEquivProd_symm_eq_add]; exact hφ_c2.differentiableAt (by norm_num)
      have hcomp_g : HasFDerivAt (fun ψ' ↦ G (sumInrCLM lam + sumInlCLM ψ'))
          ((fderiv ℝ G (sumInrCLM lam + sumInlCLM ψ)).comp sumInlCLM) ψ := by
        simpa only [Function.comp_def] using hG_diff.hasFDerivAt.comp ψ haff
      rw [hpre, hcomp_g.fderiv,
        show sumInrCLM lam + sumInlCLM ψ = θ₀ by rw [add_comm, ← sumEquivProd_symm_eq_add]]
      rfl
    rw [add_apply, hπ, ContinuousLinearMap.comp_apply, hG_psi]
    conv_lhs =>
      rw [euclideanSpace_eq_sum_single (fderiv ℝ (fun ψ' ↦ φ_nuis ψ' lam) ψ
        (EuclideanSpace.single j 1)), map_sum]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, reparamNuisDerivPsi, Matrix.of_apply]
  have hDΦ_inr : ∀ k : q, fderiv ℝ Φ θ₀ (sumInrCLM (EuclideanSpace.single k 1)) =
      ∑ b : q, reparamNuisJac φ_nuis ψ lam b k • sumInrCLM (EuclideanSpace.single b 1) := by
    intro k
    rw [hΦ_fderiv θ₀ (hφ_c2.differentiableAt (by norm_num))]
    have hπ : π₁ (sumInrCLM (EuclideanSpace.single k 1)) = 0 := by
      change sumInlCLM (e (e.symm (0, EuclideanSpace.single k 1))).1 = 0
      rw [e.apply_symm_apply]; simp
    have hG_lam : fderiv ℝ G θ₀ (sumInrCLM (EuclideanSpace.single k 1)) =
        fderiv ℝ (fun lam' ↦ φ_nuis ψ lam') lam (EuclideanSpace.single k 1) := by
      have hpre : (fun lam' ↦ φ_nuis ψ lam') = fun lam' ↦ G (sumInlCLM ψ + sumInrCLM lam') :=
        funext fun lam' ↦ (sumPair_eval (fun a b ↦ φ_nuis a b) ψ lam').symm
      have haff : HasFDerivAt (fun lam' ↦ sumInlCLM ψ + sumInrCLM lam') sumInrCLM lam :=
        (sumInrCLM (p := p) (q := q)).hasFDerivAt.const_add (sumInlCLM ψ)
      have hG_diff : DifferentiableAt ℝ G (sumInlCLM ψ + sumInrCLM lam) := by
        rw [← sumEquivProd_symm_eq_add]; exact hφ_c2.differentiableAt (by norm_num)
      have hcomp_g : HasFDerivAt (fun lam' ↦ G (sumInlCLM ψ + sumInrCLM lam'))
          ((fderiv ℝ G (sumInlCLM ψ + sumInrCLM lam)).comp sumInrCLM) lam := by
        simpa only [Function.comp_def] using hG_diff.hasFDerivAt.comp lam haff
      rw [hpre, hcomp_g.fderiv, ← sumEquivProd_symm_eq_add]
      rfl
    rw [add_apply, hπ, zero_add, ContinuousLinearMap.comp_apply, hG_lam]
    conv_lhs =>
      rw [euclideanSpace_eq_sum_single (fderiv ℝ (fun lam' ↦ φ_nuis ψ lam') lam
        (EuclideanSpace.single k 1)), map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, reparamNuisJac, Matrix.of_apply]
  have hcomp_pl_int : ∀ (b : q) (j : p), Integrable (fun y ↦
      fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
        (sumInrCLM (EuclideanSpace.single b 1))
        (sumInlCLM (EuclideanSpace.single j 1))) ν := by
    intro b j
    have heq : (fun y ↦ fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
        (sumInrCLM (EuclideanSpace.single b 1))
        (sumInlCLM (EuclideanSpace.single j 1))) =ᵐ[ν] fun y ↦
        fderiv ℝ (fun η' ↦ fderiv ℝ (fun ψ' ↦ ℓ_phi ψ' η' y) ψ) η
          (EuclideanSpace.single b 1) (EuclideanSpace.single j 1) := by
      filter_upwards [hℓ_c2] with y hy
      have hy' : ContDiffAt ℝ 2 (L_phi y) (0 + sumInlCLM ψ + sumInrCLM η) := by
        rwa [zero_add, ← sumEquivProd_symm_eq_add]
      have hfn (η' : EuclideanSpace ℝ q) :
          (fun ψ' ↦ L_phi y (0 + sumInlCLM ψ' + sumInrCLM η')) = fun ψ' ↦ ℓ_phi ψ' η' y :=
        funext fun ψ' ↦ by
          rw [zero_add]; exact sumPair_eval (fun a b ↦ ℓ_phi a b y) ψ' η'
      have hc := congrArg (fun T : EuclideanSpace ℝ q →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ) ↦
        T (EuclideanSpace.single b 1) (EuclideanSpace.single j 1)) (sndFDeriv_slice_cross hy')
      simp_rw [hfn] at hc
      rw [clmPairPrecomp_apply, show 0 + sumInlCLM ψ + sumInrCLM η = θ_eta by
        rw [zero_add, ← sumEquivProd_symm_eq_add]] at hc
      exact hc.symm
    refine (Integrable.congr ?_ heq.symm)
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1 : EuclideanSpace ℝ p)).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ p →L[ℝ] ℝ)
        (EuclideanSpace.single b 1))).integrable_comp hy_pl
  have hcomp_ll_int : ∀ (b a : q), Integrable (fun y ↦
      fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
        (sumInrCLM (EuclideanSpace.single b 1))
        (sumInrCLM (EuclideanSpace.single a 1))) ν := by
    intro b a
    have heq : (fun y ↦ fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
        (sumInrCLM (EuclideanSpace.single b 1))
        (sumInrCLM (EuclideanSpace.single a 1))) =ᵐ[ν] fun y ↦
        fderiv ℝ (fun η' ↦ fderiv ℝ (fun η'' ↦ ℓ_phi ψ η'' y) η') η
          (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) := by
      filter_upwards [hℓ_c2] with y hy
      have hy' : ContDiffAt ℝ 2 (L_phi y) (sumInlCLM ψ + sumInrCLM η) := by
        rwa [← sumEquivProd_symm_eq_add]
      have hfn : (fun η'' ↦ ℓ_phi ψ η'' y) = fun η'' ↦ L_phi y (sumInlCLM ψ + sumInrCLM η'') :=
        funext fun η'' ↦ (sumPair_eval (fun a b ↦ ℓ_phi a b y) ψ η'').symm
      have hs := sndFDeriv_slice_same hy' (EuclideanSpace.single b 1) (EuclideanSpace.single a 1)
      rw [← hfn, ← sumEquivProd_symm_eq_add] at hs
      exact hs.symm
    refine (Integrable.congr ?_ heq.symm)
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a 1 : EuclideanSpace ℝ q)).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ q →L[ℝ] ℝ)
        (EuclideanSpace.single b 1))).integrable_comp hy_ll
  have hrep_cross_int : Integrable (fun y ↦
      fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ reparamLogLik ℓ_phi φ_nuis ψ' lam' y) ψ) lam) ν := by
    refine integrable_clm_of_apply_single fun k j ↦ ?_
    have ht1 : Integrable (fun y ↦ ∑ b : q, reparamNuisJac φ_nuis ψ lam b k *
        fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
          (sumInrCLM (EuclideanSpace.single b 1)) (sumInlCLM (EuclideanSpace.single j 1))) ν :=
      integrable_finsetSum Finset.univ fun b _ ↦ (hcomp_pl_int b j).const_mul _
    have ht2 : Integrable (fun y ↦ ∑ a : q, ∑ b : q,
        reparamNuisDerivPsi φ_nuis ψ lam a j * reparamNuisJac φ_nuis ψ lam b k *
          fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
            (sumInrCLM (EuclideanSpace.single b 1)) (sumInrCLM (EuclideanSpace.single a 1))) ν :=
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hcomp_ll_int b a).const_mul _
    have ht3 : Integrable (fun y ↦ fderiv ℝ (fun η' ↦ ℓ_phi ψ η' y) η
        (fderiv ℝ (fderiv ℝ G) θ₀ (sumInrCLM (EuclideanSpace.single k 1))
          (sumInlCLM (EuclideanSpace.single j 1)))) ν :=
      (ContinuousLinearMap.apply ℝ ℝ (fderiv ℝ (fderiv ℝ G) θ₀
        (sumInrCLM (EuclideanSpace.single k 1))
        (sumInlCLM (EuclideanSpace.single j 1)))).integrable_comp hy_eta
    have ht12 : Integrable (fun y ↦
        ∑ b : q, reparamNuisJac φ_nuis ψ lam b k * fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
          (sumInrCLM (EuclideanSpace.single b 1)) (sumInlCLM (EuclideanSpace.single j 1)) +
        ∑ a : q, ∑ b : q, reparamNuisDerivPsi φ_nuis ψ lam a j * reparamNuisJac φ_nuis ψ lam b k *
          fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
            (sumInrCLM (EuclideanSpace.single b 1))
            (sumInrCLM (EuclideanSpace.single a 1))) ν := ht1.add ht2
    have hcomp_sum : Integrable (fun y ↦
        (∑ b : q, reparamNuisJac φ_nuis ψ lam b k * fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
          (sumInrCLM (EuclideanSpace.single b 1)) (sumInlCLM (EuclideanSpace.single j 1)) +
        ∑ a : q, ∑ b : q, reparamNuisDerivPsi φ_nuis ψ lam a j * reparamNuisJac φ_nuis ψ lam b k *
          fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
            (sumInrCLM (EuclideanSpace.single b 1))
            (sumInrCLM (EuclideanSpace.single a 1))) +
        fderiv ℝ (fun η' ↦ ℓ_phi ψ η' y) η
          (fderiv ℝ (fderiv ℝ G) θ₀ (sumInrCLM (EuclideanSpace.single k 1))
            (sumInlCLM (EuclideanSpace.single j 1)))) ν := ht12.add ht3
    refine hcomp_sum.congr ?_
    filter_upwards [hchain_ae] with y hy
    rw [hy k j, hDΦ_inl j, hDΦ_inr k]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, map_add]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have hRHS_block : (Dφᵀ * fisherInfoMatrix ν ℓ_phi ψ η * Dφ).toBlocks₁₂ =
      (fisherInfoPsiLam ν ℓ_phi ψ η +
        (reparamNuisDerivPsi φ_nuis ψ lam)ᵀ * fisherInfoLamLam ν ℓ_phi ψ η) *
        reparamNuisJac φ_nuis ψ lam := by
    dsimp [Dφ, reparamJacobian]
    rw [fisherInfoMatrix_def, blockInfo_def, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂]
    simp
  rw [hRHS_block]
  ext j k
  rw [fisherInfoPsiLam_eq_integral hrep_cross_int j k]
  have heta_zero : ∫ y, fderiv ℝ (fun η' ↦ ℓ_phi ψ η' y) η
      (fderiv ℝ (fderiv ℝ G) θ₀ (sumInrCLM (EuclideanSpace.single k 1))
        (sumInlCLM (EuclideanSpace.single j 1))) ∂ν = 0 := by
    rw [← ContinuousLinearMap.integral_apply hy_eta, ← expectedScoreLambda_def, hscore_eta,
      zero_apply]
  have h_expand_ae : (fun y ↦ fderiv ℝ (fun lam' ↦
        fderiv ℝ (fun ψ' ↦ reparamLogLik ℓ_phi φ_nuis ψ' lam' y) ψ) lam
        (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) =ᵐ[ν] fun y ↦
      (∑ b : q, reparamNuisJac φ_nuis ψ lam b k * fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
          (sumInrCLM (EuclideanSpace.single b 1)) (sumInlCLM (EuclideanSpace.single j 1)) +
        ∑ a : q, ∑ b : q, reparamNuisDerivPsi φ_nuis ψ lam a j *
          reparamNuisJac φ_nuis ψ lam b k * fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
            (sumInrCLM (EuclideanSpace.single b 1)) (sumInrCLM (EuclideanSpace.single a 1))) +
        fderiv ℝ (fun η' ↦ ℓ_phi ψ η' y) η
          (fderiv ℝ (fderiv ℝ G) θ₀ (sumInrCLM (EuclideanSpace.single k 1))
            (sumInlCLM (EuclideanSpace.single j 1))) := by
    filter_upwards [hchain_ae] with y hy
    rw [hy k j, hDΦ_inl j, hDΦ_inr k]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, map_add]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  have ht1 : Integrable (fun y ↦ ∑ b : q, reparamNuisJac φ_nuis ψ lam b k *
      fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
        (sumInrCLM (EuclideanSpace.single b 1)) (sumInlCLM (EuclideanSpace.single j 1))) ν :=
    integrable_finsetSum Finset.univ fun b _ ↦ (hcomp_pl_int b j).const_mul _
  have ht2 : Integrable (fun y ↦ ∑ a : q, ∑ b : q,
      reparamNuisDerivPsi φ_nuis ψ lam a j * reparamNuisJac φ_nuis ψ lam b k *
        fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
          (sumInrCLM (EuclideanSpace.single b 1)) (sumInrCLM (EuclideanSpace.single a 1))) ν :=
    integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hcomp_ll_int b a).const_mul _
  have ht3 : Integrable (fun y ↦ fderiv ℝ (fun η' ↦ ℓ_phi ψ η' y) η
      (fderiv ℝ (fderiv ℝ G) θ₀ (sumInrCLM (EuclideanSpace.single k 1))
        (sumInlCLM (EuclideanSpace.single j 1)))) ν :=
    (ContinuousLinearMap.apply ℝ ℝ (fderiv ℝ (fderiv ℝ G) θ₀
      (sumInrCLM (EuclideanSpace.single k 1))
      (sumInlCLM (EuclideanSpace.single j 1)))).integrable_comp hy_eta
  have ht12 : Integrable (fun y ↦
      ∑ b : q, reparamNuisJac φ_nuis ψ lam b k * fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
        (sumInrCLM (EuclideanSpace.single b 1)) (sumInlCLM (EuclideanSpace.single j 1)) +
      ∑ a : q, ∑ b : q, reparamNuisDerivPsi φ_nuis ψ lam a j * reparamNuisJac φ_nuis ψ lam b k *
        fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
          (sumInrCLM (EuclideanSpace.single b 1))
          (sumInrCLM (EuclideanSpace.single a 1))) ν := ht1.add ht2
  rw [integral_congr_ae h_expand_ae, integral_add ht12 ht3, heta_zero, add_zero,
    integral_add ht1 ht2,
    integral_finsetSum Finset.univ fun b _ ↦ (hcomp_pl_int b j).const_mul _,
    integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      (hcomp_ll_int b a).const_mul _]
  simp_rw [integral_const_mul]
  have hi_pl_entry : ∀ b : q, fisherInfoPsiLam ν ℓ_phi ψ η j b =
      -(∫ y, fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
        (sumInrCLM (EuclideanSpace.single b 1)) (sumInlCLM (EuclideanSpace.single j 1)) ∂ν) := by
    intro b
    have h1 := fisherInfoMatrix_apply_of_contDiffAt hℓ_c2 hy_pl (Sum.inl j) (Sum.inr b)
    rw [fisherInfoMatrix_def, blockInfo_def, Matrix.fromBlocks_apply₁₂] at h1
    rw [h1]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    rw [sumInlCLM_single, sumInrCLM_single]
  have hi_ll_entry : ∀ a b : q, fisherInfoLamLam ν ℓ_phi ψ η a b =
      -(∫ y, fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
        (sumInrCLM (EuclideanSpace.single b 1)) (sumInrCLM (EuclideanSpace.single a 1)) ∂ν) := by
    intro a b
    have h1 := fisherInfoMatrix_apply_of_contDiffAt hℓ_c2 hy_pl (Sum.inr a) (Sum.inr b)
    rw [fisherInfoMatrix_def, blockInfo_def, Matrix.fromBlocks_apply₂₂] at h1
    rw [h1]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    rw [sumInrCLM_single b, sumInrCLM_single a]
  have hsum2 : ∑ a : q, ∫ y, ∑ b : q, reparamNuisDerivPsi φ_nuis ψ lam a j *
      reparamNuisJac φ_nuis ψ lam b k * fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
        (sumInrCLM (EuclideanSpace.single b 1)) (sumInrCLM (EuclideanSpace.single a 1)) ∂ν =
      ∑ a : q, ∑ b : q, reparamNuisDerivPsi φ_nuis ψ lam a j * reparamNuisJac φ_nuis ψ lam b k *
        (-fisherInfoLamLam ν ℓ_phi ψ η a b) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun b _ ↦ (hcomp_ll_int b a).const_mul _]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, hi_ll_entry a b, neg_neg]
  rw [hsum2]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply]
  have h1' : -∑ b : q, reparamNuisJac φ_nuis ψ lam b k * ∫ y, fderiv ℝ (fderiv ℝ (L_phi y)) θ_eta
      (sumInrCLM (EuclideanSpace.single b 1)) (sumInlCLM (EuclideanSpace.single j 1)) ∂ν =
      ∑ b : q, fisherInfoPsiLam ν ℓ_phi ψ η j b * reparamNuisJac φ_nuis ψ lam b k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hi_pl_entry b]; ring
  have h2' : -∑ a : q, ∑ b : q, reparamNuisDerivPsi φ_nuis ψ lam a j *
      reparamNuisJac φ_nuis ψ lam b k * (-fisherInfoLamLam ν ℓ_phi ψ η a b) =
      ∑ b : q, (∑ a : q, reparamNuisDerivPsi φ_nuis ψ lam a j *
        fisherInfoLamLam ν ℓ_phi ψ η a b) * reparamNuisJac φ_nuis ψ lam b k := by
    rw [← Finset.sum_neg_distrib]
    simp_rw [← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [neg_add, h1', h2', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Cox–Reid orthogonalization PDE (`main.tex:250-258`)**: under `C²` regularity of an
interest-respecting reparametrization `φ(ψ, lam) = (ψ, φ_nuis ψ lam)` with invertible Jacobian
block `reparamNuisJac` and invertible nuisance information `i_ll = fisherInfoLamLam ν ℓ_phi ψ η`,
orthogonality `IsMOrthogonalAt ν (reparamLogLik ℓ_phi φ_nuis) ψ lam` is equivalent to:
1. Vanishing of the `(ψ, λ)` block of the transformed Fisher information
   `(Dφᵀ * fisherInfoMatrix ν ℓ_phi ψ η * Dφ).toBlocks₁₂ = 0`;
2. The differential system `∑ a, i_ll a b * ∂φ^a/∂ψ_j + i_pl j b = 0`;
3. The matrix PDE `reparamNuisDerivPsi = -(i_ll⁻¹ * i_plᵀ)`. -/
theorem coxReid_orthogonalization_iff {ν : Measure 𝒴}
    (ℓ_phi : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (φ_nuis : EuclideanSpace ℝ p → EuclideanSpace ℝ q → EuclideanSpace ℝ q)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q)
    (hφ_c2 : ContDiffAt ℝ 2 (fun θ : EuclideanSpace ℝ (p ⊕ q) ↦
      φ_nuis (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2)
      (EuclideanSpace.sumEquivProd.symm (ψ, lam)))
    (hℓ_c2 : ∀ᵐ y ∂ν, ContDiffAt ℝ 2 (fun θ : EuclideanSpace ℝ (p ⊕ q) ↦
      ℓ_phi (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y)
      (EuclideanSpace.sumEquivProd.symm (ψ, φ_nuis ψ lam)))
    (hy_eta : Integrable
      (fun y ↦ fderiv ℝ (fun η' ↦ ℓ_phi ψ η' y) (φ_nuis ψ lam)) ν)
    (hy_pl : Integrable
      (fun y ↦ fderiv ℝ (fun η' ↦ fderiv ℝ (fun ψ' ↦ ℓ_phi ψ' η' y) ψ) (φ_nuis ψ lam)) ν)
    (hy_ll : Integrable
      (fun y ↦ fderiv ℝ (fun η' ↦ fderiv ℝ (fun η'' ↦ ℓ_phi ψ η'' y) η') (φ_nuis ψ lam)) ν)
    (hscore_eta : expectedScoreLambda ν ℓ_phi ψ (φ_nuis ψ lam) = 0)
    (hJ : IsUnit (reparamNuisJac φ_nuis ψ lam))
    (hll : IsUnit (fisherInfoLamLam ν ℓ_phi ψ (φ_nuis ψ lam))) :
    let η := φ_nuis ψ lam
    let i_ll := fisherInfoLamLam ν ℓ_phi ψ η
    let i_pl := fisherInfoPsiLam ν ℓ_phi ψ η
    let dφ := reparamNuisDerivPsi φ_nuis ψ lam
    let Dφ := reparamJacobian φ_nuis ψ lam
    (IsMOrthogonalAt ν (reparamLogLik ℓ_phi φ_nuis) ψ lam ↔
      (Dφᵀ * fisherInfoMatrix ν ℓ_phi ψ η * Dφ).toBlocks₁₂ = 0) ∧
    (IsMOrthogonalAt ν (reparamLogLik ℓ_phi φ_nuis) ψ lam ↔
      ∀ (j : p) (b : q), (∑ a : q, i_ll a b * dφ a j) + i_pl j b = 0) ∧
    (IsMOrthogonalAt ν (reparamLogLik ℓ_phi φ_nuis) ψ lam ↔
      dφ = -(i_ll⁻¹ * i_plᵀ)) := by
  intro η i_ll i_pl dφ Dφ
  have hfish := fisherInfoPsiLam_reparamLogLik_eq ℓ_phi φ_nuis ψ lam hφ_c2 hℓ_c2 hy_eta hy_pl hy_ll
    hscore_eta
  have horth_iff_pl : IsMOrthogonalAt ν (reparamLogLik ℓ_phi φ_nuis) ψ lam ↔
      fisherInfoPsiLam ν (reparamLogLik ℓ_phi φ_nuis) ψ lam = 0 :=
    fisherInfoPsiLam_eq_zero_iff_isMOrthogonalAt.symm
  have hcongr_eq : (Dφᵀ * fisherInfoMatrix ν ℓ_phi ψ η * Dφ).toBlocks₁₂ =
      (i_pl + dφᵀ * i_ll) * reparamNuisJac φ_nuis ψ lam := by
    dsimp only [Dφ, reparamJacobian, i_pl, dφ, i_ll]
    rw [fisherInfoMatrix_def, blockInfo_def, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂]
    simp
  have hJ_iff : (i_pl + dφᵀ * i_ll) * reparamNuisJac φ_nuis ψ lam = 0 ↔ i_pl + dφᵀ * i_ll = 0 := by
    cases hJ.nonempty_invertible
    constructor
    · intro h
      calc i_pl + dφᵀ * i_ll = (i_pl + dφᵀ * i_ll) * 1 := (Matrix.mul_one _).symm
        _ = (i_pl + dφᵀ * i_ll) * (reparamNuisJac φ_nuis ψ lam *
            ⅟(reparamNuisJac φ_nuis ψ lam)) := by rw [mul_invOf_self]
        _ = ((i_pl + dφᵀ * i_ll) * reparamNuisJac φ_nuis ψ lam) *
            ⅟(reparamNuisJac φ_nuis ψ lam) := (Matrix.mul_assoc _ _ _).symm
        _ = 0 := by rw [h, Matrix.zero_mul]
    · intro h; rw [h, Matrix.zero_mul]
  have hsys_iff : i_pl + dφᵀ * i_ll = 0 ↔
      ∀ (j : p) (b : q), (∑ a : q, i_ll a b * dφ a j) + i_pl j b = 0 := by
    constructor
    · intro h j b
      have hjb := congrFun (congrFun h j) b
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, add_comm, mul_comm]
        using hjb
    · intro h
      ext j b
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, add_comm, mul_comm]
        using h j b
  have hsym_ll : i_ll.IsSymm := by
    have hsym := (fisherInfoMatrix_isSymm_of_contDiffAt hℓ_c2 hy_pl).submatrix Sum.inr
    have hsub : (fisherInfoMatrix ν ℓ_phi ψ η).submatrix Sum.inr Sum.inr = i_ll := by
      ext a b
      rw [Matrix.submatrix_apply, fisherInfoMatrix_def, blockInfo_def, Matrix.fromBlocks_apply₂₂]
    rwa [hsub] at hsym
  have hpde_iff : i_pl + dφᵀ * i_ll = 0 ↔ dφ = -(i_ll⁻¹ * i_plᵀ) := by
    have htr : i_pl + dφᵀ * i_ll = 0 ↔ i_plᵀ + i_ll * dφ = 0 := by
      constructor
      · intro h
        have h' := congrArg Matrix.transpose h
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.transpose_zero, hsym_ll.eq] at h'
        exact h'
      · intro h
        have h' := congrArg Matrix.transpose h
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.transpose_zero, hsym_ll.eq] at h'
        exact h'
    rw [htr, add_eq_zero_iff_eq_neg']
    cases hll.nonempty_invertible
    constructor
    · intro h
      calc dφ = 1 * dφ := (Matrix.one_mul _).symm
        _ = (i_ll⁻¹ * i_ll) * dφ := by rw [← Matrix.invOf_eq_nonsing_inv, invOf_mul_self]
        _ = i_ll⁻¹ * (i_ll * dφ) := Matrix.mul_assoc _ _ _
        _ = i_ll⁻¹ * (-i_plᵀ) := by rw [h]
        _ = -(i_ll⁻¹ * i_plᵀ) := Matrix.mul_neg _ _
    · intro h
      rw [h, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.invOf_eq_nonsing_inv,
        mul_invOf_self, Matrix.one_mul]
  have h1 : IsMOrthogonalAt ν (reparamLogLik ℓ_phi φ_nuis) ψ lam ↔
      (Dφᵀ * fisherInfoMatrix ν ℓ_phi ψ η * Dφ).toBlocks₁₂ = 0 := by
    rw [horth_iff_pl, hfish]
  have h2 : IsMOrthogonalAt ν (reparamLogLik ℓ_phi φ_nuis) ψ lam ↔
      ∀ (j : p) (b : q), (∑ a : q, i_ll a b * dφ a j) + i_pl j b = 0 := by
    rw [h1, hcongr_eq, hJ_iff, hsys_iff]
  have h3 : IsMOrthogonalAt ν (reparamLogLik ℓ_phi φ_nuis) ψ lam ↔ dφ = -(i_ll⁻¹ * i_plᵀ) := by
    rw [h1, hcongr_eq, hJ_iff, hpde_iff]
  exact ⟨h1, h2, h3⟩

/-- **Scalar-interest specialization (`p = Unit`) of Cox–Reid orthogonalization
(`main.tex:252-257`)**: the column derivative `a ↦ reparamNuisDerivPsi φ_nuis ψ lam a ()` equals
`-(i_ll⁻¹ *ᵥ i_col)` where `i_col b = fisherInfoPsiLam ν ℓ_phi ψ η () b`. -/
theorem coxReid_orthogonalization_scalar_psi {ν : Measure 𝒴}
    (ℓ_phi : EuclideanSpace ℝ Unit → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (φ_nuis : EuclideanSpace ℝ Unit → EuclideanSpace ℝ q → EuclideanSpace ℝ q)
    (ψ : EuclideanSpace ℝ Unit) (lam : EuclideanSpace ℝ q)
    (hφ_c2 : ContDiffAt ℝ 2 (fun θ : EuclideanSpace ℝ (Unit ⊕ q) ↦
      φ_nuis (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2)
      (EuclideanSpace.sumEquivProd.symm (ψ, lam)))
    (hℓ_c2 : ∀ᵐ y ∂ν, ContDiffAt ℝ 2 (fun θ : EuclideanSpace ℝ (Unit ⊕ q) ↦
      ℓ_phi (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y)
      (EuclideanSpace.sumEquivProd.symm (ψ, φ_nuis ψ lam)))
    (hy_eta : Integrable
      (fun y ↦ fderiv ℝ (fun η' ↦ ℓ_phi ψ η' y) (φ_nuis ψ lam)) ν)
    (hy_pl : Integrable
      (fun y ↦ fderiv ℝ (fun η' ↦ fderiv ℝ (fun ψ' ↦ ℓ_phi ψ' η' y) ψ) (φ_nuis ψ lam)) ν)
    (hy_ll : Integrable
      (fun y ↦ fderiv ℝ (fun η' ↦ fderiv ℝ (fun η'' ↦ ℓ_phi ψ η'' y) η') (φ_nuis ψ lam)) ν)
    (hscore_eta : expectedScoreLambda ν ℓ_phi ψ (φ_nuis ψ lam) = 0)
    (hJ : IsUnit (reparamNuisJac φ_nuis ψ lam))
    (hll : IsUnit (fisherInfoLamLam ν ℓ_phi ψ (φ_nuis ψ lam))) :
    let η := φ_nuis ψ lam
    let i_ll := fisherInfoLamLam ν ℓ_phi ψ η
    let i_col : q → ℝ := fun b ↦ fisherInfoPsiLam ν ℓ_phi ψ η () b
    let dφ : q → ℝ := fun a ↦ reparamNuisDerivPsi φ_nuis ψ lam a ()
    IsMOrthogonalAt ν (reparamLogLik ℓ_phi φ_nuis) ψ lam ↔ dφ = -(i_ll⁻¹ *ᵥ i_col) := by
  intro η i_ll i_col dφ
  have hcr := (coxReid_orthogonalization_iff ℓ_phi φ_nuis ψ lam hφ_c2 hℓ_c2 hy_eta hy_pl hy_ll
    hscore_eta hJ hll).2.2
  rw [hcr]
  constructor
  · intro h
    ext a
    have ha := congrFun (congrFun h a) ()
    simpa [dφ, i_col, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using ha
  · intro h
    ext a b
    cases b
    have ha := congrFun h a
    simpa [dφ, i_col, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using ha

end CoxReidReparam

end

end Papers.arxiv_2402_05708
