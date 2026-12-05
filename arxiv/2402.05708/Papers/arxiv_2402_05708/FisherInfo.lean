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

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fisher Information Blocks, Score Vectors, and Outer-Score Matrices

This module defines the Euclidean score vectors, the true and assumed outer-score matrices `q` and
`q̌`, the block Fisher information matrix `fisherInfoMatrix` (`-𝔼_m[∇²_{(ψ,λ)} ℓ]`), the assumed
Fisher information matrix `assumedFisherInfoMatrix`, and the joint expected score vector
`expectedScoreVec` from Battey and Reid (`arXiv:2402.05708`, §1.1 and §3.1), together with
orthogonality vanishing, symmetry under `C²` regularity, and positive semidefiniteness of `q`.

## Main declarations

- `scorePsiVec`, `scoreLamVec`, `trueOuterScoreMatrix`, `assumedOuterScoreMatrix`: coordinate
  score vectors and expected outer-product score matrices.
- `fisherInfoPsiPsi`, `fisherInfoPsiLam`, `fisherInfoLamPsi`, `fisherInfoLamLam`,
  `fisherInfoMatrix`, `assumedFisherInfoMatrix`, `expectedScoreVec`: Fisher information blocks and
  expected joint score vector.
- `fisherInfoPsiLam_eq_zero_of_isMOrthogonalAt`, `fisherInfoLamPsi_eq_zero_of_isMOrthogonalAt`,
  `fisherInfoMatrix_isSymm_of_contDiffAt`, `fisherInfoMatrix_apply_of_contDiffAt`,
  `integrable_crossDeriv_of_contDiffAt`, `trueOuterScoreMatrix_posSemidef`: block-zero and
  symmetry/positivity properties under `C²` regularity and integrability.

## Source correspondence

- `main.tex:195-211`: `fisherInfoPsiPsi`, `fisherInfoPsiLam`, `fisherInfoLamPsi`,
  `fisherInfoLamLam`, `fisherInfoMatrix`.
- `main.tex:582-588`: `scorePsiVec`, `scoreLamVec`, `trueOuterScoreMatrix`,
  `assumedOuterScoreMatrix`, `assumedFisherInfoMatrix`, `trueOuterScoreMatrix_posSemidef`.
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

section CanonicalDefs

variable {p q 𝒴 : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [MeasurableSpace 𝒴]

/-- Componentwise `ψ`-score vector `j ↦ ∇_ψ ℓ(ψ, lam; y)(e_j)` at observation `y`. -/
noncomputable def scorePsiVec (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : 𝒴) (j : p) : ℝ :=
  fderiv ℝ (fun ψ' ↦ ℓ ψ' lam y) ψ (EuclideanSpace.single j 1)

omit [Fintype p] [Fintype q] [DecidableEq q] [MeasurableSpace 𝒴] in
/-- Evaluation lemma for `scorePsiVec`. -/
theorem scorePsiVec_apply (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : 𝒴) (j : p) :
    scorePsiVec ℓ ψ lam y j = fderiv ℝ (fun ψ' ↦ ℓ ψ' lam y) ψ (EuclideanSpace.single j 1) := by
  rfl

/-- Componentwise `λ`-score vector `k ↦ ∇_λ ℓ(ψ, lam; y)(e_k)` at observation `y`. -/
noncomputable def scoreLamVec (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : 𝒴) (k : q) : ℝ :=
  fderiv ℝ (fun lam' ↦ ℓ ψ lam' y) lam (EuclideanSpace.single k 1)

omit [Fintype p] [DecidableEq p] [Fintype q] [MeasurableSpace 𝒴] in
/-- Evaluation lemma for `scoreLamVec`. -/
theorem scoreLamVec_apply (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : 𝒴) (k : q) :
    scoreLamVec ℓ ψ lam y k = fderiv ℝ (fun lam' ↦ ℓ ψ lam' y) lam (EuclideanSpace.single k 1) := by
  rfl

/-- Expected outer-product score matrix `q = 𝔼_μ[(∇ ℓ)(∇ ℓ)ᵀ]` built directly from the score
vectors of `ℓ` under `μ`. -/
noncomputable def trueOuterScoreMatrix (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  outerScoreMatrix μ (scorePsiVec ℓ ψ lam) (scoreLamVec ℓ ψ lam)

omit [Fintype p] [Fintype q] in
/-- Definition lemma for `trueOuterScoreMatrix`. -/
theorem trueOuterScoreMatrix_def (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    trueOuterScoreMatrix μ ℓ ψ lam =
      outerScoreMatrix μ (scorePsiVec ℓ ψ lam) (scoreLamVec ℓ ψ lam) := by rfl

/-- Assumed-model outer-product score matrix `q̌(ψ, lam)` under an assumed family `ν ψ lam`. -/
noncomputable def assumedOuterScoreMatrix
    (ν : EuclideanSpace ℝ p → EuclideanSpace ℝ q → Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  trueOuterScoreMatrix (ν ψ lam) ℓ ψ lam

omit [Fintype p] [Fintype q] in
/-- Definition lemma for `assumedOuterScoreMatrix`. -/
theorem assumedOuterScoreMatrix_def
    (ν : EuclideanSpace ℝ p → EuclideanSpace ℝ q → Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    assumedOuterScoreMatrix ν ℓ ψ lam =
      trueOuterScoreMatrix (ν ψ lam) ℓ ψ lam := by rfl

/-- The `(ψ, ψ)` Fisher information block `-𝔼_μ[∇²_{ψψ} ℓ(ψ, lam)]`. -/
noncomputable def fisherInfoPsiPsi (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) : Matrix p p ℝ :=
  Matrix.of fun j k ↦ -(∫ y, fderiv ℝ (fun ψ' ↦ fderiv ℝ (fun ψ'' ↦ ℓ ψ'' lam y) ψ') ψ
    (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) ∂μ)

omit [Fintype p] [Fintype q] [DecidableEq q] in
/-- Entrywise evaluation lemma for `fisherInfoPsiPsi`. -/
theorem fisherInfoPsiPsi_apply (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (j k : p) :
    fisherInfoPsiPsi μ ℓ ψ lam j k =
      -(∫ y, fderiv ℝ (fun ψ' ↦ fderiv ℝ (fun ψ'' ↦ ℓ ψ'' lam y) ψ') ψ
        (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) ∂μ) := by rfl

/-- The `(ψ, λ)` Fisher information block `-𝔼_μ[∇²_{ψλ} ℓ(ψ, lam)]`, defined directly from
`-expectedCrossDeriv μ ℓ ψ lam`. -/
noncomputable def fisherInfoPsiLam (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) : Matrix p q ℝ :=
  Matrix.of fun j k ↦
    -(expectedCrossDeriv μ ℓ ψ lam (EuclideanSpace.single k 1) (EuclideanSpace.single j 1))

/-- Entrywise evaluation lemma for `fisherInfoPsiLam`. -/
theorem fisherInfoPsiLam_apply (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (j : p) (k : q) :
    fisherInfoPsiLam μ ℓ ψ lam j k =
      -(expectedCrossDeriv μ ℓ ψ lam (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) := by
  rfl

/-- The `(λ, ψ)` Fisher information block `-𝔼_μ[∇²_{λψ} ℓ(ψ, lam)]`. -/
noncomputable def fisherInfoLamPsi (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) : Matrix q p ℝ :=
  Matrix.of fun k j ↦ -(∫ y, fderiv ℝ (fun ψ' ↦ fderiv ℝ (fun lam' ↦ ℓ ψ' lam' y) lam) ψ
    (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) ∂μ)

omit [Fintype p] [Fintype q] in
/-- Entrywise evaluation lemma for `fisherInfoLamPsi`. -/
theorem fisherInfoLamPsi_apply (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (k : q) (j : p) :
    fisherInfoLamPsi μ ℓ ψ lam k j =
      -(∫ y, fderiv ℝ (fun ψ' ↦ fderiv ℝ (fun lam' ↦ ℓ ψ' lam' y) lam) ψ
        (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) ∂μ) := by rfl

/-- The `(λ, λ)` Fisher information block `-𝔼_μ[∇²_{λλ} ℓ(ψ, lam)]`. -/
noncomputable def fisherInfoLamLam (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) : Matrix q q ℝ :=
  Matrix.of fun j k ↦ -(∫ y, fderiv ℝ (fun lam' ↦ fderiv ℝ (fun lam'' ↦ ℓ ψ lam'' y) lam') lam
    (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) ∂μ)

omit [Fintype p] [DecidableEq p] [Fintype q] in
/-- Entrywise evaluation lemma for `fisherInfoLamLam`. -/
theorem fisherInfoLamLam_apply (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (j k : q) :
    fisherInfoLamLam μ ℓ ψ lam j k =
      -(∫ y, fderiv ℝ (fun lam' ↦ fderiv ℝ (fun lam'' ↦ ℓ ψ lam'' y) lam') lam
        (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) ∂μ) := by rfl

/-- Full `(p ⊕ q) × (p ⊕ q)` Fisher information matrix `i = -𝔼_μ[∇²_{(ψ,λ)} ℓ(ψ, lam)]`. -/
noncomputable def fisherInfoMatrix (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  blockInfo (fisherInfoPsiPsi μ ℓ ψ lam) (fisherInfoPsiLam μ ℓ ψ lam)
    (fisherInfoLamPsi μ ℓ ψ lam) (fisherInfoLamLam μ ℓ ψ lam)

/-- Definition lemma for `fisherInfoMatrix`. -/
theorem fisherInfoMatrix_def (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    fisherInfoMatrix μ ℓ ψ lam =
      blockInfo (fisherInfoPsiPsi μ ℓ ψ lam) (fisherInfoPsiLam μ ℓ ψ lam)
        (fisherInfoLamPsi μ ℓ ψ lam) (fisherInfoLamLam μ ℓ ψ lam) := by rfl

/-- Assumed-model Fisher information matrix `ǐ(ψ, lam)` under an assumed family `ν ψ lam`. -/
noncomputable def assumedFisherInfoMatrix
    (ν : EuclideanSpace ℝ p → EuclideanSpace ℝ q → Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  fisherInfoMatrix (ν ψ lam) ℓ ψ lam

/-- Definition lemma for `assumedFisherInfoMatrix`. -/
theorem assumedFisherInfoMatrix_def
    (ν : EuclideanSpace ℝ p → EuclideanSpace ℝ q → Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    assumedFisherInfoMatrix ν ℓ ψ lam = fisherInfoMatrix (ν ψ lam) ℓ ψ lam := by rfl

/-- Joint expected score vector `θ ↦ 𝔼_μ[∇_{(ψ,λ)} ℓ(θ)]` on `EuclideanSpace ℝ (p ⊕ q)`. -/
noncomputable def expectedScoreVec (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (θ : EuclideanSpace ℝ (p ⊕ q)) : EuclideanSpace ℝ (p ⊕ q) :=
  let p₀ := EuclideanSpace.sumEquivProd θ
  WithLp.toLp 2 (Sum.elim
    (fun j ↦ expectedScorePsi μ ℓ p₀.1 p₀.2 (EuclideanSpace.single j 1))
    (fun k ↦ expectedScoreLambda μ ℓ p₀.1 p₀.2 (EuclideanSpace.single k 1)))

/-- Definition lemma for `expectedScoreVec`. -/
theorem expectedScoreVec_def (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (θ : EuclideanSpace ℝ (p ⊕ q)) :
    expectedScoreVec μ ℓ θ =
      let p₀ := EuclideanSpace.sumEquivProd θ
      WithLp.toLp 2 (Sum.elim
        (fun j ↦ expectedScorePsi μ ℓ p₀.1 p₀.2 (EuclideanSpace.single j 1))
        (fun k ↦ expectedScoreLambda μ ℓ p₀.1 p₀.2 (EuclideanSpace.single k 1))) := by rfl

/-- Left-block coordinate evaluation of `expectedScoreVec`. -/
theorem expectedScoreVec_apply_inl (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (θ : EuclideanSpace ℝ (p ⊕ q)) (j : p) :
    expectedScoreVec μ ℓ θ (Sum.inl j) =
      expectedScorePsi μ ℓ (EuclideanSpace.sumEquivProd θ).1
        (EuclideanSpace.sumEquivProd θ).2 (EuclideanSpace.single j 1) := by rfl

/-- Right-block coordinate evaluation of `expectedScoreVec`. -/
theorem expectedScoreVec_apply_inr (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (θ : EuclideanSpace ℝ (p ⊕ q)) (k : q) :
    expectedScoreVec μ ℓ θ (Sum.inr k) =
      expectedScoreLambda μ ℓ (EuclideanSpace.sumEquivProd θ).1
        (EuclideanSpace.sumEquivProd θ).2 (EuclideanSpace.single k 1) := by rfl

/-- Vanishing of `expectedScoreVec` at `(ψ₀, lam₀)` holds if and only if both `expectedScorePsi`
and `expectedScoreLambda` vanish. -/
theorem expectedScoreVec_eq_zero_iff (μ : Measure 𝒴)
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ₀ : EuclideanSpace ℝ p) (lam₀ : EuclideanSpace ℝ q) :
    expectedScoreVec μ ℓ (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)) = 0 ↔
      expectedScorePsi μ ℓ ψ₀ lam₀ = 0 ∧ expectedScoreLambda μ ℓ ψ₀ lam₀ = 0 := by
  constructor
  · intro h
    refine ⟨clm_eq_zero_of_apply_single fun j ↦ ?_, clm_eq_zero_of_apply_single fun k ↦ ?_⟩
    · simpa [expectedScoreVec] using
        congrArg (fun v : EuclideanSpace ℝ (p ⊕ q) ↦ v (Sum.inl j)) h
    · simpa [expectedScoreVec] using
        congrArg (fun v : EuclideanSpace ℝ (p ⊕ q) ↦ v (Sum.inr k)) h
  · rintro ⟨h1, h2⟩
    ext a
    rcases a with j | k <;> simp [expectedScoreVec, h1, h2]

/-- Local `m`-orthogonality `IsMOrthogonalAt μ ℓ ψ lam` forces `fisherInfoPsiLam μ ℓ ψ lam = 0`. -/
theorem fisherInfoPsiLam_eq_zero_of_isMOrthogonalAt {μ : Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψ : EuclideanSpace ℝ p} {lam : EuclideanSpace ℝ q}
    (horth : IsMOrthogonalAt μ ℓ ψ lam) :
    fisherInfoPsiLam μ ℓ ψ lam = 0 := by
  ext j k
  rw [fisherInfoPsiLam, Matrix.of_apply, (isMOrthogonalAt_iff _ _ _ _).mp horth]
  simp

/-- Vanishing of `fisherInfoPsiLam μ ℓ ψ lam` is equivalent to `IsMOrthogonalAt μ ℓ ψ lam`. -/
theorem fisherInfoPsiLam_eq_zero_iff_isMOrthogonalAt {μ : Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψ : EuclideanSpace ℝ p} {lam : EuclideanSpace ℝ q} :
    fisherInfoPsiLam μ ℓ ψ lam = 0 ↔ IsMOrthogonalAt μ ℓ ψ lam := by
  constructor
  · intro h
    rw [isMOrthogonalAt_iff]
    refine bilinear_clm_eq_zero_of_apply_single fun k j ↦ ?_
    have hj := congrFun (congrFun h j) k
    rw [fisherInfoPsiLam, Matrix.of_apply, Matrix.zero_apply, neg_eq_zero] at hj
    exact hj
  · exact fisherInfoPsiLam_eq_zero_of_isMOrthogonalAt

/-- Entrywise integral representation of `fisherInfoPsiLam` under Bochner integrability of the
cross-partial derivative operator. -/
theorem fisherInfoPsiLam_eq_integral {μ : Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψ : EuclideanSpace ℝ p} {lam : EuclideanSpace ℝ q}
    (hy_pl : Integrable
      (fun y ↦ fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam) μ)
    (j : p) (k : q) :
    fisherInfoPsiLam μ ℓ ψ lam j k =
      -(∫ y, fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam
        (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) ∂μ) := by
  let ev₁ := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ p →L[ℝ] ℝ)
    (EuclideanSpace.single k (1 : ℝ))
  have h1 := ContinuousLinearMap.integral_apply hy_pl (EuclideanSpace.single k (1 : ℝ))
  have h2 := ContinuousLinearMap.integral_apply (ev₁.integrable_comp hy_pl)
    (EuclideanSpace.single j (1 : ℝ))
  rw [fisherInfoPsiLam, Matrix.of_apply, expectedCrossDeriv_def]
  congr 1
  exact (congrArg (fun f ↦ f (EuclideanSpace.single j (1 : ℝ))) h1).trans h2

private lemma fisherInfoMatrix_isSymm_and_offdiag_of_contDiffAt {μ : Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψ : EuclideanSpace ℝ p} {lam : EuclideanSpace ℝ q}
    (hC2 : ∀ᵐ y ∂μ, ContDiffAt ℝ 2
      (fun θ : EuclideanSpace ℝ (p ⊕ q) ↦
        ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y)
      (EuclideanSpace.sumEquivProd.symm (ψ, lam)))
    (hy_pl : Integrable
      (fun y ↦ fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam) μ) :
    (fisherInfoMatrix μ ℓ ψ lam).IsSymm ∧
      fisherInfoLamPsi μ ℓ ψ lam = (fisherInfoPsiLam μ ℓ ψ lam)ᵀ := by
  let L : 𝒴 → EuclideanSpace ℝ (p ⊕ q) → ℝ := fun y θ ↦
    ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y
  have hpp : (fisherInfoPsiPsi μ ℓ ψ lam).IsSymm := by
    ext k j
    simp only [Matrix.transpose_apply, fisherInfoPsiPsi, Matrix.of_apply]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hC2] with y hy
    have hy' : ContDiffAt ℝ 2 (L y) (sumInrCLM lam + sumInlCLM ψ) := by
      rwa [add_comm, ← sumEquivProd_symm_eq_add]
    have hs₁ := sndFDeriv_slice_same hy' (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
    have hs₂ := sndFDeriv_slice_same hy' (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)
    have hfun : (fun ψ' ↦ ℓ ψ' lam y) = fun ψ' ↦ L y (sumInrCLM lam + sumInlCLM ψ') :=
      funext fun ψ' ↦ by rw [add_comm]; exact (sumPair_eval (fun a b ↦ ℓ a b y) ψ' lam).symm
    rw [hfun, hs₁, hs₂, (hy'.isSymmSndFDerivAt (by norm_num)).eq]
  have hll : (fisherInfoLamLam μ ℓ ψ lam).IsSymm := by
    ext k j
    simp only [Matrix.transpose_apply, fisherInfoLamLam, Matrix.of_apply]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hC2] with y hy
    have hy' : ContDiffAt ℝ 2 (L y) (sumInlCLM ψ + sumInrCLM lam) := by
      rwa [← sumEquivProd_symm_eq_add]
    have hs₁ := sndFDeriv_slice_same hy' (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
    have hs₂ := sndFDeriv_slice_same hy' (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)
    have hfun : (fun lam' ↦ ℓ ψ lam' y) = fun lam' ↦ L y (sumInlCLM ψ + sumInrCLM lam') :=
      funext fun lam' ↦ (sumPair_eval (fun a b ↦ ℓ a b y) ψ lam').symm
    rw [hfun, hs₁, hs₂, (hy'.isSymmSndFDerivAt (by norm_num)).eq]
  have hlp : fisherInfoLamPsi μ ℓ ψ lam = (fisherInfoPsiLam μ ℓ ψ lam)ᵀ := by
    ext k j
    rw [Matrix.transpose_apply, fisherInfoLamPsi, Matrix.of_apply,
      fisherInfoPsiLam_eq_integral hy_pl j k]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hC2] with y hy
    have hy₁ : ContDiffAt ℝ 2 (L y) (0 + sumInlCLM ψ + sumInrCLM lam) := by
      rwa [zero_add, ← sumEquivProd_symm_eq_add]
    have hy₂ : ContDiffAt ℝ 2 (L y) (0 + sumInrCLM lam + sumInlCLM ψ) := by
      rwa [zero_add, add_comm, ← sumEquivProd_symm_eq_add]
    have hc₁ := sndFDeriv_slice_cross hy₂
    have hc₂ := sndFDeriv_slice_cross hy₁
    have hfn₁ (ψ' : EuclideanSpace ℝ p) :
        (fun lam' ↦ L y (0 + sumInrCLM lam' + sumInlCLM ψ')) = fun lam' ↦ ℓ ψ' lam' y :=
      funext fun lam' ↦ by
        rw [zero_add, add_comm]; exact sumPair_eval (fun a b ↦ ℓ a b y) ψ' lam'
    have hfn₂ (lam' : EuclideanSpace ℝ q) :
        (fun ψ' ↦ L y (0 + sumInlCLM ψ' + sumInrCLM lam')) = fun ψ' ↦ ℓ ψ' lam' y :=
      funext fun ψ' ↦ by rw [zero_add]; exact sumPair_eval (fun a b ↦ ℓ a b y) ψ' lam'
    simp_rw [hfn₁] at hc₁
    simp_rw [hfn₂] at hc₂
    have e₁ := congrArg (fun T : EuclideanSpace ℝ p →L[ℝ] (EuclideanSpace ℝ q →L[ℝ] ℝ) ↦
      T (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) hc₁
    have e₂ := congrArg (fun T : EuclideanSpace ℝ q →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ) ↦
      T (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) hc₂
    rw [clmPairPrecomp_apply] at e₁ e₂
    rw [e₁, e₂, show 0 + sumInrCLM lam + sumInlCLM ψ = 0 + sumInlCLM ψ + sumInrCLM lam by
      rw [zero_add, zero_add, add_comm]]
    exact (hy₁.isSymmSndFDerivAt (by norm_num)).eq _ _
  refine ⟨?_, hlp⟩
  rw [fisherInfoMatrix_def, blockInfo_def, Matrix.IsSymm, Matrix.fromBlocks_transpose,
    hpp.eq, hll.eq, hlp, Matrix.transpose_transpose]

/-- Symmetry of the full Fisher information matrix `fisherInfoMatrix μ ℓ ψ lam` under `C²`
regularity of `ℓ` in `(ψ, lam)` and integrability of the cross-partial derivative. -/
theorem fisherInfoMatrix_isSymm_of_contDiffAt {μ : Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψ : EuclideanSpace ℝ p} {lam : EuclideanSpace ℝ q}
    (hC2 : ∀ᵐ y ∂μ, ContDiffAt ℝ 2
      (fun θ : EuclideanSpace ℝ (p ⊕ q) ↦
        ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y)
      (EuclideanSpace.sumEquivProd.symm (ψ, lam)))
    (hy_pl : Integrable
      (fun y ↦ fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam) μ) :
    (fisherInfoMatrix μ ℓ ψ lam).IsSymm :=
  (fisherInfoMatrix_isSymm_and_offdiag_of_contDiffAt hC2 hy_pl).1

/-- Local `m`-orthogonality together with `C²` regularity and cross-derivative integrability
forces the `(λ, ψ)` Fisher information block `fisherInfoLamPsi μ ℓ ψ lam = 0`. -/
theorem fisherInfoLamPsi_eq_zero_of_isMOrthogonalAt {μ : Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψ : EuclideanSpace ℝ p} {lam : EuclideanSpace ℝ q}
    (horth : IsMOrthogonalAt μ ℓ ψ lam)
    (hC2 : ∀ᵐ y ∂μ, ContDiffAt ℝ 2
      (fun θ : EuclideanSpace ℝ (p ⊕ q) ↦
        ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y)
      (EuclideanSpace.sumEquivProd.symm (ψ, lam)))
    (hy_pl : Integrable
      (fun y ↦ fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam) μ) :
    fisherInfoLamPsi μ ℓ ψ lam = 0 := by
  rw [(fisherInfoMatrix_isSymm_and_offdiag_of_contDiffAt hC2 hy_pl).2,
    fisherInfoPsiLam_eq_zero_of_isMOrthogonalAt horth, Matrix.transpose_zero]

/-- Bochner integrability of the cross-partial operator `∇²_{ψλ} ℓ` follows from `C²`
regularity in `(ψ, lam)` and integrability of the `(inr k, inl j)` entries of the joint
second derivative. -/
theorem integrable_crossDeriv_of_contDiffAt {μ : Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψ : EuclideanSpace ℝ p} {lam : EuclideanSpace ℝ q}
    (hC2 : ∀ᵐ y ∂μ, ContDiffAt ℝ 2
      (fun θ : EuclideanSpace ℝ (p ⊕ q) ↦
        ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y)
      (EuclideanSpace.sumEquivProd.symm (ψ, lam)))
    (hcomp : ∀ (k : q) (j : p), Integrable
      (fun y ↦ fderiv ℝ (fderiv ℝ (fun θ : EuclideanSpace ℝ (p ⊕ q) ↦
        ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y))
        (EuclideanSpace.sumEquivProd.symm (ψ, lam))
        (EuclideanSpace.single (Sum.inr k) 1) (EuclideanSpace.single (Sum.inl j) 1)) μ) :
    Integrable
      (fun y ↦ fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam) μ := by
  let L : 𝒴 → EuclideanSpace ℝ (p ⊕ q) → ℝ := fun y θ ↦
    ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y
  let θ₀ := EuclideanSpace.sumEquivProd.symm (ψ, lam)
  let T : 𝒴 → EuclideanSpace ℝ q →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ) := fun y ↦
    clmPairPrecomp (sumInlCLM (p := p) (q := q)) (sumInrCLM (p := p) (q := q))
      (fderiv ℝ (fderiv ℝ (L y)) θ₀)
  have hT_int : Integrable T μ := by
    refine integrable_clm_of_apply_single fun k j ↦ ?_
    simpa [T, L, θ₀, clmPairPrecomp_apply, sumInlCLM_single, sumInrCLM_single] using hcomp k j
  refine hT_int.congr ?_
  filter_upwards [hC2] with y hy
  have hy' : ContDiffAt ℝ 2 (L y) (0 + sumInlCLM ψ + sumInrCLM lam) := by
    rwa [zero_add, ← sumEquivProd_symm_eq_add]
  have hfn (lam' : EuclideanSpace ℝ q) :
      (fun ψ' ↦ L y (0 + sumInlCLM ψ' + sumInrCLM lam')) = fun ψ' ↦ ℓ ψ' lam' y :=
    funext fun ψ' ↦ by rw [zero_add]; exact sumPair_eval (fun a b ↦ ℓ a b y) ψ' lam'
  have hc := sndFDeriv_slice_cross hy'
  simp_rw [hfn] at hc
  rw [show 0 + sumInlCLM ψ + sumInrCLM lam = θ₀ by
    rw [zero_add, ← sumEquivProd_symm_eq_add]] at hc
  exact hc.symm

/-- Entrywise integral formula relating `fisherInfoMatrix μ ℓ ψ lam` to the joint second
Fréchet derivative `fderiv ℝ (fderiv ℝ (L · y)) (sumEquivProd.symm (ψ, lam))` under `C²`
regularity and cross-derivative integrability. -/
theorem fisherInfoMatrix_apply_of_contDiffAt {μ : Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψ : EuclideanSpace ℝ p} {lam : EuclideanSpace ℝ q}
    (hC2 : ∀ᵐ y ∂μ, ContDiffAt ℝ 2
      (fun θ : EuclideanSpace ℝ (p ⊕ q) ↦
        ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y)
      (EuclideanSpace.sumEquivProd.symm (ψ, lam)))
    (hy_pl : Integrable
      (fun y ↦ fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam) μ)
    (a b : p ⊕ q) :
    fisherInfoMatrix μ ℓ ψ lam a b =
      -(∫ y, fderiv ℝ (fderiv ℝ (fun θ : EuclideanSpace ℝ (p ⊕ q) ↦
        ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y))
        (EuclideanSpace.sumEquivProd.symm (ψ, lam))
        (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) ∂μ) := by
  let L : 𝒴 → EuclideanSpace ℝ (p ⊕ q) → ℝ := fun y θ ↦
    ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y
  rw [fisherInfoMatrix_def, blockInfo_def]
  rcases a with j | k <;> rcases b with j' | k'
  · simp only [Matrix.fromBlocks_apply₁₁, fisherInfoPsiPsi, Matrix.of_apply]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hC2] with y hy
    have hy' : ContDiffAt ℝ 2 (L y) (sumInrCLM lam + sumInlCLM ψ) := by
      rwa [add_comm, ← sumEquivProd_symm_eq_add]
    have hfn : (fun ψ' ↦ ℓ ψ' lam y) = fun ψ' ↦ L y (sumInrCLM lam + sumInlCLM ψ') :=
      funext fun ψ' ↦ by rw [add_comm]; exact (sumPair_eval (fun a b ↦ ℓ a b y) ψ' lam).symm
    have hs := sndFDeriv_slice_same hy' (EuclideanSpace.single j' 1) (EuclideanSpace.single j 1)
    rw [← hfn, show sumInrCLM lam + sumInlCLM ψ = EuclideanSpace.sumEquivProd.symm (ψ, lam) by
      rw [add_comm, ← sumEquivProd_symm_eq_add], sumInlCLM_single, sumInlCLM_single] at hs
    exact hs
  · simp only [Matrix.fromBlocks_apply₁₂, fisherInfoPsiLam_eq_integral hy_pl]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hC2] with y hy
    have hy' : ContDiffAt ℝ 2 (L y) (0 + sumInlCLM ψ + sumInrCLM lam) := by
      rwa [zero_add, ← sumEquivProd_symm_eq_add]
    have hfn (lam' : EuclideanSpace ℝ q) :
        (fun ψ' ↦ L y (0 + sumInlCLM ψ' + sumInrCLM lam')) = fun ψ' ↦ ℓ ψ' lam' y :=
      funext fun ψ' ↦ by rw [zero_add]; exact sumPair_eval (fun a b ↦ ℓ a b y) ψ' lam'
    have hc := congrArg (fun T : EuclideanSpace ℝ q →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ) ↦
      T (EuclideanSpace.single k' 1) (EuclideanSpace.single j 1)) (sndFDeriv_slice_cross hy')
    simp_rw [hfn] at hc
    rw [clmPairPrecomp_apply, sumInlCLM_single, sumInrCLM_single,
      show 0 + sumInlCLM ψ + sumInrCLM lam = EuclideanSpace.sumEquivProd.symm (ψ, lam) by
        rw [zero_add, ← sumEquivProd_symm_eq_add]] at hc
    exact hc
  · simp only [Matrix.fromBlocks_apply₂₁, fisherInfoLamPsi, Matrix.of_apply]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hC2] with y hy
    have hy' : ContDiffAt ℝ 2 (L y) (0 + sumInrCLM lam + sumInlCLM ψ) := by
      rwa [zero_add, add_comm, ← sumEquivProd_symm_eq_add]
    have hfn (ψ' : EuclideanSpace ℝ p) :
        (fun lam' ↦ L y (0 + sumInrCLM lam' + sumInlCLM ψ')) = fun lam' ↦ ℓ ψ' lam' y :=
      funext fun lam' ↦ by
        rw [zero_add, add_comm]; exact sumPair_eval (fun a b ↦ ℓ a b y) ψ' lam'
    have hc := congrArg (fun T : EuclideanSpace ℝ p →L[ℝ] (EuclideanSpace ℝ q →L[ℝ] ℝ) ↦
      T (EuclideanSpace.single j' 1) (EuclideanSpace.single k 1)) (sndFDeriv_slice_cross hy')
    simp_rw [hfn] at hc
    rw [clmPairPrecomp_apply, sumInlCLM_single, sumInrCLM_single,
      show 0 + sumInrCLM lam + sumInlCLM ψ = EuclideanSpace.sumEquivProd.symm (ψ, lam) by
        rw [zero_add, add_comm, ← sumEquivProd_symm_eq_add]] at hc
    exact hc
  · simp only [Matrix.fromBlocks_apply₂₂, fisherInfoLamLam, Matrix.of_apply]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hC2] with y hy
    have hy' : ContDiffAt ℝ 2 (L y) (sumInlCLM ψ + sumInrCLM lam) := by
      rwa [← sumEquivProd_symm_eq_add]
    have hfn : (fun lam' ↦ ℓ ψ lam' y) = fun lam' ↦ L y (sumInlCLM ψ + sumInrCLM lam') :=
      funext fun lam' ↦ (sumPair_eval (fun a b ↦ ℓ a b y) ψ lam').symm
    have hs := sndFDeriv_slice_same hy' (EuclideanSpace.single k' 1) (EuclideanSpace.single k 1)
    rw [← hfn, ← sumEquivProd_symm_eq_add, sumInrCLM_single, sumInrCLM_single] at hs
    exact hs

omit [Fintype p] [Fintype q] in
/-- Positive semidefiniteness of `trueOuterScoreMatrix μ ℓ ψ lam` when all pairwise score
products `s_a * s_b` are `μ`-integrable. -/
theorem trueOuterScoreMatrix_posSemidef [Finite p] [Finite q] {μ : Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψ : EuclideanSpace ℝ p} {lam : EuclideanSpace ℝ q}
    (hs_int : ∀ a b : p ⊕ q, Integrable
      (fun y ↦ Sum.elim (scorePsiVec ℓ ψ lam y) (scoreLamVec ℓ ψ lam y) a *
        Sum.elim (scorePsiVec ℓ ψ lam y) (scoreLamVec ℓ ψ lam y) b) μ) :
    (trueOuterScoreMatrix μ ℓ ψ lam).PosSemidef := by
  have := Fintype.ofFinite p
  have := Fintype.ofFinite q
  let s : 𝒴 → p ⊕ q → ℝ := fun y ↦ Sum.elim (scorePsiVec ℓ ψ lam y) (scoreLamVec ℓ ψ lam y)
  have hM : ∀ a b : p ⊕ q, trueOuterScoreMatrix μ ℓ ψ lam a b = ∫ y, s y a * s y b ∂μ := by
    intro a b
    rw [trueOuterScoreMatrix_def, outerScoreMatrix_def]
    rcases a with j | k <;> rcases b with j' | k' <;> simp [s]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext a b
    rw [Matrix.conjTranspose_apply, star_trivial, hM b a, hM a b]
    congr 1; funext y; exact mul_comm _ _
  · have hdot : star x ⬝ᵥ (trueOuterScoreMatrix μ ℓ ψ lam).mulVec x =
        ∑ a : p ⊕ q, ∑ b : p ⊕ q, x a * (∫ y, s y a * s y b ∂μ) * x b := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, hM, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hdot]
    have hpull : ∑ a : p ⊕ q, ∑ b : p ⊕ q, x a * (∫ y, s y a * s y b ∂μ) * x b =
        ∫ y, ∑ a : p ⊕ q, ∑ b : p ⊕ q, x a * (s y a * s y b) * x b ∂μ := by
      symm
      rw [integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        ((hs_int a b).const_mul (x a)).mul_const (x b)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun b _ ↦
        ((hs_int a b).const_mul (x a)).mul_const (x b)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [integral_mul_const, integral_const_mul]
    rw [hpull]
    refine integral_nonneg fun y ↦ ?_
    have hsq : ∑ a : p ⊕ q, ∑ b : p ⊕ q, x a * (s y a * s y b) * x b =
        (∑ a : p ⊕ q, x a * s y a) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsq]
    exact sq_nonneg _

end CanonicalDefs

end

end Papers.arxiv_2402_05708
