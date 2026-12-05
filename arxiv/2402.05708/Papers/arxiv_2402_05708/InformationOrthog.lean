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

public import PaperLib.Analysis.Convex.SublevelCoercivity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.FisherInfo
public import Papers.arxiv_2402_05708.GeneralConsistency

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Block Matrix Inversion, Cox–Wong Consistency, Orthogonalization, and Neyman Orthogonality

This module formalizes block Fisher matrix inversion and Schur-complement identities, orthogonal
sandwich block collapse, Neyman orthogonality (`§3.4`), Proposition 1.2 (`propCoxWong`) and its
three-block second-nuisance extension on `fisherInfoMatrix`, and Proposition 1.3 / Corollary 1.1
(`propOrthog`, `corollOrthog`) from Battey and Reid (`arXiv:2402.05708`, §1.1–§1.2, §3.4, and
Appendix A.2).

## Main declarations

- `isUnit_schurComplementInfo_of_isUnit`, `inv_blockInfo_toBlocks₁₁_eq_schur_inv`,
  `inv_blockInfo_toBlocks₁₂_eq`, `inv_blockInfo_diag`, `inv_blockInfo_diag_toBlocks₁₁`,
  `sandwich_toBlocks₁₁_of_orthogonal`, `propCoxWong_iff_neymanScore_zero`: block Fisher matrix
  inversion, orthogonal sandwich block reduction, and Neyman-orthogonality equivalence.
- `propCoxWong_scalar_equiv`, `propCoxWong_of_exists_nuisance_crit`,
  `propCoxWong_of_exists_nuisance_crit_of_posDef`, `propCoxWong_univ`,
  `propConsistency_implies_propCoxWong`, `inv_blockInfo_threeBlock_orthog`,
  `propCoxWong_second_nuisance`: Cox–Wong consistency on `fisherInfoMatrix` and its three-block
  second-nuisance extension.
- `propOrthog`, `propOrthog_fisherInfoPsiLam`, `corollOrthog_global`,
  `corollOrthog_global_fisherInfo`, `corollOrthog_localPsi`, `corollOrthog_localLambda`:
  sufficient-statistic Fisher information equality and induced `m`-orthogonality.

## Source correspondence

- `main.tex:195-223`, `697-735`: `propCoxWong_*`,
  `propConsistency_implies_propCoxWong`, `inv_blockInfo_threeBlock_orthog`,
  `propCoxWong_second_nuisance`.
- `main.tex:230-236`: `propOrthog`,
  `propOrthog_fisherInfoPsiLam`, `corollOrthog_*`.
- `main.tex:607-611`, `648-665`:
  `sandwich_toBlocks₁₁_of_orthogonal`, `propCoxWong_iff_neymanScore_zero`.
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Matrix

public section

private lemma strictConcaveOn_snd_of_prod {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E × F → ℝ}
    {Ψ : Set E} {Λ : Set F} {ψ : E} (hL : StrictConcaveOn ℝ (Ψ ×ˢ Λ) L) (hψ : ψ ∈ Ψ) :
    StrictConcaveOn ℝ Λ (fun lam ↦ L (ψ, lam)) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  · have hmem := hL.1 (Set.mk_mem_prod hψ hx) (Set.mk_mem_prod hψ hy) ha hb hab
    simpa [Convex.combo_self hab] using hmem.2
  · have hne : (ψ, x) ≠ (ψ, y) := fun h ↦ hxy (congrArg Prod.snd h)
    simpa [Convex.combo_self hab] using
      hL.2 (Set.mk_mem_prod hψ hx) (Set.mk_mem_prod hψ hy) hne ha hb hab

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

/-! ### Block Fisher information, Schur complement, Sandwich block & Neyman orthogonality -/

section BlockMatrixIdentities

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- Under `IsUnit (blockInfo ...)` and `IsUnit i_ll`, the Schur complement
`schurComplementInfo i_pp i_pl i_lp i_ll` is a unit. -/
theorem isUnit_schurComplementInfo_of_isUnit (i_pp : Matrix p p ℝ) (i_pl : Matrix p q ℝ)
    (i_lp : Matrix q p ℝ) (i_ll : Matrix q q ℝ)
    (hi : IsUnit (blockInfo i_pp i_pl i_lp i_ll)) (hll : IsUnit i_ll) :
    IsUnit (schurComplementInfo i_pp i_pl i_lp i_ll) := by
  cases hll.nonempty_invertible
  rw [blockInfo_def] at hi
  rw [schurComplementInfo_def, ← Matrix.invOf_eq_nonsing_inv]
  exact Matrix.isUnit_fromBlocks_iff_of_invertible₂₂.mp hi

/-- Top-left block of `(blockInfo i_pp i_pl i_lp i_ll)⁻¹` equals the inverse Schur complement
`(schurComplementInfo i_pp i_pl i_lp i_ll)⁻¹`. -/
theorem inv_blockInfo_toBlocks₁₁_eq_schur_inv (i_pp : Matrix p p ℝ) (i_pl : Matrix p q ℝ)
    (i_lp : Matrix q p ℝ) (i_ll : Matrix q q ℝ)
    (hi : IsUnit (blockInfo i_pp i_pl i_lp i_ll)) (hll : IsUnit i_ll) :
    (blockInfo i_pp i_pl i_lp i_ll)⁻¹.toBlocks₁₁ =
      (schurComplementInfo i_pp i_pl i_lp i_ll)⁻¹ := by
  rw [blockInfo_def] at hi ⊢
  cases hi.nonempty_invertible
  cases hll.nonempty_invertible
  have := Matrix.invertibleOfFromBlocks₂₂Invertible i_pp i_pl i_lp i_ll
  rw [schurComplementInfo_def, ← Matrix.invOf_eq_nonsing_inv i_ll,
    ← Matrix.invOf_eq_nonsing_inv (Matrix.fromBlocks i_pp i_pl i_lp i_ll),
    ← Matrix.invOf_eq_nonsing_inv (i_pp - i_pl * ⅟i_ll * i_lp),
    Matrix.invOf_fromBlocks₂₂_eq, Matrix.toBlocks_fromBlocks₁₁]

/-- Top-right block of `(blockInfo i_pp i_pl i_lp i_ll)⁻¹` equals
`-(schurComplementInfo i_pp i_pl i_lp i_ll)⁻¹ * i_pl * i_ll⁻¹`. -/
theorem inv_blockInfo_toBlocks₁₂_eq (i_pp : Matrix p p ℝ) (i_pl : Matrix p q ℝ)
    (i_lp : Matrix q p ℝ) (i_ll : Matrix q q ℝ)
    (hi : IsUnit (blockInfo i_pp i_pl i_lp i_ll)) (hll : IsUnit i_ll) :
    (blockInfo i_pp i_pl i_lp i_ll)⁻¹.toBlocks₁₂ =
      -((schurComplementInfo i_pp i_pl i_lp i_ll)⁻¹ * i_pl * i_ll⁻¹) := by
  rw [blockInfo_def] at hi ⊢
  cases hi.nonempty_invertible
  cases hll.nonempty_invertible
  have := Matrix.invertibleOfFromBlocks₂₂Invertible i_pp i_pl i_lp i_ll
  rw [schurComplementInfo_def, ← Matrix.invOf_eq_nonsing_inv i_ll,
    ← Matrix.invOf_eq_nonsing_inv (Matrix.fromBlocks i_pp i_pl i_lp i_ll),
    ← Matrix.invOf_eq_nonsing_inv (i_pp - i_pl * ⅟i_ll * i_lp),
    Matrix.invOf_fromBlocks₂₂_eq, Matrix.toBlocks_fromBlocks₁₂]

/-- Inverse of a block-diagonal Fisher information matrix `blockInfo i_pp 0 0 i_ll`. -/
theorem inv_blockInfo_diag (i_pp : Matrix p p ℝ) (i_ll : Matrix q q ℝ)
    (hpp : IsUnit i_pp) (hll : IsUnit i_ll) :
    (blockInfo i_pp 0 0 i_ll)⁻¹ = Matrix.fromBlocks i_pp⁻¹ 0 0 i_ll⁻¹ := by
  rw [blockInfo_def, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (iff_of_true hpp hll)]
  simp

/-- Top-left block of `(blockInfo i_pp 0 0 i_ll)⁻¹` equals `i_pp⁻¹`. -/
theorem inv_blockInfo_diag_toBlocks₁₁ (i_pp : Matrix p p ℝ) (i_ll : Matrix q q ℝ)
    (hpp : IsUnit i_pp) (hll : IsUnit i_ll) :
    (blockInfo i_pp 0 0 i_ll)⁻¹.toBlocks₁₁ = i_pp⁻¹ := by
  rw [inv_blockInfo_diag i_pp i_ll hpp hll, Matrix.toBlocks_fromBlocks₁₁]

/-- **Sandwich variance under parameter orthogonality (`main.tex:607-611`)**: when `i_pl = 0` and
`i_lp = 0`, the `(ψ, ψ)` block of the sandwich covariance matrix `i⁻¹ q i⁻¹` reduces to
`i_pp⁻¹ * q_mat.toBlocks₁₁ * i_pp⁻¹`. -/
theorem sandwich_toBlocks₁₁_of_orthogonal (i_pp : Matrix p p ℝ) (i_ll : Matrix q q ℝ)
    (q_mat : Matrix (p ⊕ q) (p ⊕ q) ℝ) (hpp : IsUnit i_pp) (hll : IsUnit i_ll) :
    ((blockInfo i_pp 0 0 i_ll)⁻¹ * q_mat * (blockInfo i_pp 0 0 i_ll)⁻¹).toBlocks₁₁ =
      i_pp⁻¹ * q_mat.toBlocks₁₁ * i_pp⁻¹ := by
  rw [inv_blockInfo_diag i_pp i_ll hpp hll]
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks q_mat]
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.toBlocks_fromBlocks₁₁]

/-- **Equivalence with Neyman-orthogonal score (`main.tex:658-665`)**:
under invertibility of `blockInfo` and `i_ll`, the Cox–Wong condition
`i^{ψψ} g_ψ + i^{ψλ} g_λ = 0` is equivalent to vanishing of
`neymanScore i_pl i_ll g_psi g_lam`. -/
theorem propCoxWong_iff_neymanScore_zero (i_pp : Matrix p p ℝ) (i_pl : Matrix p q ℝ)
    (i_lp : Matrix q p ℝ) (i_ll : Matrix q q ℝ) (g_psi : p → ℝ) (g_lam : q → ℝ)
    (hi : IsUnit (blockInfo i_pp i_pl i_lp i_ll)) (hll : IsUnit i_ll) :
    (blockInfo i_pp i_pl i_lp i_ll)⁻¹.toBlocks₁₁ *ᵥ g_psi +
      (blockInfo i_pp i_pl i_lp i_ll)⁻¹.toBlocks₁₂ *ᵥ g_lam = 0 ↔
      neymanScore i_pl i_ll g_psi g_lam = 0 := by
  have hS : IsUnit (schurComplementInfo i_pp i_pl i_lp i_ll) :=
    isUnit_schurComplementInfo_of_isUnit i_pp i_pl i_lp i_ll hi hll
  have hSinv : IsUnit (schurComplementInfo i_pp i_pl i_lp i_ll)⁻¹ :=
    Matrix.isUnit_nonsing_inv_iff.mpr hS
  rw [inv_blockInfo_toBlocks₁₁_eq_schur_inv _ _ _ _ hi hll,
    inv_blockInfo_toBlocks₁₂_eq _ _ _ _ hi hll,
    Matrix.neg_mulVec, ← sub_eq_add_neg, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec g_lam _ (i_pl * i_ll⁻¹),
    ← Matrix.mulVec_sub, ← neymanScore_def]
  exact ⟨fun h ↦ (Matrix.mulVec_injective_of_isUnit hSinv) (by simpa using h),
    fun h ↦ by simp [h]⟩

end BlockMatrixIdentities

/-! ### Cox–Wong consistency (`propCoxWong`), second nuisance, and Euclidean coercivity -/

section PropCoxWong

/-- **Scalar reduction of Cox–Wong consistency (`main.tex:216`, `732`)**: for `1 × 1` Fisher
information blocks with `i_pp * i_ll - i_pl ^ 2 ≠ 0` and `i_lp = i_pl`, the block condition
`i^{ψψ} g_ψ + i^{ψλ} g_λ = 0` reduces to `i_ll * g_ψ = i_pl * g_λ`. -/
theorem propCoxWong_scalar_equiv (i_pp i_pl i_ll g_psi g_lam : ℝ)
    (hdet : i_pp * i_ll - i_pl ^ 2 ≠ 0) :
    let M := blockInfo (Matrix.of fun _ _ : Unit ↦ i_pp) (Matrix.of fun _ _ : Unit ↦ i_pl)
      (Matrix.of fun _ _ : Unit ↦ i_pl) (Matrix.of fun _ _ : Unit ↦ i_ll)
    M⁻¹.toBlocks₁₁ () () * g_psi + M⁻¹.toBlocks₁₂ () () * g_lam = 0 ↔
      i_ll * g_psi = i_pl * g_lam := by
  intro M
  set d := i_pp * i_ll - i_pl ^ 2
  have hd : d ≠ 0 := hdet
  let N : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ d⁻¹ * i_ll) (Matrix.of fun _ _ ↦ -d⁻¹ * i_pl)
      (Matrix.of fun _ _ ↦ -d⁻¹ * i_pl) (Matrix.of fun _ _ ↦ d⁻¹ * i_pp)
  have hMN : N * M = 1 := by
    rw [← Matrix.fromBlocks_one]
    simp only [M, N, blockInfo_def, Matrix.fromBlocks_multiply]
    congr 1 <;> ext _ _ <;> simp [Matrix.mul_apply] <;> field_simp [hd] <;> ring
  rw [Matrix.inv_eq_left_inv hMN]
  simp only [N, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂, Matrix.of_apply]
  have hmul : d⁻¹ * i_ll * g_psi + -d⁻¹ * i_pl * g_lam = d⁻¹ * (i_ll * g_psi - i_pl * g_lam) := by
    ring
  rw [hmul, mul_eq_zero, or_iff_right (inv_ne_zero hd), sub_eq_zero]

/-- **Cox–Wong consistency (`propCoxWong`, `main.tex:215-217`), conditional on a nuisance critical
point**: on convex `Ψ ×ˢ Λ` with unique score limit `(ψ₀, lam₀)` and a nuisance critical point
`lam' ∈ Λ` at `ψStar`, if the `(ψ, ψ)` block of `(fisherInfoMatrix μ ℓ ψStar lam)⁻¹` is a unit
and the Cox–Wong condition `i^{ψψ} g_ψ + i^{ψλ} g_λ = 0` holds across `Λ`, then `ψ₀ = ψStar`. -/
theorem propCoxWong_of_exists_nuisance_crit {p q 𝒴 : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [MeasurableSpace 𝒴] {μ : Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {Ψ : Set (EuclideanSpace ℝ p)} {Λ : Set (EuclideanSpace ℝ q)}
    {ψ₀ ψStar : EuclideanSpace ℝ p} {lam₀ : EuclideanSpace ℝ q}
    (hstrict : StrictConcaveOn ℝ (Ψ ×ˢ Λ)
      (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦ ∫ y, ℓ x.1 x.2 y ∂μ))
    (hlim : IsScoreLimit μ ℓ Ψ Λ ψ₀ lam₀) (hψStar : ψStar ∈ Ψ)
    (hlam_crit : ∃ lam' ∈ Λ, expectedScoreLambda μ ℓ ψStar lam' = 0)
    (hderiv₀ : HasFDerivAt (fun x ↦ ∫ y, ℓ x.1 x.2 y ∂μ)
      ((expectedScorePsi μ ℓ ψ₀ lam₀).coprod (expectedScoreLambda μ ℓ ψ₀ lam₀)) (ψ₀, lam₀))
    (hderivStar : ∀ lam ∈ Λ, HasFDerivAt (fun x ↦ ∫ y, ℓ x.1 x.2 y ∂μ)
      ((expectedScorePsi μ ℓ ψStar lam).coprod (expectedScoreLambda μ ℓ ψStar lam))
      (ψStar, lam))
    (hinv₁₁ : ∀ lam ∈ Λ, IsUnit ((fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₁))
    (hcox : ∀ lam ∈ Λ,
      (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₁ *ᵥ
        (fun j ↦ expectedScorePsi μ ℓ ψStar lam (EuclideanSpace.single j 1)) +
      (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₂ *ᵥ
        (fun k ↦ expectedScoreLambda μ ℓ ψStar lam (EuclideanSpace.single k 1)) = 0) :
    ψ₀ = ψStar := by
  obtain ⟨lam', hlam', hcrit⟩ := hlam_crit
  have hglam0 : (fun k ↦ expectedScoreLambda μ ℓ ψStar lam' (EuclideanSpace.single k 1)) = 0 := by
    ext k; simp [hcrit]
  have hcox' := hcox lam' hlam'
  rw [hglam0, Matrix.mulVec_zero, add_zero] at hcox'
  have hgpsi0 : (fun j ↦ expectedScorePsi μ ℓ ψStar lam' (EuclideanSpace.single j 1)) = 0 :=
    Matrix.mulVec_injective_of_isUnit (hinv₁₁ lam' hlam') (by simpa using hcox')
  have hpsi_crit : expectedScorePsi μ ℓ ψStar lam' = 0 :=
    clm_eq_zero_of_apply_single fun j ↦ congrFun hgpsi0 j
  rw [isScoreLimit_iff] at hlim
  rcases hlim with ⟨hψ₀, hlam₀, hscore_psi₀, hscore_lam₀⟩
  have hcop0 : ((0 : EuclideanSpace ℝ p →L[ℝ] ℝ).coprod
      (0 : EuclideanSpace ℝ q →L[ℝ] ℝ)) = 0 := ContinuousLinearMap.ext fun _ ↦ by simp
  have hder₀' : HasFDerivAt (fun x ↦ ∫ y, ℓ x.1 x.2 y ∂μ)
      (0 : EuclideanSpace ℝ p × EuclideanSpace ℝ q →L[ℝ] ℝ) (ψ₀, lam₀) := by
    have hd := hderiv₀
    rwa [hscore_psi₀, hscore_lam₀, hcop0] at hd
  have hderS' : HasFDerivAt (fun x ↦ ∫ y, ℓ x.1 x.2 y ∂μ)
      (0 : EuclideanSpace ℝ p × EuclideanSpace ℝ q →L[ℝ] ℝ) (ψStar, lam') := by
    have hd := hderivStar lam' hlam'
    rwa [hpsi_crit, hcrit, hcop0] at hd
  exact congrArg Prod.fst (eq_of_strictConcaveOn_hasFDerivAt_zero hstrict
    (Set.mk_mem_prod hψ₀ hlam₀) (Set.mk_mem_prod hψStar hlam') hder₀' hderS')

/-- **Positive-definite Fisher information version of Cox–Wong consistency**: positive definiteness
of `fisherInfoMatrix μ ℓ ψStar lam` automatically ensures invertibility of `i^{ψψ}`. -/
theorem propCoxWong_of_exists_nuisance_crit_of_posDef {p q 𝒴 : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [MeasurableSpace 𝒴] {μ : Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {Ψ : Set (EuclideanSpace ℝ p)} {Λ : Set (EuclideanSpace ℝ q)}
    {ψ₀ ψStar : EuclideanSpace ℝ p} {lam₀ : EuclideanSpace ℝ q}
    (hstrict : StrictConcaveOn ℝ (Ψ ×ˢ Λ)
      (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦ ∫ y, ℓ x.1 x.2 y ∂μ))
    (hlim : IsScoreLimit μ ℓ Ψ Λ ψ₀ lam₀) (hψStar : ψStar ∈ Ψ)
    (hlam_crit : ∃ lam' ∈ Λ, expectedScoreLambda μ ℓ ψStar lam' = 0)
    (hderiv₀ : HasFDerivAt (fun x ↦ ∫ y, ℓ x.1 x.2 y ∂μ)
      ((expectedScorePsi μ ℓ ψ₀ lam₀).coprod (expectedScoreLambda μ ℓ ψ₀ lam₀)) (ψ₀, lam₀))
    (hderivStar : ∀ lam ∈ Λ, HasFDerivAt (fun x ↦ ∫ y, ℓ x.1 x.2 y ∂μ)
      ((expectedScorePsi μ ℓ ψStar lam).coprod (expectedScoreLambda μ ℓ ψStar lam))
      (ψStar, lam))
    (hpos : ∀ lam ∈ Λ, (fisherInfoMatrix μ ℓ ψStar lam).PosDef)
    (hcox : ∀ lam ∈ Λ,
      (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₁ *ᵥ
        (fun j ↦ expectedScorePsi μ ℓ ψStar lam (EuclideanSpace.single j 1)) +
      (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₂ *ᵥ
        (fun k ↦ expectedScoreLambda μ ℓ ψStar lam (EuclideanSpace.single k 1)) = 0) :
    ψ₀ = ψStar :=
  propCoxWong_of_exists_nuisance_crit hstrict hlim hψStar hlam_crit hderiv₀ hderivStar
    (fun lam hlam ↦ ((hpos lam hlam).inv.submatrix Sum.inl_injective).isUnit) hcox

/-- **Global-space Cox–Wong consistency (`propCoxWong`, `main.tex:215-217`)**: on all of
`EuclideanSpace ℝ p × EuclideanSpace ℝ q`, superlevel compactness yields existence of the
constrained nuisance maximizer `lam'` at `ψStar` automatically. -/
theorem propCoxWong_univ {p q 𝒴 : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [MeasurableSpace 𝒴] {μ : Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψ₀ ψStar : EuclideanSpace ℝ p} {lam₀ : EuclideanSpace ℝ q}
    (hstrict : StrictConcaveOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦ ∫ y, ℓ x.1 x.2 y ∂μ))
    (hlim : IsScoreLimit μ ℓ Set.univ Set.univ ψ₀ lam₀)
    (hderiv₀ : HasFDerivAt (fun x ↦ ∫ y, ℓ x.1 x.2 y ∂μ)
      ((expectedScorePsi μ ℓ ψ₀ lam₀).coprod (expectedScoreLambda μ ℓ ψ₀ lam₀)) (ψ₀, lam₀))
    (hderivStar : ∀ lam : EuclideanSpace ℝ q, HasFDerivAt (fun x ↦ ∫ y, ℓ x.1 x.2 y ∂μ)
      ((expectedScorePsi μ ℓ ψStar lam).coprod (expectedScoreLambda μ ℓ ψStar lam))
      (ψStar, lam))
    (hinv₁₁ : ∀ lam : EuclideanSpace ℝ q,
      IsUnit ((fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₁))
    (hcox : ∀ lam : EuclideanSpace ℝ q,
      (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₁ *ᵥ
        (fun j ↦ expectedScorePsi μ ℓ ψStar lam (EuclideanSpace.single j 1)) +
      (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₂ *ᵥ
        (fun k ↦ expectedScoreLambda μ ℓ ψStar lam (EuclideanSpace.single k 1)) = 0) :
    ψ₀ = ψStar := by
  let L : EuclideanSpace ℝ p × EuclideanSpace ℝ q → ℝ := fun x ↦ ∫ y, ℓ x.1 x.2 y ∂μ
  have hlim' := (isScoreLimit_iff _ _ _ _ _ _).mp hlim
  have hcop0 : ((0 : EuclideanSpace ℝ p →L[ℝ] ℝ).coprod
      (0 : EuclideanSpace ℝ q →L[ℝ] ℝ)) = 0 := ContinuousLinearMap.ext fun _ ↦ by simp
  have hderiv₀_zero :
      HasFDerivAt L (0 : EuclideanSpace ℝ p × EuclideanSpace ℝ q →L[ℝ] ℝ) (ψ₀, lam₀) := by
    have hd := hderiv₀
    rwa [hlim'.2.2.1, hlim'.2.2.2, hcop0] at hd
  let C : ℝ := L (ψStar, lam₀)
  have hK_full : IsCompact {x : EuclideanSpace ℝ p × EuclideanSpace ℝ q | C ≤ L x} :=
    Convex.isCompact_superlevel_of_hasFDerivAt_zero_of_strictConcaveOn hstrict.concaveOn
      hderiv₀_zero zero_lt_one (hstrict.subset (Set.subset_univ _) (convex_ball _ _)) C
  have hK_slice : IsCompact ({x : EuclideanSpace ℝ p × EuclideanSpace ℝ q | C ≤ L x} ∩
      ({ψStar} ×ˢ Set.univ)) :=
    hK_full.inter_right (isClosed_singleton.prod isClosed_univ)
  have hK_lam : IsCompact {lam : EuclideanSpace ℝ q | C ≤ L (ψStar, lam)} := by
    have himg : Prod.snd '' ({x : EuclideanSpace ℝ p × EuclideanSpace ℝ q | C ≤ L x} ∩
        ({ψStar} ×ˢ Set.univ)) = {lam : EuclideanSpace ℝ q | C ≤ L (ψStar, lam)} := by
      ext lam; constructor
      · rintro ⟨⟨ψ, lam'⟩, ⟨hL, hψ, _⟩, rfl⟩
        rw [Set.mem_singleton_iff] at hψ
        dsimp only at hψ
        rw [hψ] at hL
        exact hL
      · intro hL; exact ⟨(ψStar, lam), ⟨hL, Set.mem_singleton _, Set.mem_univ _⟩, rfl⟩
    rw [← himg]
    exact hK_slice.image continuous_snd
  have hstrict_prod : StrictConcaveOn ℝ (Set.univ ×ˢ Set.univ) L := by
    simpa [Set.univ_prod_univ] using hstrict
  have hslice_cont : Continuous (fun lam ↦ L (ψStar, lam)) := continuousOn_univ.mp
    ((strictConcaveOn_snd_of_prod hstrict_prod (Set.mem_univ ψStar)).concaveOn.continuousOn
      isOpen_univ)
  obtain ⟨lam', hlam'_mem, hlam'_max⟩ := hK_lam.exists_isMaxOn
    ⟨lam₀, show C ≤ L (ψStar, lam₀) from le_rfl⟩ hslice_cont.continuousOn
  have hglobal_max : IsMaxOn (fun lam ↦ L (ψStar, lam)) Set.univ lam' := fun lam _ ↦ by
    by_cases hmem : lam ∈ {lam : EuclideanSpace ℝ q | C ≤ L (ψStar, lam)}
    · exact hlam'_max hmem
    · change ¬ C ≤ L (ψStar, lam) at hmem
      rw [not_le] at hmem
      exact hmem.le.trans hlam'_mem
  have hderiv_lam' : HasFDerivAt (fun lam ↦ L (ψStar, lam))
      (expectedScoreLambda μ ℓ ψStar lam') lam' := by
    have hcomp : HasFDerivAt ((fun x ↦ L x) ∘ Prod.mk ψStar)
        (((expectedScorePsi μ ℓ ψStar lam').coprod (expectedScoreLambda μ ℓ ψStar lam')).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ p) (EuclideanSpace ℝ q))) lam' :=
      (hderivStar lam').comp lam' (hasFDerivAt_prodMk_right ψStar lam')
    rw [ContinuousLinearMap.coprod_comp_inr] at hcomp
    exact hcomp
  have hcrit : expectedScoreLambda μ ℓ ψStar lam' = 0 :=
    IsLocalMax.hasFDerivAt_eq_zero (hglobal_max.isLocalMax Filter.univ_mem) hderiv_lam'
  exact propCoxWong_of_exists_nuisance_crit hstrict_prod hlim (Set.mem_univ _)
    ⟨lam', Set.mem_univ _, hcrit⟩ hderiv₀ (fun lam _ ↦ hderivStar lam)
    (fun lam _ ↦ hinv₁₁ lam) (fun lam _ ↦ hcox lam)

/-- **Local `m`-orthogonality consistency implies the Cox–Wong condition (`main.tex:219`)**:
local orthogonality `ψStar ⊥_m Λ` forces `fisherInfoPsiLam μ ℓ ψStar lam = 0`, which yields
`i^{ψλ} = (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₂ = 0`, and together with
`expectedScorePsi μ ℓ ψStar lam₀ = 0` gives `g_ψ = 0`, the Cox–Wong condition across `Λ`, and
consistency `ψ₀ = ψStar`. -/
theorem propConsistency_implies_propCoxWong {p q 𝒴 : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [MeasurableSpace 𝒴] {μ : Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {Ψ : Set (EuclideanSpace ℝ p)} {Λ : Set (EuclideanSpace ℝ q)}
    {ψ₀ ψStar : EuclideanSpace ℝ p} {lam₀ : EuclideanSpace ℝ q}
    (hstrict : StrictConcaveOn ℝ (Ψ ×ˢ Λ)
      (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦ ∫ y, ℓ x.1 x.2 y ∂μ))
    (hlim : IsScoreLimit μ ℓ Ψ Λ ψ₀ lam₀) (hψStar : ψStar ∈ Ψ)
    (hΛ_open : IsOpen Λ) (hΛ_conv : Convex ℝ Λ)
    (hlam_crit : ∃ lam' ∈ Λ, expectedScoreLambda μ ℓ ψStar lam' = 0)
    (hderiv₀ : HasFDerivAt (fun x ↦ ∫ y, ℓ x.1 x.2 y ∂μ)
      ((expectedScorePsi μ ℓ ψ₀ lam₀).coprod (expectedScoreLambda μ ℓ ψ₀ lam₀)) (ψ₀, lam₀))
    (hderivStar : ∀ lam ∈ Λ, HasFDerivAt (fun x ↦ ∫ y, ℓ x.1 x.2 y ∂μ)
      ((expectedScorePsi μ ℓ ψStar lam).coprod (expectedScoreLambda μ ℓ ψStar lam))
      (ψStar, lam))
    (hderiv_cross : ∀ lam ∈ Λ, HasFDerivAt (fun lam' ↦ expectedScorePsi μ ℓ ψStar lam')
      (expectedCrossDeriv μ ℓ ψStar lam) lam)
    (hunbiased : expectedScorePsi μ ℓ ψStar lam₀ = 0)
    (horth : IsLocalMOrthogonalPsi μ ℓ ψStar Λ)
    (hi : ∀ lam ∈ Λ, IsUnit (fisherInfoMatrix μ ℓ ψStar lam))
    (hll : ∀ lam ∈ Λ, IsUnit (fisherInfoLamLam μ ℓ ψStar lam)) :
    (∀ lam ∈ Λ, expectedScorePsi μ ℓ ψStar lam = 0) ∧
    (∀ lam ∈ Λ, (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₂ = 0) ∧
    (∀ lam ∈ Λ,
      (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₁ *ᵥ
        (fun j ↦ expectedScorePsi μ ℓ ψStar lam (EuclideanSpace.single j 1)) +
      (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₂ *ᵥ
        (fun k ↦ expectedScoreLambda μ ℓ ψStar lam (EuclideanSpace.single k 1)) = 0) ∧
    ψ₀ = ψStar := by
  have hlam₀ : lam₀ ∈ Λ := ((isScoreLimit_iff _ _ _ _ _ _).mp hlim).2.1
  have hzero_psi :=
    (propConsistency_part2_of_orthog hΛ_open hΛ_conv hlam₀ hderiv_cross horth).mp hunbiased
  have hinv12_zero : ∀ lam ∈ Λ, (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₂ = 0 := by
    intro lam hlam
    have hpl0 : fisherInfoPsiLam μ ℓ ψStar lam = 0 :=
      fisherInfoPsiLam_eq_zero_of_isMOrthogonalAt
        ((isLocalMOrthogonalPsi_iff _ _ _ _).mp horth lam hlam)
    have hi_lam : IsUnit (blockInfo (fisherInfoPsiPsi μ ℓ ψStar lam)
        (fisherInfoPsiLam μ ℓ ψStar lam) (fisherInfoLamPsi μ ℓ ψStar lam)
        (fisherInfoLamLam μ ℓ ψStar lam)) := by
      rw [← fisherInfoMatrix_def]; exact hi lam hlam
    rw [fisherInfoMatrix_def,
      inv_blockInfo_toBlocks₁₂_eq _ _ _ _ hi_lam (hll lam hlam), hpl0]
    simp
  have hcox : ∀ lam ∈ Λ,
      (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₁ *ᵥ
        (fun j ↦ expectedScorePsi μ ℓ ψStar lam (EuclideanSpace.single j 1)) +
      (fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₂ *ᵥ
        (fun k ↦ expectedScoreLambda μ ℓ ψStar lam (EuclideanSpace.single k 1)) = 0 := by
    intro lam hlam
    have hgp : (fun j ↦ expectedScorePsi μ ℓ ψStar lam (EuclideanSpace.single j 1)) = 0 := by
      ext j; simp [hzero_psi lam hlam]
    rw [hinv12_zero lam hlam, hgp, Matrix.mulVec_zero, Matrix.zero_mulVec, add_zero]
  have hinv₁₁ : ∀ lam ∈ Λ, IsUnit ((fisherInfoMatrix μ ℓ ψStar lam)⁻¹.toBlocks₁₁) := by
    intro lam hlam
    have hi_lam : IsUnit (blockInfo (fisherInfoPsiPsi μ ℓ ψStar lam)
        (fisherInfoPsiLam μ ℓ ψStar lam) (fisherInfoLamPsi μ ℓ ψStar lam)
        (fisherInfoLamLam μ ℓ ψStar lam)) := by
      rw [← fisherInfoMatrix_def]; exact hi lam hlam
    rw [fisherInfoMatrix_def,
      inv_blockInfo_toBlocks₁₁_eq_schur_inv _ _ _ _ hi_lam (hll lam hlam)]
    exact Matrix.isUnit_nonsing_inv_iff.mpr
      (isUnit_schurComplementInfo_of_isUnit _ _ _ _ hi_lam (hll lam hlam))
  exact ⟨hzero_psi, hinv12_zero, hcox,
    propCoxWong_of_exists_nuisance_crit hstrict hlim hψStar hlam_crit hderiv₀
      hderivStar hinv₁₁ hcox⟩

/-- **Three-block Fisher information inverse under second-nuisance orthogonality
(`main.tex:222`)**: when the `(ψ, λ)` block is orthogonal to the second nuisance parameter `ν`
(`0` off-diagonal blocks), the inverse information matrix decouples into `(blockInfo ...)⁻¹`
and `i_nn⁻¹`. -/
theorem inv_blockInfo_threeBlock_orthog {p q r : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype r] [DecidableEq r]
    (i_pp : Matrix p p ℝ) (i_pl : Matrix p q ℝ) (i_lp : Matrix q p ℝ) (i_ll : Matrix q q ℝ)
    (i_nn : Matrix r r ℝ)
    (hpl : IsUnit (blockInfo i_pp i_pl i_lp i_ll)) (hnn : IsUnit i_nn) :
    (blockInfo (blockInfo i_pp i_pl i_lp i_ll) 0 0 i_nn)⁻¹ =
      Matrix.fromBlocks (blockInfo i_pp i_pl i_lp i_ll)⁻¹ 0 0 i_nn⁻¹ :=
  inv_blockInfo_diag (blockInfo i_pp i_pl i_lp i_ll) i_nn hpl hnn

private lemma crossDeriv_slice_nu_eq_zero {p q r 𝒴 s : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    [MeasurableSpace 𝒴] {μ : Measure 𝒴}
    {ℓ₃ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → EuclideanSpace ℝ r → 𝒴 → ℝ}
    {pl₀ : EuclideanSpace ℝ (p ⊕ q)} {nu : EuclideanSpace ℝ r}
    (a_s : EuclideanSpace ℝ s →L[ℝ] EuclideanSpace ℝ (p ⊕ q))
    (c_s : EuclideanSpace ℝ (p ⊕ q)) (s₀ : EuclideanSpace ℝ s)
    (hc_s : c_s + a_s s₀ = pl₀)
    (hsingle : ∀ idx : s, ∃ idx' : p ⊕ q,
      a_s (EuclideanSpace.single idx 1) = EuclideanSpace.single idx' 1)
    (hC2_ln : ∀ᵐ y ∂μ, ContDiffAt ℝ 2
      (fun θ : EuclideanSpace ℝ ((p ⊕ q) ⊕ r) ↦
        ℓ₃ (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd θ).1).1
           (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd θ).1).2
           (EuclideanSpace.sumEquivProd θ).2 y)
      (EuclideanSpace.sumEquivProd.symm (pl₀, nu)))
    (hy_pn : Integrable (fun y ↦
      fderiv ℝ (fun nu' ↦ fderiv ℝ (fun pl' : EuclideanSpace ℝ (p ⊕ q) ↦
        ℓ₃ (EuclideanSpace.sumEquivProd pl').1 (EuclideanSpace.sumEquivProd pl').2 nu' y) pl₀) nu)
      μ)
    (horth_s : IsMOrthogonalAt μ (fun x nu' y ↦
      ℓ₃ (EuclideanSpace.sumEquivProd (c_s + a_s x)).1
         (EuclideanSpace.sumEquivProd (c_s + a_s x)).2 nu' y) s₀ nu)
    (m : r) (idx : s) :
    ∫ y, fderiv ℝ (fderiv ℝ (fun θ : EuclideanSpace ℝ ((p ⊕ q) ⊕ r) ↦
      ℓ₃ (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd θ).1).1
         (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd θ).1).2
         (EuclideanSpace.sumEquivProd θ).2 y))
      (EuclideanSpace.sumEquivProd.symm (pl₀, nu))
      (EuclideanSpace.single (Sum.inr m) 1)
      (sumInlCLM (a_s (EuclideanSpace.single idx 1))) ∂μ = 0 := by
  let ℓ_pl : EuclideanSpace ℝ (p ⊕ q) → EuclideanSpace ℝ r → 𝒴 → ℝ := fun pl' nu' y ↦
    ℓ₃ (EuclideanSpace.sumEquivProd pl').1 (EuclideanSpace.sumEquivProd pl').2 nu' y
  let ℓ_s : EuclideanSpace ℝ s → EuclideanSpace ℝ r → 𝒴 → ℝ := fun x nu' y ↦
    ℓ_pl (c_s + a_s x) nu' y
  let θ₃₀ := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p ⊕ q) (κ := r)).symm (pl₀, nu)
  let L₃ : 𝒴 → EuclideanSpace ℝ ((p ⊕ q) ⊕ r) → ℝ := fun y θ ↦
    ℓ_pl (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y
  let A_s : EuclideanSpace ℝ s →L[ℝ] EuclideanSpace ℝ ((p ⊕ q) ⊕ r) :=
    (sumInlCLM (p := p ⊕ q) (q := r)).comp a_s
  let C_s : EuclideanSpace ℝ ((p ⊕ q) ⊕ r) := sumInlCLM c_s
  have hC_eq : C_s + A_s s₀ + sumInrCLM nu = θ₃₀ := by
    dsimp only [C_s, A_s, θ₃₀]
    rw [ContinuousLinearMap.comp_apply, ← map_add, hc_s, ← sumEquivProd_symm_eq_add]
  have hpair_eq (y : 𝒴) (hy : ContDiffAt ℝ 2 (L₃ y) θ₃₀) (m' : r) (idx' : s) :
      fderiv ℝ (fun nu' ↦ fderiv ℝ (fun x ↦ ℓ_s x nu' y) s₀) nu
        (EuclideanSpace.single m' 1) (EuclideanSpace.single idx' 1) =
      fderiv ℝ (fderiv ℝ (L₃ y)) θ₃₀
        (EuclideanSpace.single (Sum.inr m') 1)
        (sumInlCLM (a_s (EuclideanSpace.single idx' 1))) := by
    have hy' : ContDiffAt ℝ 2 (L₃ y) (C_s + A_s s₀ + sumInrCLM nu) := hC_eq.symm ▸ hy
    have hfn (nu' : EuclideanSpace ℝ r) :
        (fun x ↦ L₃ y (C_s + A_s x + sumInrCLM nu')) = fun x ↦ ℓ_s x nu' y :=
      funext fun x ↦ by
        dsimp [C_s, A_s, ℓ_s]
        rw [← map_add]
        exact sumPair_eval (fun a b ↦ ℓ_pl a b y) (c_s + a_s x) nu'
    have hc := congrArg (fun T : EuclideanSpace ℝ r →L[ℝ] (EuclideanSpace ℝ s →L[ℝ] ℝ) ↦
      T (EuclideanSpace.single m' 1) (EuclideanSpace.single idx' 1)) (sndFDeriv_slice_cross hy')
    simp_rw [hfn] at hc
    rw [clmPairPrecomp_apply, hC_eq, sumInrCLM_single] at hc
    exact hc
  have hint_s : Integrable (fun y ↦
      fderiv ℝ (fun nu' ↦ fderiv ℝ (fun x ↦ ℓ_s x nu' y) s₀) nu) μ := by
    refine integrable_clm_of_apply_single fun m' idx' ↦ ?_
    obtain ⟨a', ha'⟩ := hsingle idx'
    have hcomp_int : Integrable (fun y ↦ fderiv ℝ (fun nu' ↦ fderiv ℝ (fun pl' ↦ ℓ_pl pl' nu' y)
        pl₀) nu (EuclideanSpace.single m' 1) (EuclideanSpace.single a' 1)) μ :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a' 1 : EuclideanSpace ℝ (p ⊕ q))).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (p ⊕ q) →L[ℝ] ℝ)
          (EuclideanSpace.single m' 1))).integrable_comp hy_pn
    have hae : (fun y ↦ fderiv ℝ (fun nu' ↦ fderiv ℝ (fun x ↦ ℓ_s x nu' y) s₀) nu
        (EuclideanSpace.single m' 1) (EuclideanSpace.single idx' 1)) =ᵐ[μ] fun y ↦
        fderiv ℝ (fun nu' ↦ fderiv ℝ (fun pl' ↦ ℓ_pl pl' nu' y) pl₀) nu
          (EuclideanSpace.single m' 1) (EuclideanSpace.single a' 1) := by
      filter_upwards [hC2_ln] with y hy
      have hy2 : ContDiffAt ℝ 2 (L₃ y) (0 + sumInlCLM pl₀ + sumInrCLM nu) := by
        rwa [zero_add, ← sumEquivProd_symm_eq_add]
      have hfn2 (nu' : EuclideanSpace ℝ r) :
          (fun pl' ↦ L₃ y (0 + sumInlCLM pl' + sumInrCLM nu')) = fun pl' ↦ ℓ_pl pl' nu' y :=
        funext fun pl' ↦ by rw [zero_add]; exact sumPair_eval (fun a b ↦ ℓ_pl a b y) pl' nu'
      have hc2 := congrArg (fun T : EuclideanSpace ℝ r →L[ℝ] (EuclideanSpace ℝ (p ⊕ q) →L[ℝ] ℝ) ↦
        T (EuclideanSpace.single m' 1) (EuclideanSpace.single a' 1)) (sndFDeriv_slice_cross hy2)
      simp_rw [hfn2] at hc2
      rw [clmPairPrecomp_apply, sumInlCLM_single, sumInrCLM_single,
        show 0 + sumInlCLM pl₀ + sumInrCLM nu = θ₃₀ by rw [zero_add, ← sumEquivProd_symm_eq_add]]
        at hc2
      rw [hpair_eq y hy m' idx', ha', sumInlCLM_single, hc2]
    exact hcomp_int.congr hae.symm
  have hae_m : (fun y ↦ fderiv ℝ (fderiv ℝ (L₃ y)) θ₃₀ (EuclideanSpace.single (Sum.inr m) 1)
      (sumInlCLM (a_s (EuclideanSpace.single idx 1)))) =ᵐ[μ] fun y ↦
      fderiv ℝ (fun nu' ↦ fderiv ℝ (fun x ↦ ℓ_s x nu' y) s₀) nu
        (EuclideanSpace.single m 1) (EuclideanSpace.single idx 1) := by
    filter_upwards [hC2_ln] with y hy
    exact (hpair_eq y hy m idx).symm
  have h0 := (isMOrthogonalAt_iff _ _ _ _).mp horth_s
  rw [integral_congr_ae hae_m]
  let ev1 := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ s →L[ℝ] ℝ)
    (EuclideanSpace.single m (1 : ℝ))
  have h1 := ContinuousLinearMap.integral_apply hint_s (EuclideanSpace.single m (1 : ℝ))
  have h2 := ContinuousLinearMap.integral_apply (ev1.integrable_comp hint_s)
    (EuclideanSpace.single idx (1 : ℝ))
  change (∫ y, fderiv ℝ (fun nu' ↦ fderiv ℝ (fun x ↦ ℓ_s x nu' y) s₀) nu
      (EuclideanSpace.single m (1 : ℝ)) ∂μ) (EuclideanSpace.single idx (1 : ℝ)) =
    ∫ y, fderiv ℝ (fun nu' ↦ fderiv ℝ (fun x ↦ ℓ_s x nu' y) s₀) nu
      (EuclideanSpace.single m (1 : ℝ)) (EuclideanSpace.single idx (1 : ℝ)) ∂μ at h2
  have h3 := ((congrArg (fun f ↦ f (EuclideanSpace.single idx (1 : ℝ))) h1).trans h2).symm
  rw [← expectedCrossDeriv_def, h0] at h3
  simpa using h3

/-- **Second-nuisance extension of Cox–Wong consistency (`main.tex:222`)**: with a second
nuisance parameter `ν ∈ 𝒩` orthogonal to both `ψStar` and `Λ` (`ψStar ⊥_m 𝒩` and `Λ ⊥_m 𝒩`),
the three-block Fisher information matrix `I₃` on `(p ⊕ q) ⊕ r` has zero off-diagonal `ν`-blocks,
its inverse decouples via `inv_blockInfo_threeBlock_orthog`, the three-block Cox–Wong identity
holds across `Λ ×ˢ 𝒩` from the `(ψ, λ)`-block Cox–Wong condition, and `ψ₀ = ψStar`. -/
theorem propCoxWong_second_nuisance {p q r 𝒴 : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype r] [DecidableEq r] [MeasurableSpace 𝒴] {μ : Measure 𝒴}
    {ℓ₃ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → EuclideanSpace ℝ r → 𝒴 → ℝ}
    {Ψ : Set (EuclideanSpace ℝ p)} {Λ : Set (EuclideanSpace ℝ q)}
    {𝒩 : Set (EuclideanSpace ℝ r)} {ψ₀ ψStar : EuclideanSpace ℝ p}
    {lam₀ : EuclideanSpace ℝ q} {nu₀ : EuclideanSpace ℝ r}
    (hstrict : StrictConcaveOn ℝ (Ψ ×ˢ (Λ ×ˢ 𝒩))
      (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q × EuclideanSpace ℝ r ↦
        ∫ y, ℓ₃ x.1 x.2.1 x.2.2 y ∂μ))
    (hlim : IsScoreLimit μ (fun ψ (p' : EuclideanSpace ℝ q × EuclideanSpace ℝ r) y ↦
      ℓ₃ ψ p'.1 p'.2 y) Ψ (Λ ×ˢ 𝒩) ψ₀ (lam₀, nu₀))
    (hψStar : ψStar ∈ Ψ)
    (hcrit : ∃ lam' ∈ Λ, ∃ nu' ∈ 𝒩,
      expectedScoreLambda μ (fun ψ lam y ↦ ℓ₃ ψ lam nu' y) ψStar lam' = 0 ∧
      expectedScoreLambda μ (fun ψ nu y ↦ ℓ₃ ψ lam' nu y) ψStar nu' = 0)
    (hderiv₀ : HasFDerivAt (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q × EuclideanSpace ℝ r ↦
        ∫ y, ℓ₃ x.1 x.2.1 x.2.2 y ∂μ)
      ((expectedScorePsi μ (fun ψ (p' : EuclideanSpace ℝ q × EuclideanSpace ℝ r) y ↦
          ℓ₃ ψ p'.1 p'.2 y) ψ₀ (lam₀, nu₀)).coprod
        (expectedScoreLambda μ (fun ψ (p' : EuclideanSpace ℝ q × EuclideanSpace ℝ r) y ↦
          ℓ₃ ψ p'.1 p'.2 y) ψ₀ (lam₀, nu₀))) (ψ₀, (lam₀, nu₀)))
    (hderivStar : ∀ lam ∈ Λ, ∀ nu ∈ 𝒩,
      HasFDerivAt (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q × EuclideanSpace ℝ r ↦
          ∫ y, ℓ₃ x.1 x.2.1 x.2.2 y ∂μ)
        ((expectedScorePsi μ (fun ψ (p' : EuclideanSpace ℝ q × EuclideanSpace ℝ r) y ↦
            ℓ₃ ψ p'.1 p'.2 y) ψStar (lam, nu)).coprod
          (expectedScoreLambda μ (fun ψ (p' : EuclideanSpace ℝ q × EuclideanSpace ℝ r) y ↦
            ℓ₃ ψ p'.1 p'.2 y) ψStar (lam, nu))) (ψStar, (lam, nu)))
    (hderiv_lam : ∀ lam ∈ Λ, ∀ nu ∈ 𝒩,
      HasFDerivAt (fun lam'' ↦ ∫ y, ℓ₃ ψStar lam'' nu y ∂μ)
        (expectedScoreLambda μ (fun ψ lam'' y ↦ ℓ₃ ψ lam'' nu y) ψStar lam) lam)
    (hderiv_nu : ∀ lam ∈ Λ, ∀ nu ∈ 𝒩,
      HasFDerivAt (fun nu'' ↦ ∫ y, ℓ₃ ψStar lam nu'' y ∂μ)
        (expectedScoreLambda μ (fun ψ nu'' y ↦ ℓ₃ ψ lam nu'' y) ψStar nu) nu)
    (hC2 : ∀ lam ∈ Λ, ∀ nu ∈ 𝒩, ∀ᵐ y ∂μ, ContDiffAt ℝ 2
      (fun θ : EuclideanSpace ℝ ((p ⊕ q) ⊕ r) ↦
        ℓ₃ (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd θ).1).1
           (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd θ).1).2
           (EuclideanSpace.sumEquivProd θ).2 y)
      (EuclideanSpace.sumEquivProd.symm (EuclideanSpace.sumEquivProd.symm (ψStar, lam), nu)))
    (hy_pl_nu : ∀ lam ∈ Λ, ∀ nu ∈ 𝒩, Integrable (fun y ↦
      fderiv ℝ (fun nu' ↦ fderiv ℝ (fun pl' : EuclideanSpace ℝ (p ⊕ q) ↦
        ℓ₃ (EuclideanSpace.sumEquivProd pl').1 (EuclideanSpace.sumEquivProd pl').2 nu' y)
        (EuclideanSpace.sumEquivProd.symm (ψStar, lam))) nu) μ)
    (hy_psi_lam : ∀ lam ∈ Λ, ∀ nu ∈ 𝒩, Integrable (fun y ↦
      fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ₃ ψ' lam' nu y) ψStar) lam) μ)
    (horth_psi_nu : ∀ lam ∈ Λ, IsLocalMOrthogonalPsi μ (fun ψ nu y ↦ ℓ₃ ψ lam nu y) ψStar 𝒩)
    (horth_lam_nu : ∀ lam ∈ Λ, IsLocalMOrthogonalPsi μ (fun lam' nu y ↦ ℓ₃ ψStar lam' nu y) lam 𝒩)
    (hpl : ∀ lam ∈ Λ, ∀ nu ∈ 𝒩,
      IsUnit (fisherInfoMatrix μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam))
    (hnn : ∀ lam ∈ Λ, ∀ nu ∈ 𝒩,
      IsUnit (fisherInfoLamLam μ (fun pl' nu' y ↦
        ℓ₃ (EuclideanSpace.sumEquivProd pl').1 (EuclideanSpace.sumEquivProd pl').2 nu' y)
        (EuclideanSpace.sumEquivProd.symm (ψStar, lam)) nu))
    (hinv₁₁ : ∀ lam ∈ Λ, ∀ nu ∈ 𝒩,
      IsUnit ((fisherInfoMatrix μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam)⁻¹.toBlocks₁₁))
    (hcox : ∀ lam ∈ Λ, ∀ nu ∈ 𝒩,
      (fisherInfoMatrix μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam)⁻¹.toBlocks₁₁ *ᵥ
        (fun j ↦ expectedScorePsi μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam
          (EuclideanSpace.single j 1)) +
      (fisherInfoMatrix μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam)⁻¹.toBlocks₁₂ *ᵥ
        (fun k ↦ expectedScoreLambda μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam
          (EuclideanSpace.single k 1)) = 0) :
    (∀ lam ∈ Λ, ∀ nu ∈ 𝒩,
      let ℓ_pl : EuclideanSpace ℝ (p ⊕ q) → EuclideanSpace ℝ r → 𝒴 → ℝ := fun pl' nu' y ↦
        ℓ₃ (EuclideanSpace.sumEquivProd pl').1 (EuclideanSpace.sumEquivProd pl').2 nu' y
      let I_pl := fisherInfoMatrix μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam
      let I_nn := fisherInfoLamLam μ ℓ_pl (EuclideanSpace.sumEquivProd.symm (ψStar, lam)) nu
      let I₃ := fisherInfoMatrix μ ℓ_pl (EuclideanSpace.sumEquivProd.symm (ψStar, lam)) nu
      let g_psi : p → ℝ := fun j ↦ expectedScorePsi μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y)
        ψStar lam (EuclideanSpace.single j 1)
      let g_lam : q → ℝ := fun k ↦ expectedScoreLambda μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y)
        ψStar lam (EuclideanSpace.single k 1)
      let g_nu : r → ℝ := fun m ↦ expectedScoreLambda μ (fun ψ nu' y ↦ ℓ₃ ψ lam nu' y)
        ψStar nu (EuclideanSpace.single m 1)
      I₃ = blockInfo I_pl 0 0 I_nn ∧
      I₃⁻¹ = Matrix.fromBlocks I_pl⁻¹ 0 0 I_nn⁻¹ ∧
      (fun j : p ↦ (I₃⁻¹ *ᵥ Sum.elim (Sum.elim g_psi g_lam) g_nu) (Sum.inl (Sum.inl j))) = 0) ∧
    ψ₀ = ψStar := by
  let ℓ_pl : EuclideanSpace ℝ (p ⊕ q) → EuclideanSpace ℝ r → 𝒴 → ℝ := fun pl' nu' y ↦
    ℓ₃ (EuclideanSpace.sumEquivProd pl').1 (EuclideanSpace.sumEquivProd pl').2 nu' y
  have hblock3 : ∀ lam ∈ Λ, ∀ nu ∈ 𝒩,
      let I_pl := fisherInfoMatrix μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam
      let I_nn := fisherInfoLamLam μ ℓ_pl (EuclideanSpace.sumEquivProd.symm (ψStar, lam)) nu
      let I₃ := fisherInfoMatrix μ ℓ_pl (EuclideanSpace.sumEquivProd.symm (ψStar, lam)) nu
      let g_psi : p → ℝ := fun j ↦ expectedScorePsi μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y)
        ψStar lam (EuclideanSpace.single j 1)
      let g_lam : q → ℝ := fun k ↦ expectedScoreLambda μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y)
        ψStar lam (EuclideanSpace.single k 1)
      let g_nu : r → ℝ := fun m ↦ expectedScoreLambda μ (fun ψ nu' y ↦ ℓ₃ ψ lam nu' y)
        ψStar nu (EuclideanSpace.single m 1)
      I₃ = blockInfo I_pl 0 0 I_nn ∧
      I₃⁻¹ = Matrix.fromBlocks I_pl⁻¹ 0 0 I_nn⁻¹ ∧
      (fun j : p ↦ (I₃⁻¹ *ᵥ Sum.elim (Sum.elim g_psi g_lam) g_nu) (Sum.inl (Sum.inl j))) = 0 := by
    intro lam hlam nu hnu I_pl I_nn I₃ g_psi g_lam g_nu
    let pl₀ := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)).symm (ψStar, lam)
    let θ₃₀ := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p ⊕ q) (κ := r)).symm (pl₀, nu)
    let L₃ : 𝒴 → EuclideanSpace ℝ ((p ⊕ q) ⊕ r) → ℝ := fun y θ ↦
      ℓ_pl (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y
    have hC2_ln := hC2 lam hlam nu hnu
    have hy_pn := hy_pl_nu lam hlam nu hnu
    have hy_pl' := hy_psi_lam lam hlam nu hnu
    have horth₃ : IsMOrthogonalAt μ ℓ_pl pl₀ nu := by
      rw [isMOrthogonalAt_iff, expectedCrossDeriv_def]
      refine bilinear_clm_eq_zero_of_apply_single fun m a ↦ ?_
      let ev1 := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (p ⊕ q) →L[ℝ] ℝ)
        (EuclideanSpace.single m (1 : ℝ))
      have h1 := ContinuousLinearMap.integral_apply hy_pn (EuclideanSpace.single m (1 : ℝ))
      have h2 := ContinuousLinearMap.integral_apply (ev1.integrable_comp hy_pn)
        (EuclideanSpace.single a (1 : ℝ))
      change (∫ y, fderiv ℝ (fun nu' ↦ fderiv ℝ (fun pl' : EuclideanSpace ℝ (p ⊕ q) ↦
          ℓ₃ (EuclideanSpace.sumEquivProd pl').1 (EuclideanSpace.sumEquivProd pl').2 nu' y) pl₀) nu
          (EuclideanSpace.single m (1 : ℝ)) ∂μ) (EuclideanSpace.single a (1 : ℝ)) =
        ∫ y, fderiv ℝ (fun nu' ↦ fderiv ℝ (fun pl' : EuclideanSpace ℝ (p ⊕ q) ↦
          ℓ₃ (EuclideanSpace.sumEquivProd pl').1 (EuclideanSpace.sumEquivProd pl').2 nu' y) pl₀) nu
          (EuclideanSpace.single m (1 : ℝ)) (EuclideanSpace.single a (1 : ℝ)) ∂μ at h2
      rw [(congrArg (fun f ↦ f (EuclideanSpace.single a (1 : ℝ))) h1).trans h2]
      have hfd_eq : (fun y ↦ fderiv ℝ (fun nu' ↦ fderiv ℝ (fun pl' ↦ ℓ_pl pl' nu' y) pl₀) nu
          (EuclideanSpace.single m 1) (EuclideanSpace.single a 1)) =ᵐ[μ] fun y ↦
          fderiv ℝ (fderiv ℝ (L₃ y)) θ₃₀
            (EuclideanSpace.single (Sum.inr m) 1) (EuclideanSpace.single (Sum.inl a) 1) := by
        filter_upwards [hC2_ln] with y hy
        have hy' : ContDiffAt ℝ 2 (L₃ y) (0 + sumInlCLM pl₀ + sumInrCLM nu) := by
          rwa [zero_add, ← sumEquivProd_symm_eq_add]
        have hfn (nu' : EuclideanSpace ℝ r) :
            (fun pl' ↦ L₃ y (0 + sumInlCLM pl' + sumInrCLM nu')) = fun pl' ↦ ℓ_pl pl' nu' y :=
          funext fun pl' ↦ by rw [zero_add]; exact sumPair_eval (fun a b ↦ ℓ_pl a b y) pl' nu'
        have hc := congrArg (fun T : EuclideanSpace ℝ r →L[ℝ] (EuclideanSpace ℝ (p ⊕ q) →L[ℝ] ℝ) ↦
          T (EuclideanSpace.single m 1) (EuclideanSpace.single a 1)) (sndFDeriv_slice_cross hy')
        simp_rw [hfn] at hc
        rw [clmPairPrecomp_apply, sumInlCLM_single, sumInrCLM_single,
          show 0 + sumInlCLM pl₀ + sumInrCLM nu = θ₃₀ by
            rw [zero_add, ← sumEquivProd_symm_eq_add]] at hc
        exact hc
      rw [integral_congr_ae hfd_eq]
      rcases a with j | k
      · have hfn : (fun x nu' y ↦ ℓ_pl (sumInrCLM lam + sumInlCLM x) nu' y) =
            fun ψ nu' y ↦ ℓ₃ ψ lam nu' y := by
          ext ψ nu' y; rw [add_comm]; exact sumPair_eval (fun a b ↦ ℓ₃ a b nu' y) ψ lam
        have horth_s : IsMOrthogonalAt μ (fun x nu' y ↦
            ℓ_pl (sumInrCLM lam + sumInlCLM x) nu' y) ψStar nu := by
          rw [hfn]; exact (isLocalMOrthogonalPsi_iff _ _ _ _).mp (horth_psi_nu lam hlam) nu hnu
        have hc := crossDeriv_slice_nu_eq_zero (sumInlCLM (p := p) (q := q)) (sumInrCLM lam)
          ψStar (by rw [add_comm, ← sumEquivProd_symm_eq_add])
          (fun j' ↦ ⟨Sum.inl j', sumInlCLM_single j'⟩) hC2_ln hy_pn horth_s m j
        rwa [sumInlCLM_single, sumInlCLM_single] at hc
      · have hfn : (fun x nu' y ↦ ℓ_pl (sumInlCLM ψStar + sumInrCLM x) nu' y) =
            fun lam' nu' y ↦ ℓ₃ ψStar lam' nu' y := by
          ext lam' nu' y; exact sumPair_eval (fun a b ↦ ℓ₃ a b nu' y) ψStar lam'
        have horth_s : IsMOrthogonalAt μ (fun x nu' y ↦
            ℓ_pl (sumInlCLM ψStar + sumInrCLM x) nu' y) lam nu := by
          rw [hfn]; exact (isLocalMOrthogonalPsi_iff _ _ _ _).mp (horth_lam_nu lam hlam) nu hnu
        have hc := crossDeriv_slice_nu_eq_zero (sumInrCLM (p := p) (q := q)) (sumInlCLM ψStar)
          lam (by rw [← sumEquivProd_symm_eq_add])
          (fun k' ↦ ⟨Sum.inr k', sumInrCLM_single k'⟩) hC2_ln hy_pn horth_s m k
        rwa [sumInrCLM_single, sumInlCLM_single] at hc
    have hpsi_lam_0 : fisherInfoPsiLam μ ℓ_pl pl₀ nu = 0 :=
      fisherInfoPsiLam_eq_zero_of_isMOrthogonalAt horth₃
    have hlam_psi_0 : fisherInfoLamPsi μ ℓ_pl pl₀ nu = 0 :=
      fisherInfoLamPsi_eq_zero_of_isMOrthogonalAt horth₃ hC2_ln hy_pn
    have hI_pp_eq : fisherInfoPsiPsi μ ℓ_pl pl₀ nu = I_pl := by
      have hC2_pl : ∀ᵐ y ∂μ, ContDiffAt ℝ 2
          (fun pl' : EuclideanSpace ℝ (p ⊕ q) ↦
            ℓ₃ (EuclideanSpace.sumEquivProd pl').1 (EuclideanSpace.sumEquivProd pl').2 nu y)
          (EuclideanSpace.sumEquivProd.symm (ψStar, lam)) := by
        filter_upwards [hC2_ln] with y hy
        have hL2 : (fun pl' : EuclideanSpace ℝ (p ⊕ q) ↦
            ℓ₃ (EuclideanSpace.sumEquivProd pl').1 (EuclideanSpace.sumEquivProd pl').2 nu y) =
            fun pl' ↦ L₃ y (sumInrCLM nu + sumInlCLM pl') :=
          funext fun pl' ↦ by
            rw [add_comm]
            exact (sumPair_eval (fun a b ↦ ℓ_pl a b y) pl' nu).symm
        rw [hL2]
        have hy'' : ContDiffAt ℝ 2 (L₃ y) (sumInrCLM nu + sumInlCLM pl₀) := by
          rw [add_comm, ← sumEquivProd_symm_eq_add]; exact hy
        have hcomp_c2 : ContDiffAt ℝ 2
            (fun pl' ↦ sumInrCLM (p := p ⊕ q) (q := r) nu + sumInlCLM pl') pl₀ :=
          contDiffAt_const.add (sumInlCLM (p := p ⊕ q) (q := r)).contDiff.contDiffAt
        exact hy''.comp pl₀ hcomp_c2
      ext a b
      dsimp only [I_pl]
      rw [fisherInfoMatrix_apply_of_contDiffAt hC2_pl hy_pl' a b, fisherInfoPsiPsi_apply]
    have hI3 : I₃ = blockInfo I_pl 0 0 I_nn := by
      rw [show I₃ = fisherInfoMatrix μ ℓ_pl pl₀ nu from rfl, fisherInfoMatrix_def, hI_pp_eq,
        hpsi_lam_0, hlam_psi_0]
    have hI3_inv : I₃⁻¹ = Matrix.fromBlocks I_pl⁻¹ 0 0 I_nn⁻¹ := by
      rw [hI3]
      exact inv_blockInfo_diag I_pl I_nn (hpl lam hlam nu hnu) (hnn lam hlam nu hnu)
    refine ⟨hI3, hI3_inv, ?_⟩
    ext j
    rw [hI3_inv, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, Sum.elim_inl]
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks I_pl⁻¹]
    rw [Matrix.fromBlocks_mulVec]
    simpa [Sum.elim_inl] using congrFun (hcox lam hlam nu hnu) j
  refine ⟨hblock3, ?_⟩
  obtain ⟨lam', hlam', nu', hnu', hcrit_lam, hcrit_nu⟩ := hcrit
  have hglam0 : (fun k ↦ expectedScoreLambda μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu' y) ψStar lam'
      (EuclideanSpace.single k 1)) = 0 := by
    ext k; simp [hcrit_lam]
  have hcox' := hcox lam' hlam' nu' hnu'
  rw [hglam0, Matrix.mulVec_zero, add_zero] at hcox'
  have hgpsi0 : (fun j ↦ expectedScorePsi μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu' y) ψStar lam'
      (EuclideanSpace.single j 1)) = 0 :=
    Matrix.mulVec_injective_of_isUnit (hinv₁₁ lam' hlam' nu' hnu') (by simpa using hcox')
  have hjoint_psi :
      expectedScorePsi μ (fun ψ (p' : EuclideanSpace ℝ q × EuclideanSpace ℝ r) y ↦
        ℓ₃ ψ p'.1 p'.2 y) ψStar (lam', nu') = 0 := by
    refine clm_eq_zero_of_apply_single fun j ↦ ?_
    have hj := congrFun hgpsi0 j
    rw [expectedScorePsi_def] at hj ⊢
    exact hj
  have hderiv_pair :
      HasFDerivAt (fun p' : EuclideanSpace ℝ q × EuclideanSpace ℝ r ↦ ∫ y, ℓ₃ ψStar p'.1 p'.2 y ∂μ)
        (expectedScoreLambda μ (fun ψ (p' : EuclideanSpace ℝ q × EuclideanSpace ℝ r) y ↦
          ℓ₃ ψ p'.1 p'.2 y) ψStar (lam', nu')) (lam', nu') := by
    have hcomp := (hderivStar lam' hlam' nu' hnu').comp (lam', nu')
      (hasFDerivAt_prodMk_right ψStar (lam', nu'))
    rwa [ContinuousLinearMap.coprod_comp_inr] at hcomp
  have hinl :
      (expectedScoreLambda μ (fun ψ (p' : EuclideanSpace ℝ q × EuclideanSpace ℝ r) y ↦
        ℓ₃ ψ p'.1 p'.2 y) ψStar (lam', nu')).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ q) (EuclideanSpace ℝ r)) = 0 := by
    have hcomp := hderiv_pair.comp lam'
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (E := EuclideanSpace ℝ q) (F := EuclideanSpace ℝ r)
        lam' nu')
    rw [hcomp.unique (hderiv_lam lam' hlam' nu' hnu'), hcrit_lam]
  have hinr :
      (expectedScoreLambda μ (fun ψ (p' : EuclideanSpace ℝ q × EuclideanSpace ℝ r) y ↦
        ℓ₃ ψ p'.1 p'.2 y) ψStar (lam', nu')).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ q) (EuclideanSpace ℝ r)) = 0 := by
    have hcomp := hderiv_pair.comp nu'
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (E := EuclideanSpace ℝ q) (F := EuclideanSpace ℝ r)
        lam' nu')
    rw [hcomp.unique (hderiv_nu lam' hlam' nu' hnu'), hcrit_nu]
  have hjoint_nuis :
      expectedScoreLambda μ (fun ψ (p' : EuclideanSpace ℝ q × EuclideanSpace ℝ r) y ↦
        ℓ₃ ψ p'.1 p'.2 y) ψStar (lam', nu') = 0 := by
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    have huv : (u, v) =
        ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ q) (EuclideanSpace ℝ r) u +
        ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ q) (EuclideanSpace ℝ r) v := by
      ext <;> simp
    rw [huv, map_add]
    have hu : (expectedScoreLambda μ (fun ψ (p' : EuclideanSpace ℝ q × EuclideanSpace ℝ r) y ↦
        ℓ₃ ψ p'.1 p'.2 y) ψStar (lam', nu'))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ q) (EuclideanSpace ℝ r) u) = 0 := by
      simpa using congrArg (fun L : EuclideanSpace ℝ q →L[ℝ] ℝ ↦ L u) hinl
    have hv : (expectedScoreLambda μ (fun ψ (p' : EuclideanSpace ℝ q × EuclideanSpace ℝ r) y ↦
        ℓ₃ ψ p'.1 p'.2 y) ψStar (lam', nu'))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ q) (EuclideanSpace ℝ r) v) = 0 := by
      simpa using congrArg (fun L : EuclideanSpace ℝ r →L[ℝ] ℝ ↦ L v) hinr
    rw [hu, hv, add_zero]; simp
  rw [isScoreLimit_iff] at hlim
  rcases hlim with ⟨hψ₀, hpair₀, hscore_psi₀, hscore_nuis₀⟩
  have hcop0 : ((0 : EuclideanSpace ℝ p →L[ℝ] ℝ).coprod
      (0 : EuclideanSpace ℝ q × EuclideanSpace ℝ r →L[ℝ] ℝ)) = 0 :=
    ContinuousLinearMap.ext fun _ ↦ by simp
  have hder₀' : HasFDerivAt
      (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q × EuclideanSpace ℝ r ↦
        ∫ y, ℓ₃ x.1 x.2.1 x.2.2 y ∂μ)
      (0 : EuclideanSpace ℝ p × EuclideanSpace ℝ q × EuclideanSpace ℝ r →L[ℝ] ℝ)
      (ψ₀, (lam₀, nu₀)) := by
    have hd := hderiv₀
    rwa [hscore_psi₀, hscore_nuis₀, hcop0] at hd
  have hderS' : HasFDerivAt
      (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q × EuclideanSpace ℝ r ↦
        ∫ y, ℓ₃ x.1 x.2.1 x.2.2 y ∂μ)
      (0 : EuclideanSpace ℝ p × EuclideanSpace ℝ q × EuclideanSpace ℝ r →L[ℝ] ℝ)
      (ψStar, (lam', nu')) := by
    have hd := hderivStar lam' hlam' nu' hnu'
    rwa [hjoint_psi, hjoint_nuis, hcop0] at hd
  exact congrArg Prod.fst (eq_of_strictConcaveOn_hasFDerivAt_zero hstrict
    (Set.mk_mem_prod hψ₀ hpair₀)
    (Set.mk_mem_prod hψStar (Set.mk_mem_prod hlam' hnu')) hder₀' hderS')

end PropCoxWong

/-! ### Sufficient-statistic orthogonalization (`propOrthog`, `corollOrthog`) -/

section PropOrthog

variable {E F 𝒴 ι : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [MeasurableSpace 𝒴]

/-- **Sufficient-statistic Fisher equality (`propOrthog`, `main.tex:230-232`)**: if
`∇²_{ψλ} ℓ(ψ, lam; y)` depends affinely on statistics `(S j)` whose expectations under `μ` match
those under `ν ψ lam`, then `expectedCrossDeriv μ ℓ ψ lam = assumedCrossDeriv ν ℓ ψ lam`. -/
theorem propOrthog [Fintype ι] {μ : Measure 𝒴} [IsProbabilityMeasure μ]
    {ν : E → F → Measure 𝒴} (ℓ : E → F → 𝒴 → ℝ) (ψ : E) (lam : F)
    [IsProbabilityMeasure (ν ψ lam)]
    (c₀ : F →L[ℝ] (E →L[ℝ] ℝ)) (C : ι → (F →L[ℝ] (E →L[ℝ] ℝ))) (S : ι → 𝒴 → ℝ)
    (haff : ∀ y : 𝒴, fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam =
      c₀ + ∑ j : ι, S j y • C j)
    (hSμ : ∀ j : ι, Integrable (S j) μ)
    (hSν : ∀ j : ι, Integrable (S j) (ν ψ lam))
    (heq : ∀ j : ι, ∫ y, S j y ∂μ = ∫ y, S j y ∂(ν ψ lam)) :
    expectedCrossDeriv μ ℓ ψ lam = assumedCrossDeriv ν ℓ ψ lam := by
  have compute : ∀ (ρ : Measure 𝒴) [IsProbabilityMeasure ρ],
      (∀ j : ι, Integrable (S j) ρ) →
      expectedCrossDeriv ρ ℓ ψ lam = c₀ + ∑ j : ι, (∫ y, S j y ∂ρ) • C j := by
    intro ρ hρ hSρ
    rw [expectedCrossDeriv_def]
    simp_rw [haff]
    have hsum_int : Integrable (fun y ↦ ∑ j : ι, S j y • C j) ρ :=
      integrable_finsetSum Finset.univ fun j _ ↦ (hSρ j).smul_const (C j)
    rw [integral_add (integrable_const c₀) hsum_int, integral_const]
    have hc₀ : ρ.real Set.univ • c₀ = c₀ := by simp
    rw [hc₀, integral_finsetSum Finset.univ fun j _ ↦ (hSρ j).smul_const (C j)]
    exact congrArg (c₀ + ·) (Finset.sum_congr rfl fun j _ ↦ integral_smul_const (S j) (C j))
  rw [assumedCrossDeriv_def, compute μ hSμ, compute (ν ψ lam) hSν]
  exact congrArg (c₀ + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [heq j])

/-- **Sufficient-statistic Fisher information equality (`propOrthog`, `main.tex:230-232`)**:
under the affine sufficient-statistic representation and matching expectations between `μ` and
`ν ψ lam`, the `(ψ, λ)` Fisher information block `fisherInfoPsiLam μ ℓ ψ lam` coincides with the
assumed-model `(ψ, λ)` block `(assumedFisherInfoMatrix ν ℓ ψ lam).toBlocks₁₂` and with
`fisherInfoPsiLam (ν ψ lam) ℓ ψ lam`. -/
theorem propOrthog_fisherInfoPsiLam {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype ι] {μ : Measure 𝒴} [IsProbabilityMeasure μ]
    {ν : EuclideanSpace ℝ p → EuclideanSpace ℝ q → Measure 𝒴}
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q)
    [IsProbabilityMeasure (ν ψ lam)]
    (c₀ : EuclideanSpace ℝ q →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ))
    (C : ι → (EuclideanSpace ℝ q →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ)))
    (S : ι → 𝒴 → ℝ)
    (haff : ∀ y : 𝒴, fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam =
      c₀ + ∑ j : ι, S j y • C j)
    (hSμ : ∀ j : ι, Integrable (S j) μ)
    (hSν : ∀ j : ι, Integrable (S j) (ν ψ lam))
    (heq : ∀ j : ι, ∫ y, S j y ∂μ = ∫ y, S j y ∂(ν ψ lam)) :
    fisherInfoPsiLam μ ℓ ψ lam = (assumedFisherInfoMatrix ν ℓ ψ lam).toBlocks₁₂ ∧
      fisherInfoPsiLam μ ℓ ψ lam = fisherInfoPsiLam (ν ψ lam) ℓ ψ lam := by
  have hcross : expectedCrossDeriv μ ℓ ψ lam = assumedCrossDeriv ν ℓ ψ lam :=
    propOrthog ℓ ψ lam c₀ C S haff hSμ hSν heq
  have hinfo : fisherInfoPsiLam μ ℓ ψ lam = fisherInfoPsiLam (ν ψ lam) ℓ ψ lam := by
    ext j k
    simp only [fisherInfoPsiLam_apply]
    rw [hcross, assumedCrossDeriv_def]
  refine ⟨?_, hinfo⟩
  rw [assumedFisherInfoMatrix_def, fisherInfoMatrix_def, blockInfo_toBlocks₁₂]
  exact hinfo

/-- **Global `m`-orthogonality from sufficient statistics (`corollOrthog`, `main.tex:234-236`)**:
under the affinity and expectation-matching conditions on `Ψ ×ˢ Λ`, vanishing of
`assumedCrossDeriv` implies `IsGlobalMOrthogonal`. -/
theorem corollOrthog_global [Fintype ι] {μ : Measure 𝒴} [IsProbabilityMeasure μ]
    {ν : E → F → Measure 𝒴} (ℓ : E → F → 𝒴 → ℝ) (Ψ : Set E) (Λ : Set F)
    (hprob : ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, IsProbabilityMeasure (ν ψ lam))
    (c₀ : E → F → (F →L[ℝ] (E →L[ℝ] ℝ))) (C : E → F → ι → (F →L[ℝ] (E →L[ℝ] ℝ)))
    (S : E → F → ι → 𝒴 → ℝ)
    (haff : ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, ∀ y : 𝒴,
      fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam =
        c₀ ψ lam + ∑ j : ι, S ψ lam j y • C ψ lam j)
    (hSμ : ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, ∀ j : ι, Integrable (S ψ lam j) μ)
    (hSν : ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, ∀ j : ι, Integrable (S ψ lam j) (ν ψ lam))
    (heq : ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, ∀ j : ι, ∫ y, S ψ lam j y ∂μ = ∫ y, S ψ lam j y ∂(ν ψ lam))
    (hassumed : ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, assumedCrossDeriv ν ℓ ψ lam = 0) :
    IsGlobalMOrthogonal μ ℓ Ψ Λ := by
  rw [isGlobalMOrthogonal_iff]
  intro ψ hψ lam hlam
  have := hprob ψ hψ lam hlam
  rw [isMOrthogonalAt_iff, propOrthog ℓ ψ lam (c₀ ψ lam) (C ψ lam) (S ψ lam)
    (haff ψ hψ lam hlam) (hSμ ψ hψ lam hlam) (hSν ψ hψ lam hlam) (heq ψ hψ lam hlam)]
  exact hassumed ψ hψ lam hlam

/-- **Global `m`-orthogonality from assumed Fisher block (`corollOrthog`, `main.tex:234-236`)**:
under the sufficient-statistic hypotheses on `Ψ ×ˢ Λ`, vanishing of
`(assumedFisherInfoMatrix ν ℓ ψ lam).toBlocks₁₂` implies `IsGlobalMOrthogonal μ ℓ Ψ Λ`. -/
theorem corollOrthog_global_fisherInfo {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype ι] {μ : Measure 𝒴} [IsProbabilityMeasure μ]
    {ν : EuclideanSpace ℝ p → EuclideanSpace ℝ q → Measure 𝒴}
    (ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ)
    (Ψ : Set (EuclideanSpace ℝ p)) (Λ : Set (EuclideanSpace ℝ q))
    (hprob : ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, IsProbabilityMeasure (ν ψ lam))
    (c₀ : EuclideanSpace ℝ p → EuclideanSpace ℝ q →
      (EuclideanSpace ℝ q →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ)))
    (C : EuclideanSpace ℝ p → EuclideanSpace ℝ q → ι →
      (EuclideanSpace ℝ q →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ)))
    (S : EuclideanSpace ℝ p → EuclideanSpace ℝ q → ι → 𝒴 → ℝ)
    (haff : ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, ∀ y : 𝒴,
      fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam =
        c₀ ψ lam + ∑ j : ι, S ψ lam j y • C ψ lam j)
    (hSμ : ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, ∀ j : ι, Integrable (S ψ lam j) μ)
    (hSν : ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, ∀ j : ι, Integrable (S ψ lam j) (ν ψ lam))
    (heq : ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, ∀ j : ι, ∫ y, S ψ lam j y ∂μ = ∫ y, S ψ lam j y ∂(ν ψ lam))
    (hassumed : ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, (assumedFisherInfoMatrix ν ℓ ψ lam).toBlocks₁₂ = 0) :
    IsGlobalMOrthogonal μ ℓ Ψ Λ := by
  rw [isGlobalMOrthogonal_iff]
  intro ψ hψ lam hlam
  have := hprob ψ hψ lam hlam
  rw [← fisherInfoPsiLam_eq_zero_iff_isMOrthogonalAt,
    (propOrthog_fisherInfoPsiLam ℓ ψ lam (c₀ ψ lam) (C ψ lam) (S ψ lam)
      (haff ψ hψ lam hlam) (hSμ ψ hψ lam hlam) (hSν ψ hψ lam hlam)
      (heq ψ hψ lam hlam)).1]
  exact hassumed ψ hψ lam hlam

/-- **Local `m`-orthogonality `ψ ⊥_m Λ` from sufficient statistics (`corollOrthog`,
`main.tex:234-236`)**. -/
theorem corollOrthog_localPsi [Fintype ι] {μ : Measure 𝒴} [IsProbabilityMeasure μ]
    {ν : E → F → Measure 𝒴} (ℓ : E → F → 𝒴 → ℝ) (ψ : E) (Λ : Set F)
    (hprob : ∀ lam ∈ Λ, IsProbabilityMeasure (ν ψ lam))
    (c₀ : F → (F →L[ℝ] (E →L[ℝ] ℝ))) (C : F → ι → (F →L[ℝ] (E →L[ℝ] ℝ)))
    (S : F → ι → 𝒴 → ℝ)
    (haff : ∀ lam ∈ Λ, ∀ y : 𝒴,
      fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam =
        c₀ lam + ∑ j : ι, S lam j y • C lam j)
    (hSμ : ∀ lam ∈ Λ, ∀ j : ι, Integrable (S lam j) μ)
    (hSν : ∀ lam ∈ Λ, ∀ j : ι, Integrable (S lam j) (ν ψ lam))
    (heq : ∀ lam ∈ Λ, ∀ j : ι, ∫ y, S lam j y ∂μ = ∫ y, S lam j y ∂(ν ψ lam))
    (hassumed : ∀ lam ∈ Λ, assumedCrossDeriv ν ℓ ψ lam = 0) :
    IsLocalMOrthogonalPsi μ ℓ ψ Λ := by
  rw [isLocalMOrthogonalPsi_iff]
  intro lam hlam
  have := hprob lam hlam
  rw [isMOrthogonalAt_iff, propOrthog ℓ ψ lam (c₀ lam) (C lam) (S lam)
    (haff lam hlam) (hSμ lam hlam) (hSν lam hlam) (heq lam hlam)]
  exact hassumed lam hlam

/-- **Local `m`-orthogonality `Ψ ⊥_m lam` from sufficient statistics (`corollOrthog`,
`main.tex:234-236`)**. -/
theorem corollOrthog_localLambda [Fintype ι] {μ : Measure 𝒴} [IsProbabilityMeasure μ]
    {ν : E → F → Measure 𝒴} (ℓ : E → F → 𝒴 → ℝ) (Ψ : Set E) (lam : F)
    (hprob : ∀ ψ ∈ Ψ, IsProbabilityMeasure (ν ψ lam))
    (c₀ : E → (F →L[ℝ] (E →L[ℝ] ℝ))) (C : E → ι → (F →L[ℝ] (E →L[ℝ] ℝ)))
    (S : E → ι → 𝒴 → ℝ)
    (haff : ∀ ψ ∈ Ψ, ∀ y : 𝒴,
      fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam =
        c₀ ψ + ∑ j : ι, S ψ j y • C ψ j)
    (hSμ : ∀ ψ ∈ Ψ, ∀ j : ι, Integrable (S ψ j) μ)
    (hSν : ∀ ψ ∈ Ψ, ∀ j : ι, Integrable (S ψ j) (ν ψ lam))
    (heq : ∀ ψ ∈ Ψ, ∀ j : ι, ∫ y, S ψ j y ∂μ = ∫ y, S ψ j y ∂(ν ψ lam))
    (hassumed : ∀ ψ ∈ Ψ, assumedCrossDeriv ν ℓ ψ lam = 0) :
    IsLocalMOrthogonalLambda μ ℓ Ψ lam := by
  rw [isLocalMOrthogonalLambda_iff]
  intro ψ hψ
  have := hprob ψ hψ
  rw [isMOrthogonalAt_iff, propOrthog ℓ ψ lam (c₀ ψ) (C ψ) (S ψ)
    (haff ψ hψ) (hSμ ψ hψ) (hSν ψ hψ) (heq ψ hψ)]
  exact hassumed ψ hψ

end PropOrthog

end

end Papers.arxiv_2402_05708
