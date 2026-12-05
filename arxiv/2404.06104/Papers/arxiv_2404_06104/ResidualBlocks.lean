module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Alessio Marta, "A
   singular Riemannian Geometry Approach to Deep Neural Networks III. Piecewise Differentiable
   Layers and Random Walks on $n$-dimensional Classes", arXiv:2404.06104,
   https://arxiv.org/abs/2404.06104v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06104.Defs
public import Papers.arxiv_2404_06104.SingularMetric
public import PaperLib.NumericalAnalysis.NeuralNetwork.ResNet

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Residual Blocks and U-Net Skip Connections (Section 4.2)

Formalizes Section 4.2 (`\label{ssec:residual_blocks}`, `eq:residual_block`, `fig:residual`) of
Alessandro Benfenati and Alessio Marta, *A singular Riemannian Geometry Approach to Deep Neural
Networks III. Piecewise Differentiable Layers and Random Walks on $n$-dimensional Classes*
(`arXiv:2404.06104v1`), under standard Lean axioms:

1. `SmoothBranchChain` & `ResidualBlock` API (`isOpen_dom`, `isOpen_outDom`, `length`, `eval`,
   `prodMap`, `domOpens`, `branchEval`, `prodChain`, `dupDiag`, `prodAdd`, `eval_eq_prodDiagram`,
   `eval_contDiffOn`).
2. Submersion & Banach surjectivity (`fderiv_eval`, `isSubmersionOnOpen_iff`,
   `isSubmersionOnOpen_of_opNorm_lt_one`, `surjective_of_opNorm_le`, `range_eq_univ_of_opNorm_le`).
3. Pullback metrics on `Manifold.SingularRiemannianMetric` (`ResidualBlock.pullbackMetric`,
   `ResidualBlock.pullbackFromAmbient`, `nullSubspace_pullbackMetric_eq_ker_fderiv`,
   `nullSubspace_pullbackFromAmbient_eq_ker_fderiv`).
4. Canonical bridges, U-Net skips, & `fig:residual` (`resNetLayerToResidualBlock`,
   `uNetSkipConcat`, `uNetSkipAdd`, `uNetSkipMerge`, `residualBlock_twoStep_factorization`, and
   length-2 witness `resBlockWitness`).
-/

public section

namespace Papers.arxiv_2404_06104

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

universe u

section EuclidHelpers

private def toLpCLM (d : ℕ) : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.toContinuousLinearMap

private def diagEuclidLinear (d : ℕ) (c : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
    ({ toFun := fun (v : EuclideanSpace ℝ (Fin d)) j ↦ c j * v j
       map_add' := fun u v ↦ by ext j; simp [mul_add]
       map_smul' := fun r v ↦ by ext j; simp; ring } :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (Fin d → ℝ))).toContinuousLinearMap

@[simp] private lemma diagEuclidLinear_apply (d : ℕ) (c : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) : diagEuclidLinear d c v j = c j * v j := by rfl

private lemma opNorm_diagEuclidLinear_le {d : ℕ} {c : Fin d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ j : Fin d, |c j| ≤ M) : ‖diagEuclidLinear d c‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v ↦ ?_
  have hsq : ‖diagEuclidLinear d c v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Real.norm_eq_abs, diagEuclidLinear_apply, abs_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq.2 (by rw [abs_abs, abs_of_nonneg hM]; exact hc j)) (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hM (norm_nonneg v))

private lemma hasFDerivAt_euclid_coordwise {d : ℕ} (φ : Fin d → ℝ → ℝ) (φ' : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hφ : ∀ j : Fin d, HasDerivAt (φ j) (φ' j) (x j)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (fun j ↦ φ j (z j)))
      (diagEuclidLinear d φ') x := by
  have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ fun j ↦ φ j (z j))
      (ContinuousLinearMap.pi fun j ↦
        (ContinuousLinearMap.toSpanSingleton ℝ (φ' j)).comp (EuclideanSpace.proj (𝕜 := ℝ) j))
      x :=
    hasFDerivAt_pi.2 fun j ↦
      (hφ j).hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  refine ((toLpCLM d).hasFDerivAt.comp x hpi).congr_fderiv ?_
  ext v j; simp [toLpCLM, diagEuclidLinear_apply, mul_comm]

private def resDropLastProj (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
    ({ toFun := fun (v : EuclideanSpace ℝ (Fin (m + 1))) j ↦ v j.castSucc
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] (Fin m → ℝ))).toContinuousLinearMap

@[simp] private lemma resDropLastProj_apply (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1)))
    (j : Fin m) : resDropLastProj m v j = v j.castSucc := by rfl

end EuclidHelpers

section SmoothBranchChainOps

namespace SmoothBranchChain

variable {E₀ E₁ E₂ : Type u} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {M₀ : Set E₀} {M₁ : Set E₁} {M₂ : Set E₂}

/-- The input domain `M₀` of a `SmoothBranchChain` is open. -/
lemma isOpen_dom (c : SmoothBranchChain E₀ M₀ E₁ M₁) : IsOpen M₀ :=
  SmoothBranchChain.casesOn c (fun hM₀ _ _ _ _ ↦ hM₀) (fun hM₀ _ _ _ _ ↦ hM₀)

/-- The output domain `M₁` of a `SmoothBranchChain` is open. -/
lemma isOpen_outDom (c : SmoothBranchChain E₀ M₀ E₁ M₁) : IsOpen M₁ :=
  SmoothBranchChain.rec (motive := fun _ _ _ _ _ _ _ M₁ _ ↦ IsOpen M₁)
    (fun _ hM₁ _ _ _ ↦ hM₁) (fun _ _ _ _ _ hOut ↦ hOut) c

/-- Number of `C^1` maps `Λ_1, ..., Λ_m` (`m ≥ 1`) in a `SmoothBranchChain`. -/
def length (c : SmoothBranchChain E₀ M₀ E₁ M₁) : ℕ :=
  SmoothBranchChain.rec (motive := fun _ _ _ _ _ _ _ _ _ ↦ ℕ)
    (fun _ _ _ _ _ ↦ 1) (fun _ _ _ _ _ n ↦ n + 1) c

@[simp] lemma length_single (hM₀ : IsOpen M₀) (hM₁ : IsOpen M₁) (Λ : E₀ → E₁)
    (hCont : ContDiffOn ℝ 1 Λ M₀) (hMap : MapsTo Λ M₀ M₁) :
    (SmoothBranchChain.single hM₀ hM₁ Λ hCont hMap).length = 1 := by rfl

@[simp] lemma length_cons (hM₀ : IsOpen M₀) (Λ : E₀ → E₁) (hCont : ContDiffOn ℝ 1 Λ M₀)
    (hMap : MapsTo Λ M₀ M₁) (tail : SmoothBranchChain E₁ M₁ E₂ M₂) :
    (SmoothBranchChain.cons hM₀ Λ hCont hMap tail).length = tail.length + 1 := by rfl

/-- Composite branch map `Λ_m ∘ ... ∘ Λ_1 : E₀ → E₁` along a `SmoothBranchChain`. -/
def eval (c : SmoothBranchChain E₀ M₀ E₁ M₁) : E₀ → E₁ :=
  SmoothBranchChain.rec (motive := fun E₀ _ _ _ E₁ _ _ _ _ ↦ E₀ → E₁)
    (fun _ _ Λ _ _ ↦ Λ) (fun _ Λ _ _ _ tailEval ↦ tailEval ∘ Λ) c

@[simp] lemma eval_single (hM₀ : IsOpen M₀) (hM₁ : IsOpen M₁) (Λ : E₀ → E₁)
    (hCont : ContDiffOn ℝ 1 Λ M₀) (hMap : MapsTo Λ M₀ M₁) :
    (SmoothBranchChain.single hM₀ hM₁ Λ hCont hMap).eval = Λ := by rfl

@[simp] lemma eval_cons (hM₀ : IsOpen M₀) (Λ : E₀ → E₁) (hCont : ContDiffOn ℝ 1 Λ M₀)
    (hMap : MapsTo Λ M₀ M₁) (tail : SmoothBranchChain E₁ M₁ E₂ M₂) :
    (SmoothBranchChain.cons hM₀ Λ hCont hMap tail).eval = tail.eval ∘ Λ := by rfl

/-- Evaluation of a `SmoothBranchChain` maps the input domain `M₀` into `M₁`. -/
theorem eval_mapsTo (c : SmoothBranchChain E₀ M₀ E₁ M₁) : MapsTo c.eval M₀ M₁ := by
  induction c with
  | single _ _ _ _ hMap => exact hMap
  | cons _ _ _ hMap _ ih => exact ih.comp hMap

/-- Composite evaluation of a `SmoothBranchChain` is `C^1` on `M₀`. -/
theorem eval_contDiffOn (c : SmoothBranchChain E₀ M₀ E₁ M₁) : ContDiffOn ℝ 1 c.eval M₀ := by
  induction c with
  | single _ _ _ hCont _ => exact hCont
  | cons _ _ hCont hMap _ ih => exact ih.comp hCont hMap

/-- Propagates `(Λ_j × id)` along a `SmoothBranchChain` on product spaces `E₀ × S → E₁ × S`. -/
def prodMap (S : Type u) (c : SmoothBranchChain E₀ M₀ E₁ M₁) : E₀ × S → E₁ × S :=
  SmoothBranchChain.rec (motive := fun E₀ _ _ _ E₁ _ _ _ _ ↦ E₀ × S → E₁ × S)
    (fun _ _ Λ _ _ p ↦ (Λ p.1, p.2)) (fun _ Λ _ _ _ tailProd p ↦ tailProd (Λ p.1, p.2)) c

lemma prodMap_single (S : Type u) (hM₀ : IsOpen M₀) (hM₁ : IsOpen M₁) (Λ : E₀ → E₁)
    (hCont : ContDiffOn ℝ 1 Λ M₀) (hMap : MapsTo Λ M₀ M₁) :
    (SmoothBranchChain.single hM₀ hM₁ Λ hCont hMap).prodMap S = Prod.map Λ id := by rfl

lemma prodMap_cons (S : Type u) (hM₀ : IsOpen M₀) (Λ : E₀ → E₁) (hCont : ContDiffOn ℝ 1 Λ M₀)
    (hMap : MapsTo Λ M₀ M₁) (tail : SmoothBranchChain E₁ M₁ E₂ M₂) :
    (SmoothBranchChain.cons hM₀ Λ hCont hMap tail).prodMap S =
      tail.prodMap S ∘ Prod.map Λ id := by rfl

@[simp] lemma prodMap_eq (S : Type u) (c : SmoothBranchChain E₀ M₀ E₁ M₁) (p : E₀ × S) :
    c.prodMap S p = (c.eval p.1, p.2) := by
  induction c with
  | single => rfl
  | cons _ Λ _ _ _ ih => exact ih (_, p.2)

/-- Product-propagated branch chain `c.prodMap S` maps `M₀ ×ˢ T` into `M₁ ×ˢ T`. -/
theorem prodMap_mapsTo (S : Type u) (c : SmoothBranchChain E₀ M₀ E₁ M₁) (T : Set S) :
    MapsTo (c.prodMap S) (M₀ ×ˢ T) (M₁ ×ˢ T) := fun _ hp ↦ by
  rw [c.prodMap_eq]; exact ⟨c.eval_mapsTo hp.1, hp.2⟩

/-- Product-propagated branch chain `c.prodMap S` is `C^1` on `M₀ ×ˢ T`. -/
theorem prodMap_contDiffOn {S : Type u} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (c : SmoothBranchChain E₀ M₀ E₁ M₁) (T : Set S) :
    ContDiffOn ℝ 1 (c.prodMap S) (M₀ ×ˢ T) := by
  rw [show c.prodMap S = fun p : E₀ × S ↦ (c.eval p.1, p.2) from funext (c.prodMap_eq S)]
  exact (c.eval_contDiffOn.comp (contDiffOn_fst (s := M₀ ×ˢ T)) fun _ hp ↦ hp.1).prodMk
    contDiffOn_snd

end SmoothBranchChain

end SmoothBranchChainOps

section ResidualBlockOps

/-- Diagonal duplication arrow `(Id, Id) : E₀ → E₀ × E₀` in `eq:residual_block`. -/
@[expose] def dupDiag {E₀ : Type*} (x : E₀) : E₀ × E₀ := (x, x)
lemma dupDiag_def {E₀ : Type*} (x : E₀) : dupDiag x = (x, x) := by rfl
lemma dupDiag_mapsTo {E₀ : Type*} (M : Set E₀) : MapsTo dupDiag M (M ×ˢ M) := fun _ hx ↦ ⟨hx, hx⟩

/-- Product summation arrow `π₁ + π₂ : E₀ × E₀ → E₀` in `eq:residual_block`. -/
@[expose] def prodAdd {E₀ : Type*} [Add E₀] (p : E₀ × E₀) : E₀ := p.1 + p.2
lemma prodAdd_def {E₀ : Type*} [Add E₀] (p : E₀ × E₀) : prodAdd p = p.1 + p.2 := by rfl
@[simp] lemma prodAdd_apply {E₀ : Type*} [Add E₀] (x y : E₀) : prodAdd (x, y) = x + y := by rfl

namespace ResidualBlock

section Ops

variable {E₀ : Type u} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] (block : ResidualBlock E₀)

lemma isOpen_dom : IsOpen block.dom := block.branch.isOpen_dom
lemma isOpen_outDom : IsOpen block.outDom := block.branch.isOpen_outDom

/-- Open manifold view `TopologicalSpace.Opens E₀` of `block.dom`. -/
def domOpens : TopologicalSpace.Opens E₀ := ⟨block.dom, block.isOpen_dom⟩
@[simp] lemma coe_domOpens : (block.domOpens : Set E₀) = block.dom := by rfl

/-- Number of layers in the residual branch of `block`. -/
def length : ℕ := block.branch.length
lemma length_def : block.length = block.branch.length := by rfl

/-- Branch map `Λ_m ∘ ... ∘ Λ_1 : E₀ → E₀`. -/
def branchEval : E₀ → E₀ := block.branch.eval
lemma branchEval_def : block.branchEval = block.branch.eval := by rfl
theorem branchEval_mapsTo : MapsTo block.branchEval block.dom block.outDom :=
  block.branch.eval_mapsTo
theorem branchEval_contDiffOn : ContDiffOn ℝ 1 block.branchEval block.dom :=
  block.branch.eval_contDiffOn

/-- Unfolded product chain arrow `(Λ_m × Id) ∘ ... ∘ (Λ_1 × Id) : E₀ × E₀ → E₀ × E₀`. -/
def prodChain : E₀ × E₀ → E₀ × E₀ := block.branch.prodMap E₀
lemma prodChain_def : block.prodChain = block.branch.prodMap E₀ := by rfl
@[simp] lemma prodChain_apply (p : E₀ × E₀) : block.prodChain p = (block.branchEval p.1, p.2) :=
  block.branch.prodMap_eq E₀ p

/-- Full residual block map `x ↦ branchEval x + x`. -/
def eval (x : E₀) : E₀ := block.branchEval x + x
lemma eval_def (x : E₀) : block.eval x = block.branchEval x + x := by rfl

/-- Exact equivalence between the unfolded product-diagram arrow composition
`(π₁ + π₂) ∘ (∏ (Λ_j × Id)) ∘ (Id, Id)` (`eq:residual_block`) and `branchEval x + x`. -/
theorem prodAdd_prodChain_dupDiag (x : E₀) :
    prodAdd (block.prodChain (dupDiag x)) = block.branchEval x + x := by simp [dupDiag_def]

/-- Residual block evaluation `block.eval x` equals the unfolded product-diagram composition. -/
theorem eval_eq_prodDiagram (x : E₀) :
    block.eval x = prodAdd (block.prodChain (dupDiag x)) :=
  (block.prodAdd_prodChain_dupDiag x).symm

/-- Function-level equivalence `block.eval = prodAdd ∘ block.prodChain ∘ dupDiag`. -/
theorem eval_eq_comp : block.eval = prodAdd ∘ block.prodChain ∘ dupDiag :=
  funext block.eval_eq_prodDiagram

/-- Every `C^1` residual block is `ContDiffOn ℝ 1` on `block.dom`. -/
theorem eval_contDiffOn : ContDiffOn ℝ 1 block.eval block.dom := by
  rw [show block.eval = fun x ↦ block.branchEval x + x from funext block.eval_def]
  exact block.branchEval_contDiffOn.add contDiffOn_id

lemma fderiv_eval {x : E₀} (hx : x ∈ block.dom) :
    fderiv ℝ block.eval x = fderiv ℝ block.branchEval x + ContinuousLinearMap.id ℝ E₀ := by
  have hfun : block.eval = fun z ↦ block.branchEval z + z := funext block.eval_def
  have hd : DifferentiableAt ℝ block.branchEval x :=
    (block.branchEval_contDiffOn.contDiffAt (block.isOpen_dom.mem_nhds hx)).differentiableAt
      one_ne_zero
  rw [hfun]; exact (hd.hasFDerivAt.add (ContinuousLinearMap.id ℝ E₀).hasFDerivAt).fderiv

/-- Characterization of when a residual block defines a `C^1` submersion on `block.dom`. -/
theorem isSubmersionOnOpen_iff :
    IsSubmersionOnOpen block.dom block.eval ↔
      ∀ x ∈ block.dom,
        Function.Surjective (fderiv ℝ block.branchEval x + ContinuousLinearMap.id ℝ E₀) := by
  rw [isSubmersionOnOpen_iff_surjective_fderiv]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ⟨block.eval_contDiffOn, fun x hx ↦ ?_⟩⟩
  · simpa [block.fderiv_eval hx] using h.2 x hx
  · rw [block.fderiv_eval hx]; exact h x hx

/-- In finite dimensions, `‖Df_x‖ < 1` implies `I + Df_x` is injective hence surjective, making
`block.eval` a `C^1` submersion on `block.dom`. -/
theorem isSubmersionOnOpen_of_opNorm_lt_one [FiniteDimensional ℝ E₀]
    (hnorm : ∀ x ∈ block.dom, ‖fderiv ℝ block.branchEval x‖ < 1) :
    IsSubmersionOnOpen block.dom block.eval := by
  refine block.isSubmersionOnOpen_iff.2 fun x hx ↦
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 ?_
  rw [injective_iff_map_eq_zero]; intro v hv; by_contra hv0
  have hveq : v = -fderiv ℝ block.branchEval x v := eq_neg_of_add_eq_zero_right hv
  have h1 : ‖v‖ ≤ ‖fderiv ℝ block.branchEval x‖ * ‖v‖ := by
    conv_lhs => rw [hveq, norm_neg]
    exact (fderiv ℝ block.branchEval x).le_opNorm v
  have h2 : ‖fderiv ℝ block.branchEval x‖ * ‖v‖ < 1 * ‖v‖ :=
    mul_lt_mul_of_pos_right (hnorm x hx) (norm_pos_iff.2 hv0)
  linarith

/-- Banach contraction surjectivity (`manuscript.tex:461-470`): on any complete normed space
`E₀`, if `block.dom = Set.univ` and `‖Df_x‖ ≤ c < 1` uniformly on `E₀`, then `block.eval` is
surjective via Banach's fixed-point theorem applied to `x ↦ y - block.branchEval x`. -/
theorem surjective_of_opNorm_le [CompleteSpace E₀] (hdom : block.dom = Set.univ)
    (hcontr : ∃ c < 1, ∀ x : E₀, ‖fderiv ℝ block.branchEval x‖ ≤ c) :
    Function.Surjective block.eval := by
  obtain ⟨c, hc1, hc⟩ := hcontr
  let K : ℝ≥0 := Real.toNNReal (max c 0)
  have hK_coe : (K : ℝ) = max c 0 := Real.coe_toNNReal _ (le_max_right c 0)
  have hK_lt : K < 1 := by
    rw [← NNReal.coe_lt_coe, hK_coe, NNReal.coe_one]; exact max_lt hc1 zero_lt_one
  have hdiff : Differentiable ℝ block.branchEval :=
    (contDiffOn_univ.1 (hdom ▸ block.branchEval_contDiffOn)).differentiable one_ne_zero
  have hLipBranch : LipschitzWith K block.branchEval :=
    lipschitzWith_of_nnNorm_fderiv_le hdiff fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, hK_coe]; exact (hc x).trans (le_max_left c 0)
  intro y
  have hContract : ContractingWith K (fun x ↦ y - block.branchEval x) := by
    refine ⟨hK_lt, lipschitzWith_iff_dist_le_mul.2 fun x₁ x₂ ↦ ?_⟩
    rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
    simpa [dist_eq_norm] using lipschitzWith_iff_dist_le_mul.1 hLipBranch x₁ x₂
  obtain ⟨x, hfix, _⟩ := hContract.exists_fixedPoint 0 (by simp [edist_dist])
  refine ⟨x, ?_⟩
  change y - block.branchEval x = x at hfix
  rw [eval_def]; nth_rw 2 [← hfix]; exact add_sub_cancel _ _

/-- Corollary of `surjective_of_opNorm_le`: `block.eval '' Set.univ = Set.univ`. -/
theorem range_eq_univ_of_opNorm_le [CompleteSpace E₀] (hdom : block.dom = Set.univ)
    (hcontr : ∃ c < 1, ∀ x : E₀, ‖fderiv ℝ block.branchEval x‖ ≤ c) :
    block.eval '' Set.univ = Set.univ :=
  Set.image_univ.trans (block.surjective_of_opNorm_le hdom hcontr).range_eq

/-- Pullback `Manifold.SingularRiemannianMetric` on `block.domOpens` induced by
`block.eval : block.domOpens → V` (`manuscript.tex:470`). -/
def pullbackMetric {V : TopologicalSpace.Opens E₀} (hMap : MapsTo block.eval block.dom V)
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, E₀) 0 V) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, E₀) 0 block.domOpens :=
  pullbackOpens block.domOpens V block.eval
    (by simpa [coe_domOpens] using block.eval_contDiffOn)
    (by simpa [coe_domOpens] using hMap) gOut

lemma pullbackMetric_def {V : TopologicalSpace.Opens E₀} (hMap : MapsTo block.eval block.dom V)
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, E₀) 0 V) :
    block.pullbackMetric hMap gOut =
      pullbackOpens block.domOpens V block.eval
        (by simpa [coe_domOpens] using block.eval_contDiffOn)
        (by simpa [coe_domOpens] using hMap) gOut := by rfl

@[simp] lemma pullbackMetric_form {V : TopologicalSpace.Opens E₀}
    (hMap : MapsTo block.eval block.dom V) (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, E₀) 0 V)
    (p : block.domOpens) (v w : TangentSpace 𝓘(ℝ, E₀) p) :
    (block.pullbackMetric hMap gOut).form p v w =
      gOut.form
        (restrictOpens block.domOpens V block.eval (by simpa [coe_domOpens] using hMap) p)
        ((tangentToAmbient _).symm (fderiv ℝ block.eval p.1 (tangentToAmbient p v)))
        ((tangentToAmbient _).symm (fderiv ℝ block.eval p.1 (tangentToAmbient p w))) :=
  pullbackOpens_form block.domOpens V block.eval
    (by simpa [coe_domOpens] using block.eval_contDiffOn)
    (by simpa [coe_domOpens] using hMap) gOut p v w

/-- When `gOut` is positive definite on `V`, the null subspace of `block.pullbackMetric` at
`p : block.domOpens` identifies via `tangentToAmbient p` with `Ker(D(block.eval)_p)`
(`manuscript.tex:470`). -/
theorem nullSubspace_pullbackMetric_eq_ker_fderiv {V : TopologicalSpace.Opens E₀}
    (hMap : MapsTo block.eval block.dom V) (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, E₀) 0 V)
    (hpos : gOut.IsPosDef) (p : block.domOpens) :
    Submodule.map (tangentToAmbient p).toLinearMap
        ((block.pullbackMetric hMap gOut).nullSubspace p) =
      (fderiv ℝ block.eval p.1).ker :=
  nullSubspace_pullbackOpens_eq_ker_fderiv block.domOpens V block.eval
    (by simpa [coe_domOpens] using block.eval_contDiffOn)
    (by simpa [coe_domOpens] using hMap) gOut hpos p

/-- Pullback `Manifold.SingularRiemannianMetric` on `block.domOpens` from an ambient metric on
`E₀`. -/
def pullbackFromAmbient (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, E₀) 0 E₀) :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, E₀) 0 block.domOpens :=
  Papers.arxiv_2404_06104.pullbackFromAmbient block.domOpens block.eval
    (by simpa [coe_domOpens] using block.eval_contDiffOn) gOut

/-- When an ambient metric `gOut` on `E₀` is positive definite, the null subspace of
`block.pullbackFromAmbient` at `p : block.domOpens` identifies with `Ker(D(block.eval)_p)`. -/
theorem nullSubspace_pullbackFromAmbient_eq_ker_fderiv
    (gOut : Manifold.SingularRiemannianMetric 𝓘(ℝ, E₀) 0 E₀) (hpos : gOut.IsPosDef)
    (p : block.domOpens) :
    Submodule.map (tangentToAmbient p).toLinearMap
        ((block.pullbackFromAmbient gOut).nullSubspace p) =
      (fderiv ℝ block.eval p.1).ker :=
  Papers.arxiv_2404_06104.nullSubspace_pullbackFromAmbient_eq_ker_fderiv block.domOpens
    block.eval (by simpa [coe_domOpens] using block.eval_contDiffOn) gOut hpos p

end Ops

end ResidualBlock

end ResidualBlockOps

section BridgesAndUNet

/-- Bridge converting a `C^1`-activated `NeuralNetwork.ResNetLayer N` into a `ResidualBlock`
on `EuclideanSpace ℝ (Fin N)`. -/
def resNetLayerToResidualBlock {N : ℕ} (layer : NeuralNetwork.ResNetLayer N)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) : ResidualBlock (EuclideanSpace ℝ (Fin N)) where
  dom := Set.univ
  outDom := Set.univ
  branch :=
    let Λ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun x ↦
      WithLp.toLp 2 (NeuralNetwork.multidimAct σ (layer.weight.mulVec x.ofLp + layer.bias))
    have haff : ContDiff ℝ 1
        (fun x : EuclideanSpace ℝ (Fin N) ↦ layer.weight.mulVec x.ofLp + layer.bias) := by
      refine (contDiff_pi.2 fun i ↦ ?_).add contDiff_const
      change ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin N) ↦
        ∑ j : Fin N, layer.weight i j * x j
      exact ContDiff.sum fun j _ ↦ contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    have hΛ : ContDiff ℝ 1 Λ :=
      (toLpCLM N).contDiff.comp ((NeuralNetwork.contDiff_multidimAct hσ).comp haff)
    .single isOpen_univ isOpen_univ Λ hΛ.contDiffOn (mapsTo_univ _ _)

/-- Exact agreement between `(resNetLayerToResidualBlock layer hσ).eval x` and the Euclidean
lift of `layer.eval σ x.ofLp`. -/
theorem resNetLayerToResidualBlock_eval {N : ℕ} (layer : NeuralNetwork.ResNetLayer N)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (x : EuclideanSpace ℝ (Fin N)) :
    (resNetLayerToResidualBlock layer hσ).eval x = WithLp.toLp 2 (layer.eval σ x.ofLp) := by
  ext i
  rw [ResidualBlock.eval_def, ResidualBlock.branchEval_def]
  dsimp [resNetLayerToResidualBlock]
  rw [SmoothBranchChain.eval_single]
  simp [NeuralNetwork.ResNetLayer.eval_apply, add_comm]

/-- U-Net concatenation skip connection (`manuscript.tex:448-450`): propagates an encoder feature
`e : E_enc` alongside a `SmoothBranchChain` `c : M₀ → ... → M₁` via `(z, e) ↦ (c.eval z, e)`. -/
def uNetSkipConcat (E_enc : Type u)
    {E₀ E₁ : Type u} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {M₀ : Set E₀} {M₁ : Set E₁}
    (c : SmoothBranchChain E₀ M₀ E₁ M₁) : E₀ × E_enc → E₁ × E_enc :=
  c.prodMap E_enc

@[simp] lemma uNetSkipConcat_apply (E_enc : Type u)
    {E₀ E₁ : Type u} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {M₀ : Set E₀} {M₁ : Set E₁}
    (c : SmoothBranchChain E₀ M₀ E₁ M₁) (p : E₀ × E_enc) :
    uNetSkipConcat E_enc c p = (c.eval p.1, p.2) :=
  c.prodMap_eq E_enc p

/-- `uNetSkipConcat` is `C^1` on `M₀ ×ˢ M_enc` (`manuscript.tex:448-450`). -/
theorem contDiffOn_uNetSkipConcat (E_enc : Type u) [NormedAddCommGroup E_enc]
    [NormedSpace ℝ E_enc] {E₀ E₁ : Type u} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {M₀ : Set E₀} {M₁ : Set E₁}
    (c : SmoothBranchChain E₀ M₀ E₁ M₁) (M_enc : Set E_enc) :
    ContDiffOn ℝ 1 (uNetSkipConcat E_enc c) (M₀ ×ˢ M_enc) :=
  c.prodMap_contDiffOn M_enc

/-- U-Net additive skip connection `(z, e) ↦ c.eval z + e` (`manuscript.tex:448-450`). -/
def uNetSkipAdd {E₀ : Type u} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {M₀ M₁ : Set E₀} (c : SmoothBranchChain E₀ M₀ E₀ M₁) : E₀ × E₀ → E₀ :=
  prodAdd ∘ c.prodMap E₀

@[simp] lemma uNetSkipAdd_apply {E₀ : Type u} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {M₀ M₁ : Set E₀} (c : SmoothBranchChain E₀ M₀ E₀ M₁) (p : E₀ × E₀) :
    uNetSkipAdd c p = c.eval p.1 + p.2 := by
  simp [uNetSkipAdd, prodAdd_def]

/-- `uNetSkipAdd` is `C^1` on `M₀ ×ˢ M_enc` (`manuscript.tex:448-450`). -/
theorem contDiffOn_uNetSkipAdd {E₀ : Type u} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    {M₀ M₁ : Set E₀} (c : SmoothBranchChain E₀ M₀ E₀ M₁) (M_enc : Set E₀) :
    ContDiffOn ℝ 1 (uNetSkipAdd c) (M₀ ×ˢ M_enc) := by
  rw [show uNetSkipAdd c = fun p : E₀ × E₀ ↦ c.eval p.1 + p.2 from funext (uNetSkipAdd_apply c)]
  exact (c.eval_contDiffOn.comp (contDiffOn_fst (s := M₀ ×ˢ M_enc)) fun _ hp ↦ hp.1).add
    contDiffOn_snd

/-- General U-Net skip connection combining `(c.eval z, e)` via a `C^1` decoder map `merge`. -/
def uNetSkipMerge {E_enc E₀ E₁ E_out : Type u}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {M₀ : Set E₀} {M₁ : Set E₁}
    (c : SmoothBranchChain E₀ M₀ E₁ M₁) (merge : E₁ × E_enc → E_out) : E₀ × E_enc → E_out :=
  merge ∘ c.prodMap E_enc

@[simp] lemma uNetSkipMerge_apply {E_enc E₀ E₁ E_out : Type u}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {M₀ : Set E₀} {M₁ : Set E₁} (c : SmoothBranchChain E₀ M₀ E₁ M₁)
    (merge : E₁ × E_enc → E_out) (p : E₀ × E_enc) :
    uNetSkipMerge c merge p = merge (c.eval p.1, p.2) := by
  simp [uNetSkipMerge]

/-- Composing a `C^1` decoder `merge` with a U-Net skip branch yields a `C^1` map on
`M₀ ×ˢ M_enc`. -/
theorem contDiffOn_uNetSkipMerge {E_enc E₀ E₁ E_out : Type u} [NormedAddCommGroup E_enc]
    [NormedSpace ℝ E_enc] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E_out] [NormedSpace ℝ E_out]
    {M₀ : Set E₀} {M₁ : Set E₁} {M_enc : Set E_enc} (c : SmoothBranchChain E₀ M₀ E₁ M₁)
    {merge : E₁ × E_enc → E_out} (hmerge : ContDiffOn ℝ 1 merge (M₁ ×ˢ M_enc)) :
    ContDiffOn ℝ 1 (uNetSkipMerge c merge) (M₀ ×ˢ M_enc) := by
  rw [show uNetSkipMerge c merge = merge ∘ c.prodMap E_enc from rfl]
  exact hmerge.comp (c.prodMap_contDiffOn M_enc) (c.prodMap_mapsTo E_enc M_enc)

end BridgesAndUNet

section FigureResidualAndWitness

/-- Exact `k = 2` chain factorization matching `fig:residual` (`manuscript.tex:452-469`):
`M₀ --{(Id, Id)}--> M₀ × M₀ --{Λ₁ × Id}--> M₁ × M₀ --{Λ₂ × Id}--> M₂ × M₀ --{π₁ + π₂}--> M₃`,
showing `block.length = 2`, `block.prodChain = (Λ₂ × id) ∘ (Λ₁ × id)`, and diagram arrows. -/
theorem residualBlock_twoStep_factorization {E₀ E₁ : Type u}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {M₀ : Set E₀} {M₁ : Set E₁} {M₂ M₃ : Set E₀}
    (hM₀ : IsOpen M₀) (hM₁ : IsOpen M₁) (hM₂ : IsOpen M₂)
    (Λ₁ : E₀ → E₁) (hCont₁ : ContDiffOn ℝ 1 Λ₁ M₀) (hMap₁ : MapsTo Λ₁ M₀ M₁)
    (Λ₂ : E₁ → E₀) (hCont₂ : ContDiffOn ℝ 1 Λ₂ M₁) (hMap₂ : MapsTo Λ₂ M₁ M₂)
    (hAdd : ∀ p ∈ M₂, ∀ q ∈ M₀, p + q ∈ M₃) :
    let block : ResidualBlock E₀ :=
      ⟨M₀, M₂, .cons hM₀ Λ₁ hCont₁ hMap₁ (.single hM₁ hM₂ Λ₂ hCont₂ hMap₂)⟩
    block.length = 2 ∧
      block.prodChain = Prod.map Λ₂ id ∘ Prod.map Λ₁ id ∧
      block.branchEval = Λ₂ ∘ Λ₁ ∧
      block.eval = prodAdd ∘ (Prod.map Λ₂ id ∘ Prod.map Λ₁ id) ∘ dupDiag ∧
      (∀ x : E₀, block.eval x = Λ₂ (Λ₁ x) + x) ∧
      MapsTo dupDiag M₀ (M₀ ×ˢ M₀) ∧
      (MapsTo (Prod.map Λ₁ id) (M₀ ×ˢ M₀) (M₁ ×ˢ M₀) ∧
        ContDiffOn ℝ 1 (Prod.map Λ₁ id) (M₀ ×ˢ M₀)) ∧
      (MapsTo (Prod.map Λ₂ id) (M₁ ×ˢ M₀) (M₂ ×ˢ M₀) ∧
        ContDiffOn ℝ 1 (Prod.map Λ₂ id) (M₁ ×ˢ M₀)) ∧
      MapsTo prodAdd (M₂ ×ˢ M₀) M₃ ∧ MapsTo block.eval M₀ M₃ := by
  intro block
  have hprod : block.prodChain = Prod.map Λ₂ id ∘ Prod.map Λ₁ id := by
    rw [ResidualBlock.prodChain_def, SmoothBranchChain.prodMap_cons,
      SmoothBranchChain.prodMap_single]
  have hbr : block.branchEval = Λ₂ ∘ Λ₁ := by
    rw [ResidualBlock.branchEval_def, SmoothBranchChain.eval_cons, SmoothBranchChain.eval_single]
  have hev : block.eval = prodAdd ∘ (Prod.map Λ₂ id ∘ Prod.map Λ₁ id) ∘ dupDiag := by
    rw [block.eval_eq_comp, hprod]
  have hcd₁ : ContDiffOn ℝ 1 (Prod.map Λ₁ id) (M₀ ×ˢ M₀) :=
    (hCont₁.comp (contDiffOn_fst (s := M₀ ×ˢ M₀)) fun _ hp ↦ hp.1).prodMk contDiffOn_snd
  have hcd₂ : ContDiffOn ℝ 1 (Prod.map Λ₂ id) (M₁ ×ˢ M₀) :=
    (hCont₂.comp (contDiffOn_fst (s := M₁ ×ˢ M₀)) fun _ hp ↦ hp.1).prodMk contDiffOn_snd
  refine ⟨by rfl, hprod, hbr, hev, fun x ↦ by simp [hev, prodAdd_def, dupDiag_def],
    dupDiag_mapsTo M₀, ⟨fun _ hp ↦ ⟨hMap₁ hp.1, hp.2⟩, hcd₁⟩,
    ⟨fun _ hp ↦ ⟨hMap₂ hp.1, hp.2⟩, hcd₂⟩, fun _ hp ↦ hAdd _ hp.1 _ hp.2,
    fun x hx ↦ by rw [ResidualBlock.eval_def, hbr]; exact hAdd _ (hMap₂ (hMap₁ hx)) _ hx⟩

/-- First branch layer `ℝ² → ℝ³` of the concrete `fig:residual` witness `resBlockWitness`. -/
def resBlockWitnessL1 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(1 / 4 : ℝ) * Real.tanh (x 0), (1 / 4 : ℝ) * Real.tanh (x 1),
    (1 / 4 : ℝ) * Real.tanh (x 0)]

private lemma contDiff_resBlockWitnessL1 : ContDiff ℝ 1 resBlockWitnessL1 := by
  have hc : ∀ i : Fin 2, ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 4 : ℝ) * Real.tanh (x i) := fun i ↦
    contDiff_const.mul ((Real.contDiff_tanh (n := (1 : ℕ∞ω))).comp
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)
  have hpi : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 2) ↦
      ![(1 / 4 : ℝ) * Real.tanh (x 0), (1 / 4 : ℝ) * Real.tanh (x 1),
        (1 / 4 : ℝ) * Real.tanh (x 0)] :=
    contDiff_pi.2 fun j ↦ by fin_cases j <;> [exact hc 0; exact hc 1; exact hc 0]
  exact (toLpCLM 3).contDiff.comp hpi

/-- Concrete length-2 `C^1` residual block witness `ℝ² → ℝ³ → ℝ²` matching `fig:residual`. -/
def resBlockWitness : ResidualBlock (EuclideanSpace ℝ (Fin 2)) where
  dom := Set.univ
  outDom := Set.univ
  branch :=
    .cons isOpen_univ resBlockWitnessL1 contDiff_resBlockWitnessL1.contDiffOn (mapsTo_univ _ _)
      (.single isOpen_univ isOpen_univ (resDropLastProj 2) (resDropLastProj 2).contDiff.contDiffOn
        (mapsTo_univ _ _))

/-- `resBlockWitness` is a genuine length-2 residual block (`k = 2`). -/
theorem resBlockWitness_length : resBlockWitness.length = 2 := by rfl

private lemma resBlockWitness_branchEval_eq (x : EuclideanSpace ℝ (Fin 2)) :
    resBlockWitness.branchEval x =
      WithLp.toLp 2 (fun j : Fin 2 ↦ (1 / 4 : ℝ) * Real.tanh (x j)) := by
  ext j; fin_cases j <;> rfl

/-- Coordinate formula for `resBlockWitness.eval`. -/
theorem resBlockWitness_eval_apply (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    resBlockWitness.eval x j = (1 / 4 : ℝ) * Real.tanh (x j) + x j := by
  rw [ResidualBlock.eval_def, PiLp.add_apply, resBlockWitness_branchEval_eq]

/-- The branch differential of `resBlockWitness` satisfies `‖Df_x‖ < 1` everywhere. -/
theorem resBlockWitness_branch_opNorm_lt_one (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ resBlockWitness.branchEval x‖ < 1 := by
  have hf : HasFDerivAt resBlockWitness.branchEval
      (diagEuclidLinear 2 (fun j : Fin 2 ↦ (1 / 4 : ℝ) * (1 / Real.cosh (x j) ^ 2))) x := by
    rw [funext resBlockWitness_branchEval_eq]
    exact hasFDerivAt_euclid_coordwise (fun _ t ↦ (1 / 4 : ℝ) * Real.tanh t) _ x
      fun j ↦ by simpa using (Real.hasDerivAt_tanh (x j)).const_mul (1 / 4 : ℝ)
  rw [hf.fderiv]
  refine (opNorm_diagEuclidLinear_le (M := 1 / 4) (by norm_num) fun j ↦ ?_).trans_lt (by norm_num)
  have hinv : 1 / Real.cosh (x j) ^ 2 ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (Real.one_le_cosh (x j))) (by positivity)
  rw [abs_of_nonneg (by positivity)]; nlinarith

/-- `resBlockWitness.eval` is a genuine global `C^1` submersion on `ℝ²`. -/
theorem resBlockWitness_isSubmersionOnOpen :
    IsSubmersionOnOpen resBlockWitness.dom resBlockWitness.eval :=
  resBlockWitness.isSubmersionOnOpen_of_opNorm_lt_one fun x _ ↦
    resBlockWitness_branch_opNorm_lt_one x

/-- Pullback `Manifold.SingularRiemannianMetric` on `resBlockWitness.domOpens` induced by
composing `resBlockWitness.eval` with the projection `ℝ² → ℝ¹`. -/
def resBlockWitnessPullbackMetric :
    Manifold.SingularRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 resBlockWitness.domOpens :=
  resBlockWitness.pullbackMetric (V := ⊤) (mapsTo_univ _ _)
    (pullbackFromAmbient (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
      (resDropLastProj 1) (resDropLastProj 1).contDiff.contDiffOn
      (ofEuclidean (EuclideanSpace ℝ (Fin 1)) 0))

/-- At every point `p : resBlockWitness.domOpens`, `resBlockWitnessPullbackMetric` has a
non-trivial null subspace. -/
theorem resBlockWitness_pullbackMetric_nontrivial_nullSubspace
    (p : resBlockWitness.domOpens) :
    ∃ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p,
      v ≠ 0 ∧ v ∈ resBlockWitnessPullbackMetric.nullSubspace p := by
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  obtain ⟨u, hu⟩ :=
    ((isSubmersionOnOpen_iff_surjective_fderiv _).1 resBlockWitness_isSubmersionOnOpen).2 p.1 p.2 e1
  refine ⟨(tangentToAmbient p).symm u, ?_, ?_⟩
  · intro h0
    have hu0 : u = 0 := by simpa using congrArg (tangentToAmbient p) h0
    rw [hu0, map_zero] at hu
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hu
    simp [e1] at h1
  · rw [Manifold.SingularRiemannianMetric.mem_nullSubspace_iff, resBlockWitnessPullbackMetric,
      ResidualBlock.pullbackMetric_form, ContinuousLinearEquiv.apply_symm_apply, hu,
      pullbackFromAmbient_ofEuclidean_form, ContinuousLinearEquiv.apply_symm_apply,
      (resDropLastProj 1).fderiv]
    have hzero : resDropLastProj 1 e1 = 0 := by
      ext j; fin_cases j; change e1 (0 : Fin 1).castSucc = 0; simp [e1]
    simp [hzero]

end FigureResidualAndWitness

end

end Papers.arxiv_2404_06104
