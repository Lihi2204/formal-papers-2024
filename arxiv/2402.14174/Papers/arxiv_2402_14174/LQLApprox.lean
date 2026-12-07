module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Lidard, Haimin Hu, Asher Hancock,
   Zixu Zhang, Albert Gimó Contreras, Vikash Modi, Jonathan DeCastro, Deepak Gopinath, Guy
   Rosman, Naomi Ehrich Leonard, María Santos, Jaime Fernández Fisac, "Blending Data-Driven
   Priors in Dynamic Games", arXiv:2402.14174 (v3), https://arxiv.org/abs/2402.14174. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2402_14174.GlobalNash
public import Papers.arxiv_2402_14174.InhomLQL
public import Papers.arxiv_2402_14174.LaplaceLQL

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Cost Quadraticization, LQL Local Game Assembly, Social Cost, and Line-Search Descent

Formalization of the Linear–Quadratic–Laplace (*LQL*) cost quadraticization, local open-loop and
closed-loop inhomogeneous KL-LQG game assembly, exactness on inhomogeneous quadratic/Gaussian
models, social total and trajectory costs, first-order rollout sensitivity, backtracking line-search
strict descent, and a non-degenerate nonlinear witness for Section III-C-1
(`subsec:solving_general_KLGame`, `par: LQL`) in Lidard et al., *Blending Data-Driven Priors in
Dynamic Games* (`arXiv:2402.14174v3`).

## Main declarations

* `Papers.arxiv_2402_14174.quadraticizedCostGradX`,
  `Papers.arxiv_2402_14174.quadraticizedCostGradU`,
  `Papers.arxiv_2402_14174.quadraticizedCostQ`,
  `Papers.arxiv_2402_14174.quadraticizedCostR`,
  `Papers.arxiv_2402_14174.lqlSecondOrderCostApprox`: block gradients, Hessians, second-order
  Taylor cost model, and exact recovery on symmetric quadratic and inhomogeneous quadratic costs.
* `Papers.arxiv_2402_14174.lqlOpenLoopGame`, `Papers.arxiv_2402_14174.lqlClosedLoopGame`,
  `Papers.arxiv_2402_14174.lqlOpenLoopGame_wellPosed`,
  `Papers.arxiv_2402_14174.lqlClosedLoopGame_wellPosed`,
  `Papers.arxiv_2402_14174.lqlOpenLoopGame_stageCost`,
  `Papers.arxiv_2402_14174.lqlClosedLoopGame_stageCost`,
  `Papers.arxiv_2402_14174.lqlOpenLoopGame_exact_kllqgGame`,
  `Papers.arxiv_2402_14174.lqlClosedLoopGame_exact_closedLoopKLLQGGame`: local open-loop and
  closed-loop inhomogeneous KL-LQG game assembly in deviation coordinates around `η`,
  well-posedness, exact recovery (including first-order gradients), and global FBNE bridges.
* `Papers.arxiv_2402_14174.socialTotalCost`, `Papers.arxiv_2402_14174.socialTrajectoryCost`,
  `Papers.arxiv_2402_14174.tendsto_socialTrajectoryCost_forwardPassRollout_zero`,
  `Papers.arxiv_2402_14174.rolloutSensitivity`,
  `Papers.arxiv_2402_14174.hasDerivAt_socialTrajectoryCost_forwardPassRollout_zero`,
  `Papers.arxiv_2402_14174.exists_halving_step_strict_descent`: social costs, rollout continuity,
  first-order trajectory sensitivity, and simultaneous proximity and strict descent under halving.
* `Papers.arxiv_2402_14174.lqlWitnessGame`,
  `Papers.arxiv_2402_14174.lqlWitnessGame_wellPosed`,
  `Papers.arxiv_2402_14174.lqlWitnessGame_nonzero_grads`,
  `Papers.arxiv_2402_14174.lqlWitnessRollout_strict_descent`: two-player nonlinear witness.

## Source correspondence

* `subtex/formulation.tex` lines 624–675
  (Section III-C-1: Backward Pass, Forward Pass, and Line Search).

## Formalization Notes

* `lqlOpenLoopGame` and `lqlClosedLoopGame` assemble full inhomogeneous KL-LQG approximations
  (`InhomogeneousOpenLoopKLLQGGame` and `InhomogeneousKLLQGGame`) in deviation coordinates
  `δx = x - η.state t.castSucc`, `δu = u - (fun j ↦ η.ctrl j t)` around `η`, retaining
  first-order cost gradients `(q, r)` (`quadraticizedCostGradX`, `quadraticizedCostGradU`),
  constant stage offsets `c0`, affine dynamics drifts `dynDrift`, and shifted initial/reference
  means (`lqlOpenLoopGame_stageCost`, `lqlClosedLoopGame_stageCost`).
-/

public section

open Filter GameTheory InformationTheory MeasureTheory Matrix ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2402_14174

local postfix:1024 "ᴸ" => Matrix.toEuclideanLin
local prefix:max "𝔼 " => EuclideanSpace ℝ

/-! ### 1. First-Order Gradients and Second-Order Cost Quadraticization -/

section CostQuadraticization

private lemma inner_single_one_left {d : Type*} [Fintype d] [DecidableEq d] (r : d) (v : 𝔼 d) :
    ⟪EuclideanSpace.single r (1 : ℝ), v⟫ = v r := by
  simp [PiLp.inner_apply, EuclideanSpace.single]

private lemma euclideanSpace_sum_single {d : Type*} [Fintype d] [DecidableEq d] (v : 𝔼 d) :
    ∑ r : d, v r • EuclideanSpace.single r (1 : ℝ) = v := by
  ext k; simp [EuclideanSpace.single, Pi.single_apply]

private lemma toEuclideanLin_single_eq {a b : Type*} [Fintype b] [DecidableEq b]
    (M : Matrix a b ℝ) (i : a) (j : b) : (Mᴸ (EuclideanSpace.single j 1)) i = M i j := by
  change (M.toLpLin 2 2 (PiLp.single 2 j 1)).ofLp i = M i j
  rw [Matrix.ofLp_toLpLin]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma inner_symm_toEuclideanLin_cost {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.IsHermitian) (x y : 𝔼 d) : ⟪x, Mᴸ y⟫ = ⟪y, Mᴸ x⟫ := by
  have hMT : Mᵀ = M := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := M)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hMT] at hadj
  calc
    ⟪x, Mᴸ y⟫ = ⟪x, (LinearMap.adjoint Mᴸ) y⟫ := by rw [← hadj]
    _ = ⟪Mᴸ x, y⟫ := LinearMap.adjoint_inner_right _ _ _
    _ = ⟪y, Mᴸ x⟫ := real_inner_comm _ _

private lemma fderiv_half_quad_add_linear_const {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.IsHermitian) (q : 𝔼 d) (C : ℝ) (v w : 𝔼 d) :
    fderiv ℝ (fun z : 𝔼 d ↦ 2⁻¹ * ⟪z, Mᴸ z⟫ + ⟪q, z⟫ + C) v w = ⟪v, Mᴸ w⟫ + ⟪q, w⟫ := by
  let L := Mᴸ.toContinuousLinearMap
  have hq : HasFDerivAt (fun z : 𝔼 d ↦ 2⁻¹ * ⟪z, Mᴸ z⟫ + ⟪q, z⟫ + C)
      ((2 : ℝ)⁻¹ • ((fderivInnerCLM ℝ (v, L v)).comp
          ((ContinuousLinearMap.id ℝ (𝔼 d)).prod L)) +
        (fderivInnerCLM ℝ (q, v)).comp
          ((0 : 𝔼 d →L[ℝ] 𝔼 d).prod (ContinuousLinearMap.id ℝ (𝔼 d))) + 0) v :=
    ((((hasFDerivAt_id v).inner ℝ L.hasFDerivAt).const_mul (2⁻¹ : ℝ)).add
      ((hasFDerivAt_const q v).inner ℝ (hasFDerivAt_id v))).add (hasFDerivAt_const C v)
  rw [hq.fderiv]
  simp only [add_zero, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
    fderivInnerCLM_apply, inner_zero_left, smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap']
  rw [inner_symm_toEuclideanLin_cost hM v w]; ring

private lemma second_fderiv_half_quad_add_linear_const {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.IsHermitian) (q : 𝔼 d) (C : ℝ) (v₀ : 𝔼 d) (r s : d) :
    fderiv ℝ (fun v : 𝔼 d ↦ fderiv ℝ (fun z : 𝔼 d ↦ 2⁻¹ * ⟪z, Mᴸ z⟫ + ⟪q, z⟫ + C) v
        (EuclideanSpace.single s 1)) v₀ (EuclideanSpace.single r 1) = M r s := by
  have hfun : (fun v : 𝔼 d ↦ fderiv ℝ (fun z : 𝔼 d ↦ 2⁻¹ * ⟪z, Mᴸ z⟫ + ⟪q, z⟫ + C) v
      (EuclideanSpace.single s 1)) =
      fun v ↦ ⟪v, Mᴸ (EuclideanSpace.single s 1)⟫ + ⟪q, EuclideanSpace.single s 1⟫ :=
    funext fun v ↦ fderiv_half_quad_add_linear_const hM q C v (EuclideanSpace.single s 1)
  rw [hfun]
  have hd : HasFDerivAt
      (fun v : 𝔼 d ↦ ⟪v, Mᴸ (EuclideanSpace.single s 1)⟫ + ⟪q, EuclideanSpace.single s 1⟫)
      ((fderivInnerCLM ℝ (v₀, Mᴸ (EuclideanSpace.single s 1))).comp
          ((ContinuousLinearMap.id ℝ (𝔼 d)).prod 0) + 0) v₀ :=
    ((hasFDerivAt_id v₀).inner ℝ (hasFDerivAt_const _ v₀)).add (hasFDerivAt_const _ v₀)
  rw [hd.fderiv]
  simp only [add_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, fderivInnerCLM_apply, inner_zero_right, zero_add]
  rw [inner_single_one_left, toEuclideanLin_single_eq]

/-- First-order state gradient $\nabla_x l(\bar{x}, \bar{u})$ of a scalar stage cost `l` at
`(xBar, uBar)` in the standard Euclidean orthonormal basis. -/
noncomputable def quadraticizedCostGradX {ι nx : Type*} [DecidableEq nx] {m : ι → Type*}
    (l : 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ) (xBar : 𝔼 nx) (uBar : ∀ j, 𝔼 (m j)) : 𝔼 nx :=
  (WithLp.equiv 2 (nx → ℝ)).symm fun r ↦
    fderiv ℝ (fun x ↦ l x uBar) xBar (EuclideanSpace.single r 1)

lemma quadraticizedCostGradX_def {ι nx : Type*} [DecidableEq nx] {m : ι → Type*}
    (l : 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ) (xBar : 𝔼 nx) (uBar : ∀ j, 𝔼 (m j)) :
    quadraticizedCostGradX l xBar uBar = (WithLp.equiv 2 (nx → ℝ)).symm fun r ↦
      fderiv ℝ (fun x ↦ l x uBar) xBar (EuclideanSpace.single r 1) := by rfl

@[simp]
lemma quadraticizedCostGradX_apply {ι nx : Type*} [DecidableEq nx] {m : ι → Type*}
    (l : 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ) (xBar : 𝔼 nx) (uBar : ∀ j, 𝔼 (m j)) (r : nx) :
    quadraticizedCostGradX l xBar uBar r =
      fderiv ℝ (fun x ↦ l x uBar) xBar (EuclideanSpace.single r 1) := by rfl

/-- Euclidean inner product with `quadraticizedCostGradX l xBar uBar` equals the directional
Fréchet derivative `fderiv ℝ (fun x ↦ l x uBar) xBar`. -/
theorem inner_quadraticizedCostGradX {ι nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*}
    (l : 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ) (xBar : 𝔼 nx) (uBar : ∀ j, 𝔼 (m j)) (dx : 𝔼 nx) :
    ⟪quadraticizedCostGradX l xBar uBar, dx⟫ = fderiv ℝ (fun x ↦ l x uBar) xBar dx := by
  conv_rhs => rw [← euclideanSpace_sum_single dx]
  rw [map_sum]
  simp only [ContinuousLinearMap.map_smul, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, quadraticizedCostGradX_apply]

/-- First-order control gradient $\nabla_{u^j} l(\bar{x}, \bar{u})$ of a scalar stage cost `l` with
respect to player `j`'s control at `(xBar, uBar)` in the standard Euclidean basis. -/
noncomputable def quadraticizedCostGradU {ι nx : Type*} [DecidableEq ι] {m : ι → Type*}
    (l : 𝔼 nx → (∀ k, 𝔼 (m k)) → ℝ) (j : ι) [DecidableEq (m j)]
    (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) : 𝔼 (m j) :=
  (WithLp.equiv 2 (m j → ℝ)).symm fun r ↦
    fderiv ℝ (fun uj ↦ l xBar (Function.update uBar j uj)) (uBar j) (EuclideanSpace.single r 1)

lemma quadraticizedCostGradU_def {ι nx : Type*} [DecidableEq ι] {m : ι → Type*}
    (l : 𝔼 nx → (∀ k, 𝔼 (m k)) → ℝ) (j : ι) [DecidableEq (m j)]
    (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) :
    quadraticizedCostGradU l j xBar uBar = (WithLp.equiv 2 (m j → ℝ)).symm fun r ↦
      fderiv ℝ (fun uj ↦ l xBar (Function.update uBar j uj)) (uBar j)
        (EuclideanSpace.single r 1) := by rfl

@[simp]
lemma quadraticizedCostGradU_apply {ι nx : Type*} [DecidableEq ι] {m : ι → Type*}
    (l : 𝔼 nx → (∀ k, 𝔼 (m k)) → ℝ) (j : ι) [DecidableEq (m j)]
    (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) (r : m j) :
    quadraticizedCostGradU l j xBar uBar r =
      fderiv ℝ (fun uj ↦ l xBar (Function.update uBar j uj)) (uBar j)
        (EuclideanSpace.single r 1) := by rfl

/-- Euclidean inner product with `quadraticizedCostGradU l j xBar uBar` equals the directional
Fréchet derivative `fderiv ℝ (fun uj ↦ l xBar (Function.update uBar j uj)) (uBar j)`. -/
theorem inner_quadraticizedCostGradU {ι nx : Type*} [DecidableEq ι] {m : ι → Type*}
    (l : 𝔼 nx → (∀ k, 𝔼 (m k)) → ℝ) (j : ι) [Fintype (m j)] [DecidableEq (m j)]
    (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) (duj : 𝔼 (m j)) :
    ⟪quadraticizedCostGradU l j xBar uBar, duj⟫ =
      fderiv ℝ (fun uj ↦ l xBar (Function.update uBar j uj)) (uBar j) duj := by
  conv_rhs => rw [← euclideanSpace_sum_single duj]
  rw [map_sum]
  simp only [ContinuousLinearMap.map_smul, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, quadraticizedCostGradU_apply]

/-- Second-order state Hessian matrix $\nabla_x^2 l(\bar{x}, \bar{u})$ of a scalar stage cost `l`
at `(xBar, uBar)` in the standard Euclidean orthonormal basis. -/
noncomputable def quadraticizedCostQ {ι nx : Type*} [DecidableEq nx] {m : ι → Type*}
    (l : 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ) (xBar : 𝔼 nx) (uBar : ∀ j, 𝔼 (m j)) : Matrix nx nx ℝ :=
  Matrix.of fun r s ↦
    fderiv ℝ (fun x ↦ fderiv ℝ (fun w ↦ l w uBar) x (EuclideanSpace.single s 1))
      xBar (EuclideanSpace.single r 1)

lemma quadraticizedCostQ_def {ι nx : Type*} [DecidableEq nx] {m : ι → Type*}
    (l : 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ) (xBar : 𝔼 nx) (uBar : ∀ j, 𝔼 (m j)) :
    quadraticizedCostQ l xBar uBar = Matrix.of fun r s ↦
      fderiv ℝ (fun x ↦ fderiv ℝ (fun w ↦ l w uBar) x (EuclideanSpace.single s 1))
        xBar (EuclideanSpace.single r 1) := by rfl

@[simp]
lemma quadraticizedCostQ_apply {ι nx : Type*} [DecidableEq nx] {m : ι → Type*}
    (l : 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ) (xBar : 𝔼 nx) (uBar : ∀ j, 𝔼 (m j)) (r s : nx) :
    quadraticizedCostQ l xBar uBar r s =
      fderiv ℝ (fun x ↦ fderiv ℝ (fun w ↦ l w uBar) x (EuclideanSpace.single s 1))
        xBar (EuclideanSpace.single r 1) := by rfl

/-- Second-order control Hessian matrix $\nabla_{u^j}^2 l(\bar{x}, \bar{u})$ of a scalar stage
cost `l` with respect to player `j`'s control at `(xBar, uBar)`. -/
noncomputable def quadraticizedCostR {ι nx : Type*} [DecidableEq ι] {m : ι → Type*}
    (l : 𝔼 nx → (∀ k, 𝔼 (m k)) → ℝ) (j : ι) [DecidableEq (m j)]
    (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) : Matrix (m j) (m j) ℝ :=
  Matrix.of fun r s ↦
    fderiv ℝ (fun uj ↦ fderiv ℝ (fun wj ↦ l xBar (Function.update uBar j wj)) uj
        (EuclideanSpace.single s 1)) (uBar j) (EuclideanSpace.single r 1)

lemma quadraticizedCostR_def {ι nx : Type*} [DecidableEq ι] {m : ι → Type*}
    (l : 𝔼 nx → (∀ k, 𝔼 (m k)) → ℝ) (j : ι) [DecidableEq (m j)]
    (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) :
    quadraticizedCostR l j xBar uBar = Matrix.of fun r s ↦
      fderiv ℝ (fun uj ↦ fderiv ℝ (fun wj ↦ l xBar (Function.update uBar j wj)) uj
          (EuclideanSpace.single s 1)) (uBar j) (EuclideanSpace.single r 1) := by rfl

@[simp]
lemma quadraticizedCostR_apply {ι nx : Type*} [DecidableEq ι] {m : ι → Type*}
    (l : 𝔼 nx → (∀ k, 𝔼 (m k)) → ℝ) (j : ι) [DecidableEq (m j)]
    (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) (r s : m j) :
    quadraticizedCostR l j xBar uBar r s =
      fderiv ℝ (fun uj ↦ fderiv ℝ (fun wj ↦ l xBar (Function.update uBar j wj)) uj
          (EuclideanSpace.single s 1)) (uBar j) (EuclideanSpace.single r 1) := by rfl

section ExactQuadratic

variable {ι : Type*} [Fintype ι] {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)]

private lemma quadratic_slice_x (Q : Matrix nx nx ℝ) (R : ∀ k, Matrix (m k) (m k) ℝ)
    (uBar : ∀ k, 𝔼 (m k)) :
    (fun x : 𝔼 nx ↦ 2⁻¹ * (⟪x, Qᴸ x⟫ + ∑ k, ⟪uBar k, (R k)ᴸ (uBar k)⟫)) =
      fun x ↦ 2⁻¹ * ⟪x, Qᴸ x⟫ + ⟪(0 : 𝔼 nx), x⟫ +
        2⁻¹ * ∑ k, ⟪uBar k, (R k)ᴸ (uBar k)⟫ := by
  funext x; simp only [inner_zero_left, add_zero]; ring

private lemma quadratic_slice_u [DecidableEq ι] (Q : Matrix nx nx ℝ)
    (R : ∀ k, Matrix (m k) (m k) ℝ) (j : ι) (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) :
    (fun uj : 𝔼 (m j) ↦ 2⁻¹ * (⟪xBar, Qᴸ xBar⟫ +
        ∑ k, ⟪Function.update uBar j uj k, (R k)ᴸ (Function.update uBar j uj k)⟫)) =
      fun uj ↦ 2⁻¹ * ⟪uj, (R j)ᴸ uj⟫ + ⟪(0 : 𝔼 (m j)), uj⟫ +
        2⁻¹ * (⟪xBar, Qᴸ xBar⟫ + ∑ k ∈ Finset.univ.erase j, ⟪uBar k, (R k)ᴸ (uBar k)⟫) := by
  funext uj
  rw [← Finset.add_sum_erase Finset.univ
      (fun k ↦ ⟪Function.update uBar j uj k, (R k)ᴸ (Function.update uBar j uj k)⟫)
      (Finset.mem_univ j), Function.update_self]
  have herase :
      ∑ k ∈ Finset.univ.erase j,
          ⟪Function.update uBar j uj k, (R k)ᴸ (Function.update uBar j uj k)⟫ =
        ∑ k ∈ Finset.univ.erase j, ⟪uBar k, (R k)ᴸ (uBar k)⟫ :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [herase]; simp only [inner_zero_left, add_zero]; ring

/-- On a symmetric quadratic stage cost, `quadraticizedCostQ` recovers `Q` identically at every
operating point `(xBar, uBar)`. -/
theorem quadraticizedCostQ_quadratic {Q : Matrix nx nx ℝ} (hQ : Q.IsHermitian)
    (R : ∀ k, Matrix (m k) (m k) ℝ) (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) :
    quadraticizedCostQ (fun x u ↦ 2⁻¹ * (⟪x, Qᴸ x⟫ + ∑ k, ⟪u k, (R k)ᴸ (u k)⟫)) xBar uBar =
      Q := by
  ext r s; rw [quadraticizedCostQ_apply]; simp_rw [quadratic_slice_x Q R uBar]
  exact second_fderiv_half_quad_add_linear_const hQ 0 _ xBar r s

/-- On a symmetric quadratic stage cost, `quadraticizedCostGradX` recovers `Qᴸ xBar` identically
at every operating point `(xBar, uBar)`. -/
theorem quadraticizedCostGradX_quadratic {Q : Matrix nx nx ℝ} (hQ : Q.IsHermitian)
    (R : ∀ k, Matrix (m k) (m k) ℝ) (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) :
    quadraticizedCostGradX (fun x u ↦ 2⁻¹ * (⟪x, Qᴸ x⟫ + ∑ k, ⟪u k, (R k)ᴸ (u k)⟫)) xBar uBar =
      Qᴸ xBar := by
  ext r; rw [quadraticizedCostGradX_apply]; simp_rw [quadratic_slice_x Q R uBar]
  rw [fderiv_half_quad_add_linear_const hQ 0 _ xBar (EuclideanSpace.single r 1),
    inner_zero_left, add_zero, inner_symm_toEuclideanLin_cost hQ, inner_single_one_left]

/-- On a symmetric quadratic stage cost, `quadraticizedCostR` for player `j` recovers `R j`
identically at every operating point `(xBar, uBar)`. -/
theorem quadraticizedCostR_quadratic [DecidableEq ι] (Q : Matrix nx nx ℝ)
    {R : ∀ k, Matrix (m k) (m k) ℝ} {j : ι} (hRj : (R j).IsHermitian)
    (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) :
    quadraticizedCostR (fun x u ↦ 2⁻¹ * (⟪x, Qᴸ x⟫ + ∑ k, ⟪u k, (R k)ᴸ (u k)⟫)) j xBar uBar =
      R j := by
  ext r s; rw [quadraticizedCostR_apply]; simp_rw [quadratic_slice_u Q R j xBar uBar]
  exact second_fderiv_half_quad_add_linear_const hRj 0 _ (uBar j) r s

/-- On a symmetric quadratic stage cost, `quadraticizedCostGradU` for player `j` recovers
`(R j)ᴸ (uBar j)` identically at every operating point `(xBar, uBar)`. -/
theorem quadraticizedCostGradU_quadratic [DecidableEq ι] (Q : Matrix nx nx ℝ)
    {R : ∀ k, Matrix (m k) (m k) ℝ} {j : ι} (hRj : (R j).IsHermitian)
    (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) :
    quadraticizedCostGradU (fun x u ↦ 2⁻¹ * (⟪x, Qᴸ x⟫ + ∑ k, ⟪u k, (R k)ᴸ (u k)⟫))
        j xBar uBar =
      (R j)ᴸ (uBar j) := by
  ext r; rw [quadraticizedCostGradU_apply]; simp_rw [quadratic_slice_u Q R j xBar uBar]
  rw [fderiv_half_quad_add_linear_const hRj 0 _ (uBar j) (EuclideanSpace.single r 1),
    inner_zero_left, add_zero, inner_symm_toEuclideanLin_cost hRj, inner_single_one_left]

/-- Second-order Taylor quadratic model of a scalar stage cost `l` around `(xBar, uBar)` using
the block gradients and Hessians (`quadraticizedCostGradX`, `quadraticizedCostGradU`,
`quadraticizedCostQ`, `quadraticizedCostR`). -/
noncomputable def lqlSecondOrderCostApprox [DecidableEq ι]
    (l : 𝔼 nx → (∀ k, 𝔼 (m k)) → ℝ) (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k))
    (x : 𝔼 nx) (u : ∀ k, 𝔼 (m k)) : ℝ :=
  l xBar uBar + ⟪quadraticizedCostGradX l xBar uBar, x - xBar⟫ +
    ∑ j, ⟪quadraticizedCostGradU l j xBar uBar, u j - uBar j⟫ +
    2⁻¹ * (⟪x - xBar, (quadraticizedCostQ l xBar uBar)ᴸ (x - xBar)⟫ +
      ∑ j, ⟪u j - uBar j, (quadraticizedCostR l j xBar uBar)ᴸ (u j - uBar j)⟫)

lemma lqlSecondOrderCostApprox_def [DecidableEq ι]
    (l : 𝔼 nx → (∀ k, 𝔼 (m k)) → ℝ) (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k))
    (x : 𝔼 nx) (u : ∀ k, 𝔼 (m k)) :
    lqlSecondOrderCostApprox l xBar uBar x u =
      l xBar uBar + ⟪quadraticizedCostGradX l xBar uBar, x - xBar⟫ +
        ∑ j, ⟪quadraticizedCostGradU l j xBar uBar, u j - uBar j⟫ +
        2⁻¹ * (⟪x - xBar, (quadraticizedCostQ l xBar uBar)ᴸ (x - xBar)⟫ +
          ∑ j, ⟪u j - uBar j, (quadraticizedCostR l j xBar uBar)ᴸ (u j - uBar j)⟫) := by rfl

@[simp]
lemma lqlSecondOrderCostApprox_self [DecidableEq ι]
    (l : 𝔼 nx → (∀ k, 𝔼 (m k)) → ℝ) (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) :
    lqlSecondOrderCostApprox l xBar uBar xBar uBar = l xBar uBar := by
  simp [lqlSecondOrderCostApprox]

private lemma half_quad_taylor_identity {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.IsHermitian) (xBar x : 𝔼 d) :
    2⁻¹ * ⟪xBar, Mᴸ xBar⟫ + ⟪Mᴸ xBar, x - xBar⟫ + 2⁻¹ * ⟪x - xBar, Mᴸ (x - xBar)⟫ =
      2⁻¹ * ⟪x, Mᴸ x⟫ := by
  have h1 : ⟪Mᴸ xBar, x⟫ = ⟪xBar, Mᴸ x⟫ :=
    (real_inner_comm _ _).trans (inner_symm_toEuclideanLin_cost hM xBar x).symm
  have h2 : ⟪Mᴸ xBar, xBar⟫ = ⟪xBar, Mᴸ xBar⟫ := real_inner_comm _ _
  have h3 : ⟪x, Mᴸ xBar⟫ = ⟪xBar, Mᴸ x⟫ := (inner_symm_toEuclideanLin_cost hM xBar x).symm
  simp only [map_sub, inner_sub_left, inner_sub_right, h1, h2, h3]; ring

/-- On any block-diagonal quadratic stage cost with Hermitian matrices `Q` and `R j`, the
second-order Taylor approximation `lqlSecondOrderCostApprox` around any `(xBar, uBar)` reproduces
the stage cost identically across all `(x, u)`. -/
theorem lqlSecondOrderCostApprox_quadratic [DecidableEq ι] {Q : Matrix nx nx ℝ}
    (hQ : Q.IsHermitian) {R : ∀ k, Matrix (m k) (m k) ℝ} (hR : ∀ k, (R k).IsHermitian)
    (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) (x : 𝔼 nx) (u : ∀ k, 𝔼 (m k)) :
    lqlSecondOrderCostApprox
        (fun x' u' ↦ 2⁻¹ * (⟪x', Qᴸ x'⟫ + ∑ k, ⟪u' k, (R k)ᴸ (u' k)⟫)) xBar uBar x u =
      2⁻¹ * (⟪x, Qᴸ x⟫ + ∑ k, ⟪u k, (R k)ᴸ (u k)⟫) := by
  rw [lqlSecondOrderCostApprox_def, quadraticizedCostGradX_quadratic hQ R,
    quadraticizedCostQ_quadratic hQ R]
  simp_rw [fun k ↦ quadraticizedCostGradU_quadratic Q (hR k) xBar uBar,
    fun k ↦ quadraticizedCostR_quadratic Q (hR k) xBar uBar]
  have hx := half_quad_taylor_identity hQ xBar x
  have hu :
      ∑ j, (2⁻¹ * ⟪uBar j, (R j)ᴸ (uBar j)⟫ + ⟪(R j)ᴸ (uBar j), u j - uBar j⟫ +
          2⁻¹ * ⟪u j - uBar j, (R j)ᴸ (u j - uBar j)⟫) =
        ∑ j, 2⁻¹ * ⟪u j, (R j)ᴸ (u j)⟫ :=
    Finset.sum_congr rfl fun j _ ↦ half_quad_taylor_identity (hR j) (uBar j) (u j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hu ⊢; linarith

private lemma inhom_quadratic_slice_x (Q : Matrix nx nx ℝ) (R : ∀ k, Matrix (m k) (m k) ℝ)
    (q : 𝔼 nx) (r : ∀ k, 𝔼 (m k)) (c0 : ℝ) (uBar : ∀ k, 𝔼 (m k)) :
    (fun x : 𝔼 nx ↦ 2⁻¹ * (⟪x, Qᴸ x⟫ + ∑ k, ⟪uBar k, (R k)ᴸ (uBar k)⟫) +
        ⟪q, x⟫ + ∑ k, ⟪r k, uBar k⟫ + c0) =
      fun x ↦ 2⁻¹ * ⟪x, Qᴸ x⟫ + ⟪q, x⟫ +
        (2⁻¹ * ∑ k, ⟪uBar k, (R k)ᴸ (uBar k)⟫ + ∑ k, ⟪r k, uBar k⟫ + c0) := by
  funext x; ring

private lemma inhom_quadratic_slice_u [DecidableEq ι] (Q : Matrix nx nx ℝ)
    (R : ∀ k, Matrix (m k) (m k) ℝ) (q : 𝔼 nx) (r : ∀ k, 𝔼 (m k)) (c0 : ℝ) (j : ι)
    (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) :
    (fun uj : 𝔼 (m j) ↦ 2⁻¹ * (⟪xBar, Qᴸ xBar⟫ +
        ∑ k, ⟪Function.update uBar j uj k, (R k)ᴸ (Function.update uBar j uj k)⟫) +
        ⟪q, xBar⟫ + ∑ k, ⟪r k, Function.update uBar j uj k⟫ + c0) =
      fun uj ↦ 2⁻¹ * ⟪uj, (R j)ᴸ uj⟫ + ⟪r j, uj⟫ +
        (2⁻¹ * (⟪xBar, Qᴸ xBar⟫ + ∑ k ∈ Finset.univ.erase j, ⟪uBar k, (R k)ᴸ (uBar k)⟫) +
          ⟪q, xBar⟫ + ∑ k ∈ Finset.univ.erase j, ⟪r k, uBar k⟫ + c0) := by
  funext uj
  rw [← Finset.add_sum_erase Finset.univ
      (fun k ↦ ⟪Function.update uBar j uj k, (R k)ᴸ (Function.update uBar j uj k)⟫)
      (Finset.mem_univ j), Function.update_self,
    ← Finset.add_sum_erase Finset.univ
      (fun k ↦ ⟪r k, Function.update uBar j uj k⟫) (Finset.mem_univ j), Function.update_self]
  have h1 :
      ∑ k ∈ Finset.univ.erase j,
          ⟪Function.update uBar j uj k, (R k)ᴸ (Function.update uBar j uj k)⟫ =
        ∑ k ∈ Finset.univ.erase j, ⟪uBar k, (R k)ᴸ (uBar k)⟫ :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have h2 : ∑ k ∈ Finset.univ.erase j, ⟪r k, Function.update uBar j uj k⟫ =
      ∑ k ∈ Finset.univ.erase j, ⟪r k, uBar k⟫ :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [h1, h2]; ring

/-- On any inhomogeneous block-diagonal quadratic stage cost with Hermitian matrices `Q` and `R k`,
`quadraticizedCostQ` recovers `Q`. -/
theorem quadraticizedCostQ_inhomQuadratic {Q : Matrix nx nx ℝ} (hQ : Q.IsHermitian)
    (R : ∀ k, Matrix (m k) (m k) ℝ) (q : 𝔼 nx) (r : ∀ k, 𝔼 (m k)) (c0 : ℝ)
    (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) :
    quadraticizedCostQ (fun x u ↦ 2⁻¹ * (⟪x, Qᴸ x⟫ + ∑ k, ⟪u k, (R k)ᴸ (u k)⟫) +
      ⟪q, x⟫ + ∑ k, ⟪r k, u k⟫ + c0) xBar uBar = Q := by
  ext a b; rw [quadraticizedCostQ_apply]; simp_rw [inhom_quadratic_slice_x Q R q r c0 uBar]
  exact second_fderiv_half_quad_add_linear_const hQ q _ xBar a b

/-- On any inhomogeneous block-diagonal quadratic stage cost with Hermitian `Q`,
`quadraticizedCostGradX` recovers `Qᴸ xBar + q`. -/
theorem quadraticizedCostGradX_inhomQuadratic {Q : Matrix nx nx ℝ} (hQ : Q.IsHermitian)
    (R : ∀ k, Matrix (m k) (m k) ℝ) (q : 𝔼 nx) (r : ∀ k, 𝔼 (m k)) (c0 : ℝ)
    (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) :
    quadraticizedCostGradX (fun x u ↦ 2⁻¹ * (⟪x, Qᴸ x⟫ + ∑ k, ⟪u k, (R k)ᴸ (u k)⟫) +
      ⟪q, x⟫ + ∑ k, ⟪r k, u k⟫ + c0) xBar uBar = Qᴸ xBar + q := by
  ext a; rw [quadraticizedCostGradX_apply]; simp_rw [inhom_quadratic_slice_x Q R q r c0 uBar]
  rw [fderiv_half_quad_add_linear_const hQ q _ xBar (EuclideanSpace.single a 1),
    inner_symm_toEuclideanLin_cost hQ, inner_single_one_left, real_inner_comm _ q,
    inner_single_one_left]; rfl

/-- On any inhomogeneous block-diagonal quadratic stage cost with Hermitian `R j`,
`quadraticizedCostR` for player `j` recovers `R j`. -/
theorem quadraticizedCostR_inhomQuadratic [DecidableEq ι] (Q : Matrix nx nx ℝ)
    {R : ∀ k, Matrix (m k) (m k) ℝ} {j : ι} (hRj : (R j).IsHermitian)
    (q : 𝔼 nx) (r : ∀ k, 𝔼 (m k)) (c0 : ℝ) (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) :
    quadraticizedCostR (fun x u ↦ 2⁻¹ * (⟪x, Qᴸ x⟫ + ∑ k, ⟪u k, (R k)ᴸ (u k)⟫) +
      ⟪q, x⟫ + ∑ k, ⟪r k, u k⟫ + c0) j xBar uBar = R j := by
  ext a b; rw [quadraticizedCostR_apply]
  simp_rw [inhom_quadratic_slice_u Q R q r c0 j xBar uBar]
  exact second_fderiv_half_quad_add_linear_const hRj (r j) _ (uBar j) a b

/-- On any inhomogeneous block-diagonal quadratic stage cost with Hermitian `R j`,
`quadraticizedCostGradU` for player `j` recovers `(R j)ᴸ (uBar j) + r j`. -/
theorem quadraticizedCostGradU_inhomQuadratic [DecidableEq ι] (Q : Matrix nx nx ℝ)
    {R : ∀ k, Matrix (m k) (m k) ℝ} {j : ι} (hRj : (R j).IsHermitian)
    (q : 𝔼 nx) (r : ∀ k, 𝔼 (m k)) (c0 : ℝ) (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) :
    quadraticizedCostGradU (fun x u ↦ 2⁻¹ * (⟪x, Qᴸ x⟫ + ∑ k, ⟪u k, (R k)ᴸ (u k)⟫) +
      ⟪q, x⟫ + ∑ k, ⟪r k, u k⟫ + c0) j xBar uBar = (R j)ᴸ (uBar j) + r j := by
  ext a; rw [quadraticizedCostGradU_apply]
  simp_rw [inhom_quadratic_slice_u Q R q r c0 j xBar uBar]
  rw [fderiv_half_quad_add_linear_const hRj (r j) _ (uBar j) (EuclideanSpace.single a 1),
    inner_symm_toEuclideanLin_cost hRj, inner_single_one_left, real_inner_comm _ (r j),
    inner_single_one_left]; rfl

/-- On any inhomogeneous block-diagonal quadratic stage cost with Hermitian matrices `Q` and `R k`,
`lqlSecondOrderCostApprox` around any `(xBar, uBar)` reproduces the stage cost identically across
all `(x, u)`. -/
theorem lqlSecondOrderCostApprox_inhomQuadratic [DecidableEq ι] {Q : Matrix nx nx ℝ}
    (hQ : Q.IsHermitian) {R : ∀ k, Matrix (m k) (m k) ℝ} (hR : ∀ k, (R k).IsHermitian)
    (q : 𝔼 nx) (r : ∀ k, 𝔼 (m k)) (c0 : ℝ)
    (xBar : 𝔼 nx) (uBar : ∀ k, 𝔼 (m k)) (x : 𝔼 nx) (u : ∀ k, 𝔼 (m k)) :
    lqlSecondOrderCostApprox
        (fun x' u' ↦ 2⁻¹ * (⟪x', Qᴸ x'⟫ + ∑ k, ⟪u' k, (R k)ᴸ (u' k)⟫) +
          ⟪q, x'⟫ + ∑ k, ⟪r k, u' k⟫ + c0)
        xBar uBar x u =
      2⁻¹ * (⟪x, Qᴸ x⟫ + ∑ k, ⟪u k, (R k)ᴸ (u k)⟫) + ⟪q, x⟫ + ∑ k, ⟪r k, u k⟫ + c0 := by
  rw [lqlSecondOrderCostApprox_def, quadraticizedCostGradX_inhomQuadratic hQ R q r c0,
    quadraticizedCostQ_inhomQuadratic hQ R q r c0]
  simp_rw [fun k ↦ quadraticizedCostGradU_inhomQuadratic Q (hR k) q r c0 xBar uBar,
    fun k ↦ quadraticizedCostR_inhomQuadratic Q (hR k) q r c0 xBar uBar,
    inner_add_left, inner_sub_right, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hx := half_quad_taylor_identity hQ xBar x
  have hu :
      ∑ j, (2⁻¹ * ⟪uBar j, (R j)ᴸ (uBar j)⟫ + ⟪(R j)ᴸ (uBar j), u j - uBar j⟫ +
          2⁻¹ * ⟪u j - uBar j, (R j)ᴸ (u j - uBar j)⟫) =
        ∑ j, 2⁻¹ * ⟪u j, (R j)ᴸ (u j)⟫ :=
    Finset.sum_congr rfl fun j _ ↦ half_quad_taylor_identity (hR j) (uBar j) (u j)
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    inner_sub_right] at hx hu ⊢
  linarith

end ExactQuadratic

end CostQuadraticization

/-! ### 2. LQL Local KL-LQG Game Assembly, Well-Posedness, and Exactness -/

section LQLGameAssembly

variable {ι : Type*} [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- Assemble the local open-loop inhomogeneous KL-LQG approximation
`InhomogeneousOpenLoopKLLQGGame ι T nx m` in deviation coordinates around nominal trajectory `η`,
incorporating first-order dynamics linearizations (`linearizedA`, `linearizedB`), dynamics defect
drift `dynDrift`, first-order cost gradients (`quadraticizedCostGradX`, `quadraticizedCostGradU`),
second-order cost Hessians (`quadraticizedCostQ`, `quadraticizedCostR`), constant cost `c0`, shifted
initial/reference means, and Laplace reference covariances `laplaceCov`. -/
noncomputable def lqlOpenLoopGame (initMean : 𝔼 nx) (initCov distCov : Matrix nx nx ℝ)
    (dyn : Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx)
    (stageCost : ι → Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ) (regWeight : ι → ℝ)
    (refDensity : ∀ i, Fin (T + 1) → 𝔼 (m i) → ℝ) (μMode : ∀ i, Fin (T + 1) → 𝔼 (m i))
    (η : NominalTrajectory ι T nx m) : InhomogeneousOpenLoopKLLQGGame ι T nx m where
  initMean := initMean - η.state 0
  initCov := initCov
  distCov := distCov
  A t := linearizedA (dyn t) (η.state t.castSucc) (fun j ↦ η.ctrl j t)
  B j t := linearizedB (dyn t) j (η.state t.castSucc) (fun k ↦ η.ctrl k t)
  Q i t := quadraticizedCostQ (stageCost i t) (η.state t.castSucc) (fun k ↦ η.ctrl k t)
  R i j t := quadraticizedCostR (stageCost i t) j (η.state t.castSucc) (fun k ↦ η.ctrl k t)
  regWeight := regWeight
  refMean i t := μMode i t - η.ctrl i t
  refCov i t := laplaceCov (refDensity i t) (μMode i t)
  dynDrift t := dyn t (η.state t.castSucc) (fun j ↦ η.ctrl j t) - η.state t.succ
  q i t := quadraticizedCostGradX (stageCost i t) (η.state t.castSucc) (fun k ↦ η.ctrl k t)
  r i j t := quadraticizedCostGradU (stageCost i t) j (η.state t.castSucc) (fun k ↦ η.ctrl k t)
  c0 i t := stageCost i t (η.state t.castSucc) (fun k ↦ η.ctrl k t)

/-- Assemble the local closed-loop inhomogeneous KL-LQG approximation
`InhomogeneousKLLQGGame ι T nx m` in deviation coordinates around nominal trajectory `η`, pairing
linearized dynamics and full second-order Taylor stage costs with Laplace covariances and
deviation-shifted closed-loop reference policy parameters `(refGain, refOffset)`. -/
noncomputable def lqlClosedLoopGame (initMean : 𝔼 nx) (initCov distCov : Matrix nx nx ℝ)
    (dyn : Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx)
    (stageCost : ι → Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ) (regWeight : ι → ℝ)
    (refDensity : ∀ i, Fin (T + 1) → 𝔼 (m i) → ℝ) (μMode : ∀ i, Fin (T + 1) → 𝔼 (m i))
    (refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ)
    (refOffset : ∀ i, Fin (T + 1) → 𝔼 (m i))
    (η : NominalTrajectory ι T nx m) : InhomogeneousKLLQGGame ι T nx m where
  initMean := initMean - η.state 0
  initCov := initCov
  distCov := distCov
  A t := linearizedA (dyn t) (η.state t.castSucc) (fun j ↦ η.ctrl j t)
  B j t := linearizedB (dyn t) j (η.state t.castSucc) (fun k ↦ η.ctrl k t)
  Q i t := quadraticizedCostQ (stageCost i t) (η.state t.castSucc) (fun k ↦ η.ctrl k t)
  R i j t := quadraticizedCostR (stageCost i t) j (η.state t.castSucc) (fun k ↦ η.ctrl k t)
  regWeight := regWeight
  refGain := refGain
  refOffset i t := refOffset i t + (refGain i t)ᴸ (η.state t.castSucc) + η.ctrl i t
  refCov i t := laplaceCov (refDensity i t) (μMode i t)
  dynDrift t := dyn t (η.state t.castSucc) (fun j ↦ η.ctrl j t) - η.state t.succ
  q i t := quadraticizedCostGradX (stageCost i t) (η.state t.castSucc) (fun k ↦ η.ctrl k t)
  r i j t := quadraticizedCostGradU (stageCost i t) j (η.state t.castSucc) (fun k ↦ η.ctrl k t)
  c0 i t := stageCost i t (η.state t.castSucc) (fun k ↦ η.ctrl k t)

section LQLSimp

variable (initMean : 𝔼 nx) (initCov distCov : Matrix nx nx ℝ)
  (dyn : Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx)
  (stageCost : ι → Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ) (regWeight : ι → ℝ)
  (refDensity : ∀ i, Fin (T + 1) → 𝔼 (m i) → ℝ) (μMode : ∀ i, Fin (T + 1) → 𝔼 (m i))
  (refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ) (refOffset : ∀ i, Fin (T + 1) → 𝔼 (m i))
  (η : NominalTrajectory ι T nx m)

@[simp] lemma lqlOpenLoopGame_initMean : (lqlOpenLoopGame initMean initCov distCov dyn stageCost
    regWeight refDensity μMode η).initMean = initMean - η.state 0 := by rfl
@[simp] lemma lqlOpenLoopGame_initCov : (lqlOpenLoopGame initMean initCov distCov dyn stageCost
    regWeight refDensity μMode η).initCov = initCov := by rfl
@[simp] lemma lqlOpenLoopGame_distCov : (lqlOpenLoopGame initMean initCov distCov dyn stageCost
    regWeight refDensity μMode η).distCov = distCov := by rfl
@[simp] lemma lqlOpenLoopGame_A (t : Fin (T + 1)) : (lqlOpenLoopGame initMean initCov distCov
    dyn stageCost regWeight refDensity μMode η).A t =
    linearizedA (dyn t) (η.state t.castSucc) (fun j ↦ η.ctrl j t) := by rfl
@[simp] lemma lqlOpenLoopGame_B (j : ι) (t : Fin (T + 1)) : (lqlOpenLoopGame initMean initCov
    distCov dyn stageCost regWeight refDensity μMode η).B j t =
    linearizedB (dyn t) j (η.state t.castSucc) (fun k ↦ η.ctrl k t) := by rfl
@[simp] lemma lqlOpenLoopGame_Q (i : ι) (t : Fin (T + 1)) : (lqlOpenLoopGame initMean initCov
    distCov dyn stageCost regWeight refDensity μMode η).Q i t =
    quadraticizedCostQ (stageCost i t) (η.state t.castSucc) (fun k ↦ η.ctrl k t) := by rfl
@[simp] lemma lqlOpenLoopGame_R (i j : ι) (t : Fin (T + 1)) : (lqlOpenLoopGame initMean initCov
    distCov dyn stageCost regWeight refDensity μMode η).R i j t =
    quadraticizedCostR (stageCost i t) j (η.state t.castSucc) (fun k ↦ η.ctrl k t) := by rfl
@[simp] lemma lqlOpenLoopGame_regWeight : (lqlOpenLoopGame initMean initCov distCov dyn stageCost
    regWeight refDensity μMode η).regWeight = regWeight := by rfl
@[simp] lemma lqlOpenLoopGame_refMean (i : ι) (t : Fin (T + 1)) :
    (lqlOpenLoopGame initMean initCov distCov dyn stageCost regWeight refDensity μMode η).refMean
      i t = μMode i t - η.ctrl i t := by rfl
@[simp] lemma lqlOpenLoopGame_refCov (i : ι) (t : Fin (T + 1)) : (lqlOpenLoopGame initMean initCov
    distCov dyn stageCost regWeight refDensity μMode η).refCov i t =
    laplaceCov (refDensity i t) (μMode i t) := by rfl
@[simp] lemma lqlOpenLoopGame_dynDrift (t : Fin (T + 1)) : (lqlOpenLoopGame initMean initCov
    distCov dyn stageCost regWeight refDensity μMode η).dynDrift t =
    dyn t (η.state t.castSucc) (fun j ↦ η.ctrl j t) - η.state t.succ := by rfl
@[simp] lemma lqlOpenLoopGame_q (i : ι) (t : Fin (T + 1)) : (lqlOpenLoopGame initMean initCov
    distCov dyn stageCost regWeight refDensity μMode η).q i t =
    quadraticizedCostGradX (stageCost i t) (η.state t.castSucc) (fun k ↦ η.ctrl k t) := by rfl
@[simp] lemma lqlOpenLoopGame_r (i j : ι) (t : Fin (T + 1)) : (lqlOpenLoopGame initMean initCov
    distCov dyn stageCost regWeight refDensity μMode η).r i j t =
    quadraticizedCostGradU (stageCost i t) j (η.state t.castSucc) (fun k ↦ η.ctrl k t) := by rfl
@[simp] lemma lqlOpenLoopGame_c0 (i : ι) (t : Fin (T + 1)) : (lqlOpenLoopGame initMean initCov
    distCov dyn stageCost regWeight refDensity μMode η).c0 i t =
    stageCost i t (η.state t.castSucc) (fun k ↦ η.ctrl k t) := by rfl

@[simp] lemma lqlClosedLoopGame_initMean : (lqlClosedLoopGame initMean initCov distCov dyn
    stageCost regWeight refDensity μMode refGain refOffset η).initMean =
    initMean - η.state 0 := by rfl
@[simp] lemma lqlClosedLoopGame_initCov : (lqlClosedLoopGame initMean initCov distCov dyn
    stageCost regWeight refDensity μMode refGain refOffset η).initCov = initCov := by rfl
@[simp] lemma lqlClosedLoopGame_distCov : (lqlClosedLoopGame initMean initCov distCov dyn
    stageCost regWeight refDensity μMode refGain refOffset η).distCov = distCov := by rfl
@[simp] lemma lqlClosedLoopGame_A (t : Fin (T + 1)) : (lqlClosedLoopGame initMean initCov distCov
    dyn stageCost regWeight refDensity μMode refGain refOffset η).A t =
    linearizedA (dyn t) (η.state t.castSucc) (fun j ↦ η.ctrl j t) := by rfl
@[simp] lemma lqlClosedLoopGame_B (j : ι) (t : Fin (T + 1)) : (lqlClosedLoopGame initMean
    initCov distCov dyn stageCost regWeight refDensity μMode refGain refOffset η).B j t =
    linearizedB (dyn t) j (η.state t.castSucc) (fun k ↦ η.ctrl k t) := by rfl
@[simp] lemma lqlClosedLoopGame_Q (i : ι) (t : Fin (T + 1)) : (lqlClosedLoopGame initMean
    initCov distCov dyn stageCost regWeight refDensity μMode refGain refOffset η).Q i t =
    quadraticizedCostQ (stageCost i t) (η.state t.castSucc) (fun k ↦ η.ctrl k t) := by rfl
@[simp] lemma lqlClosedLoopGame_R (i j : ι) (t : Fin (T + 1)) : (lqlClosedLoopGame initMean
    initCov distCov dyn stageCost regWeight refDensity μMode refGain refOffset η).R i j t =
    quadraticizedCostR (stageCost i t) j (η.state t.castSucc) (fun k ↦ η.ctrl k t) := by rfl
@[simp] lemma lqlClosedLoopGame_regWeight : (lqlClosedLoopGame initMean initCov distCov dyn
    stageCost regWeight refDensity μMode refGain refOffset η).regWeight = regWeight := by rfl
@[simp] lemma lqlClosedLoopGame_refGain : (lqlClosedLoopGame initMean initCov distCov dyn
    stageCost regWeight refDensity μMode refGain refOffset η).refGain = refGain := by rfl
@[simp] lemma lqlClosedLoopGame_refOffset (i : ι) (t : Fin (T + 1)) :
    (lqlClosedLoopGame initMean initCov distCov dyn stageCost regWeight refDensity μMode refGain
      refOffset η).refOffset i t =
    refOffset i t + (refGain i t)ᴸ (η.state t.castSucc) + η.ctrl i t := by rfl
@[simp] lemma lqlClosedLoopGame_refCov (i : ι) (t : Fin (T + 1)) : (lqlClosedLoopGame initMean
    initCov distCov dyn stageCost regWeight refDensity μMode refGain refOffset η).refCov i t =
    laplaceCov (refDensity i t) (μMode i t) := by rfl
@[simp] lemma lqlClosedLoopGame_dynDrift (t : Fin (T + 1)) : (lqlClosedLoopGame initMean initCov
    distCov dyn stageCost regWeight refDensity μMode refGain refOffset η).dynDrift t =
    dyn t (η.state t.castSucc) (fun j ↦ η.ctrl j t) - η.state t.succ := by rfl
@[simp] lemma lqlClosedLoopGame_q (i : ι) (t : Fin (T + 1)) : (lqlClosedLoopGame initMean initCov
    distCov dyn stageCost regWeight refDensity μMode refGain refOffset η).q i t =
    quadraticizedCostGradX (stageCost i t) (η.state t.castSucc) (fun k ↦ η.ctrl k t) := by rfl
@[simp] lemma lqlClosedLoopGame_r (i j : ι) (t : Fin (T + 1)) : (lqlClosedLoopGame initMean
    initCov distCov dyn stageCost regWeight refDensity μMode refGain refOffset η).r i j t =
    quadraticizedCostGradU (stageCost i t) j (η.state t.castSucc) (fun k ↦ η.ctrl k t) := by rfl
@[simp] lemma lqlClosedLoopGame_c0 (i : ι) (t : Fin (T + 1)) : (lqlClosedLoopGame initMean
    initCov distCov dyn stageCost regWeight refDensity μMode refGain refOffset η).c0 i t =
    stageCost i t (η.state t.castSucc) (fun k ↦ η.ctrl k t) := by rfl

end LQLSimp

/-- Embedding `lqlOpenLoopGame` into `InhomogeneousKLLQGGame` via `.toInhomClosedLoop` agrees with
`lqlClosedLoopGame` at zero reference gain `0` and offset `-μMode`. -/
theorem lqlOpenLoopGame_toClosedLoop (initMean : 𝔼 nx) (initCov distCov : Matrix nx nx ℝ)
    (dyn : Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx)
    (stageCost : ι → Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ) (regWeight : ι → ℝ)
    (refDensity : ∀ i, Fin (T + 1) → 𝔼 (m i) → ℝ) (μMode : ∀ i, Fin (T + 1) → 𝔼 (m i))
    (η : NominalTrajectory ι T nx m) :
    (lqlOpenLoopGame initMean initCov distCov dyn stageCost regWeight refDensity
        μMode η).toInhomClosedLoop =
      lqlClosedLoopGame initMean initCov distCov dyn stageCost regWeight refDensity μMode
        (fun _ _ ↦ 0) (fun i t ↦ -μMode i t) η := by
  refine InhomogeneousKLLQGGame.ext_of_toClosedLoop ?_
    (InhomogeneousOpenLoopKLLQGGame.toInhomClosedLoop_dynDrift _)
    (InhomogeneousOpenLoopKLLQGGame.toInhomClosedLoop_q _)
    (InhomogeneousOpenLoopKLLQGGame.toInhomClosedLoop_r _)
    (InhomogeneousOpenLoopKLLQGGame.toInhomClosedLoop_c0 _)
  rw [InhomogeneousOpenLoopKLLQGGame.toInhomClosedLoop_toClosedLoop]
  refine ClosedLoopKLLQGGame.ext (KLLQGGame.toClosedLoop_initMean _)
    (KLLQGGame.toClosedLoop_initCov _) (KLLQGGame.toClosedLoop_distCov _)
    (KLLQGGame.toClosedLoop_A _) (KLLQGGame.toClosedLoop_B _) (KLLQGGame.toClosedLoop_Q _)
    (KLLQGGame.toClosedLoop_R _) (KLLQGGame.toClosedLoop_regWeight _)
    (funext₂ fun i t ↦ KLLQGGame.toClosedLoop_refGain _ i t) (funext₂ fun i t ↦ ?_)
    (KLLQGGame.toClosedLoop_refCov _)
  rw [KLLQGGame.toClosedLoop_refOffset, lqlOpenLoopGame_refMean, lqlClosedLoopGame_refOffset,
    map_zero, LinearMap.zero_apply, add_zero]; abel

section LQLAssemblyTheorems

variable [Fintype ι] {initMean : 𝔼 nx} {initCov distCov : Matrix nx nx ℝ}
  {dyn : Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx}
  {stageCost : ι → Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ} {regWeight : ι → ℝ}
  {refDensity : ∀ i, Fin (T + 1) → 𝔼 (m i) → ℝ} {μMode : ∀ i, Fin (T + 1) → 𝔼 (m i)}

/-- The `KLGame` stage cost of `lqlClosedLoopGame` at deviation `(δx, δu)` coincides identically
with the full second-order Taylor approximation `lqlSecondOrderCostApprox` evaluated at
`(η.state + δx, η.ctrl + δu)`. -/
theorem lqlClosedLoopGame_stageCost (refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ)
    (refOffset : ∀ i, Fin (T + 1) → 𝔼 (m i)) (η : NominalTrajectory ι T nx m)
    (i : ι) (t : Fin (T + 1)) (δx : 𝔼 nx) (δu : ∀ j, 𝔼 (m j)) :
    (lqlClosedLoopGame initMean initCov distCov dyn stageCost regWeight refDensity μMode
        refGain refOffset η).toKLGame.stageCost i t δx δu =
      lqlSecondOrderCostApprox (stageCost i t) (η.state t.castSucc) (fun k ↦ η.ctrl k t)
        (η.state t.castSucc + δx) (fun k ↦ η.ctrl k t + δu k) := by
  simp only [InhomogeneousKLLQGGame.toKLGame_stageCost, lqlSecondOrderCostApprox_def,
    lqlClosedLoopGame_Q, lqlClosedLoopGame_R, lqlClosedLoopGame_q, lqlClosedLoopGame_r,
    lqlClosedLoopGame_c0, add_sub_cancel_left]
  ring

/-- The `KLGame` stage cost of `lqlOpenLoopGame` at deviation `(δx, δu)` coincides identically with
`lqlSecondOrderCostApprox` evaluated at `(η.state + δx, η.ctrl + δu)`. -/
theorem lqlOpenLoopGame_stageCost (η : NominalTrajectory ι T nx m)
    (i : ι) (t : Fin (T + 1)) (δx : 𝔼 nx) (δu : ∀ j, 𝔼 (m j)) :
    (lqlOpenLoopGame initMean initCov distCov dyn stageCost regWeight refDensity
        μMode η).toKLGame.stageCost i t δx δu =
      lqlSecondOrderCostApprox (stageCost i t) (η.state t.castSucc) (fun k ↦ η.ctrl k t)
        (η.state t.castSucc + δx) (fun k ↦ η.ctrl k t + δu k) := by
  rw [← InhomogeneousOpenLoopKLLQGGame.toInhomClosedLoop_toKLGame, lqlOpenLoopGame_toClosedLoop]
  exact lqlClosedLoopGame_stageCost (fun _ _ ↦ 0) (fun i t ↦ -μMode i t) η i t δx δu

/-- Well-posedness of `lqlClosedLoopGame` from PSD/PD cost Hessians, positive regularization
weights, and positive-definite Laplace reference precisions. -/
theorem lqlClosedLoopGame_wellPosed (refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ)
    (refOffset : ∀ i, Fin (T + 1) → 𝔼 (m i)) (η : NominalTrajectory ι T nx m)
    (hinit : initCov.PosSemidef) (hdist : distCov.PosSemidef)
    (hQ : ∀ i t, (quadraticizedCostQ (stageCost i t) (η.state t.castSucc)
      (fun k ↦ η.ctrl k t)).PosSemidef)
    (hR_off : ∀ i j, j ≠ i → ∀ t, (quadraticizedCostR (stageCost i t) j
      (η.state t.castSucc) (fun k ↦ η.ctrl k t)).PosSemidef)
    (hR_diag : ∀ i t, (quadraticizedCostR (stageCost i t) i
      (η.state t.castSucc) (fun k ↦ η.ctrl k t)).PosDef)
    (hreg : ∀ i, 0 < regWeight i)
    (hprec : ∀ i t, (laplacePrecision (refDensity i t) (μMode i t)).PosDef) :
    (lqlClosedLoopGame initMean initCov distCov dyn stageCost regWeight refDensity μMode
      refGain refOffset η).WellPosed :=
  InhomogeneousKLLQGGame.wellPosed_iff.mpr
    { initCov_psd := hinit, distCov_psd := hdist, Q_psd := hQ, R_offDiag_psd := hR_off,
      R_diag_pd := hR_diag, reg_pos := hreg, refCov_pd := fun i t ↦ posDef_laplaceCov (hprec i t) }

/-- Well-posedness of `lqlOpenLoopGame` from PSD/PD stage cost Hessians, positive regularization
weights, and positive-definite Laplace reference precisions. -/
theorem lqlOpenLoopGame_wellPosed (η : NominalTrajectory ι T nx m)
    (hinit : initCov.PosSemidef) (hdist : distCov.PosSemidef)
    (hQ : ∀ i t, (quadraticizedCostQ (stageCost i t) (η.state t.castSucc)
      (fun k ↦ η.ctrl k t)).PosSemidef)
    (hR_off : ∀ i j, j ≠ i → ∀ t, (quadraticizedCostR (stageCost i t) j
      (η.state t.castSucc) (fun k ↦ η.ctrl k t)).PosSemidef)
    (hR_diag : ∀ i t, (quadraticizedCostR (stageCost i t) i
      (η.state t.castSucc) (fun k ↦ η.ctrl k t)).PosDef)
    (hreg : ∀ i, 0 < regWeight i)
    (hprec : ∀ i t, (laplacePrecision (refDensity i t) (μMode i t)).PosDef) :
    (lqlOpenLoopGame initMean initCov distCov dyn stageCost regWeight refDensity
      μMode η).WellPosed :=
  InhomogeneousOpenLoopKLLQGGame.wellPosed_iff.mpr
    { initCov_psd := hinit, distCov_psd := hdist, Q_psd := hQ, R_offDiag_psd := hR_off,
      R_diag_pd := hR_diag, reg_pos := hreg, refCov_pd := fun i t ↦ posDef_laplaceCov (hprec i t) }

/-- Exactness of `lqlOpenLoopGame` on a well-posed `KLLQGGame` around the zero nominal
trajectory `⟨0, 0⟩`: recovers `G₀.toInhomogeneous` (and hence `G₀` and `G₀.toKLGame`). -/
theorem lqlOpenLoopGame_exact_kllqgGame {G₀ : KLLQGGame ι T nx m} (hG₀ : G₀.WellPosed) :
    lqlOpenLoopGame G₀.initMean G₀.initCov G₀.distCov
        (fun t x u ↦ (G₀.A t)ᴸ x + ∑ k, (G₀.B k t)ᴸ (u k)) G₀.toKLGame.stageCost G₀.regWeight
        (fun i t ↦ multivariateGaussianPDFReal (G₀.refMean i t) (G₀.refCov i t))
        G₀.refMean ⟨0, 0⟩ = G₀.toInhomogeneous := by
  have hsc (i : ι) (t : Fin (T + 1)) : G₀.toKLGame.stageCost i t =
      fun x u ↦ 2⁻¹ * (⟪x, (G₀.Q i t)ᴸ x⟫ + ∑ j, ⟪u j, (G₀.R i j t)ᴸ (u j)⟫) := by
    funext x u; simp
  have hlin (t : Fin (T + 1)) : (fun (x : 𝔼 nx) (u : ∀ k, 𝔼 (m k)) ↦ (G₀.A t)ᴸ x +
      ∑ k, (G₀.B k t)ᴸ (u k)) = fun x u ↦ (G₀.A t)ᴸ x + ∑ k, (G₀.B k t)ᴸ (u k) + 0 := by simp
  refine InhomogeneousOpenLoopKLLQGGame.ext_of_toKLLQGGame ?_ (funext fun t ↦ ?_)
    (funext₂ fun i t ↦ ?_) (funext₃ fun i j t ↦ ?_) (funext₂ fun i t ↦ ?_)
  · rw [KLLQGGame.toInhomogeneous_toKLLQGGame]
    refine KLLQGGame.ext (by simp) rfl rfl (funext fun t ↦ ?_) (funext₂ fun j t ↦ ?_)
      (funext₂ fun i t ↦ ?_) (funext₃ fun i j t ↦ ?_) rfl (by ext i t; simp) (funext₂ fun i t ↦ ?_)
    · rw [lqlOpenLoopGame_A, hlin]; exact linearizedA_affine (G₀.A t) _ 0 0 0
    · rw [lqlOpenLoopGame_B, hlin]; exact linearizedB_affine (G₀.A t) _ 0 j 0 0
    · rw [lqlOpenLoopGame_Q, hsc]
      exact quadraticizedCostQ_quadratic (hG₀.Q_psd i t).isHermitian _ _ _
    · rw [lqlOpenLoopGame_R, hsc]
      exact quadraticizedCostR_quadratic (G₀.Q i t) (R := fun k ↦ G₀.R i k t) (j := j)
        (hG₀.R_psd i j t).isHermitian _ _
    · rw [lqlOpenLoopGame_refCov,
        laplaceCov_multivariateGaussianPDFReal (G₀.refMean i t) (hG₀.refCov_pd i t)]
  · simp
  · rw [lqlOpenLoopGame_q, hsc, quadraticizedCostGradX_quadratic (hG₀.Q_psd i t).isHermitian]
    simp
  · rw [lqlOpenLoopGame_r, hsc, quadraticizedCostGradU_quadratic (G₀.Q i t)
      (R := fun k ↦ G₀.R i k t) (j := j) (hG₀.R_psd i j t).isHermitian]
    simp
  · simp

/-- Exactness of `lqlClosedLoopGame` on a well-posed `ClosedLoopKLLQGGame` around the zero
nominal trajectory `⟨0, 0⟩`: recovers `G.toInhomogeneous` (and hence `G` and `G.toKLGame`). -/
theorem lqlClosedLoopGame_exact_closedLoopKLLQGGame {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) :
    lqlClosedLoopGame G.initMean G.initCov G.distCov
        (fun t x u ↦ (G.A t)ᴸ x + ∑ k, (G.B k t)ᴸ (u k)) G.toKLGame.stageCost G.regWeight
        (fun i t ↦ multivariateGaussianPDFReal (-G.refOffset i t) (G.refCov i t))
        (fun i t ↦ -G.refOffset i t) G.refGain G.refOffset ⟨0, 0⟩ = G.toInhomogeneous := by
  have hsc (i : ι) (t : Fin (T + 1)) : G.toKLGame.stageCost i t =
      fun x u ↦ 2⁻¹ * (⟪x, (G.Q i t)ᴸ x⟫ + ∑ j, ⟪u j, (G.R i j t)ᴸ (u j)⟫) := by
    funext x u; simp
  have hlin (t : Fin (T + 1)) : (fun (x : 𝔼 nx) (u : ∀ k, 𝔼 (m k)) ↦ (G.A t)ᴸ x +
      ∑ k, (G.B k t)ᴸ (u k)) = fun x u ↦ (G.A t)ᴸ x + ∑ k, (G.B k t)ᴸ (u k) + 0 := by simp
  refine InhomogeneousKLLQGGame.ext_of_toClosedLoop ?_ (funext fun t ↦ ?_)
    (funext₂ fun i t ↦ ?_) (funext₃ fun i j t ↦ ?_) (funext₂ fun i t ↦ ?_)
  · rw [ClosedLoopKLLQGGame.toInhomogeneous_toClosedLoop]
    refine ClosedLoopKLLQGGame.ext (by simp) rfl rfl (funext fun t ↦ ?_) (funext₂ fun j t ↦ ?_)
      (funext₂ fun i t ↦ ?_) (funext₃ fun i j t ↦ ?_) rfl rfl (by ext i t; simp)
      (funext₂ fun i t ↦ ?_)
    · rw [lqlClosedLoopGame_A, hlin]; exact linearizedA_affine (G.A t) _ 0 0 0
    · rw [lqlClosedLoopGame_B, hlin]; exact linearizedB_affine (G.A t) _ 0 j 0 0
    · rw [lqlClosedLoopGame_Q, hsc]
      exact quadraticizedCostQ_quadratic (hG.Q_psd i t).isHermitian _ _ _
    · rw [lqlClosedLoopGame_R, hsc]
      exact quadraticizedCostR_quadratic (G.Q i t) (R := fun k ↦ G.R i k t) (j := j)
        (hG.R_psd i j t).isHermitian _ _
    · rw [lqlClosedLoopGame_refCov, laplaceCov_multivariateGaussianPDFReal _ (hG.refCov_pd i t)]
  · simp
  · rw [lqlClosedLoopGame_q, hsc, quadraticizedCostGradX_quadratic (hG.Q_psd i t).isHermitian]
    simp
  · rw [lqlClosedLoopGame_r, hsc, quadraticizedCostGradU_quadratic (G.Q i t)
      (R := fun k ↦ G.R i k t) (j := j) (hG.R_psd i j t).isHermitian]
    simp
  · simp

/-- Exact shifted-coordinate stage cost recovery along ANY nominal trajectory `η` for arbitrary
inhomogeneous symmetric quadratic stage costs (including purely linear costs `Q = 0, R = 0`). -/
theorem lqlClosedLoopGame_exact_stageCost_of_inhomQuadratic
    (G : InhomogeneousKLLQGGame ι T nx m) (hG : G.WellPosed)
    (refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ) (refOffset : ∀ i, Fin (T + 1) → 𝔼 (m i))
    (η : NominalTrajectory ι T nx m) (i : ι) (t : Fin (T + 1)) (δx : 𝔼 nx)
    (δu : ∀ j, 𝔼 (m j)) :
    (lqlClosedLoopGame G.initMean G.initCov G.distCov
        (fun s x u ↦ (G.A s)ᴸ x + ∑ k, (G.B k s)ᴸ (u k) + G.dynDrift s)
        G.toKLGame.stageCost G.regWeight refDensity μMode refGain refOffset η).toKLGame.stageCost
        i t δx δu =
      G.toKLGame.stageCost i t (η.state t.castSucc + δx) (fun k ↦ η.ctrl k t + δu k) := by
  rw [lqlClosedLoopGame_stageCost]
  have hsc : G.toKLGame.stageCost i t = fun x u ↦
      2⁻¹ * (⟪x, (G.Q i t)ᴸ x⟫ + ∑ k, ⟪u k, (G.R i k t)ᴸ (u k)⟫) +
        ⟪G.q i t, x⟫ + ∑ k, ⟪G.r i k t, u k⟫ + G.c0 i t := by
    funext x u; simp
  rw [hsc]
  have hGp : G.toClosedLoopKLLQGGame.WellPosed := InhomogeneousKLLQGGame.wellPosed_iff.mp hG
  exact lqlSecondOrderCostApprox_inhomQuadratic (hGp.Q_psd i t).isHermitian
    (fun k ↦ (hGp.R_psd i k t).isHermitian) (G.q i t) (fun k ↦ G.r i k t) (G.c0 i t) _ _ _ _

/-- Global Feedback Nash Equilibrium existence and uniqueness for a well-posed `lqlOpenLoopGame`
with unique stagewise Riccati solutions. -/
theorem lqlOpenLoopGame_existsUnique_fbne {η : NominalTrajectory ι T nx m}
    (hwp : (lqlOpenLoopGame initMean initCov distCov dyn stageCost regWeight refDensity
      μMode η).WellPosed)
    (hsol : (lqlOpenLoopGame initMean initCov distCov dyn stageCost regWeight refDensity
      μMode η).HasUniqueRiccatiSolution) :
    ∃! polStar : ∀ i, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i)),
      IsFeedbackNashEquilibrium
        (lqlOpenLoopGame initMean initCov distCov dyn stageCost regWeight refDensity
          μMode η).toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i)) polStar :=
  inhomOpenLoop_existsUnique_feedbackNashEquilibrium hwp hsol

/-- Global Feedback Nash Equilibrium existence and uniqueness for a well-posed `lqlClosedLoopGame`
with unique stagewise Riccati solutions. -/
theorem lqlClosedLoopGame_existsUnique_fbne {refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ}
    {refOffset : ∀ i, Fin (T + 1) → 𝔼 (m i)} {η : NominalTrajectory ι T nx m}
    (hwp : (lqlClosedLoopGame initMean initCov distCov dyn stageCost regWeight refDensity
      μMode refGain refOffset η).WellPosed)
    (hsol : (lqlClosedLoopGame initMean initCov distCov dyn stageCost regWeight refDensity
      μMode refGain refOffset η).HasUniqueRiccatiSolution) :
    ∃! polStar : ∀ i, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i)),
      IsFeedbackNashEquilibrium
        (lqlClosedLoopGame initMean initCov distCov dyn stageCost regWeight refDensity
          μMode refGain refOffset η).toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i)) polStar :=
  inhomClosedLoop_existsUnique_feedbackNashEquilibrium hwp hsol

end LQLAssemblyTheorems

end LQLGameAssembly

/-! ### 3. Social Cost, First-Order Rollout Sensitivity, and Backtracking Line-Search Descent -/

section SocialCostAndLineSearch

/-- Social total expected KL-regularized cost $\sum_{i} J^i(\pi)$ across all players for a general
`KLGame` and feedback policy profile `pol`. -/
noncomputable def socialTotalCost {ι : Type*} [Fintype ι] {T : ℕ} {X : Type*}
    [MeasurableSpace X] {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*}
    [MeasurableSpace D] (G : KLGame ι T X U D)
    (pol : ∀ j, Fin (T + 1) → Kernel X (U j)) : EReal :=
  ∑ i, totalCost G i pol

lemma socialTotalCost_def {ι : Type*} [Fintype ι] {T : ℕ} {X : Type*} [MeasurableSpace X]
    {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*} [MeasurableSpace D]
    (G : KLGame ι T X U D) (pol : ∀ j, Fin (T + 1) → Kernel X (U j)) :
    socialTotalCost G pol = ∑ i, totalCost G i pol := by rfl

private lemma ereal_coe_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∑ i ∈ s, ((f i : ℝ) : EReal) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

/-- Evaluation of `socialTotalCost G pol` when every player's initial cost-to-go is real-valued
and `initLaw`-integrable. -/
theorem socialTotalCost_coe_of_integrable {ι : Type*} [Fintype ι] {T : ℕ} {X : Type*}
    [MeasurableSpace X] {U : ι → Type*} [∀ j, MeasurableSpace (U j)] {D : Type*}
    [MeasurableSpace D] (G : KLGame ι T X U D)
    (pol : ∀ j, Fin (T + 1) → Kernel X (U j)) {v₀ : ι → X → ℝ}
    (hv₀ : ∀ i x₀, policyValue G i pol 0 x₀ = (v₀ i x₀ : EReal))
    (hint : ∀ i, Integrable (v₀ i) G.initLaw) :
    socialTotalCost G pol = ((∑ i, ∫ x₀, v₀ i x₀ ∂G.initLaw : ℝ) : EReal) := by
  rw [socialTotalCost_def]
  simp_rw [fun i ↦ totalCost_coe_of_integrable G i pol (hv₀ i) (hint i)]
  exact ereal_coe_finset_sum Finset.univ _

/-- Exact closed-form `socialTotalCost` of a well-posed `ClosedLoopKLLQGGame` evaluated at the
Riccati equilibrium policy `riccatiPolicy G`. -/
theorem socialTotalCost_riccatiPolicy {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ}
    {nx : Type*} [Fintype nx] [DecidableEq nx] {m : ι → Type*} [∀ j, Fintype (m j)]
    [∀ j, DecidableEq (m j)] {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed) :
    socialTotalCost G.toKLGame (riccatiPolicy G) =
      ((∑ i, quadraticValue (riccatiZ G 0 i) (riccatiz G 0 i)
          (riccatiEta G 0 i + 2⁻¹ * (riccatiZ G 0 i * G.initCov).trace) G.initMean : ℝ) : EReal) :=
  by
  rw [socialTotalCost_def]
  simp_rw [fun i ↦ totalCost_riccatiPolicy hG i]
  exact ereal_coe_finset_sum Finset.univ _

/-- Finite-horizon nominal social trajectory cost $\sum_{i} \sum_{t=0}^T l_t^i(\bar{x}_t,
\bar{u}_t)$ along a trajectory `η`. -/
noncomputable def socialTrajectoryCost {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*}
    [Fintype nx] {m : ι → Type*} [∀ i, Fintype (m i)]
    (stageCost : ι → Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ)
    (η : NominalTrajectory ι T nx m) : ℝ :=
  ∑ i, ∑ t : Fin (T + 1), stageCost i t (η.state t.castSucc) (fun j ↦ η.ctrl j t)

lemma socialTrajectoryCost_def {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*} [Fintype nx]
    {m : ι → Type*} [∀ i, Fintype (m i)]
    (stageCost : ι → Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ)
    (η : NominalTrajectory ι T nx m) :
    socialTrajectoryCost stageCost η =
      ∑ i, ∑ t : Fin (T + 1), stageCost i t (η.state t.castSucc) (fun j ↦ η.ctrl j t) := by rfl

section RolloutSocialCost

variable {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)]

private lemma tendsto_sum_finset {α β : Type*} {F : Filter α} (s : Finset β)
    (f : β → α → ℝ) (l : β → ℝ) (hf : ∀ b ∈ s, Tendsto (f b) F (𝓝 (l b))) :
    Tendsto (fun a ↦ ∑ b ∈ s, f b a) F (𝓝 (∑ b ∈ s, l b)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma hasDerivAt_finset_sum {β : Type*} (s : Finset β) {f : β → ℝ → ℝ}
    {f' : β → ℝ} {x : ℝ} (hf : ∀ b ∈ s, HasDerivAt (f b) (f' b) x) :
    HasDerivAt (fun t ↦ ∑ b ∈ s, f b t) (∑ b ∈ s, f' b) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

/-- At step size `ε = 0` from a feasible nominal trajectory `η`, `socialTrajectoryCost` on
`forwardPassRollout` equals `socialTrajectoryCost stageCost η`. -/
theorem socialTrajectoryCost_forwardPassRollout_zero
    {dyn : Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx}
    (stageCost : ι → Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ)
    {η : NominalTrajectory ι T nx m} (hfeas : η.IsFeasible dyn)
    (K : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ) (κ : ∀ i, Fin (T + 1) → 𝔼 (m i)) :
    socialTrajectoryCost stageCost (forwardPassRollout dyn η K κ 0) =
      socialTrajectoryCost stageCost η := by
  rw [forwardPassRollout_zero K κ hfeas]

/-- Continuity of `socialTrajectoryCost` along `forwardPassRollout` as step size `ε → 0` under
continuous dynamics `dyn`, continuous stage costs `stageCost`, and feasible `η`. -/
theorem tendsto_socialTrajectoryCost_forwardPassRollout_zero
    {dyn : Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx}
    {stageCost : ι → Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ}
    {η : NominalTrajectory ι T nx m}
    (hdyn : ∀ t, Continuous (fun p : 𝔼 nx × (∀ j, 𝔼 (m j)) ↦ dyn t p.1 p.2))
    (hcost : ∀ i t, Continuous (fun p : 𝔼 nx × (∀ j, 𝔼 (m j)) ↦ stageCost i t p.1 p.2))
    (hfeas : η.IsFeasible dyn)
    (K : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ) (κ : ∀ i, Fin (T + 1) → 𝔼 (m i)) :
    Tendsto (fun ε : ℝ ↦ socialTrajectoryCost stageCost (forwardPassRollout dyn η K κ ε))
      (𝓝 0) (𝓝 (socialTrajectoryCost stageCost η)) := by
  have hlim := tendsto_forwardPassRollout_zero K κ hdyn hfeas
  simp_rw [socialTrajectoryCost_def]
  refine tendsto_sum_finset Finset.univ _ _ fun i _ ↦
    tendsto_sum_finset Finset.univ _ _ fun t _ ↦ ?_
  have hprod : Tendsto
      (fun ε : ℝ ↦ ((forwardPassRollout dyn η K κ ε).state t.castSucc,
        fun j ↦ (forwardPassRollout dyn η K κ ε).ctrl j t))
      (𝓝 0) (𝓝 (η.state t.castSucc, fun j ↦ η.ctrl j t)) :=
    (hlim.1 t.castSucc).prodMk_nhds (tendsto_pi_nhds.mpr fun j ↦ hlim.2 j t)
  exact ((hcost i t).continuousAt.tendsto).comp hprod

/-- **Backtracking halving line-search termination with strict social-cost descent**: for continuous
dynamics `dyn`, feasible nominal trajectory `η`, proximity tolerance `0 < δ`, and strictly
negative right-hand directional derivative of `ε ↦ socialTrajectoryCost ... (rollout ε)` at `0`,
there exists a halving iterate `k : ℕ` (`ε = 2⁻ᵏ ∈ (0, 1]`) simultaneously achieving `< δ`
state/control proximity to `η` AND strict decrease `socialTrajectoryCost(rollout(2⁻ᵏ)) <
socialTrajectoryCost(η)`. -/
theorem exists_halving_step_strict_descent
    {dyn : Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx}
    (stageCost : ι → Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ)
    {η : NominalTrajectory ι T nx m}
    (hdyn : ∀ t, Continuous (fun p : 𝔼 nx × (∀ j, 𝔼 (m j)) ↦ dyn t p.1 p.2))
    (hfeas : η.IsFeasible dyn)
    (K : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ) (κ : ∀ i, Fin (T + 1) → 𝔼 (m i))
    {δ d : ℝ} (hδ : 0 < δ) (hd : d < 0)
    (hderiv : HasDerivWithinAt
      (fun ε : ℝ ↦ socialTrajectoryCost stageCost (forwardPassRollout dyn η K κ ε))
      d (Set.Ici 0) 0) :
    ∃ k : ℕ, ((2 : ℝ)⁻¹) ^ k ∈ Set.Ioc 0 1 ∧
      (∀ s, dist ((forwardPassRollout dyn η K κ (((2 : ℝ)⁻¹) ^ k)).state s) (η.state s) < δ) ∧
      (∀ i t, dist ((forwardPassRollout dyn η K κ (((2 : ℝ)⁻¹) ^ k)).ctrl i t) (η.ctrl i t) < δ) ∧
      socialTrajectoryCost stageCost (forwardPassRollout dyn η K κ (((2 : ℝ)⁻¹) ^ k)) <
        socialTrajectoryCost stageCost η := by
  let f : ℝ → ℝ := fun ε ↦ socialTrajectoryCost stageCost (forwardPassRollout dyn η K κ ε)
  have hslope : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun x hx ↦ ⟨le_of_lt hx, ne_of_gt hx⟩)
  have hev_neg_slope : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ slope f 0 ε < 0 :=
    Filter.inter_mem self_mem_nhdsWithin (hslope.eventually (Iio_mem_nhds hd))
  have hhalf_zero : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hhalf : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hhalf_zero
      (Eventually.of_forall fun k ↦ show (0 : ℝ) < ((2 : ℝ)⁻¹) ^ k from by positivity)
  have hev_dec : ∀ᶠ k : ℕ in atTop, f (((2 : ℝ)⁻¹) ^ k) < socialTrajectoryCost stageCost η := by
    refine (hhalf.eventually hev_neg_slope).mono fun k ⟨hpos, hsl⟩ ↦ ?_
    rw [slope_def_field, sub_zero] at hsl
    have hdiff : f (((2 : ℝ)⁻¹) ^ k) - f 0 < 0 := by
      have hm := mul_neg_of_neg_of_pos hsl hpos; rwa [div_mul_cancel₀ _ hpos.ne'] at hm
    have hf0 : f 0 = socialTrajectoryCost stageCost η :=
      socialTrajectoryCost_forwardPassRollout_zero stageCost hfeas K κ
    linarith
  have hlim := tendsto_forwardPassRollout_zero K κ hdyn hfeas
  have hev_state : ∀ᶠ k : ℕ in atTop,
      ∀ s, dist ((forwardPassRollout dyn η K κ (((2 : ℝ)⁻¹) ^ k)).state s) (η.state s) < δ :=
    Filter.eventually_all.mpr fun s ↦
      ((hlim.1 s).comp hhalf_zero).eventually (Metric.ball_mem_nhds (η.state s) hδ)
  have hev_ctrl : ∀ᶠ k : ℕ in atTop, ∀ p : ι × Fin (T + 1),
      dist ((forwardPassRollout dyn η K κ (((2 : ℝ)⁻¹) ^ k)).ctrl p.1 p.2)
        (η.ctrl p.1 p.2) < δ :=
    Filter.eventually_all.mpr fun p ↦
      ((hlim.2 p.1 p.2).comp hhalf_zero).eventually (Metric.ball_mem_nhds (η.ctrl p.1 p.2) hδ)
  obtain ⟨k, ⟨hks, hkc⟩, hkdec⟩ := ((hev_state.and hev_ctrl).and hev_dec).exists
  refine ⟨k, ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩, hks,
    fun i t ↦ hkc (i, t), hkdec⟩

/-- Two-sided derivative variant of `exists_halving_step_strict_descent`. -/
theorem exists_halving_step_strict_descent_of_hasDerivAt
    {dyn : Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx}
    (stageCost : ι → Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ)
    {η : NominalTrajectory ι T nx m}
    (hdyn : ∀ t, Continuous (fun p : 𝔼 nx × (∀ j, 𝔼 (m j)) ↦ dyn t p.1 p.2))
    (hfeas : η.IsFeasible dyn)
    (K : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ) (κ : ∀ i, Fin (T + 1) → 𝔼 (m i))
    {δ d : ℝ} (hδ : 0 < δ) (hd : d < 0)
    (hderiv : HasDerivAt
      (fun ε : ℝ ↦ socialTrajectoryCost stageCost (forwardPassRollout dyn η K κ ε)) d 0) :
    ∃ k : ℕ, ((2 : ℝ)⁻¹) ^ k ∈ Set.Ioc 0 1 ∧
      (∀ s, dist ((forwardPassRollout dyn η K κ (((2 : ℝ)⁻¹) ^ k)).state s) (η.state s) < δ) ∧
      (∀ i t, dist ((forwardPassRollout dyn η K κ (((2 : ℝ)⁻¹) ^ k)).ctrl i t) (η.ctrl i t) < δ) ∧
      socialTrajectoryCost stageCost (forwardPassRollout dyn η K κ (((2 : ℝ)⁻¹) ^ k)) <
        socialTrajectoryCost stageCost η :=
  exists_halving_step_strict_descent stageCost hdyn hfeas K κ hδ hd hderiv.hasDerivWithinAt

/-- First-order state trajectory sensitivity $\delta x_s = \frac{\mathrm{d}}{\mathrm{d}\varepsilon}
x_s^+(\varepsilon)\big|_{\varepsilon = 0}$ along `forwardPassRollout` driven by feedforward offsets
`κ`. -/
noncomputable def rolloutSensitivity [DecidableEq ι] [∀ j, DecidableEq (m j)]
    (dyn : Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx)
    (η : NominalTrajectory ι T nx m) (κ : ∀ i, Fin (T + 1) → 𝔼 (m i)) :
    Fin (T + 2) → 𝔼 nx :=
  Fin.induction 0 fun t dx ↦
    (linearizedA (dyn t) (η.state t.castSucc) (fun j ↦ η.ctrl j t))ᴸ dx -
      ∑ j, (linearizedB (dyn t) j (η.state t.castSucc) (fun k ↦ η.ctrl k t))ᴸ (κ j t)

@[simp]
lemma rolloutSensitivity_zero [DecidableEq ι] [∀ j, DecidableEq (m j)]
    (dyn : Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx)
    (η : NominalTrajectory ι T nx m) (κ : ∀ i, Fin (T + 1) → 𝔼 (m i)) :
    rolloutSensitivity dyn η κ 0 = 0 := by simp [rolloutSensitivity]

@[simp]
lemma rolloutSensitivity_succ [DecidableEq ι] [∀ j, DecidableEq (m j)]
    (dyn : Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx)
    (η : NominalTrajectory ι T nx m) (κ : ∀ i, Fin (T + 1) → 𝔼 (m i)) (t : Fin (T + 1)) :
    rolloutSensitivity dyn η κ t.succ =
      (linearizedA (dyn t) (η.state t.castSucc) (fun j ↦ η.ctrl j t))ᴸ
          (rolloutSensitivity dyn η κ t.castSucc) -
        ∑ j, (linearizedB (dyn t) j (η.state t.castSucc) (fun k ↦ η.ctrl k t))ᴸ (κ j t) := by
  simp [rolloutSensitivity]

private lemma fderiv_prod_pi_split [DecidableEq ι]
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : ι → Type*} [∀ j, NormedAddCommGroup (U j)]
    [∀ j, NormedSpace ℝ (U j)] {g : X × (∀ j, U j) → E} {xBar : X} {uBar : ∀ j, U j}
    (hg : DifferentiableAt ℝ g (xBar, uBar)) (dx : X) (du : ∀ j, U j) :
    fderiv ℝ g (xBar, uBar) (dx, du) =
      fderiv ℝ (fun x ↦ g (x, uBar)) xBar dx +
        ∑ j, fderiv ℝ (fun uj ↦ g (xBar, Function.update uBar j uj)) (uBar j) (du j) := by
  let S (j : ι) : U j →L[ℝ] (∀ k, U k) :=
    ContinuousLinearMap.pi fun k ↦ if h : k = j then h ▸ ContinuousLinearMap.id ℝ (U j) else 0
  have hsplit : (dx, du) = (dx, 0) + ∑ j, ((0 : X), S j (du j)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · funext k
      simp only [Prod.snd_add, Prod.snd_sum, zero_add, Finset.sum_apply]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [S, hj.symm])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp [S]
  have hx : HasFDerivAt (fun x : X ↦ g (x, uBar))
      ((fderiv ℝ g (xBar, uBar)).comp ((ContinuousLinearMap.id ℝ X).prod 0)) xBar :=
    hg.hasFDerivAt.comp xBar ((hasFDerivAt_id xBar).prodMk (hasFDerivAt_const uBar xBar))
  have hu : ∀ j, HasFDerivAt (fun uj : U j ↦ g (xBar, Function.update uBar j uj))
      ((fderiv ℝ g (xBar, uBar)).comp ((0 : U j →L[ℝ] X).prod (S j))) (uBar j) := by
    intro j
    have hupd : HasFDerivAt (fun uj : U j ↦ Function.update uBar j uj) (S j) (uBar j) := by
      rw [hasFDerivAt_pi]; intro k
      split_ifs with h
      · subst h
        simp only [Function.update_self]
        exact (hasFDerivAt_id (uBar k) :
          HasFDerivAt (fun uj : U k ↦ uj) (ContinuousLinearMap.id ℝ (U k)) (uBar k))
      · simpa [Function.update_of_ne h] using hasFDerivAt_const (uBar k) (uBar j)
    have hgupd : HasFDerivAt g (fderiv ℝ g (xBar, uBar)) (xBar, Function.update uBar j (uBar j)) :=
      by simpa only [Function.update_eq_self] using hg.hasFDerivAt
    exact hgupd.comp (uBar j) ((hasFDerivAt_const xBar (uBar j)).prodMk hupd)
  conv_lhs => rw [hsplit]
  rw [map_add, map_sum, hx.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hu j).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply]

private lemma hasDerivAt_ctrl_of_hasDerivAt_state
    {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {x : ℝ → X} {xBar dx : X} (hx0 : x 0 = xBar) (hx : HasDerivAt x dx 0)
    (uBarj : U) (L : X →L[ℝ] U) (κjt : U) :
    HasDerivAt (fun ε : ℝ ↦ uBarj + (-(ε • L (x ε - xBar)) - ε • κjt)) (-κjt) 0 := by
  have hv : HasDerivAt (fun ε ↦ L (x ε - xBar)) (L dx) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 (hx.sub_const xBar)
  have hsmul : HasDerivAt (fun ε : ℝ ↦ ε • L (x ε - xBar))
      ((0 : ℝ) • L dx + (1 : ℝ) • L (x 0 - xBar)) 0 := (hasDerivAt_id (0 : ℝ)).smul hv
  simp only [hx0, sub_self, map_zero, zero_smul, smul_zero, add_zero] at hsmul
  have hκ : HasDerivAt (fun ε : ℝ ↦ ε • κjt) ((1 : ℝ) • κjt) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const κjt
  have hsub := hsmul.neg.sub hκ
  simp only [neg_zero, one_smul, zero_sub] at hsub
  exact hsub.const_add uBarj

private lemma hasDerivAt_forwardPassRollout_ctrl_zero [DecidableEq ι] [∀ j, DecidableEq (m j)]
    {dyn : Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx} {η : NominalTrajectory ι T nx m}
    (hfeas : η.IsFeasible dyn)
    (K : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ) (κ : ∀ i, Fin (T + 1) → 𝔼 (m i))
    {t : Fin (T + 1)}
    (hs : HasDerivAt (fun ε : ℝ ↦ (forwardPassRollout dyn η K κ ε).state t.castSucc)
      (rolloutSensitivity dyn η κ t.castSucc) 0) (j : ι) :
    HasDerivAt (fun ε : ℝ ↦ (forwardPassRollout dyn η K κ ε).ctrl j t) (-κ j t) 0 := by
  have hx0 : (forwardPassRollout dyn η K κ 0).state t.castSucc = η.state t.castSucc := by
    rw [forwardPassRollout_zero K κ hfeas]
  have hfun : (fun ε : ℝ ↦ (forwardPassRollout dyn η K κ ε).ctrl j t) =
      fun ε ↦ η.ctrl j t + (-(ε • (K j t).toEuclideanLin.toContinuousLinearMap
        ((forwardPassRollout dyn η K κ ε).state t.castSucc - η.state t.castSucc)) - ε • κ j t) := by
    funext ε
    simp only [forwardPassRollout_ctrl, map_smul, LinearMap.smul_apply,
      LinearMap.coe_toContinuousLinearMap']
  rw [hfun]
  exact hasDerivAt_ctrl_of_hasDerivAt_state hx0 hs (η.ctrl j t)
    (K j t).toEuclideanLin.toContinuousLinearMap (κ j t)

/-- First-order directional derivative of the `forwardPassRollout` state sequence at `ε = 0`
equals `rolloutSensitivity dyn η κ`. -/
theorem hasDerivAt_forwardPassRollout_state_zero [DecidableEq ι] [∀ j, DecidableEq (m j)]
    {dyn : Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx} {η : NominalTrajectory ι T nx m}
    (hdyn : ∀ t, DifferentiableAt ℝ (fun p : 𝔼 nx × (∀ j, 𝔼 (m j)) ↦ dyn t p.1 p.2)
      (η.state t.castSucc, fun j ↦ η.ctrl j t))
    (hfeas : η.IsFeasible dyn)
    (K : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ) (κ : ∀ i, Fin (T + 1) → 𝔼 (m i))
    (s : Fin (T + 2)) :
    HasDerivAt (fun ε : ℝ ↦ (forwardPassRollout dyn η K κ ε).state s)
      (rolloutSensitivity dyn η κ s) 0 := by
  induction s using Fin.induction with
  | zero =>
    simpa [forwardPassRollout_state_zero, rolloutSensitivity_zero] using
      hasDerivAt_const (0 : ℝ) (η.state 0)
  | succ t ih =>
    have hx0 : (forwardPassRollout dyn η K κ 0).state t.castSucc = η.state t.castSucc := by
      rw [forwardPassRollout_zero K κ hfeas]
    have hctrl : ∀ j, HasDerivAt (fun ε : ℝ ↦ (forwardPassRollout dyn η K κ ε).ctrl j t)
        (-κ j t) 0 := hasDerivAt_forwardPassRollout_ctrl_zero hfeas K κ ih
    have hpair : HasDerivAt
        (fun ε : ℝ ↦ ((forwardPassRollout dyn η K κ ε).state t.castSucc,
          fun j ↦ (forwardPassRollout dyn η K κ ε).ctrl j t))
        (rolloutSensitivity dyn η κ t.castSucc, fun j ↦ -κ j t) 0 :=
      ih.prodMk (hasDerivAt_pi.mpr hctrl)
    have hu0 : (fun j ↦ (forwardPassRollout dyn η K κ 0).ctrl j t) = fun j ↦ η.ctrl j t := by
      funext j; rw [forwardPassRollout_zero K κ hfeas]
    have hd_at : HasFDerivAt (fun p : 𝔼 nx × (∀ j, 𝔼 (m j)) ↦ dyn t p.1 p.2)
        (fderiv ℝ (fun p ↦ dyn t p.1 p.2) (η.state t.castSucc, fun j ↦ η.ctrl j t))
        ((forwardPassRollout dyn η K κ 0).state t.castSucc,
          fun j ↦ (forwardPassRollout dyn η K κ 0).ctrl j t) := by
      rw [hx0, hu0]; exact (hdyn t).hasFDerivAt
    have hcomp := hd_at.comp_hasDerivAt (0 : ℝ) hpair
    have hsucc : (fun ε : ℝ ↦ (forwardPassRollout dyn η K κ ε).state t.succ) =
        fun ε ↦ dyn t ((forwardPassRollout dyn η K κ ε).state t.castSucc)
          (fun j ↦ (forwardPassRollout dyn η K κ ε).ctrl j t) :=
      funext fun ε ↦ forwardPassRollout_state_succ dyn η K κ ε t
    rw [hsucc]
    convert hcomp using 1
    · rfl
    · rw [rolloutSensitivity_succ, fderiv_prod_pi_split (hdyn t), toEuclideanLin_linearizedA]
      simp only [ContinuousLinearMap.coe_coe, sub_eq_add_neg]
      congr 1; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← map_neg, toEuclideanLin_linearizedB]; rfl

/-- First-order directional derivative of `socialTrajectoryCost` along `forwardPassRollout` at
step size `ε = 0` in terms of `quadraticizedCostGradX`, `quadraticizedCostGradU`, and
`rolloutSensitivity`. -/
theorem hasDerivAt_socialTrajectoryCost_forwardPassRollout_zero [DecidableEq ι]
    [∀ j, DecidableEq (m j)]
    {dyn : Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → 𝔼 nx}
    (stageCost : ι → Fin (T + 1) → 𝔼 nx → (∀ j, 𝔼 (m j)) → ℝ)
    {η : NominalTrajectory ι T nx m}
    (hdyn : ∀ t, DifferentiableAt ℝ (fun p : 𝔼 nx × (∀ j, 𝔼 (m j)) ↦ dyn t p.1 p.2)
      (η.state t.castSucc, fun j ↦ η.ctrl j t))
    (hcost : ∀ i t, DifferentiableAt ℝ (fun p : 𝔼 nx × (∀ j, 𝔼 (m j)) ↦ stageCost i t p.1 p.2)
      (η.state t.castSucc, fun j ↦ η.ctrl j t))
    (hfeas : η.IsFeasible dyn)
    (K : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ) (κ : ∀ i, Fin (T + 1) → 𝔼 (m i)) :
    HasDerivAt (fun ε : ℝ ↦ socialTrajectoryCost stageCost (forwardPassRollout dyn η K κ ε))
      (∑ i, ∑ t : Fin (T + 1),
        (⟪quadraticizedCostGradX (stageCost i t) (η.state t.castSucc) (fun j ↦ η.ctrl j t),
            rolloutSensitivity dyn η κ t.castSucc⟫ -
          ∑ j, ⟪quadraticizedCostGradU (stageCost i t) j (η.state t.castSucc)
            (fun k ↦ η.ctrl k t), κ j t⟫)) 0 := by
  simp_rw [socialTrajectoryCost_def]
  refine hasDerivAt_finset_sum Finset.univ fun i _ ↦ hasDerivAt_finset_sum Finset.univ fun t _ ↦ ?_
  have hx0 : (forwardPassRollout dyn η K κ 0).state t.castSucc = η.state t.castSucc := by
    rw [forwardPassRollout_zero K κ hfeas]
  have hu0 : (fun j ↦ (forwardPassRollout dyn η K κ 0).ctrl j t) = fun j ↦ η.ctrl j t := by
    funext j; rw [forwardPassRollout_zero K κ hfeas]
  have hs := hasDerivAt_forwardPassRollout_state_zero hdyn hfeas K κ t.castSucc
  have hc := hasDerivAt_forwardPassRollout_ctrl_zero hfeas K κ hs
  have hc_at : HasFDerivAt (fun p : 𝔼 nx × (∀ j, 𝔼 (m j)) ↦ stageCost i t p.1 p.2)
      (fderiv ℝ (fun p ↦ stageCost i t p.1 p.2) (η.state t.castSucc, fun j ↦ η.ctrl j t))
      ((forwardPassRollout dyn η K κ 0).state t.castSucc,
        fun j ↦ (forwardPassRollout dyn η K κ 0).ctrl j t) := by
    rw [hx0, hu0]; exact (hcost i t).hasFDerivAt
  have hcomp := hc_at.comp_hasDerivAt (0 : ℝ) (hs.prodMk (hasDerivAt_pi.mpr hc))
  convert hcomp using 1
  · rfl
  · rw [fderiv_prod_pi_split (hcost i t), inner_quadraticizedCostGradX]
    simp_rw [inner_quadraticizedCostGradU, map_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

end RolloutSocialCost

end SocialCostAndLineSearch

/-! ### 4. Non-Degenerate Two-Player Nonlinear LQL Witness -/

section Witness

private noncomputable def e2w (v : Fin 2 → ℝ) : 𝔼 (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm v
private noncomputable def e1w (x : ℝ) : 𝔼 (Fin 1) := EuclideanSpace.single 0 x

private noncomputable def lqlWitnessQ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]

private lemma lqlWitnessQ_posDef : lqlWitnessQ.PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
  have hEq : lqlWitnessQ = (1 : Matrix (Fin 2) (Fin 2) ℝ) + Mᵀ * M := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [lqlWitnessQ, M, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hEq]
  have hM : (Mᵀ * M).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).conjTranspose_mul_mul_same M
  exact Matrix.PosDef.one.add_posSemidef hM

/-- Nonlinear two-player, two-state transition map $x_{t+1} = (x_{t,0} + x_{t,1}^2 + u_t^0,
x_{t,1} + u_t^1)$. -/
noncomputable def lqlWitnessDyn (_ : Fin 2) (x : 𝔼 (Fin 2))
    (u : ∀ _ : Fin 2, 𝔼 (Fin 1)) : 𝔼 (Fin 2) :=
  (x 0 + (x 1) ^ 2 + u 0 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (x 1 + u 1 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Non-diagonal coupled quadratic stage cost for the two-player LQL witness. -/
noncomputable def lqlWitnessStageCost (_ _ : Fin 2) (x : 𝔼 (Fin 2))
    (u : ∀ _ : Fin 2, 𝔼 (Fin 1)) : ℝ :=
  2⁻¹ * (⟪x, lqlWitnessQᴸ x⟫ + ∑ j, ⟪u j, (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴸ (u j)⟫)

/-- Feasible constant nonzero equilibrium nominal trajectory for `lqlWitnessDyn`. -/
noncomputable def lqlWitnessNominal : NominalTrajectory (Fin 2) 1 (Fin 2) (fun _ ↦ Fin 1) where
  state _ := e2w ![1, 1]
  ctrl i _ := if i = 0 then e1w (-1) else e1w 0

theorem lqlWitnessNominal_isFeasible : lqlWitnessNominal.IsFeasible lqlWitnessDyn := by
  rw [NominalTrajectory.isFeasible_iff]
  intro t; ext a
  fin_cases a <;> simp [lqlWitnessNominal, lqlWitnessDyn, e2w, e1w, EuclideanSpace.single]

/-- Non-degenerate two-player, two-state, two-stage open-loop inhomogeneous LQL game assembled from
nonlinear dynamics `lqlWitnessDyn`, coupled cost `lqlWitnessStageCost`, and Gaussian reference
densities around `lqlWitnessNominal`. -/
noncomputable def lqlWitnessGame :
    InhomogeneousOpenLoopKLLQGGame (Fin 2) 1 (Fin 2) (fun _ ↦ Fin 1) :=
  lqlOpenLoopGame (e2w ![1, 1]) 1 1 lqlWitnessDyn lqlWitnessStageCost (fun _ ↦ 1)
    (fun i _ ↦ multivariateGaussianPDFReal (if i = 0 then e1w 1 else e1w (-1)) 1)
    (fun i _ ↦ if i = 0 then e1w 1 else e1w (-1)) lqlWitnessNominal

/-- `lqlWitnessGame` satisfies `lqlOpenLoopGame_wellPosed` (and hence
`InhomogeneousOpenLoopKLLQGGame.WellPosed`). -/
theorem lqlWitnessGame_wellPosed : lqlWitnessGame.WellPosed := by
  have hsc (i t : Fin 2) : lqlWitnessStageCost i t = fun x u ↦
      2⁻¹ * (⟪x, lqlWitnessQᴸ x⟫ + ∑ j, ⟪u j, (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴸ (u j)⟫) := rfl
  have h1pd : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  refine lqlOpenLoopGame_wellPosed lqlWitnessNominal Matrix.PosSemidef.one Matrix.PosSemidef.one
    (fun i t ↦ ?_) (fun i j _ t ↦ ?_) (fun i t ↦ ?_) (fun _ ↦ zero_lt_one) (fun i _ ↦ ?_)
  · rw [hsc, quadraticizedCostQ_quadratic lqlWitnessQ_posDef.isHermitian]
    exact lqlWitnessQ_posDef.posSemidef
  · rw [hsc, quadraticizedCostR_quadratic lqlWitnessQ (R := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      h1pd.isHermitian]; exact Matrix.PosSemidef.one
  · rw [hsc, quadraticizedCostR_quadratic lqlWitnessQ (R := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      h1pd.isHermitian]; exact h1pd
  · rw [laplacePrecision_multivariateGaussianPDFReal _ h1pd]; exact h1pd.inv

/-- `lqlWitnessGame` retains nonzero first-order state and control cost gradients around the
nonzero operating trajectory `lqlWitnessNominal`. -/
theorem lqlWitnessGame_nonzero_grads :
    lqlWitnessGame.q 0 0 ≠ 0 ∧ lqlWitnessGame.r 0 0 0 ≠ 0 := by
  have hsc (i t : Fin 2) : lqlWitnessStageCost i t = fun x u ↦
      2⁻¹ * (⟪x, lqlWitnessQᴸ x⟫ + ∑ j, ⟪u j, (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴸ (u j)⟫) := rfl
  have hq : lqlWitnessGame.q 0 0 = lqlWitnessQᴸ (e2w ![1, 1]) := by
    rw [lqlWitnessGame, lqlOpenLoopGame_q, hsc,
      quadraticizedCostGradX_quadratic lqlWitnessQ_posDef.isHermitian]; rfl
  have hr : lqlWitnessGame.r 0 0 0 = e1w (-1) := by
    rw [lqlWitnessGame, lqlOpenLoopGame_r, hsc, quadraticizedCostGradU_quadratic lqlWitnessQ
      (R := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (j := 0) Matrix.PosDef.one.isHermitian]
    simp [lqlWitnessNominal, e1w, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg (fun v : 𝔼 (Fin 2) ↦ v 0) h
    rw [hq] at this; simp [lqlWitnessQ, e2w, Matrix.toEuclideanLin] at this; norm_num at this
  · have := congrArg (fun v : 𝔼 (Fin 1) ↦ v 0) h; rw [hr] at this; simp [e1w] at this

private lemma continuous_and_diff_lqlWitnessDyn (t : Fin 2) :
    Continuous (fun p : 𝔼 (Fin 2) × (∀ _ : Fin 2, 𝔼 (Fin 1)) ↦ lqlWitnessDyn t p.1 p.2) ∧
      ∀ p : 𝔼 (Fin 2) × (∀ _ : Fin 2, 𝔼 (Fin 1)),
        DifferentiableAt ℝ (fun q : 𝔼 (Fin 2) × (∀ _ : Fin 2, 𝔼 (Fin 1)) ↦
          lqlWitnessDyn t q.1 q.2) p := by
  let x0 : 𝔼 (Fin 2) × (∀ _ : Fin 2, 𝔼 (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
  let x1 : 𝔼 (Fin 2) × (∀ _ : Fin 2, 𝔼 (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _)
  let u0 : 𝔼 (Fin 2) × (∀ _ : Fin 2, 𝔼 (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ 𝔼 (Fin 1)) (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ _ _))
  let u1 : 𝔼 (Fin 2) × (∀ _ : Fin 2, 𝔼 (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ 𝔼 (Fin 1)) (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ _ _))
  have hfun : (fun p : 𝔼 (Fin 2) × (∀ _ : Fin 2, 𝔼 (Fin 1)) ↦ lqlWitnessDyn t p.1 p.2) =
      fun p ↦ (x0 p + (x1 p) ^ 2 + u0 p) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (x1 p + u1 p) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl
  rw [hfun]
  have hdiff : Differentiable ℝ (fun p ↦
      (x0 p + (x1 p) ^ 2 + u0 p) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (x1 p + u1 p) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
    (((x0.differentiable.add (x1.differentiable.pow 2)).add u0.differentiable).smul_const _).add
      ((x1.differentiable.add u1.differentiable).smul_const _)
  exact ⟨hdiff.continuous, fun p ↦ hdiff p⟩

private lemma diff_lqlWitnessStageCost (i t : Fin 2)
    (p : 𝔼 (Fin 2) × (∀ _ : Fin 2, 𝔼 (Fin 1))) :
    DifferentiableAt ℝ (fun q : 𝔼 (Fin 2) × (∀ _ : Fin 2, 𝔼 (Fin 1)) ↦
      lqlWitnessStageCost i t q.1 q.2) p := by
  let Qclm := lqlWitnessQᴸ.toContinuousLinearMap
  have hx : DifferentiableAt ℝ (fun q : 𝔼 (Fin 2) × (∀ _ : Fin 2, 𝔼 (Fin 1)) ↦
      ⟪q.1, Qclm q.1⟫) p :=
    (differentiableAt_fst).inner ℝ (Qclm.differentiableAt.comp p differentiableAt_fst)
  have hu : ∀ j : Fin 2, DifferentiableAt ℝ (fun q : 𝔼 (Fin 2) × (∀ _ : Fin 2, 𝔼 (Fin 1)) ↦
      ⟪q.2 j, (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴸ.toContinuousLinearMap (q.2 j)⟫) p := fun j ↦
    let hj : DifferentiableAt ℝ (fun q : 𝔼 (Fin 2) × (∀ _ : Fin 2, 𝔼 (Fin 1)) ↦ q.2 j) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ 𝔼 (Fin 1)) j).differentiableAt.comp
        p differentiableAt_snd
    hj.inner ℝ ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᴸ.toContinuousLinearMap.differentiableAt.comp p hj)
  exact (hx.add (DifferentiableAt.fun_sum fun j _ ↦ hu j)).const_mul (2⁻¹ : ℝ)

private lemma lqlWitnessDyn_linearizedB (t j : Fin 2) :
    linearizedB (lqlWitnessDyn t) j (lqlWitnessNominal.state t.castSucc)
        (fun k ↦ lqlWitnessNominal.ctrl k t) =
      if j = 0 then Matrix.of ![![1], ![0]] else Matrix.of ![![0], ![1]] := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_linearizedB (m := fun _ : Fin 2 ↦ Fin 1)]
  let u0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  rcases show j = 0 ∨ j = 1 by fin_cases j <;> simp with rfl | rfl
  · simp only [↓reduceIte]
    have hfun : (fun uj : 𝔼 (Fin 1) ↦ lqlWitnessDyn t (lqlWitnessNominal.state t.castSucc)
        (Function.update (fun k ↦ lqlWitnessNominal.ctrl k t) 0 uj)) =
        fun uj ↦ u0 uj • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      funext uj; ext a; fin_cases a <;>
        simp [lqlWitnessDyn, lqlWitnessNominal, e2w, e1w, u0, EuclideanSpace.single]; ring
    have hd := ((u0.hasFDerivAt (x := lqlWitnessNominal.ctrl 0 t)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
      (2 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    rw [hfun, hd.fderiv]; ext v a; fin_cases a <;> simp [u0, Matrix.toEuclideanLin,
      Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, EuclideanSpace.single]
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    have hfun : (fun uj : 𝔼 (Fin 1) ↦ lqlWitnessDyn t (lqlWitnessNominal.state t.castSucc)
        (Function.update (fun k ↦ lqlWitnessNominal.ctrl k t) 1 uj)) =
        fun uj ↦ u0 uj • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
      funext uj; ext a; fin_cases a <;>
        simp [lqlWitnessDyn, lqlWitnessNominal, e2w, e1w, u0, EuclideanSpace.single]; ring
    have hd := ((u0.hasFDerivAt (x := lqlWitnessNominal.ctrl 1 t)).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).add_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    rw [hfun, hd.fderiv]; ext v a; fin_cases a <;> simp [u0, Matrix.toEuclideanLin,
      Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, EuclideanSpace.single]

/-- Simultaneous state/control proximity and strict social trajectory cost descent for the
nonlinear witness `lqlWitnessDyn` and `lqlWitnessStageCost` along halving line search. -/
theorem lqlWitnessRollout_strict_descent {δ : ℝ} (hδ : 0 < δ) :
    let κ : ∀ _ : Fin 2, Fin 2 → 𝔼 (Fin 1) := fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let K : ∀ _ : Fin 2, Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun _ _ ↦ 0
    ∃ k : ℕ, ((2 : ℝ)⁻¹) ^ k ∈ Set.Ioc 0 1 ∧
      (∀ s, dist ((forwardPassRollout lqlWitnessDyn lqlWitnessNominal K κ (((2 : ℝ)⁻¹) ^ k)).state
          s) (lqlWitnessNominal.state s) < δ) ∧
      (∀ i t, dist ((forwardPassRollout lqlWitnessDyn lqlWitnessNominal K κ (((2 : ℝ)⁻¹) ^ k)).ctrl
          i t) (lqlWitnessNominal.ctrl i t) < δ) ∧
      socialTrajectoryCost lqlWitnessStageCost
          (forwardPassRollout lqlWitnessDyn lqlWitnessNominal K κ (((2 : ℝ)⁻¹) ^ k)) <
        socialTrajectoryCost lqlWitnessStageCost lqlWitnessNominal := by
  intro κ K
  have hd0 : ∀ t, DifferentiableAt ℝ (fun p ↦ lqlWitnessDyn t p.1 p.2)
      (lqlWitnessNominal.state t.castSucc, fun j ↦ lqlWitnessNominal.ctrl j t) :=
    fun t ↦ (continuous_and_diff_lqlWitnessDyn t).2 _
  have hc0 : ∀ i t, DifferentiableAt ℝ (fun p ↦ lqlWitnessStageCost i t p.1 p.2)
      (lqlWitnessNominal.state t.castSucc, fun j ↦ lqlWitnessNominal.ctrl j t) :=
    fun i t ↦ diff_lqlWitnessStageCost i t _
  have hderiv := hasDerivAt_socialTrajectoryCost_forwardPassRollout_zero lqlWitnessStageCost
    hd0 hc0 lqlWitnessNominal_isFeasible K κ
  have hsens1 : rolloutSensitivity lqlWitnessDyn lqlWitnessNominal κ (0 : Fin 2).succ =
      e2w ![-1, -1] := by
    rw [rolloutSensitivity_succ, Fin.sum_univ_two, lqlWitnessDyn_linearizedB,
      lqlWitnessDyn_linearizedB, show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
      rolloutSensitivity_zero, map_zero, zero_sub]
    ext a; fin_cases a <;>
      simp [κ, e2w, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct,
        EuclideanSpace.single, Pi.single_apply]
  have hsc (i t : Fin 2) : lqlWitnessStageCost i t = fun x u ↦
      2⁻¹ * (⟪x, lqlWitnessQᴸ x⟫ + ∑ j, ⟪u j, (1 : Matrix (Fin 1) (Fin 1) ℝ)ᴸ (u j)⟫) := rfl
  have hgradX (i t : Fin 2) : quadraticizedCostGradX (lqlWitnessStageCost i t)
      (lqlWitnessNominal.state t.castSucc) (fun j ↦ lqlWitnessNominal.ctrl j t) =
      lqlWitnessQᴸ (e2w ![1, 1]) := by
    rw [hsc, quadraticizedCostGradX_quadratic lqlWitnessQ_posDef.isHermitian]; rfl
  have hgradU (i t j : Fin 2) : quadraticizedCostGradU (lqlWitnessStageCost i t) j
      (lqlWitnessNominal.state t.castSucc) (fun k ↦ lqlWitnessNominal.ctrl k t) =
      if j = 0 then e1w (-1) else e1w 0 := by
    rw [hsc, quadraticizedCostGradU_quadratic lqlWitnessQ
      (R := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (j := j) Matrix.PosDef.one.isHermitian]
    fin_cases j <;> simp [lqlWitnessNominal, e1w, Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hval : (∑ i : Fin 2, ∑ t : Fin 2,
      (⟪quadraticizedCostGradX (lqlWitnessStageCost i t) (lqlWitnessNominal.state t.castSucc)
          (fun j ↦ lqlWitnessNominal.ctrl j t),
          rolloutSensitivity lqlWitnessDyn lqlWitnessNominal κ t.castSucc⟫ -
        ∑ j, ⟪quadraticizedCostGradU (lqlWitnessStageCost i t) j
          (lqlWitnessNominal.state t.castSucc) (fun k ↦ lqlWitnessNominal.ctrl k t), κ j t⟫)) =
      (-8 : ℝ) := by
    simp_rw [hgradX, hgradU, Fin.sum_univ_two, show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
      show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, rolloutSensitivity_zero, hsens1,
      inner_zero_right]
    simp [κ, e2w, e1w, lqlWitnessQ, PiLp.inner_apply, EuclideanSpace.single, Matrix.toEuclideanLin]
    norm_num
  rw [hval] at hderiv
  exact exists_halving_step_strict_descent_of_hasDerivAt lqlWitnessStageCost
    (fun t ↦ (continuous_and_diff_lqlWitnessDyn t).1) lqlWitnessNominal_isFeasible K κ hδ
    (by norm_num) hderiv

end Witness

end Papers.arxiv_2402_14174
