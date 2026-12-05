module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongchang Hao, Yanshuai Cao, Lili Mou,
   "Ginger: An Efficient Curvature Approximation with Linear Complexity for General Neural
   Networks", arXiv:2402.03295 (v1), https://arxiv.org/abs/2402.03295. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Generalized Gauss--Newton, Fisher Information, and Stochastic EMA

Formalization of Section 2.1 (Generalized Gauss--Newton and Natural Gradient Methods) of
arXiv:2402.03295v1 ("Ginger: An Efficient Curvature Approximation with Linear Complexity for
General Neural Networks") under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2402.03295».probModel`, `Papers.«arxiv-2402.03295».sampleNllLoss`,
  `Papers.«arxiv-2402.03295».mleLoss`: conditional probabilistic model $p_\theta(y|x)$, sample
  negative log-likelihood $-\log p_\theta(y|x)$, and dataset-averaged MLE objective.
* `Papers.«arxiv-2402.03295».euclideanJacobian`, `Papers.«arxiv-2402.03295».hessianMatrix`:
  Jacobian and Hessian matrices on `EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2402.03295».hessianMatrix_comp_eq`,
  `Papers.«arxiv-2402.03295».hessianMatrix_mleLoss_eq`: second-order chain rule decomposition of
  the Hessian of the MLE loss into Gauss--Newton and second-derivative curvature terms.
* `Papers.«arxiv-2402.03295».ggnMatrix`, `Papers.«arxiv-2402.03295».ggnMatrix_isHermitian`,
  `Papers.«arxiv-2402.03295».ggnMatrix_posSemidef`: the generalized Gauss--Newton matrix, symmetry,
  and positive semidefiniteness under positive semidefinite outer loss Hessians.
* `Papers.«arxiv-2402.03295».expLogPartition`, `Papers.«arxiv-2402.03295».expFamilyProb`,
  `Papers.«arxiv-2402.03295».hessianMatrix_neg_log_expFamilyProb_eq_cov`,
  `Papers.«arxiv-2402.03295».fisherMatrix`,
  `Papers.«arxiv-2402.03295».ggnMatrix_expFamily_eq_fisherMatrix`: exponential family outer
  Hessian equals score covariance (independent of target label), and the resulting GGN--Fisher
  identity, instantiated on softmax (`softmaxProb`, `gradient_log_softmaxProb`,
  `hessianMatrix_neg_log_softmaxProb`, `ggnMatrix_softmax_eq_fisherMatrix`).
* `Papers.«arxiv-2402.03295».emaGGN`, `Papers.«arxiv-2402.03295».integral_emaGGN_eq`,
  `Papers.«arxiv-2402.03295».tendsto_integral_emaGGN`,
  `Papers.«arxiv-2402.03295».miniBatchScore`,
  `Papers.«arxiv-2402.03295».integral_vecMulVec_miniBatchScore`: exponential moving average of
  outer products, convergence in Bochner expectation to the Fisher/GGN matrix, and unbiasedness of
  the normalized mini-batch score outer product.
* `Papers.«arxiv-2402.03295».nonvacuity_fin2_fisher_ggn`: non-degenerate witness on
  `EuclideanSpace ℝ (Fin 2)` with softmax, a nonlinear quadratic/linear network, a 2-point dataset,
  and a `Bool` probability space.

## Source correspondence

* Section 2.1, `sections/2-approach.tex` (lines 3–56):
  - Eq. (`eq:exp`) & Eq. (`eq:mle`): `probModel`, `sampleNllLoss`, `mleLoss`.
  - Eq. (4) & Eq. (`eq:gn-def`): `euclideanJacobian`, `hessianMatrix`, `hessianMatrix_comp_eq`,
    `hessianMatrix_mleLoss_eq`, `ggnMatrix`, `ggnMatrix_isHermitian`, `ggnMatrix_posSemidef`.
  - Eq. (`eq:cov-hessian`) & Eq. (`eq:fisher-form`): `expLogPartition`, `expFamilyProb`,
    `hessianMatrix_neg_log_expFamilyProb_eq_cov`, `fisherMatrix`,
    `ggnMatrix_expFamily_eq_fisherMatrix`, and softmax instantiation.
  - Eq. (`eq:ema`), Eq. (`eq:def-d`), and line 54: `emaGGN`, `emaGGN_closed_form`,
    `integral_emaGGN_eq`, `tendsto_integral_emaGGN`, `miniBatchScore`,
    `integral_vecMulVec_miniBatchScore`.
-/

@[expose] public section

namespace Papers.arxiv_2402_03295

open Filter InnerProductSpace Matrix MeasureTheory ProbabilityTheory Topology
open scoped Gradient Matrix.Norms.L2Operator

/-! ### Conditional probability model and MLE objective -/

/-- Conditional predictive probability $p_\theta(y|x) := r(y \mid f(\theta; x))$ induced by a
parameterized logit map `f` and an output distribution `r`. -/
def probModel {X Y : Type*} {d c : ℕ} (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) (y : Y) : ℝ := r (f θ x) y

/-- Definitional unfolding of `probModel`. -/
theorem probModel_def {X Y : Type*} {d c : ℕ} (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) (y : Y) :
    probModel r f θ x y = r (f θ x) y := rfl

/-- Evaluation lemma for `probModel`. -/
@[simp, grind =]
theorem probModel_apply {X Y : Type*} {d c : ℕ} (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) (y : Y) :
    probModel r f θ x y = r (f θ x) y := rfl

/-- Per-sample negative log-likelihood $-\log p_\theta(y|x)$. -/
noncomputable def sampleNllLoss {X Y : Type*} {d c : ℕ} (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) (y : Y) : ℝ := -Real.log (probModel r f θ x y)

/-- Definitional unfolding of `sampleNllLoss`. -/
theorem sampleNllLoss_def {X Y : Type*} {d c : ℕ} (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) (y : Y) :
    sampleNllLoss r f θ x y = -Real.log (probModel r f θ x y) := rfl

/-- Evaluation lemma for `sampleNllLoss`. -/
@[simp, grind =]
theorem sampleNllLoss_apply {X Y : Type*} {d c : ℕ} (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) (y : Y) :
    sampleNllLoss r f θ x y = -Real.log (r (f θ x) y) := rfl

/-- Empirical negative log-likelihood over an indexed dataset `dataset : Fin m → X × Y`. -/
noncomputable def mleLoss {X Y : Type*} {d c m : ℕ} (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ k : Fin m, sampleNllLoss r f θ (dataset k).1 (dataset k).2

/-- Definitional unfolding of `mleLoss`. -/
theorem mleLoss_def {X Y : Type*} {d c m : ℕ} (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin d)) :
    mleLoss r f dataset θ =
      (m : ℝ)⁻¹ * ∑ k : Fin m, sampleNllLoss r f θ (dataset k).1 (dataset k).2 := rfl

/-- Evaluation lemma for `mleLoss`. -/
@[simp, grind =]
theorem mleLoss_apply {X Y : Type*} {d c m : ℕ} (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin d)) :
    mleLoss r f dataset θ =
      (m : ℝ)⁻¹ * ∑ k : Fin m, -Real.log (r (f θ (dataset k).1) (dataset k).2) := rfl

/-! ### Euclidean Jacobian, Hessian matrix, Gauss--Newton decomposition, and GGN matrix -/

/-- Jacobian matrix $\partial g(\theta) / \partial \theta \in \mathbb{R}^{c \times d}$ of a map
$g : \mathbb{R}^d \to \mathbb{R}^c$ in standard coordinates. -/
noncomputable def euclideanJacobian {d c : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c))
    (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin c) (Fin d) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ g θ (EuclideanSpace.single j 1) i

/-- Definitional unfolding of `euclideanJacobian`. -/
theorem euclideanJacobian_def {d c : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c))
    (θ : EuclideanSpace ℝ (Fin d)) :
    euclideanJacobian g θ = Matrix.of fun i j ↦ fderiv ℝ g θ (EuclideanSpace.single j 1) i := rfl

/-- Entrywise evaluation of `euclideanJacobian`. -/
@[simp, grind =]
theorem euclideanJacobian_apply {d c : ℕ} (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c))
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin c) (j : Fin d) :
    euclideanJacobian g θ i j = fderiv ℝ g θ (EuclideanSpace.single j 1) i := rfl

/-- Hessian matrix $\nabla^2 \varphi(u) \in \mathbb{R}^{n \times n}$ of a scalar function
$\varphi : \mathbb{R}^n \to \mathbb{R}$ in standard coordinates. -/
noncomputable def hessianMatrix {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ TauCeti.hessianOperator φ u (EuclideanSpace.single j 1) i

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix φ u =
      Matrix.of fun i j ↦ TauCeti.hessianOperator φ u (EuclideanSpace.single j 1) i := rfl

/-- Entrywise evaluation of `hessianMatrix`. -/
@[simp, grind =]
theorem hessianMatrix_apply {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix φ u i j = TauCeti.hessianOperator φ u (EuclideanSpace.single j 1) i := rfl

private lemma euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Expressing entries of `hessianMatrix` directly as the second Fréchet derivative evaluated on
standard basis vectors. -/
theorem hessianMatrix_eq_sndFDeriv {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    hessianMatrix φ u i j =
      fderiv ℝ (fderiv ℝ φ) u (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  rw [hessianMatrix_apply, ← TauCeti.inner_hessianOperator_left]
  simp [EuclideanSpace.inner_single_right]

/-- The Hessian matrix of a $C^2$ scalar function on $\mathbb{R}^n$ is real symmetric. -/
theorem hessianMatrix_isHermitian {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ u) :
    (hessianMatrix φ u).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, hessianMatrix_eq_sndFDeriv]
  exact hφ.isSymmSndFDerivAt (by simp) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private lemma hessianMatrix_const_add {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (fun x ↦ c + φ x) u = hessianMatrix φ u := by
  ext i j
  simp only [hessianMatrix_eq_sndFDeriv]
  have hf : fderiv ℝ (fun x ↦ c + φ x) = fderiv ℝ φ := funext fun _ ↦ fderiv_const_add c
  rw [hf]

private lemma hessianMatrix_add_continuousLinearMap {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (hφ : ContDiffAt ℝ 2 φ u) :
    hessianMatrix (fun x ↦ φ x + L x) u = hessianMatrix φ u := by
  ext i j
  simp only [hessianMatrix_eq_sndFDeriv]
  have hdiff : ∀ᶠ x in 𝓝 u, DifferentiableAt ℝ φ x :=
    ((hφ.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hx ↦
      hx.differentiableAt one_ne_zero
  have hev : fderiv ℝ (fun x ↦ φ x + L x) =ᶠ[𝓝 u] fun x ↦ fderiv ℝ φ x + L := by
    filter_upwards [hdiff] with x hx
    simpa [L.fderiv] using (hx.hasFDerivAt.fun_add L.hasFDerivAt).fderiv
  have hLconst : HasFDerivAt (fun x ↦ fderiv ℝ φ x + L) (fderiv ℝ (fderiv ℝ φ) u) u := by
    simpa using (hφ.hasFDerivAt_fderiv le_rfl).fun_add (hasFDerivAt_const L u)
  rw [(hLconst.congr_of_eventuallyEq hev).fderiv]

private lemma hessianMatrix_add {n : ℕ} {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ u) (hψ : ContDiffAt ℝ 2 ψ u) :
    hessianMatrix (fun x ↦ φ x + ψ x) u = hessianMatrix φ u + hessianMatrix ψ u := by
  ext i j
  simp only [Matrix.add_apply, hessianMatrix_eq_sndFDeriv]
  have h1 : ∀ᶠ x in 𝓝 u, DifferentiableAt ℝ φ x :=
    ((hφ.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hx ↦
      hx.differentiableAt one_ne_zero
  have h2 : ∀ᶠ x in 𝓝 u, DifferentiableAt ℝ ψ x :=
    ((hψ.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hx ↦
      hx.differentiableAt one_ne_zero
  have hev : fderiv ℝ (fun x ↦ φ x + ψ x) =ᶠ[𝓝 u] fun x ↦ fderiv ℝ φ x + fderiv ℝ ψ x := by
    filter_upwards [h1, h2] with x hx1 hx2
    exact fderiv_fun_add hx1 hx2
  have hsum := (hφ.hasFDerivAt_fderiv le_rfl).fun_add (hψ.hasFDerivAt_fderiv le_rfl)
  rw [(hsum.congr_of_eventuallyEq hev).fderiv]
  simp

private lemma hessianMatrix_smul {n : ℕ} (c : ℝ) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ u) :
    hessianMatrix (fun x ↦ c * φ x) u = c • hessianMatrix φ u := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, hessianMatrix_eq_sndFDeriv]
  have h1 : ∀ᶠ x in 𝓝 u, DifferentiableAt ℝ φ x :=
    ((hφ.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hx ↦
      hx.differentiableAt one_ne_zero
  have hev : fderiv ℝ (fun x ↦ c * φ x) =ᶠ[𝓝 u] fun x ↦ c • fderiv ℝ φ x := by
    filter_upwards [h1] with x hx
    exact fderiv_const_mul hx c
  have hsm := (hφ.hasFDerivAt_fderiv le_rfl).const_smul c
  rw [(hsm.congr_of_eventuallyEq hev).fderiv]
  simp

private lemma hessianMatrix_sum {ι : Type*} (s : Finset ι) {n : ℕ}
    {φ : ι → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ k ∈ s, ContDiffAt ℝ 2 (φ k) u) :
    hessianMatrix (fun x ↦ ∑ k ∈ s, φ k x) u = ∑ k ∈ s, hessianMatrix (φ k) u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i j
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ k ∈ (∅ : Finset ι), φ k x) =
        fun _ ↦ 0 := funext fun _ ↦ Finset.sum_empty
    have h0 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext fun _ ↦ fderiv_const_apply 0
    rw [hfun, Finset.sum_empty, Matrix.zero_apply, hessianMatrix_eq_sndFDeriv, h0]
    simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    have hk_diff : ContDiffAt ℝ 2 (φ k) u := hφ k (Finset.mem_insert_self k s)
    have hs_diff : ∀ j ∈ s, ContDiffAt ℝ 2 (φ j) u :=
      fun j hj ↦ hφ j (Finset.mem_insert_of_mem hj)
    have hs_sum : ContDiffAt ℝ 2 (fun x ↦ ∑ j ∈ s, φ j x) u :=
      ContDiffAt.sum fun j hj ↦ hs_diff j hj
    have hfun : (fun x ↦ ∑ j ∈ insert k s, φ j x) = fun x ↦ φ k x + ∑ j ∈ s, φ j x :=
      funext fun _ ↦ Finset.sum_insert hk
    rw [hfun, hessianMatrix_add hk_diff hs_sum, ih hs_diff]

private lemma sndFDeriv_proj_comp {d c : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c)}
    {θ : EuclideanSpace ℝ (Fin d)} (hg : ContDiffAt ℝ 2 g θ) (i : Fin c)
    (v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fun θ' ↦ g θ' i)) θ v w = (fderiv ℝ (fderiv ℝ g) θ v w) i := by
  let L : EuclideanSpace ℝ (Fin c) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin c ↦ ℝ) i
  have h1 : ∀ᶠ x in 𝓝 θ, DifferentiableAt ℝ g x :=
    ((hg.of_le (by norm_num)).eventually (by norm_num)).mono fun _ hx ↦
      hx.differentiableAt one_ne_zero
  have hev : fderiv ℝ (fun θ' ↦ g θ' i) =ᶠ[𝓝 θ] fun θ' ↦ L ∘L fderiv ℝ g θ' := by
    filter_upwards [h1] with x hx
    exact (L.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  have hcomp : HasFDerivAt (fun θ' ↦ L ∘L fderiv ℝ g θ')
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin c)) ℝ L).comp (fderiv ℝ (fderiv ℝ g) θ)) θ :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin c)) ℝ L).hasFDerivAt.comp θ (hg.hasFDerivAt_fderiv le_rfl)
  rw [(hcomp.congr_of_eventuallyEq hev).fderiv]
  rfl

/-- Second-order chain rule for the Hessian matrix of a composition $\varphi \circ g$. -/
theorem hessianMatrix_comp_eq {d c : ℕ} {φ : EuclideanSpace ℝ (Fin c) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin c)} {θ : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 2 φ (g θ)) (hg : ContDiffAt ℝ 2 g θ) :
    hessianMatrix (fun θ' ↦ φ (g θ')) θ =
      (euclideanJacobian g θ)ᵀ * hessianMatrix φ (g θ) * euclideanJacobian g θ +
        ∑ i : Fin c,
          fderiv ℝ φ (g θ) (EuclideanSpace.single i 1) •
            hessianMatrix (fun θ' ↦ g θ' i) θ := by
  ext a b
  rw [hessianMatrix_eq_sndFDeriv]
  change fderiv ℝ (fderiv ℝ (φ ∘ g)) θ (EuclideanSpace.single b 1)
      (EuclideanSpace.single a 1) = _
  rw [TauCeti.fderiv_fderiv_comp_apply hφ hg]
  have hb : fderiv ℝ g θ (EuclideanSpace.single b 1) =
      ∑ j : Fin c, euclideanJacobian g θ j b • EuclideanSpace.single j (1 : ℝ) := by
    simpa [euclideanJacobian_apply] using
      euclideanSpace_eq_sum_single (fderiv ℝ g θ (EuclideanSpace.single b 1))
  have ha : fderiv ℝ g θ (EuclideanSpace.single a 1) =
      ∑ i : Fin c, euclideanJacobian g θ i a • EuclideanSpace.single i (1 : ℝ) := by
    simpa [euclideanJacobian_apply] using
      euclideanSpace_eq_sum_single (fderiv ℝ g θ (EuclideanSpace.single a 1))
  have hterm1 :
      fderiv ℝ (fderiv ℝ φ) (g θ) (fderiv ℝ g θ (EuclideanSpace.single b 1))
        (fderiv ℝ g θ (EuclideanSpace.single a 1)) =
        ((euclideanJacobian g θ)ᵀ * hessianMatrix φ (g θ) * euclideanJacobian g θ) a b := by
    conv_lhs => rw [hb, ha]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, ← hessianMatrix_eq_sndFDeriv]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hterm2 :
      fderiv ℝ φ (g θ) (fderiv ℝ (fderiv ℝ g) θ (EuclideanSpace.single b 1)
        (EuclideanSpace.single a 1)) =
        (∑ i : Fin c,
          fderiv ℝ φ (g θ) (EuclideanSpace.single i 1) •
            hessianMatrix (fun θ' ↦ g θ' i) θ) a b := by
    have hexp := euclideanSpace_eq_sum_single
      (fderiv ℝ (fderiv ℝ g) θ (EuclideanSpace.single b 1) (EuclideanSpace.single a 1))
    conv_lhs => rw [hexp]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply,
      hessianMatrix_eq_sndFDeriv, sndFDeriv_proj_comp hg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [Matrix.add_apply, hterm1, hterm2]

/-- Hessian decomposition of the empirical MLE loss into its Gauss--Newton curvature matrix and
second-order model-Hessian terms. -/
theorem hessianMatrix_mleLoss_eq {X Y : Type*} {d c m : ℕ}
    (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin d))
    (hr : ∀ k : Fin m,
      ContDiffAt ℝ 2 (fun z ↦ -Real.log (r z (dataset k).2)) (f θ (dataset k).1))
    (hf : ∀ k : Fin m, ContDiffAt ℝ 2 (fun θ' ↦ f θ' (dataset k).1) θ) :
    hessianMatrix (mleLoss r f dataset) θ =
      (m : ℝ)⁻¹ • ∑ k : Fin m,
        ((euclideanJacobian (fun θ' ↦ f θ' (dataset k).1) θ)ᵀ *
          hessianMatrix (fun z ↦ -Real.log (r z (dataset k).2)) (f θ (dataset k).1) *
          euclideanJacobian (fun θ' ↦ f θ' (dataset k).1) θ +
          ∑ i : Fin c,
            fderiv ℝ (fun z ↦ -Real.log (r z (dataset k).2)) (f θ (dataset k).1)
              (EuclideanSpace.single i 1) •
              hessianMatrix (fun θ' ↦ f θ' (dataset k).1 i) θ) := by
  have hcomp : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      ContDiffAt ℝ 2 (fun θ' ↦ sampleNllLoss r f θ' (dataset k).1 (dataset k).2) θ := by
    intro k _
    change ContDiffAt ℝ 2
      ((fun z ↦ -Real.log (r z (dataset k).2)) ∘ fun θ' ↦ f θ' (dataset k).1) θ
    exact (hr k).comp θ (hf k)
  have hsum :
      ContDiffAt ℝ 2 (fun θ' ↦ ∑ k : Fin m, sampleNllLoss r f θ' (dataset k).1 (dataset k).2) θ :=
    ContDiffAt.sum hcomp
  rw [show mleLoss r f dataset =
      fun θ' ↦ (m : ℝ)⁻¹ * ∑ k : Fin m, sampleNllLoss r f θ' (dataset k).1 (dataset k).2 from rfl]
  rw [hessianMatrix_smul (m : ℝ)⁻¹ hsum, hessianMatrix_sum Finset.univ hcomp]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ hessianMatrix_comp_eq (hr k) (hf k)

/-- Generalized Gauss--Newton (GGN) matrix associated with conditional model `r`, logit map `f`,
dataset `dataset`, and parameter `θ`. -/
noncomputable def ggnMatrix {X Y : Type*} {d c m : ℕ} (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (m : ℝ)⁻¹ • ∑ k : Fin m,
    (euclideanJacobian (fun θ' ↦ f θ' (dataset k).1) θ)ᵀ *
      hessianMatrix (fun z ↦ -Real.log (r z (dataset k).2)) (f θ (dataset k).1) *
      euclideanJacobian (fun θ' ↦ f θ' (dataset k).1) θ

/-- Definitional unfolding of `ggnMatrix`. -/
theorem ggnMatrix_def {X Y : Type*} {d c m : ℕ} (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin d)) :
    ggnMatrix r f dataset θ =
      (m : ℝ)⁻¹ • ∑ k : Fin m,
        (euclideanJacobian (fun θ' ↦ f θ' (dataset k).1) θ)ᵀ *
          hessianMatrix (fun z ↦ -Real.log (r z (dataset k).2)) (f θ (dataset k).1) *
          euclideanJacobian (fun θ' ↦ f θ' (dataset k).1) θ :=
  rfl

/-- Evaluation lemma for `ggnMatrix`. -/
@[simp, grind =]
theorem ggnMatrix_apply {X Y : Type*} {d c m : ℕ} (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin d)) :
    ggnMatrix r f dataset θ =
      (m : ℝ)⁻¹ • ∑ k : Fin m,
        (euclideanJacobian (fun θ' ↦ f θ' (dataset k).1) θ)ᵀ *
          hessianMatrix (fun z ↦ -Real.log (r z (dataset k).2)) (f θ (dataset k).1) *
          euclideanJacobian (fun θ' ↦ f θ' (dataset k).1) θ :=
  rfl

/-- Difference between the exact MLE Hessian and the GGN matrix under $C^2$ regularity. -/
theorem hessianMatrix_mleLoss_eq_ggnMatrix_add {X Y : Type*} {d c m : ℕ}
    (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin d))
    (hr : ∀ k : Fin m,
      ContDiffAt ℝ 2 (fun z ↦ -Real.log (r z (dataset k).2)) (f θ (dataset k).1))
    (hf : ∀ k : Fin m, ContDiffAt ℝ 2 (fun θ' ↦ f θ' (dataset k).1) θ) :
    hessianMatrix (mleLoss r f dataset) θ =
      ggnMatrix r f dataset θ +
        (m : ℝ)⁻¹ • ∑ k : Fin m, ∑ i : Fin c,
          fderiv ℝ (fun z ↦ -Real.log (r z (dataset k).2)) (f θ (dataset k).1)
            (EuclideanSpace.single i 1) •
            hessianMatrix (fun θ' ↦ f θ' (dataset k).1 i) θ := by
  rw [hessianMatrix_mleLoss_eq r f dataset θ hr hf, Finset.sum_add_distrib, smul_add, ggnMatrix_def]

/-- The GGN matrix is real symmetric whenever the outer-loss Hessians with respect to logits are
real symmetric (in particular, when the outer negative log-likelihoods are $C^2$). -/
theorem ggnMatrix_isHermitian {X Y : Type*} {d c m : ℕ}
    (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin d))
    (hr : ∀ k : Fin m,
      ContDiffAt ℝ 2 (fun z ↦ -Real.log (r z (dataset k).2)) (f θ (dataset k).1)) :
    (ggnMatrix r f dataset θ).IsHermitian := by
  rw [ggnMatrix_def, Matrix.IsHermitian]
  ext a b
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hH : (hessianMatrix (fun z ↦ -Real.log (r z (dataset k).2))
      (f θ (dataset k).1))ᵀ =
      hessianMatrix (fun z ↦ -Real.log (r z (dataset k).2)) (f θ (dataset k).1) := by
    simpa using (hessianMatrix_isHermitian (hr k)).eq
  have hsym :
      ((euclideanJacobian (fun θ' ↦ f θ' (dataset k).1) θ)ᵀ *
        hessianMatrix (fun z ↦ -Real.log (r z (dataset k).2)) (f θ (dataset k).1) *
        euclideanJacobian (fun θ' ↦ f θ' (dataset k).1) θ)ᵀ =
      (euclideanJacobian (fun θ' ↦ f θ' (dataset k).1) θ)ᵀ *
        hessianMatrix (fun z ↦ -Real.log (r z (dataset k).2)) (f θ (dataset k).1) *
        euclideanJacobian (fun θ' ↦ f θ' (dataset k).1) θ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH,
      Matrix.mul_assoc]
  exact congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M a b) hsym

/-- The GGN matrix is positive semidefinite whenever each outer negative log-likelihood Hessian
with respect to logits is positive semidefinite. -/
theorem ggnMatrix_posSemidef {X Y : Type*} {d c m : ℕ}
    (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin d))
    (hpsd : ∀ k : Fin m,
      (hessianMatrix (fun z ↦ -Real.log (r z (dataset k).2))
        (f θ (dataset k).1)).PosSemidef) :
    (ggnMatrix r f dataset θ).PosSemidef := by
  rw [ggnMatrix_def]
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (Nat.cast_nonneg m))
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  have hconj := (hpsd k).conjTranspose_mul_mul_same
    (euclideanJacobian (fun θ' ↦ f θ' (dataset k).1) θ)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hconj

/-! ### Exponential family, Fisher information matrix, and softmax instantiation -/

/-- Log-partition function $A(z) = \log \sum_y h(y) \exp\langle z, T(y)\rangle$ for an
exponential family with base measure `h` and sufficient statistic `T`. -/
noncomputable def expLogPartition {Y : Type*} [Fintype Y] {c : ℕ}
    (h : Y → ℝ) (T : Y → EuclideanSpace ℝ (Fin c)) (z : EuclideanSpace ℝ (Fin c)) : ℝ :=
  Real.log (∑ y : Y, h y * Real.exp ⟪z, T y⟫_ℝ)

/-- Definitional unfolding of `expLogPartition`. -/
theorem expLogPartition_def {Y : Type*} [Fintype Y] {c : ℕ}
    (h : Y → ℝ) (T : Y → EuclideanSpace ℝ (Fin c)) (z : EuclideanSpace ℝ (Fin c)) :
    expLogPartition h T z = Real.log (∑ y : Y, h y * Real.exp ⟪z, T y⟫_ℝ) :=
  rfl

/-- Evaluation lemma for `expLogPartition`. -/
@[simp, grind =]
theorem expLogPartition_apply {Y : Type*} [Fintype Y] {c : ℕ}
    (h : Y → ℝ) (T : Y → EuclideanSpace ℝ (Fin c)) (z : EuclideanSpace ℝ (Fin c)) :
    expLogPartition h T z = Real.log (∑ y : Y, h y * Real.exp ⟪z, T y⟫_ℝ) :=
  rfl

/-- Exponential family conditional density
$r(y \mid z) = h(y) \exp\langle z, T(y)\rangle / \sum_{y'} h(y') \exp\langle z, T(y')\rangle$. -/
noncomputable def expFamilyProb {Y : Type*} [Fintype Y] {c : ℕ}
    (h : Y → ℝ) (T : Y → EuclideanSpace ℝ (Fin c))
    (z : EuclideanSpace ℝ (Fin c)) (y : Y) : ℝ :=
  h y * Real.exp ⟪z, T y⟫_ℝ / ∑ y' : Y, h y' * Real.exp ⟪z, T y'⟫_ℝ

/-- Definitional unfolding of `expFamilyProb`. -/
theorem expFamilyProb_def {Y : Type*} [Fintype Y] {c : ℕ} (h : Y → ℝ)
    (T : Y → EuclideanSpace ℝ (Fin c)) (z : EuclideanSpace ℝ (Fin c)) (y : Y) :
    expFamilyProb h T z y =
      h y * Real.exp ⟪z, T y⟫_ℝ / ∑ y' : Y, h y' * Real.exp ⟪z, T y'⟫_ℝ := rfl

/-- Evaluation lemma for `expFamilyProb`. -/
@[simp, grind =]
theorem expFamilyProb_apply {Y : Type*} [Fintype Y] {c : ℕ} (h : Y → ℝ)
    (T : Y → EuclideanSpace ℝ (Fin c)) (z : EuclideanSpace ℝ (Fin c)) (y : Y) :
    expFamilyProb h T z y =
      h y * Real.exp ⟪z, T y⟫_ℝ / ∑ y' : Y, h y' * Real.exp ⟪z, T y'⟫_ℝ := rfl

private lemma expPartition_pos {Y : Type*} [Fintype Y] [Nonempty Y] {c : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (z : EuclideanSpace ℝ (Fin c)) :
    0 < ∑ y : Y, h y * Real.exp ⟪z, T y⟫_ℝ :=
  Finset.sum_pos (fun y _ ↦ mul_pos (hh y) (Real.exp_pos _)) Finset.univ_nonempty

/-- Every exponential family probability is strictly positive when `h` is strictly positive. -/
theorem expFamilyProb_pos {Y : Type*} [Fintype Y] [Nonempty Y] {c : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (z : EuclideanSpace ℝ (Fin c)) (y : Y) :
    0 < expFamilyProb h T z y :=
  div_pos (mul_pos (hh y) (Real.exp_pos _)) (expPartition_pos hh T z)

/-- The exponential family probabilities sum to `1` over a finite nonempty output alphabet. -/
theorem sum_expFamilyProb_eq_one {Y : Type*} [Fintype Y] [Nonempty Y] {c : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (z : EuclideanSpace ℝ (Fin c)) :
    ∑ y : Y, expFamilyProb h T z y = 1 := by
  simp only [expFamilyProb_apply, ← Finset.sum_div]
  exact div_self (expPartition_pos hh T z).ne'

/-- Natural exponential-family form $r(y \mid z) = h(y) \exp(\langle z, T(y)\rangle - A(z))$. -/
theorem expFamilyProb_eq_mul_exp_sub {Y : Type*} [Fintype Y] [Nonempty Y] {c : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (z : EuclideanSpace ℝ (Fin c)) (y : Y) :
    expFamilyProb h T z y = h y * Real.exp (⟪z, T y⟫_ℝ - expLogPartition h T z) := by
  have hZ : 0 < ∑ y' : Y, h y' * Real.exp ⟪z, T y'⟫_ℝ := expPartition_pos hh T z
  rw [Real.exp_sub, expLogPartition_apply, Real.exp_log hZ, expFamilyProb_apply]
  ring

/-- Log-probability identity $\log r(y \mid z) = \log h(y) + \langle z, T(y)\rangle - A(z)$. -/
theorem log_expFamilyProb_eq {Y : Type*} [Fintype Y] [Nonempty Y] {c : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (z : EuclideanSpace ℝ (Fin c)) (y : Y) :
    Real.log (expFamilyProb h T z y) =
      Real.log (h y) + ⟪z, T y⟫_ℝ - expLogPartition h T z := by
  rw [expFamilyProb_eq_mul_exp_sub hh T z y, Real.log_mul (hh y).ne' (Real.exp_ne_zero _),
    Real.log_exp]
  ring

private lemma hasFDerivAt_inner_right_const {n : ℕ} (v z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, v⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v) z := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, v⟫_ℝ) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v) :=
    funext fun x ↦ by simp [real_inner_comm]
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v).hasFDerivAt

private lemma contDiff_inner_right_const {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, v⟫_ℝ) := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, v⟫_ℝ) =
      ⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v) :=
    funext fun x ↦ by simp [real_inner_comm]
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v).contDiff

private lemma contDiff_expPartition {Y : Type*} [Fintype Y] {c : ℕ}
    (h : Y → ℝ) (T : Y → EuclideanSpace ℝ (Fin c)) :
    ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin c) ↦ ∑ y : Y, h y * Real.exp ⟪z, T y⟫_ℝ) :=
  ContDiff.sum fun y _ ↦
    contDiff_const.mul (ContDiff.exp (contDiff_inner_right_const (T y)))

/-- Smoothness ($C^\infty$) of the log-partition function `expLogPartition`. -/
theorem contDiff_expLogPartition {Y : Type*} [Fintype Y] [Nonempty Y] {c : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c)) :
    ContDiff ℝ ⊤ (expLogPartition h T) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hZ : (∑ y : Y, h y * Real.exp ⟪z, T y⟫_ℝ) ≠ 0 := (expPartition_pos hh T z).ne'
  exact (Real.contDiffAt_log.mpr hZ).comp z (contDiff_expPartition h T).contDiffAt

/-- Smoothness ($C^\infty$) of the negative log-likelihood $-\log r(y \mid \cdot)$ for an
exponential family. -/
theorem contDiff_neg_log_expFamilyProb {Y : Type*} [Fintype Y] [Nonempty Y] {c : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c)) (y : Y) :
    ContDiff ℝ ⊤ (fun z ↦ -Real.log (expFamilyProb h T z y)) := by
  have hfun : (fun z ↦ -Real.log (expFamilyProb h T z y)) =
      fun z ↦ expLogPartition h T z - (Real.log (h y) + ⟪z, T y⟫_ℝ) := by
    funext z
    rw [log_expFamilyProb_eq hh T z y]
    ring
  rw [hfun]
  exact (contDiff_expLogPartition hh T).sub (contDiff_const.add (contDiff_inner_right_const (T y)))

/-- Gradient of the log-partition function equals the expected sufficient statistic
$\nabla A(z) = \sum_y r(y \mid z) T(y)$. -/
theorem hasGradientAt_expLogPartition {Y : Type*} [Fintype Y] [Nonempty Y] {c : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (z : EuclideanSpace ℝ (Fin c)) :
    HasGradientAt (expLogPartition h T) (∑ y : Y, expFamilyProb h T z y • T y) z := by
  let Z : EuclideanSpace ℝ (Fin c) → ℝ := fun z' ↦ ∑ y : Y, h y * Real.exp ⟪z', T y⟫_ℝ
  have hZpos : 0 < Z z := expPartition_pos hh T z
  have hterm : ∀ y : Y,
      HasFDerivAt (fun z' ↦ h y * Real.exp ⟪z', T y⟫_ℝ)
        ((h y * Real.exp ⟪z, T y⟫_ℝ) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c)) (T y)) z := by
    intro y
    simpa [smul_smul, mul_comm] using ((hasFDerivAt_inner_right_const (T y) z).exp).const_mul (h y)
  have hZ : HasFDerivAt Z
      (∑ y : Y, (h y * Real.exp ⟪z, T y⟫_ℝ) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c)) (T y)) z :=
    HasFDerivAt.fun_sum fun y _ ↦ hterm y
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hZ.log hZpos.ne').congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, map_sum, map_smul, expFamilyProb_apply, Z]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Formula for the gradient of `expLogPartition`. -/
theorem gradient_expLogPartition {Y : Type*} [Fintype Y] [Nonempty Y] {c : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (z : EuclideanSpace ℝ (Fin c)) :
    ∇ (expLogPartition h T) z = ∑ y : Y, expFamilyProb h T z y • T y :=
  (hasGradientAt_expLogPartition hh T z).gradient

/-- Gradient of the log-probability $\nabla_z \log r(y \mid z) = T(y) - \mathbb{E}[T]$. -/
theorem hasGradientAt_log_expFamilyProb {Y : Type*} [Fintype Y] [Nonempty Y] {c : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (z : EuclideanSpace ℝ (Fin c)) (y : Y) :
    HasGradientAt (fun z' ↦ Real.log (expFamilyProb h T z' y))
      (T y - ∑ y' : Y, expFamilyProb h T z y' • T y') z := by
  have hfun : (fun z' ↦ Real.log (expFamilyProb h T z' y)) =
      fun z' ↦ Real.log (h y) + ⟪z', T y⟫_ℝ - expLogPartition h T z' :=
    funext fun z' ↦ log_expFamilyProb_eq hh T z' y
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun z' ↦ Real.log (h y) + ⟪z', T y⟫_ℝ)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c)) (T y)) z := by
    simpa using (hasFDerivAt_inner_right_const (T y) z).const_add (Real.log (h y))
  convert hlin.sub (hasGradientAt_expLogPartition hh T z).hasFDerivAt using 1
  simp [map_sub]

/-- Formula for the gradient of `fun z' ↦ Real.log (expFamilyProb h T z' y)`. -/
theorem gradient_log_expFamilyProb {Y : Type*} [Fintype Y] [Nonempty Y] {c : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (z : EuclideanSpace ℝ (Fin c)) (y : Y) :
    ∇ (fun z' ↦ Real.log (expFamilyProb h T z' y)) z =
      T y - ∑ y' : Y, expFamilyProb h T z y' • T y' :=
  (hasGradientAt_log_expFamilyProb hh T z y).gradient

/-- The expected score vanishes: $\sum_y r(y \mid z) \nabla_z \log r(y \mid z) = 0$. -/
theorem sum_expFamilyProb_smul_gradient_log_eq_zero {Y : Type*} [Fintype Y] [Nonempty Y] {c : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (z : EuclideanSpace ℝ (Fin c)) :
    ∑ y : Y, expFamilyProb h T z y •
      ∇ (fun z' ↦ Real.log (expFamilyProb h T z' y)) z = 0 := by
  simp only [gradient_log_expFamilyProb hh T z, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, sum_expFamilyProb_eq_one hh T z, one_smul, sub_self]

/-- The Hessian of $-\log r(y \mid z)$ equals the Hessian of the log-partition function $A(z)$,
and hence does not depend on the target label `y`. -/
theorem hessianMatrix_neg_log_expFamilyProb {Y : Type*} [Fintype Y] [Nonempty Y] {c : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (z : EuclideanSpace ℝ (Fin c)) (y : Y) :
    hessianMatrix (fun z' ↦ -Real.log (expFamilyProb h T z' y)) z =
      hessianMatrix (expLogPartition h T) z := by
  have hfun : (fun z' ↦ -Real.log (expFamilyProb h T z' y)) =
      fun z' ↦ (-Real.log (h y)) + (expLogPartition h T z' +
        (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c)) (T y))) z') := by
    funext z'
    rw [log_expFamilyProb_eq hh T z' y]
    simp only [neg_apply, toDual_apply_apply, real_inner_comm]
    ring
  rw [hfun, hessianMatrix_const_add,
    hessianMatrix_add_continuousLinearMap _ z
      ((contDiff_expLogPartition hh T).contDiffAt.of_le (by simp))]

/-- Outer-loss Hessian identity for exponential families: the Hessian of $-\log r(y \mid z)$
equals the score covariance $\sum_{\hat{y}} r(\hat{y} \mid z)
(\nabla_z \log r(\hat{y} \mid z)) (\nabla_z \log r(\hat{y} \mid z))^\top$. -/
theorem hessianMatrix_neg_log_expFamilyProb_eq_cov {Y : Type*} [Fintype Y] [Nonempty Y] {c : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (z : EuclideanSpace ℝ (Fin c)) (y : Y) :
    hessianMatrix (fun z' ↦ -Real.log (expFamilyProb h T z' y)) z =
      ∑ yhat : Y, expFamilyProb h T z yhat •
        Matrix.vecMulVec
          (∇ (fun z' ↦ Real.log (expFamilyProb h T z' yhat)) z).ofLp
          (∇ (fun z' ↦ Real.log (expFamilyProb h T z' yhat)) z).ofLp := by
  rw [hessianMatrix_neg_log_expFamilyProb hh T z y]
  let g : Y → EuclideanSpace ℝ (Fin c) :=
    fun yhat ↦ ∇ (fun z' ↦ Real.log (expFamilyProb h T z' yhat)) z
  have hprob : ∀ yhat : Y,
      HasFDerivAt (fun z' ↦ expFamilyProb h T z' yhat)
        (expFamilyProb h T z yhat •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c)) (g yhat)) z := by
    intro yhat
    have hlog : HasFDerivAt (fun z' ↦ Real.log (expFamilyProb h T z' yhat))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c)) (g yhat)) z := by
      rw [show g yhat = T yhat - ∑ y' : Y, expFamilyProb h T z y' • T y' from
        gradient_log_expFamilyProb hh T z yhat]
      exact (hasGradientAt_log_expFamilyProb hh T z yhat).hasFDerivAt
    have hfun : (fun z' ↦ expFamilyProb h T z' yhat) =
        fun z' ↦ Real.exp (Real.log (expFamilyProb h T z' yhat)) :=
      funext fun z' ↦ (Real.exp_log (expFamilyProb_pos hh T z' yhat)).symm
    rw [hfun]
    simpa only [Real.exp_log (expFamilyProb_pos hh T z yhat)] using hlog.exp
  have hgradA : ∇ (expLogPartition h T) =
      fun z' ↦ ∑ yhat : Y, expFamilyProb h T z' yhat • T yhat :=
    funext fun z' ↦ gradient_expLogPartition hh T z'
  have hfderiv : fderiv ℝ (∇ (expLogPartition h T)) z =
      ∑ yhat : Y,
        (expFamilyProb h T z yhat •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c)) (g yhat)).smulRight (T yhat) := by
    have hHessA : HasFDerivAt (∇ (expLogPartition h T))
        (∑ yhat : Y,
          (expFamilyProb h T z yhat •
            InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c)) (g yhat)).smulRight (T yhat))
        z := by
      rw [hgradA]
      exact HasFDerivAt.fun_sum fun yhat _ ↦ (hprob yhat).smul_const (T yhat)
    exact hHessA.fderiv
  have hzero_j : ∀ j : Fin c, ∑ yhat : Y, expFamilyProb h T z yhat * g yhat j = 0 := by
    intro j
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin c) ↦ v j)
      (sum_expFamilyProb_smul_gradient_log_eq_zero hh T z)
    simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, g] using h0
  ext i j
  rw [hessianMatrix_apply, ← TauCeti.fderiv_gradient, hfderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, toDual_apply_apply, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
  have hT_i : ∀ yhat : Y,
      T yhat i = g yhat i + (∑ y' : Y, expFamilyProb h T z y' • T y') i := by
    intro yhat
    have hg_def : g yhat = T yhat - ∑ y' : Y, expFamilyProb h T z y' • T y' :=
      gradient_log_expFamilyProb hh T z yhat
    have hgi := congrArg (fun v : EuclideanSpace ℝ (Fin c) ↦ v i) hg_def
    rw [PiLp.sub_apply] at hgi
    linarith
  have hinner_g : ∀ yhat : Y, ⟪g yhat, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = g yhat j := by
    intro yhat
    simp [EuclideanSpace.inner_single_right]
  simp_rw [hinner_g, hT_i]
  calc
    ∑ yhat : Y, (expFamilyProb h T z yhat * g yhat j) *
        (g yhat i + (∑ y' : Y, expFamilyProb h T z y' • T y') i)
      = (∑ yhat : Y, expFamilyProb h T z yhat * (g yhat i * g yhat j)) +
          (∑ y' : Y, expFamilyProb h T z y' • T y') i *
            (∑ yhat : Y, expFamilyProb h T z yhat * g yhat j) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun yhat _ ↦ ?_
          ring
    _ = ∑ yhat : Y, expFamilyProb h T z yhat * (g yhat i * g yhat j) := by
          rw [hzero_j j, mul_zero, add_zero]

/-- The Hessian of the exponential-family log-partition function is positive semidefinite. -/
theorem hessianMatrix_expLogPartition_posSemidef {Y : Type*} [Fintype Y] [Nonempty Y] {c : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (z : EuclideanSpace ℝ (Fin c)) :
    (hessianMatrix (expLogPartition h T) z).PosSemidef := by
  let y0 : Y := Classical.arbitrary Y
  rw [← hessianMatrix_neg_log_expFamilyProb hh T z y0,
    hessianMatrix_neg_log_expFamilyProb_eq_cov hh T z y0]
  refine Matrix.posSemidef_sum Finset.univ fun yhat _ ↦ ?_
  refine Matrix.PosSemidef.smul ?_ (expFamilyProb_pos hh T z yhat).le
  simpa using Matrix.posSemidef_vecMulVec_self_star
    (∇ (fun z' ↦ Real.log (expFamilyProb h T z' yhat)) z).ofLp

/-- The Hessian of $-\log r(y \mid z)$ for an exponential family is positive semidefinite. -/
theorem hessianMatrix_neg_log_expFamilyProb_posSemidef {Y : Type*} [Fintype Y] [Nonempty Y]
    {c : ℕ} {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (z : EuclideanSpace ℝ (Fin c)) (y : Y) :
    (hessianMatrix (fun z' ↦ -Real.log (expFamilyProb h T z' y)) z).PosSemidef := by
  rw [hessianMatrix_neg_log_expFamilyProb hh T z y]
  exact hessianMatrix_expLogPartition_posSemidef hh T z

/-- The GGN matrix for any exponential-family output model is positive semidefinite. -/
theorem ggnMatrix_expFamily_posSemidef {X Y : Type*} [Fintype Y] [Nonempty Y] {d c m : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin d)) :
    (ggnMatrix (expFamilyProb h T) f dataset θ).PosSemidef :=
  ggnMatrix_posSemidef (expFamilyProb h T) f dataset θ fun k ↦
    hessianMatrix_neg_log_expFamilyProb_posSemidef hh T (f θ (dataset k).1) (dataset k).2

/-- Empirical Fisher information matrix
$F(\theta) = \frac{1}{|\mathcal{D}|} \sum_{(x,\cdot)\in\mathcal{D}} \sum_{\hat{y}}
p_\theta(\hat{y} \mid x) \nabla_\theta \log p_\theta(\hat{y} \mid x)
\nabla_\theta \log p_\theta(\hat{y} \mid x)^\top$. -/
noncomputable def fisherMatrix {X Y : Type*} [Fintype Y] {d c m : ℕ}
    (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (m : ℝ)⁻¹ • ∑ k : Fin m, ∑ yhat : Y,
    probModel r f θ (dataset k).1 yhat •
      Matrix.vecMulVec
        (∇ (fun θ' ↦ Real.log (probModel r f θ' (dataset k).1 yhat)) θ).ofLp
        (∇ (fun θ' ↦ Real.log (probModel r f θ' (dataset k).1 yhat)) θ).ofLp

/-- Definitional unfolding of `fisherMatrix`. -/
theorem fisherMatrix_def {X Y : Type*} [Fintype Y] {d c m : ℕ}
    (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin d)) :
    fisherMatrix r f dataset θ =
      (m : ℝ)⁻¹ • ∑ k : Fin m, ∑ yhat : Y,
        probModel r f θ (dataset k).1 yhat •
          Matrix.vecMulVec
            (∇ (fun θ' ↦ Real.log (probModel r f θ' (dataset k).1 yhat)) θ).ofLp
            (∇ (fun θ' ↦ Real.log (probModel r f θ' (dataset k).1 yhat)) θ).ofLp :=
  rfl

/-- Evaluation lemma for `fisherMatrix`. -/
@[simp, grind =]
theorem fisherMatrix_apply {X Y : Type*} [Fintype Y] {d c m : ℕ}
    (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin d)) :
    fisherMatrix r f dataset θ =
      (m : ℝ)⁻¹ • ∑ k : Fin m, ∑ yhat : Y,
        r (f θ (dataset k).1) yhat •
          Matrix.vecMulVec
            (∇ (fun θ' ↦ Real.log (r (f θ' (dataset k).1) yhat)) θ).ofLp
            (∇ (fun θ' ↦ Real.log (r (f θ' (dataset k).1) yhat)) θ).ofLp :=
  rfl

/-- Parameter-space score chain rule:
$\nabla_\theta \log p_\theta(\hat{y} \mid x) = J_f(\theta; x)^\top \nabla_z \log r(\hat{y} \mid z)$
for a general differentiable outer log-likelihood and differentiable model map `f`. -/
theorem gradient_log_probModel_eq_transpose_mulVec {X Y : Type*} {d c : ℕ}
    (r : EuclideanSpace ℝ (Fin c) → Y → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (θ : EuclideanSpace ℝ (Fin d)) (x : X) (y : Y)
    (hr : DifferentiableAt ℝ (fun z ↦ Real.log (r z y)) (f θ x))
    (hf : DifferentiableAt ℝ (fun θ' ↦ f θ' x) θ) :
    (∇ (fun θ' ↦ Real.log (probModel r f θ' x y)) θ).ofLp =
      (euclideanJacobian (fun θ' ↦ f θ' x) θ)ᵀ *ᵥ
        (∇ (fun z ↦ Real.log (r z y)) (f θ x)).ofLp := by
  ext a
  change (∇ (fun θ' ↦ Real.log (r (f θ' x) y)) θ) a = _
  have hcomp : HasFDerivAt (fun θ' ↦ Real.log (r (f θ' x) y))
      ((fderiv ℝ (fun z ↦ Real.log (r z y)) (f θ x)).comp
        (fderiv ℝ (fun θ' ↦ f θ' x) θ)) θ := by
    change HasFDerivAt ((fun z ↦ Real.log (r z y)) ∘ fun θ' ↦ f θ' x) _ θ
    exact hr.hasFDerivAt.comp θ hf.hasFDerivAt
  have h1 : (∇ (fun θ' ↦ Real.log (r (f θ' x) y)) θ) a =
      fderiv ℝ (fun θ' ↦ Real.log (r (f θ' x) y)) θ (EuclideanSpace.single a 1) := by
    rw [← toDual_gradient, toDual_apply_apply, EuclideanSpace.inner_single_right]
    simp
  rw [h1, hcomp.fderiv, ContinuousLinearMap.comp_apply, ← toDual_gradient, toDual_apply_apply]
  have hJ : fderiv ℝ (fun θ' ↦ f θ' x) θ (EuclideanSpace.single a 1) =
      ∑ i : Fin c,
        euclideanJacobian (fun θ' ↦ f θ' x) θ i a • EuclideanSpace.single i (1 : ℝ) := by
    simpa [euclideanJacobian_apply] using
      euclideanSpace_eq_sum_single (fderiv ℝ (fun θ' ↦ f θ' x) θ (EuclideanSpace.single a 1))
  rw [hJ, inner_sum]
  simp only [real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul, conj_trivial,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]

/-- GGN--Fisher identity for exponential-family output models: when `f` is differentiable at `θ`
on each dataset input, the GGN matrix equals the Fisher information matrix. -/
theorem ggnMatrix_expFamily_eq_fisherMatrix {X Y : Type*} [Fintype Y] [Nonempty Y] {d c m : ℕ}
    {h : Y → ℝ} (hh : ∀ y : Y, 0 < h y) (T : Y → EuclideanSpace ℝ (Fin c))
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin d))
    (hf : ∀ k : Fin m, DifferentiableAt ℝ (fun θ' ↦ f θ' (dataset k).1) θ) :
    ggnMatrix (expFamilyProb h T) f dataset θ =
      fisherMatrix (expFamilyProb h T) f dataset θ := by
  rw [ggnMatrix_def, fisherMatrix_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let x := (dataset k).1
  let y := (dataset k).2
  let J := euclideanJacobian (fun θ' ↦ f θ' x) θ
  rw [hessianMatrix_neg_log_expFamilyProb_eq_cov hh T (f θ x) y,
    Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun yhat _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hr : DifferentiableAt ℝ (fun z ↦ Real.log (expFamilyProb h T z yhat)) (f θ x) :=
    (hasGradientAt_log_expFamilyProb hh T (f θ x) yhat).differentiableAt
  rw [gradient_log_probModel_eq_transpose_mulVec (expFamilyProb h T) f θ x yhat hr (hf k)]
  let g := (∇ (fun z ↦ Real.log (expFamilyProb h T z yhat)) (f θ x)).ofLp
  change Jᵀ * Matrix.vecMulVec g g * J = Matrix.vecMulVec (Jᵀ *ᵥ g) (Jᵀ *ᵥ g)
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  conv_lhs => rhs; rw [← Matrix.transpose_transpose J, Matrix.vecMul_transpose]

/-- Softmax categorical distribution $\mathrm{softmax}(z)_y = \exp(z_y) / \sum_{y'} \exp(z_{y'})$
over `Fin c`. -/
noncomputable def softmaxProb {c : ℕ} (z : EuclideanSpace ℝ (Fin c)) (y : Fin c) : ℝ :=
  Real.exp (z y) / ∑ y' : Fin c, Real.exp (z y')

/-- Definitional unfolding of `softmaxProb`. -/
theorem softmaxProb_def {c : ℕ} (z : EuclideanSpace ℝ (Fin c)) (y : Fin c) :
    softmaxProb z y = Real.exp (z y) / ∑ y' : Fin c, Real.exp (z y') :=
  rfl

/-- Evaluation lemma for `softmaxProb`. -/
@[simp, grind =]
theorem softmaxProb_apply {c : ℕ} (z : EuclideanSpace ℝ (Fin c)) (y : Fin c) :
    softmaxProb z y = Real.exp (z y) / ∑ y' : Fin c, Real.exp (z y') :=
  rfl

/-- Softmax is an exponential family with unit base measure `h = 1` and canonical basis
sufficient statistic `T y = EuclideanSpace.single y 1`. -/
theorem softmaxProb_eq_expFamilyProb {c : ℕ} (z : EuclideanSpace ℝ (Fin c)) (y : Fin c) :
    softmaxProb z y =
      expFamilyProb (fun _ : Fin c ↦ (1 : ℝ)) (fun y' ↦ EuclideanSpace.single y' 1) z y := by
  simp [softmaxProb_apply, expFamilyProb_apply, EuclideanSpace.inner_single_right]

/-- Every softmax probability is strictly positive when `c ≠ 0`. -/
theorem softmaxProb_pos {c : ℕ} [NeZero c] (z : EuclideanSpace ℝ (Fin c)) (y : Fin c) :
    0 < softmaxProb z y := by
  have _ : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp (NeZero.pos c)
  rw [softmaxProb_eq_expFamilyProb]
  exact expFamilyProb_pos (fun _ ↦ one_pos) (fun y' ↦ EuclideanSpace.single y' 1) z y

/-- Softmax probabilities sum to `1` when `c ≠ 0`. -/
theorem sum_softmaxProb_eq_one {c : ℕ} [NeZero c] (z : EuclideanSpace ℝ (Fin c)) :
    ∑ y : Fin c, softmaxProb z y = 1 := by
  have _ : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp (NeZero.pos c)
  simp_rw [softmaxProb_eq_expFamilyProb]
  exact sum_expFamilyProb_eq_one (fun _ ↦ one_pos) (fun y' ↦ EuclideanSpace.single y' 1) z

/-- Gradient of the log-softmax probability: $\nabla_z \log \mathrm{softmax}(z)_y = e_y - p$. -/
theorem gradient_log_softmaxProb {c : ℕ} [NeZero c] (z : EuclideanSpace ℝ (Fin c)) (y : Fin c) :
    ∇ (fun z' ↦ Real.log (softmaxProb z' y)) z =
      EuclideanSpace.single y 1 - WithLp.toLp 2 (softmaxProb z) := by
  have _ : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp (NeZero.pos c)
  have hfun : (fun z' ↦ Real.log (softmaxProb z' y)) =
      fun z' ↦ Real.log (expFamilyProb (fun _ : Fin c ↦ 1)
        (fun y' ↦ EuclideanSpace.single y' 1) z' y) :=
    funext fun z' ↦ congrArg Real.log (softmaxProb_eq_expFamilyProb z' y)
  rw [hfun, gradient_log_expFamilyProb (fun _ ↦ one_pos)
    (fun y' ↦ EuclideanSpace.single y' 1) z y]
  congr 1
  ext i
  simp [softmaxProb_apply, expFamilyProb_apply, Finset.sum_apply, Pi.single_apply,
    EuclideanSpace.inner_single_right]

/-- Explicit Hessian / Fisher covariance matrix of softmax cross-entropy:
$\nabla_z^2 (-\log \mathrm{softmax}(z)_y) = \mathrm{diag}(p) - p p^\top$. -/
theorem hessianMatrix_neg_log_softmaxProb {c : ℕ} [NeZero c]
    (z : EuclideanSpace ℝ (Fin c)) (y : Fin c) :
    hessianMatrix (fun z' ↦ -Real.log (softmaxProb z' y)) z =
      Matrix.diagonal (softmaxProb z) - Matrix.vecMulVec (softmaxProb z) (softmaxProb z) := by
  have _ : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp (NeZero.pos c)
  have hfun : (fun z' ↦ -Real.log (softmaxProb z' y)) =
      fun z' ↦ -Real.log (expFamilyProb (fun _ : Fin c ↦ 1)
        (fun y' ↦ EuclideanSpace.single y' 1) z' y) :=
    funext fun z' ↦ congrArg (fun t ↦ -Real.log t) (softmaxProb_eq_expFamilyProb z' y)
  rw [hfun, hessianMatrix_neg_log_expFamilyProb_eq_cov (fun _ ↦ one_pos)
    (fun y' ↦ EuclideanSpace.single y' 1) z y]
  have hgrad : ∀ yhat : Fin c,
      (∇ (fun z' ↦ Real.log (expFamilyProb (fun _ : Fin c ↦ 1)
        (fun y' ↦ EuclideanSpace.single y' 1) z' yhat)) z).ofLp =
      (EuclideanSpace.single yhat (1 : ℝ)).ofLp - softmaxProb z := by
    intro yhat
    have hfun' : (fun z' ↦ Real.log (softmaxProb z' yhat)) =
        fun z' ↦ Real.log (expFamilyProb (fun _ : Fin c ↦ 1)
          (fun y' ↦ EuclideanSpace.single y' 1) z' yhat) :=
      funext fun z' ↦ congrArg Real.log (softmaxProb_eq_expFamilyProb z' yhat)
    rw [← hfun', gradient_log_softmaxProb z yhat]
    rfl
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Matrix.sub_apply, Matrix.diagonal_apply]
  simp_rw [hgrad, ← softmaxProb_eq_expFamilyProb, Pi.sub_apply]
  have hsub : ∀ yhat : Fin c,
      softmaxProb z yhat * (((EuclideanSpace.single yhat (1 : ℝ)).ofLp i - softmaxProb z i) *
        ((EuclideanSpace.single yhat (1 : ℝ)).ofLp j - softmaxProb z j)) =
      (if yhat = i ∧ yhat = j then softmaxProb z yhat else 0) -
        (if yhat = i then softmaxProb z yhat * softmaxProb z j else 0) -
        (if yhat = j then softmaxProb z i * softmaxProb z yhat else 0) +
        softmaxProb z yhat * (softmaxProb z i * softmaxProb z j) := by
    intro yhat
    by_cases hi : i = yhat <;> by_cases hj : j = yhat
    · subst hi hj
      simp only [PiLp.single_apply, ↓reduceIte, and_self]
      ring
    · subst hi
      simp only [PiLp.single_apply, ↓reduceIte, hj, Ne.symm hj, and_false]
      ring
    · subst hj
      simp only [PiLp.single_apply, ↓reduceIte, hi, Ne.symm hi, false_and]
      ring
    · simp only [PiLp.single_apply, hi, hj, ↓reduceIte, Ne.symm hi, Ne.symm hj, false_and]
      ring
  simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_softmaxProb_eq_one z, one_mul]
  have h1 : (∑ yhat : Fin c, if yhat = i ∧ yhat = j then softmaxProb z yhat else 0) =
      if i = j then softmaxProb z i else 0 := by
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun yhat _ ↦ ?_
      split_ifs with h
      · exact (hij (h.1.symm.trans h.2)).elim
      · rfl
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1]
  ring

/-- The softmax outer-loss Hessian `Matrix.diagonal (softmaxProb z) - vecMulVec p p` is positive
semidefinite. -/
theorem hessianMatrix_neg_log_softmaxProb_posSemidef {c : ℕ} [NeZero c]
    (z : EuclideanSpace ℝ (Fin c)) (y : Fin c) :
    (hessianMatrix (fun z' ↦ -Real.log (softmaxProb z' y)) z).PosSemidef := by
  have _ : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp (NeZero.pos c)
  have hfun : (fun z' ↦ -Real.log (softmaxProb z' y)) =
      fun z' ↦ -Real.log (expFamilyProb (fun _ : Fin c ↦ 1)
        (fun y' ↦ EuclideanSpace.single y' 1) z' y) :=
    funext fun z' ↦ congrArg (fun t ↦ -Real.log t) (softmaxProb_eq_expFamilyProb z' y)
  rw [hfun]
  exact hessianMatrix_neg_log_expFamilyProb_posSemidef (fun _ ↦ one_pos)
    (fun y' ↦ EuclideanSpace.single y' 1) z y

/-- GGN--Fisher identity for softmax models. -/
theorem ggnMatrix_softmax_eq_fisherMatrix {X : Type*} {d c m : ℕ} [NeZero c]
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Fin c) (θ : EuclideanSpace ℝ (Fin d))
    (hf : ∀ k : Fin m, DifferentiableAt ℝ (fun θ' ↦ f θ' (dataset k).1) θ) :
    ggnMatrix softmaxProb f dataset θ = fisherMatrix softmaxProb f dataset θ := by
  have _ : Nonempty (Fin c) := Fin.pos_iff_nonempty.mp (NeZero.pos c)
  have hr : (softmaxProb : EuclideanSpace ℝ (Fin c) → Fin c → ℝ) =
      expFamilyProb (fun _ : Fin c ↦ 1) (fun y' ↦ EuclideanSpace.single y' 1) :=
    funext fun z ↦ funext fun y ↦ softmaxProb_eq_expFamilyProb z y
  rw [hr]
  exact ggnMatrix_expFamily_eq_fisherMatrix (fun _ ↦ one_pos)
    (fun y' ↦ EuclideanSpace.single y' 1) f dataset θ hf

/-- Positive semidefiniteness of the GGN matrix for softmax models. -/
theorem ggnMatrix_softmax_posSemidef {X : Type*} {d c m : ℕ} [NeZero c]
    (f : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin c))
    (dataset : Fin m → X × Fin c) (θ : EuclideanSpace ℝ (Fin d)) :
    (ggnMatrix softmaxProb f dataset θ).PosSemidef :=
  ggnMatrix_posSemidef softmaxProb f dataset θ fun k ↦
    hessianMatrix_neg_log_softmaxProb_posSemidef (f θ (dataset k).1) (dataset k).2

/-! ### Exponential moving average of outer products and mini-batch score -/

/-- Exponential moving average recursion $G_{t+1} = \alpha G_t + (1 - \alpha) v_t v_t^\top$
starting from initialization $G_0$. -/
noncomputable def emaGGN {d : ℕ} (α : ℝ) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → Fin d → ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => G₀
  | t + 1 => α • emaGGN α G₀ v t + (1 - α) • Matrix.vecMulVec (v t) (v t)

/-- Definitional unfolding of `emaGGN`. -/
theorem emaGGN_def {d : ℕ} (α : ℝ) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → Fin d → ℝ) (t : ℕ) :
    emaGGN α G₀ v t =
      match t with
      | 0 => G₀
      | k + 1 => α • emaGGN α G₀ v k + (1 - α) • Matrix.vecMulVec (v k) (v k) := by
  cases t <;> rfl

/-- Base step of `emaGGN`. -/
@[simp]
theorem emaGGN_zero {d : ℕ} (α : ℝ) (G₀ : Matrix (Fin d) (Fin d) ℝ) (v : ℕ → Fin d → ℝ) :
    emaGGN α G₀ v 0 = G₀ :=
  rfl

/-- Recursive step of `emaGGN`. -/
@[simp]
theorem emaGGN_succ {d : ℕ} (α : ℝ) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → Fin d → ℝ) (t : ℕ) :
    emaGGN α G₀ v (t + 1) =
      α • emaGGN α G₀ v t + (1 - α) • Matrix.vecMulVec (v t) (v t) :=
  rfl

/-- Closed-form unrolling of `emaGGN α G₀ v t`. -/
theorem emaGGN_closed_form {d : ℕ} (α : ℝ) (G₀ : Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → Fin d → ℝ) (t : ℕ) :
    emaGGN α G₀ v t =
      α ^ t • G₀ +
        (1 - α) • ∑ k ∈ Finset.range t, α ^ (t - 1 - k) • Matrix.vecMulVec (v k) (v k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [emaGGN_succ, ih, smul_add, smul_smul, pow_succ', smul_comm α (1 - α), Finset.sum_range_succ]
    have hsum :
        α • ∑ k ∈ Finset.range t, α ^ (t - 1 - k) • Matrix.vecMulVec (v k) (v k) =
          ∑ k ∈ Finset.range t, α ^ (t - k) • Matrix.vecMulVec (v k) (v k) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [smul_smul]
      have hk_lt : k < t := Finset.mem_range.mp hk
      rw [show t - k = (t - 1 - k) + 1 by omega, pow_succ']
    have hlast : t - t = 0 := Nat.sub_self t
    rw [hsum]
    simp only [Nat.add_one_sub_one, hlast, pow_zero, one_smul, smul_add, add_assoc]

/-- Integrability of the stochastic EMA matrix iterate `emaGGN` when each rank-1 outer product is
integrable on a finite measure space. -/
theorem integrable_emaGGN {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {d : ℕ} (α : ℝ) (G₀ : Matrix (Fin d) (Fin d) ℝ) (v : ℕ → Ω → Fin d → ℝ)
    (hv_int : ∀ k, Integrable (fun ω ↦ Matrix.vecMulVec (v k ω) (v k ω)) μ) (t : ℕ) :
    Integrable (fun ω ↦ emaGGN α G₀ (fun k ↦ v k ω) t) μ := by
  induction t with
  | zero =>
    simpa only [emaGGN_zero] using integrable_const G₀
  | succ t ih =>
    simpa only [emaGGN_succ, Pi.smul_apply] using (ih.smul α).fun_add ((hv_int t).smul (1 - α))

/-- Expectation identity for the stochastic EMA iterate:
$\mathbb{E}[G_t] = \alpha^t G_0 + (1 - \alpha^t) G$ when each rank-1 outer product has expectation
`G` under a probability measure. -/
theorem integral_emaGGN_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} (α : ℝ) (G₀ G : Matrix (Fin d) (Fin d) ℝ)
    (v : ℕ → Ω → Fin d → ℝ)
    (hv_int : ∀ k, Integrable (fun ω ↦ Matrix.vecMulVec (v k ω) (v k ω)) μ)
    (hv_exp : ∀ k, ∫ ω, Matrix.vecMulVec (v k ω) (v k ω) ∂μ = G) (t : ℕ) :
    ∫ ω, emaGGN α G₀ (fun k ↦ v k ω) t ∂μ = α ^ t • G₀ + (1 - α ^ t) • G := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : Integrable (fun ω ↦ α • emaGGN α G₀ (fun k ↦ v k ω) t) μ :=
      (integrable_emaGGN α G₀ v hv_int t).smul α
    have h2 : Integrable (fun ω ↦ (1 - α) • Matrix.vecMulVec (v t ω) (v t ω)) μ :=
      (hv_int t).smul (1 - α)
    simp only [emaGGN_succ]
    rw [integral_add h1 h2, integral_smul, integral_smul, ih, hv_exp t, smul_add, smul_smul,
      smul_smul, ← pow_succ', add_assoc, ← add_smul]
    congr 2
    ring

/-- Convergence in expectation of the stochastic EMA estimator: if $|\alpha| < 1$, then
$\mathbb{E}[G_t] \to G$ as $t \to \infty$. -/
theorem tendsto_integral_emaGGN {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {α : ℝ} (hα : |α| < 1)
    (G₀ G : Matrix (Fin d) (Fin d) ℝ) (v : ℕ → Ω → Fin d → ℝ)
    (hv_int : ∀ k, Integrable (fun ω ↦ Matrix.vecMulVec (v k ω) (v k ω)) μ)
    (hv_exp : ∀ k, ∫ ω, Matrix.vecMulVec (v k ω) (v k ω) ∂μ = G) :
    Tendsto (fun t ↦ ∫ ω, emaGGN α G₀ (fun k ↦ v k ω) t ∂μ) atTop (𝓝 G) := by
  have hfun : (fun t ↦ ∫ ω, emaGGN α G₀ (fun k ↦ v k ω) t ∂μ) =
      fun t ↦ α ^ t • G₀ + (1 - α ^ t) • G :=
    funext fun t ↦ integral_emaGGN_eq α G₀ G v hv_int hv_exp t
  rw [hfun]
  have hpow : Tendsto (fun t : ℕ ↦ α ^ t) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hα
  have hlim : Tendsto (fun t : ℕ ↦ α ^ t • G₀ + (1 - α ^ t) • G) atTop
      (𝓝 ((0 : ℝ) • G₀ + (1 - (0 : ℝ)) • G)) :=
    (hpow.smul (tendsto_const_nhds (x := G₀))).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).smul (tendsto_const_nhds (x := G)))
  simpa using hlim

/-- Normalized mini-batch score vector
$d_t = |\mathcal{B}_t|^{-1/2} \sum_{i \in \mathcal{B}_t} s_i$. -/
noncomputable def miniBatchScore {ι : Type*} (B : Finset ι) {Ω : Type*} {d : ℕ}
    (s : ι → Ω → Fin d → ℝ) (ω : Ω) : Fin d → ℝ :=
  (Real.sqrt B.card)⁻¹ • ∑ i ∈ B, s i ω

/-- Definitional unfolding of `miniBatchScore`. -/
theorem miniBatchScore_def {ι : Type*} (B : Finset ι) {Ω : Type*} {d : ℕ}
    (s : ι → Ω → Fin d → ℝ) (ω : Ω) :
    miniBatchScore B s ω = (Real.sqrt B.card)⁻¹ • ∑ i ∈ B, s i ω :=
  rfl

/-- Evaluation lemma for `miniBatchScore`. -/
@[simp, grind =]
theorem miniBatchScore_apply {ι : Type*} (B : Finset ι) {Ω : Type*} {d : ℕ}
    (s : ι → Ω → Fin d → ℝ) (ω : Ω) (a : Fin d) :
    miniBatchScore B s ω a = (Real.sqrt B.card)⁻¹ * ∑ i ∈ B, s i ω a := by
  simp [miniBatchScore, Finset.sum_apply]

private noncomputable def matrixEntryCLM {d : ℕ} (a b : Fin d) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M a b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ by
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm M a b

private def matrixUnit {d : ℕ} (a b : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if i = a ∧ j = b then 1 else 0

private lemma matrix_integrable_of_entrywise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {M : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ a b : Fin d, Integrable (fun ω ↦ M ω a b) μ) :
    Integrable M μ := by
  have hrep : M = fun ω ↦ ∑ a : Fin d, ∑ b : Fin d, M ω a b • matrixUnit a b := by
    funext ω
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matrixUnit, Matrix.of_apply]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha.symm]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hrep]
  refine integrable_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ (hM a b).smul_const (matrixUnit a b)

private lemma matrix_integral_apply {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Integrable M μ) (a b : Fin d) :
    (∫ ω, M ω ∂μ) a b = ∫ ω, M ω a b ∂μ :=
  (ContinuousLinearMap.integral_comp_comm (matrixEntryCLM a b) hM).symm

private lemma pi_coord_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {X : Ω → Fin d → ℝ} {p : ENNReal} (hX : MemLp X p μ) (a : Fin d) :
    MemLp (fun ω ↦ X ω a) p μ := by
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
    (ContinuousLinearMap.proj (R := ℝ) a).comp_memLp' hX

private lemma memLp_finset_sum_aux {ι Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (B : Finset ι) {p : ENNReal}
    {f : ι → Ω → E} (hf : ∀ i ∈ B, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ B, f i ω) p μ := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    simp
  | @insert k s hk ih =>
    have hk_mem : MemLp (f k) p μ := hf k (Finset.mem_insert_self k s)
    have hs_mem : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun ω ↦ ∑ i ∈ insert k s, f i ω) = f k + fun ω ↦ ∑ i ∈ s, f i ω :=
      funext fun _ ↦ Finset.sum_insert hk
    rw [hfun]
    exact hk_mem.add hs_mem

/-- Integrability of the outer product `vecMulVec (miniBatchScore B s ω) (miniBatchScore B s ω)`
for `L²` score vectors. -/
theorem integrable_vecMulVec_miniBatchScore {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : Finset ι) {d : ℕ} (s : ι → Ω → Fin d → ℝ)
    (hs_mem : ∀ i ∈ B, MemLp (s i) 2 μ) :
    Integrable (fun ω ↦ Matrix.vecMulVec (miniBatchScore B s ω) (miniBatchScore B s ω)) μ := by
  have hsum_mem : MemLp (fun ω ↦ ∑ i ∈ B, s i ω) 2 μ := memLp_finset_sum_aux B hs_mem
  have hmb_mem : MemLp (miniBatchScore B s) 2 μ := hsum_mem.const_smul (Real.sqrt B.card)⁻¹
  refine matrix_integrable_of_entrywise fun a b ↦ ?_
  simp only [Matrix.vecMulVec_apply]
  exact (pi_coord_memLp hmb_mem a).integrable_mul (pi_coord_memLp hmb_mem b)

/-- Unbiasedness of the mini-batch score outer product: for any nonempty mini-batch `B` of
pairwise-independent, centered $L^2$ score vectors with covariance `G`, the expected outer product
of `miniBatchScore B s` equals `G`. -/
theorem integral_vecMulVec_miniBatchScore {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (B : Finset ι) (hB : B.Nonempty) {d : ℕ}
    (s : ι → Ω → Fin d → ℝ) (G : Matrix (Fin d) (Fin d) ℝ)
    (hs_mem : ∀ i ∈ B, MemLp (s i) 2 μ)
    (hs_indep : (B : Set ι).Pairwise fun i j ↦ s i ⟂ᵢ[μ] s j)
    (hs_mean : ∀ i ∈ B, ∫ ω, s i ω ∂μ = 0)
    (hs_cov : ∀ i ∈ B, ∫ ω, Matrix.vecMulVec (s i ω) (s i ω) ∂μ = G) :
    ∫ ω, Matrix.vecMulVec (miniBatchScore B s ω) (miniBatchScore B s ω) ∂μ = G := by
  classical
  have hmb_int :
      Integrable (fun ω ↦ Matrix.vecMulVec (miniBatchScore B s ω) (miniBatchScore B s ω)) μ :=
    integrable_vecMulVec_miniBatchScore B s hs_mem
  have hs_cov_int : ∀ i ∈ B, Integrable (fun ω ↦ Matrix.vecMulVec (s i ω) (s i ω)) μ := by
    intro i hi
    refine matrix_integrable_of_entrywise fun a b ↦ ?_
    exact (pi_coord_memLp (hs_mem i hi) a).integrable_mul (pi_coord_memLp (hs_mem i hi) b)
  have hmean_coord : ∀ i ∈ B, ∀ a : Fin d, ∫ ω, s i ω a ∂μ = 0 := by
    intro i hi a
    have hint : Integrable (s i) μ := (hs_mem i hi).integrable one_le_two
    have hproj := ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) a) hint
    simpa [hs_mean i hi] using hproj
  have hpair_int : ∀ i ∈ B, ∀ j ∈ B, ∀ a b : Fin d,
      Integrable (fun ω ↦ s i ω a * s j ω b) μ := fun i hi j hj a b ↦
    (pi_coord_memLp (hs_mem i hi) a).integrable_mul (pi_coord_memLp (hs_mem j hj) b)
  have hpair_exp : ∀ i ∈ B, ∀ j ∈ B, ∀ a b : Fin d,
      ∫ ω, s i ω a * s j ω b ∂μ = if i = j then G a b else 0 := by
    intro i hi j hj a b
    split_ifs with hij
    · subst hij
      have hM := matrix_integral_apply (hs_cov_int i hi) a b
      simp only [Matrix.vecMulVec_apply, hs_cov i hi] at hM
      exact hM.symm
    · have hind : (fun ω ↦ s i ω a) ⟂ᵢ[μ] (fun ω ↦ s j ω b) :=
        (hs_indep hi hj hij).comp (measurable_pi_apply a) (measurable_pi_apply b)
      have ha_aes := (pi_coord_memLp (hs_mem i hi) a).aestronglyMeasurable
      have hb_aes := (pi_coord_memLp (hs_mem j hj) b).aestronglyMeasurable
      rw [hind.integral_fun_mul_eq_mul_integral ha_aes hb_aes, hmean_coord i hi a,
        hmean_coord j hj b, zero_mul]
  ext a b
  rw [matrix_integral_apply hmb_int a b]
  have hfun : (fun ω ↦ Matrix.vecMulVec (miniBatchScore B s ω) (miniBatchScore B s ω) a b) =
      fun ω ↦ (B.card : ℝ)⁻¹ * ∑ i ∈ B, ∑ j ∈ B, s i ω a * s j ω b := by
    funext ω
    simp only [Matrix.vecMulVec_apply, miniBatchScore_apply]
    have hsq : (Real.sqrt B.card)⁻¹ * (Real.sqrt B.card)⁻¹ = (B.card : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg B.card)]
    calc
      ((Real.sqrt B.card)⁻¹ * ∑ x ∈ B, s x ω a) *
          ((Real.sqrt B.card)⁻¹ * ∑ x ∈ B, s x ω b)
        = ((Real.sqrt B.card)⁻¹ * (Real.sqrt B.card)⁻¹) *
            ((∑ x ∈ B, s x ω a) * ∑ x ∈ B, s x ω b) := by ring
      _ = (B.card : ℝ)⁻¹ * ∑ i ∈ B, ∑ j ∈ B, s i ω a * s j ω b := by
          rw [hsq, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
  rw [hfun, integral_const_mul, integral_finsetSum B fun i hi ↦
    integrable_finsetSum B fun j hj ↦ hpair_int i hi j hj a b]
  have hsum : (∑ i ∈ B, ∫ ω, ∑ j ∈ B, s i ω a * s j ω b ∂μ) = (B.card : ℝ) * G a b := by
    have h1 : ∀ i ∈ B, (∫ ω, ∑ j ∈ B, s i ω a * s j ω b ∂μ) = G a b := by
      intro i hi
      rw [integral_finsetSum B fun j hj ↦ hpair_int i hi j hj a b,
        Finset.sum_congr rfl fun j hj ↦ hpair_exp i hi j hj a b]
      simp [hi]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hB.card_ne_zero), one_mul]

/-- Convergence in expectation of the stochastic EMA estimator driven by independent mini-batch
score vectors. -/
theorem tendsto_integral_emaGGN_miniBatchScore {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {α : ℝ} (hα : |α| < 1)
    (G₀ G : Matrix (Fin d) (Fin d) ℝ) (B : ℕ → Finset ι) (hB : ∀ k, (B k).Nonempty)
    (s : ℕ → ι → Ω → Fin d → ℝ) (hs_mem : ∀ k, ∀ i ∈ B k, MemLp (s k i) 2 μ)
    (hs_indep : ∀ k, (B k : Set ι).Pairwise fun i j ↦ s k i ⟂ᵢ[μ] s k j)
    (hs_mean : ∀ k, ∀ i ∈ B k, ∫ ω, s k i ω ∂μ = 0)
    (hs_cov : ∀ k, ∀ i ∈ B k, ∫ ω, Matrix.vecMulVec (s k i ω) (s k i ω) ∂μ = G) :
    Tendsto (fun t ↦ ∫ ω, emaGGN α G₀ (fun k ↦ miniBatchScore (B k) (s k) ω) t ∂μ)
      atTop (𝓝 G) :=
  tendsto_integral_emaGGN hα G₀ G (fun k ω ↦ miniBatchScore (B k) (s k) ω)
    (fun k ↦ integrable_vecMulVec_miniBatchScore (B k) (s k) (hs_mem k))
    (fun k ↦ integral_vecMulVec_miniBatchScore (B k) (hB k) (s k) G
      (hs_mem k) (hs_indep k) (hs_mean k) (hs_cov k))

/-! ### Non-vacuity witness on EuclideanSpace ℝ (Fin 2) -/

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with softmax (`c = 2`), a nonlinear
quadratic/linear network `f θ x = (θ₀ + x θ₁, θ₀² + θ₁)` at `θ₀ = (1, 0)`, a 2-point dataset,
and a uniform `Bool` probability space confirming positive definiteness, `GGN = Fisher ≠ 0`, and
EMA convergence in expectation. -/
theorem nonvacuity_fin2_fisher_ggn :
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun θ x ↦ WithLp.toLp 2 ![θ 0 + x * θ 1, θ 0 ^ 2 + θ 1]
    let dataset : Fin 2 → ℝ × Fin 2 := ![(0, 0), (2, 1)]
    let G : Matrix (Fin 2) (Fin 2) ℝ := ggnMatrix softmaxProb f dataset θ₀
    let μ : Measure Bool := (2⁻¹ : ENNReal) • Measure.count
    let v : ℕ → Bool → Fin 2 → ℝ := fun _ b ↦ if b then ![1 / 2, 1 / 2] else ![1 / 2, -1 / 2]
    let α : ℝ := 1 / 2
    let G₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    G = fisherMatrix softmaxProb f dataset θ₀ ∧
      G = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      G.PosDef ∧
      G ≠ 0 ∧
      Tendsto (fun t ↦ ∫ ω, emaGGN α G₀ (fun k ↦ v k ω) t ∂μ) atTop (𝓝 G) := by
  intro θ₀ f dataset G μ v α G₀
  have hcoord0 : ∀ x : ℝ, HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0 + x * θ 1)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
        x • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) θ₀ := fun x ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.fun_add
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.const_mul x)
  have hcoord1 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0 ^ 2 + θ 1)
      ((2 * θ₀ 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) θ₀ := by
    simpa using (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.pow 2).fun_add
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt)
  have hf_diff : ∀ x : ℝ, DifferentiableAt ℝ (fun θ ↦ f θ x) θ₀ := by
    intro x
    rw [differentiableAt_piLp]
    intro i
    fin_cases i
    · exact (hcoord0 x).differentiableAt
    · exact hcoord1.differentiableAt
  have hG_fisher : G = fisherMatrix softmaxProb f dataset θ₀ :=
    ggnMatrix_softmax_eq_fisherMatrix f dataset θ₀ fun k ↦ hf_diff (dataset k).1
  have hJ : ∀ x : ℝ,
      euclideanJacobian (fun θ ↦ f θ x) θ₀ = Matrix.of ![![1, x], ![2, 1]] := by
    intro x
    ext i j
    rw [euclideanJacobian_apply]
    have hcomp_i :
        (fderiv ℝ (fun θ ↦ f θ x) θ₀) (EuclideanSpace.single j 1) i =
          fderiv ℝ (fun θ ↦ f θ x i) θ₀ (EuclideanSpace.single j 1) := by
      have hp := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp θ₀
        (hf_diff x).hasFDerivAt).fderiv
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
        hp.symm
    rw [hcomp_i]
    have hθ0 : θ₀ 0 = 1 := rfl
    fin_cases i <;> dsimp
    · have h0' : fderiv ℝ (fun θ ↦ f θ x 0) θ₀ =
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
            x • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 := (hcoord0 x).fderiv
      rw [h0']
      fin_cases j <;> simp
    · have h1' : fderiv ℝ (fun θ ↦ f θ x 1) θ₀ =
          (2 * θ₀ 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
            PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 := hcoord1.fderiv
      rw [h1', hθ0]
      fin_cases j <;> simp
  have hfθ0 : ∀ x : ℝ, f θ₀ x = WithLp.toLp 2 ![1, 1] := by
    intro x
    ext i
    fin_cases i <;> simp [f, θ₀]
  have hsoft : ∀ x : ℝ, softmaxProb (f θ₀ x) = ![1 / 2, 1 / 2] := by
    intro x
    funext i
    rw [hfθ0 x]
    fin_cases i <;> simp [softmaxProb_apply, Fin.sum_univ_two]
    all_goals field_simp; norm_num
  have hHess : ∀ x : ℝ, ∀ y : Fin 2,
      hessianMatrix (fun z' ↦ -Real.log (softmaxProb z' y)) (f θ₀ x) =
        Matrix.of ![![1 / 4, -1 / 4], ![-1 / 4, 1 / 4]] := by
    intro x y
    rw [hessianMatrix_neg_log_softmaxProb, hsoft x]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  have hG_eq : G = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    change ggnMatrix softmaxProb f dataset θ₀ = _
    rw [ggnMatrix_def, Fin.sum_univ_two]
    have hx0 : (dataset 0).1 = 0 := rfl
    have hx1 : (dataset 1).1 = 2 := rfl
    rw [hx0, hx1, hJ 0, hJ 2, hHess 0 (dataset 0).2, hHess 2 (dataset 1).2]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hG_posDef : G.PosDef := by
    rw [hG_eq]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hG_ne : G ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    rw [hG_eq] at h00
    norm_num at h00
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset,
      Finset.card_univ, Fintype.card_bool]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hv_int : ∀ k, Integrable (fun ω ↦ Matrix.vecMulVec (v k ω) (v k ω)) μ :=
    fun _ ↦ Integrable.of_finite
  have hv_exp : ∀ k, ∫ ω, Matrix.vecMulVec (v k ω) (v k ω) ∂μ = G := by
    intro k
    rw [hG_eq]
    have hcount : ∫ ω, Matrix.vecMulVec (v k ω) (v k ω) ∂Measure.count =
        ∑ ω : Bool, Matrix.vecMulVec (v k ω) (v k ω) := by
      rw [integral_fintype Integrable.of_finite]
      simp [Measure.real]
    have hsm : ∫ ω, Matrix.vecMulVec (v k ω) (v k ω) ∂μ =
        ((2⁻¹ : ENNReal).toReal) • ∫ ω, Matrix.vecMulVec (v k ω) (v k ω) ∂Measure.count := by
      simp [μ, integral_smul_measure]
    rw [hsm, hcount, Fintype.sum_bool]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [v, Matrix.vecMulVec_apply, ENNReal.toReal_inv]
  have hα : |α| < 1 := by norm_num [α]
  exact ⟨hG_fisher, hG_eq, hG_posDef, hG_ne,
    tendsto_integral_emaGGN hα G₀ G v hv_int hv_exp⟩

end Papers.arxiv_2402_03295
