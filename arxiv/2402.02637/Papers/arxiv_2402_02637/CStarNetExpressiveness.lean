module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuka Hashimoto, Masahiro Ikeda, Hachem
   Kadri, "$C^*$-Algebraic Machine Learning: Moving in a New Direction", arXiv:2402.02637 (v2),
   https://arxiv.org/abs/2402.02637. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Expressiveness and Operator Representation of `C⋆`-Algebra Feedforward Networks

This module formalizes multilayer `C⋆`-algebra neural networks over `C(Z, ℂ)`, their pointwise
evaluation as families of scalar networks, basis-discretized weight parameterizations, the
polynomial expressiveness result under linear activations together with its exact multilinear
expansion across layers, and the embedding of `C(Z, ℂ)` into bounded operators on `L²(Z, μ)` and
diagonal matrices on finite spaces.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2402_02637

open scoped ENNReal BigOperators

section CStarNet

/-- A multilayer feedforward neural network with parameters in a `C⋆`-algebra `A`, depth `L`, and
layer widths `d : ℕ → ℕ`. -/
structure CStarFeedforwardNet (A : Type*) (d : ℕ → ℕ) (L : ℕ) where
  /-- Weight matrices at each layer `j`, mapping width `d j` to width `d (j + 1)`. -/
  weight : ∀ j : Fin L, Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) A
  /-- Bias vectors at each layer `j`. -/
  bias : ∀ j : Fin L, Fin (d (j.1 + 1)) → A
  /-- Nonlinear activation functions at each layer `j`. -/
  act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → A) → (Fin (d (j.1 + 1)) → A)

/-- Restrict a depth-`(L + 1)` `C⋆`-algebra network to its first `L` layers. -/
@[expose]
def CStarFeedforwardNet.truncate {A : Type*} {d : ℕ → ℕ} {L : ℕ}
    (net : CStarFeedforwardNet A d (L + 1)) : CStarFeedforwardNet A d L where
  weight j := net.weight j.castSucc
  bias j := net.bias j.castSucc
  act j := net.act j.castSucc

/-- Evaluate a `C⋆`-algebra feedforward network recursively across layers `0` through `L`, starting
from `x` at layer `0` and applying `u ↦ act j (weight j *ᵥ u + bias j)` at each layer `j`. -/
@[expose]
def evalCStarNet {A : Type*} [Semiring A] {d : ℕ → ℕ} :
    ∀ {L : ℕ}, CStarFeedforwardNet A d L → (Fin (d 0) → A) → (Fin (d L) → A)
  | 0, _, x => x
  | L + 1, net, x =>
    net.act (Fin.last L)
      (Matrix.mulVec (net.weight (Fin.last L)) (evalCStarNet net.truncate x) +
        net.bias (Fin.last L))

/-- Evaluating a zero-layer `C⋆`-algebra network returns the input unchanged. -/
@[simp]
theorem evalCStarNet_zero {A : Type*} [Semiring A] {d : ℕ → ℕ}
    (net : CStarFeedforwardNet A d 0) (x : Fin (d 0) → A) :
    evalCStarNet net x = x := rfl

/-- Evaluating a depth-`(L + 1)` `C⋆`-algebra network applies the final layer to the output of
the truncated depth-`L` network. -/
@[simp]
theorem evalCStarNet_succ {A : Type*} [Semiring A] {d : ℕ → ℕ} {L : ℕ}
    (net : CStarFeedforwardNet A d (L + 1)) (x : Fin (d 0) → A) :
    evalCStarNet net x =
      net.act (Fin.last L)
        (Matrix.mulVec (net.weight (Fin.last L)) (evalCStarNet net.truncate x) +
          net.bias (Fin.last L)) := rfl

/-- A scalar-valued multilayer feedforward neural network over `𝕜` of depth `L` and layer widths
`d : ℕ → ℕ`. -/
structure ScalarFeedforwardNet (𝕜 : Type*) (d : ℕ → ℕ) (L : ℕ) where
  /-- Scalar weight matrices at each layer `j`. -/
  weight : ∀ j : Fin L, Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) 𝕜
  /-- Scalar bias vectors at each layer `j`. -/
  bias : ∀ j : Fin L, Fin (d (j.1 + 1)) → 𝕜
  /-- Scalar activation functions at each layer `j`. -/
  act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → 𝕜) → (Fin (d (j.1 + 1)) → 𝕜)

/-- Restrict a depth-`(L + 1)` scalar feedforward network to its first `L` layers. -/
@[expose]
def ScalarFeedforwardNet.truncate {𝕜 : Type*} {d : ℕ → ℕ} {L : ℕ}
    (net : ScalarFeedforwardNet 𝕜 d (L + 1)) : ScalarFeedforwardNet 𝕜 d L where
  weight j := net.weight j.castSucc
  bias j := net.bias j.castSucc
  act j := net.act j.castSucc

/-- Evaluate a scalar feedforward network recursively across layers `0` through `L`. -/
@[expose]
def evalScalarNet {𝕜 : Type*} [Semiring 𝕜] {d : ℕ → ℕ} :
    ∀ {L : ℕ}, ScalarFeedforwardNet 𝕜 d L → (Fin (d 0) → 𝕜) → (Fin (d L) → 𝕜)
  | 0, _, x => x
  | L + 1, net, x =>
    net.act (Fin.last L)
      (Matrix.mulVec (net.weight (Fin.last L)) (evalScalarNet net.truncate x) +
        net.bias (Fin.last L))

/-- Evaluating a zero-layer scalar network returns the input unchanged. -/
@[simp]
theorem evalScalarNet_zero {𝕜 : Type*} [Semiring 𝕜] {d : ℕ → ℕ}
    (net : ScalarFeedforwardNet 𝕜 d 0) (x : Fin (d 0) → 𝕜) :
    evalScalarNet net x = x := rfl

/-- Evaluating a depth-`(L + 1)` scalar network applies the final layer to the output of the
truncated depth-`L` network. -/
@[simp]
theorem evalScalarNet_succ {𝕜 : Type*} [Semiring 𝕜] {d : ℕ → ℕ} {L : ℕ}
    (net : ScalarFeedforwardNet 𝕜 d (L + 1)) (x : Fin (d 0) → 𝕜) :
    evalScalarNet net x =
      net.act (Fin.last L)
        (Matrix.mulVec (net.weight (Fin.last L)) (evalScalarNet net.truncate x) +
          net.bias (Fin.last L)) := rfl

/-- Specialize a `C(Z, ℂ)`-valued feedforward network at a point `z : Z` using pointwise scalar
activation functions `pointwiseAct`. -/
def CStarFeedforwardNet.evalAt {Z : Type*} [TopologicalSpace Z] {d : ℕ → ℕ} {L : ℕ}
    (net : CStarFeedforwardNet C(Z, ℂ) d L) (z : Z)
    (pointwiseAct : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) → (Fin (d (j.1 + 1)) → ℂ)) :
    ScalarFeedforwardNet ℂ d L where
  weight j i k := net.weight j i k z
  bias j i := net.bias j i z
  act j := pointwiseAct j

/-- Pointwise evaluation theorem: when `A = C(Z, ℂ)` for a topological space `Z` and each
activation `net.act j` acts pointwise via `pointwiseAct j`, evaluating the `C⋆`-algebra network at
`x` and `z : Z` equals evaluating the specialized scalar network `net.evalAt z pointwiseAct` at
`fun k ↦ x k z`. -/
theorem evalCStarNet_pointwise {Z : Type*} [TopologicalSpace Z]
    {d : ℕ → ℕ} {L : ℕ} (net : CStarFeedforwardNet C(Z, ℂ) d L)
    (pointwiseAct : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) → (Fin (d (j.1 + 1)) → ℂ))
    (hact : ∀ (j : Fin L) (y : Fin (d (j.1 + 1)) → C(Z, ℂ)) (i : Fin (d (j.1 + 1))) (z : Z),
      net.act j y i z = pointwiseAct j (fun r ↦ y r z) i)
    (x : Fin (d 0) → C(Z, ℂ)) (i : Fin (d L)) (z : Z) :
    evalCStarNet net x i z = evalScalarNet (net.evalAt z pointwiseAct) (fun k ↦ x k z) i := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [evalCStarNet_succ, evalScalarNet_succ]
    rw [hact (Fin.last L)]
    congr 1
    ext r
    simp only [Pi.add_apply, ContinuousMap.add_apply, Matrix.mulVec, dotProduct,
      ContinuousMap.sum_apply, ContinuousMap.mul_apply, CStarFeedforwardNet.evalAt]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ih net.truncate (fun j ↦ pointwiseAct j.castSucc)
      (fun j y r' z' ↦ hact j.castSucc y r' z') k]
    rfl

end CStarNet

section DiscretizedNet

/-- Basis-discretized weight matrices `w^j_{i,k} = ∑ l, coeff j l i k • v l` in `C(Z, ℂ)` expanded
along a finite family `v : Fin m → C(Z, ℂ)` with complex coefficients `coeff`. -/
noncomputable def discretizedWeight {Z : Type*} [TopologicalSpace Z] {d : ℕ → ℕ} {L m : ℕ}
    (v : Fin m → C(Z, ℂ))
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (j : Fin L) : Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) C(Z, ℂ) :=
  Matrix.of fun i k ↦ ∑ l : Fin m, coeff j l i k • v l

/-- Entrywise evaluation of a basis-discretized weight matrix at `z : Z`. -/
@[simp]
theorem discretizedWeight_apply {Z : Type*} [TopologicalSpace Z] {d : ℕ → ℕ} {L m : ℕ}
    (v : Fin m → C(Z, ℂ))
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (j : Fin L) (i : Fin (d (j.1 + 1))) (k : Fin (d j.1)) (z : Z) :
    discretizedWeight v coeff j i k z = ∑ l : Fin m, coeff j l i k * v l z := by
  simp [discretizedWeight, ContinuousMap.sum_apply]

/-- Construct a `C(Z, ℂ)`-valued feedforward network whose weights are expanded in the finite
family `v : Fin m → C(Z, ℂ)` with complex tensor coefficients `coeff`. -/
noncomputable def discretizedCStarNet {Z : Type*} [TopologicalSpace Z] {d : ℕ → ℕ} {L m : ℕ}
    (v : Fin m → C(Z, ℂ))
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (bias : ∀ j : Fin L, Fin (d (j.1 + 1)) → C(Z, ℂ))
    (act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → C(Z, ℂ)) → (Fin (d (j.1 + 1)) → C(Z, ℂ))) :
    CStarFeedforwardNet C(Z, ℂ) d L where
  weight := discretizedWeight v coeff
  bias := bias
  act := act

/-- Lift a `ℂ`-linear map on `Fin n → ℂ` to a pointwise operator on `Fin n → C(Z, ℂ)`. -/
@[expose]
def pointwiseLinearAct {Z : Type*} [TopologicalSpace Z] {n : ℕ}
    (σ : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (y : Fin n → C(Z, ℂ)) (i : Fin n) : C(Z, ℂ) where
  toFun z := σ (fun r ↦ y r z) i
  continuous_toFun := by
    have hcont : Continuous (fun z : Z ↦ σ (fun r ↦ y r z)) :=
      (LinearMap.continuous_of_finiteDimensional σ).comp (continuous_pi fun r ↦ (y r).continuous)
    exact (continuous_apply i).comp hcont

/-- Pointwise evaluation of a lifted `ℂ`-linear activation map. -/
@[simp]
theorem pointwiseLinearAct_apply {Z : Type*} [TopologicalSpace Z] {n : ℕ}
    (σ : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (y : Fin n → C(Z, ℂ)) (i : Fin n) (z : Z) :
    pointwiseLinearAct σ y i z = σ (fun r ↦ y r z) i := rfl

end DiscretizedNet

section PolynomialExpressiveness

/-- Propagate a vector `u : Fin (d s) → ℂ` from layer `s` up to layer `L` (`s ≤ L`) along a choice
of basis indices `idx : Fin (L - s) → Fin m` by applying `v ↦ act j (Matrix.mulVec (coeff j l) v)`
across layers `s, ..., L - 1`. -/
def propagateFrom {d : ℕ → ℕ} {m : ℕ} (s : ℕ) :
    ∀ {L : ℕ}, s ≤ L →
      (∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ) →
      (∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ)) →
      (Fin (d s) → ℂ) → (Fin (L - s) → Fin m) → (Fin (d L) → ℂ)
  | 0, hs, _, _, u, _ => fun i ↦ u (i.cast (congrArg d (Nat.le_zero.mp hs)).symm)
  | L + 1, hs, coeff, act, u, idx =>
    if hsL : s ≤ L then
      act (Fin.last L)
        (Matrix.mulVec (coeff (Fin.last L) (idx ⟨L - s, by omega⟩))
          (propagateFrom s hsL (fun j ↦ coeff j.castSucc) (fun j ↦ act j.castSucc)
            u (fun r ↦ idx ⟨r.1, by omega⟩)))
    else
      fun i ↦ u (i.cast (congrArg d (by omega : s = L + 1)).symm)

/-- Propagating from layer `L` to layer `L` leaves the vector unchanged. -/
@[simp]
theorem propagateFrom_self {d : ℕ → ℕ} {m L : ℕ} (hs : L ≤ L)
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (u : Fin (d L) → ℂ) (idx : Fin (L - L) → Fin m) :
    propagateFrom L hs coeff act u idx = u := by
  cases L with
  | zero =>
    ext i
    rfl
  | succ L =>
    simp [propagateFrom]

/-- Propagating from layer `s ≤ L` to layer `L + 1` applies the final layer `Fin.last L` with
basis index `idx ⟨L - s, _⟩` to the propagation up to layer `L`. -/
theorem propagateFrom_succ_of_le {d : ℕ → ℕ} {m s L : ℕ} (hsL : s ≤ L)
    (coeff : ∀ j : Fin (L + 1), Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin (L + 1), (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (u : Fin (d s) → ℂ) (idx : Fin (L + 1 - s) → Fin m) :
    propagateFrom s (Nat.le_succ_of_le hsL) coeff act u idx =
      act (Fin.last L)
        (Matrix.mulVec (coeff (Fin.last L) (idx ⟨L - s, by omega⟩))
          (propagateFrom s hsL (fun j ↦ coeff j.castSucc) (fun j ↦ act j.castSucc)
            u (fun r ↦ idx ⟨r.1, by omega⟩))) := by
  simp [propagateFrom, hsL]

/-- Coefficient of the degree-`L` basis monomial `∏ j : Fin L, X (idx j)` obtained by propagating
the initial input `x₀ : Fin (d 0) → ℂ` through all `L` layers along `idx : Fin L → Fin m`. -/
def topHomogCoeff {d : ℕ → ℕ} {m L : ℕ}
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (x₀ : Fin (d 0) → ℂ) (idx : Fin L → Fin m) : Fin (d L) → ℂ :=
  propagateFrom 0 (Nat.zero_le L) coeff act x₀ (fun r ↦ idx ⟨r.1, by omega⟩)

/-- Coefficient of the degree-`(L - (j₀ + 1))` bias-propagated monomial obtained by applying
`act j₀` to the bias `b₀ j₀` at layer `j₀ : Fin L` and propagating through layers
`j₀ + 1, ..., L - 1` along `idx : Fin (L - (j₀ + 1)) → Fin m`. -/
def biasPropagatedCoeff {d : ℕ → ℕ} {m L : ℕ}
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (b₀ : ∀ j : Fin L, Fin (d (j.1 + 1)) → ℂ)
    (j₀ : Fin L) (idx : Fin (L - (j₀.1 + 1)) → Fin m) : Fin (d L) → ℂ :=
  propagateFrom (j₀.1 + 1) j₀.2 coeff act (act j₀ (b₀ j₀)) idx

private theorem topHomogCoeff_succ {d : ℕ → ℕ} {m L : ℕ}
    (coeff : ∀ j : Fin (L + 1), Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin (L + 1), (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (x₀ : Fin (d 0) → ℂ) (idx : Fin (L + 1) → Fin m) :
    topHomogCoeff coeff act x₀ idx =
      act (Fin.last L)
        (Matrix.mulVec (coeff (Fin.last L) (idx (Fin.last L)))
          (topHomogCoeff (fun j ↦ coeff j.castSucc) (fun j ↦ act j.castSucc)
            x₀ (fun j ↦ idx j.castSucc))) := by
  unfold topHomogCoeff
  rw [propagateFrom_succ_of_le (Nat.zero_le L)]
  rfl

private theorem biasPropagatedCoeff_last {d : ℕ → ℕ} {m L : ℕ}
    (coeff : ∀ j : Fin (L + 1), Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin (L + 1), (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (b₀ : ∀ j : Fin (L + 1), Fin (d (j.1 + 1)) → ℂ)
    (idx : Fin (L + 1 - (L + 1)) → Fin m) :
    biasPropagatedCoeff coeff act b₀ (Fin.last L) idx = act (Fin.last L) (b₀ (Fin.last L)) := by
  unfold biasPropagatedCoeff
  exact propagateFrom_self (Nat.le_refl (L + 1)) coeff act _ idx

private theorem biasPropagatedCoeff_castSucc {d : ℕ → ℕ} {m L : ℕ}
    (coeff : ∀ j : Fin (L + 1), Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin (L + 1), (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (b₀ : ∀ j : Fin (L + 1), Fin (d (j.1 + 1)) → ℂ)
    (j₀ : Fin L) (idx : Fin (L + 1 - (j₀.1 + 1)) → Fin m) :
    biasPropagatedCoeff coeff act b₀ j₀.castSucc idx =
      act (Fin.last L)
        (Matrix.mulVec (coeff (Fin.last L) (idx ⟨L - (j₀.1 + 1), by omega⟩))
          (biasPropagatedCoeff (fun j ↦ coeff j.castSucc) (fun j ↦ act j.castSucc)
            (fun j ↦ b₀ j.castSucc) j₀ (fun r ↦ idx ⟨r.1, by omega⟩))) := by
  unfold biasPropagatedCoeff
  exact propagateFrom_succ_of_le j₀.2 coeff act _ idx

private def splitSnocEquiv (k m : ℕ) : (Fin (k + 1) → Fin m) ≃ (Fin k → Fin m) × Fin m where
  toFun idx := (fun j ↦ idx j.castSucc, idx (Fin.last k))
  invFun p := Fin.snoc (α := fun _ ↦ Fin m) p.1 p.2
  left_inv idx := Fin.snoc_init_self idx
  right_inv := fun ⟨idx₀, l⟩ ↦ by
    ext i <;> simp

private theorem sum_tuple_split {k m : ℕ} (f : (Fin (k + 1) → Fin m) → ℂ) :
    (∑ idx : Fin (k + 1) → Fin m, f idx) =
      ∑ idx₀ : Fin k → Fin m, ∑ l : Fin m, f (Fin.snoc (α := fun _ ↦ Fin m) idx₀ l) := by
  rw [← Equiv.sum_comp (splitSnocEquiv k m).symm, Fintype.sum_prod_type]
  rfl

private theorem prod_snoc {k m : ℕ} (w : Fin m → ℂ) (idx₀ : Fin k → Fin m) (l : Fin m) :
    (∏ j : Fin (k + 1), w (Fin.snoc (α := fun _ ↦ Fin m) idx₀ l j)) =
      (∏ j : Fin k, w (idx₀ j)) * w l := by
  rw [Fin.prod_univ_castSucc]
  simp

private theorem single_layer_linear_decomp {n₁ n₂ m : ℕ}
    (w : Fin m → ℂ) (C : Fin m → Matrix (Fin n₂) (Fin n₁) ℂ)
    (σ : (Fin n₂ → ℂ) →ₗ[ℂ] (Fin n₂ → ℂ)) (u : Fin n₁ → ℂ) (b : Fin n₂ → ℂ) :
    σ (Matrix.mulVec (Matrix.of fun r s ↦ ∑ l : Fin m, C l r s * w l) u + b) =
      (∑ l : Fin m, w l • σ (Matrix.mulVec (C l) u)) + σ b := by
  have hvec : Matrix.mulVec (Matrix.of fun r s ↦ ∑ l : Fin m, C l r s * w l) u =
      ∑ l : Fin m, w l • Matrix.mulVec (C l) u := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hvec, map_add, map_sum]
  refine congrArg (· + σ b) (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [map_smul]

/-- Exact multilinear expansion of a linearized basis-discretized `C⋆`-algebra network:
for constant input `x₀` and constant biases `b₀`, the `i`-th output at `z : Z` expands explicitly
as the degree-`L` homogeneous multilinear form in `(v 0 z, ..., v (m - 1) z)` applied to `x₀`
plus the `L` bias-propagated multilinear forms of degrees `L - 1, L - 2, ..., 0`. -/
theorem cstarNet_linear_explicit_expansion {Z : Type*} [TopologicalSpace Z]
    {d : ℕ → ℕ} {L m : ℕ} (v : Fin m → C(Z, ℂ))
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (x₀ : Fin (d 0) → ℂ) (b₀ : ∀ j : Fin L, Fin (d (j.1 + 1)) → ℂ)
    (i : Fin (d L)) (z : Z) :
    evalCStarNet
      (discretizedCStarNet v coeff
        (fun j r ↦ ContinuousMap.const Z (b₀ j r))
        (fun j ↦ pointwiseLinearAct (act j)))
      (fun k ↦ ContinuousMap.const Z (x₀ k)) i z =
      (∑ idx : Fin L → Fin m,
          (∏ j : Fin L, v (idx j) z) * topHomogCoeff coeff act x₀ idx i) +
        ∑ j₀ : Fin L,
          ∑ idx : Fin (L - (j₀.1 + 1)) → Fin m,
            (∏ r : Fin (L - (j₀.1 + 1)), v (idx r) z) *
              biasPropagatedCoeff coeff act b₀ j₀ idx i := by
  induction L with
  | zero =>
    simp [topHomogCoeff]
  | succ L ih =>
    let net := discretizedCStarNet v coeff
      (fun j r ↦ ContinuousMap.const Z (b₀ j r))
      (fun j ↦ pointwiseLinearAct (act j))
    set coeff' := fun j : Fin L ↦ coeff j.castSucc
    set act' := fun j : Fin L ↦ act j.castSucc
    set b₀' := fun j : Fin L ↦ b₀ j.castSucc
    have htrunc : net.truncate =
        discretizedCStarNet v coeff'
          (fun j s ↦ ContinuousMap.const Z (b₀' j s))
          (fun j ↦ pointwiseLinearAct (act' j)) := rfl
    have hevalSucc : evalCStarNet net (fun k ↦ ContinuousMap.const Z (x₀ k)) i z =
        act (Fin.last L)
          (fun r : Fin (d (L + 1)) ↦
            ((Matrix.mulVec (discretizedWeight v coeff (Fin.last L))
                (evalCStarNet net.truncate (fun k ↦ ContinuousMap.const Z (x₀ k)))) +
              fun s ↦ ContinuousMap.const Z (b₀ (Fin.last L) s)) r z) i := rfl
    have hvec :
        (fun r : Fin (d (L + 1)) ↦
          ((Matrix.mulVec (discretizedWeight v coeff (Fin.last L))
              (evalCStarNet net.truncate (fun k ↦ ContinuousMap.const Z (x₀ k)))) +
            fun s ↦ ContinuousMap.const Z (b₀ (Fin.last L) s)) r z) =
        Matrix.mulVec (Matrix.of fun r s ↦ ∑ l : Fin m, coeff (Fin.last L) l r s * v l z)
            (fun s : Fin (d L) ↦
              evalCStarNet
                (discretizedCStarNet v coeff'
                  (fun j s ↦ ContinuousMap.const Z (b₀' j s))
                  (fun j ↦ pointwiseLinearAct (act' j)))
                (fun k ↦ ContinuousMap.const Z (x₀ k)) s z) +
          b₀ (Fin.last L) := by
      ext r
      rw [htrunc]
      simp [Matrix.mulVec, dotProduct, ContinuousMap.sum_apply]
    change evalCStarNet net (fun k ↦ ContinuousMap.const Z (x₀ k)) i z = _
    rw [hevalSucc, hvec, single_layer_linear_decomp]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hIH :
        (fun s : Fin (d L) ↦
          evalCStarNet
            (discretizedCStarNet v coeff'
              (fun j r ↦ ContinuousMap.const Z (b₀' j r))
              (fun j ↦ pointwiseLinearAct (act' j)))
            (fun k ↦ ContinuousMap.const Z (x₀ k)) s z) =
        (fun s : Fin (d L) ↦
          (∑ idx : Fin L → Fin m,
              (∏ j : Fin L, v (idx j) z) * topHomogCoeff coeff' act' x₀ idx s) +
            ∑ j₀ : Fin L,
              ∑ idx : Fin (L - (j₀.1 + 1)) → Fin m,
                (∏ r : Fin (L - (j₀.1 + 1)), v (idx r) z) *
                  biasPropagatedCoeff coeff' act' b₀' j₀ idx s) :=
      funext fun s ↦ ih coeff' act' b₀' s
    rw [hIH]
    have hstep (l : Fin m) :
        act (Fin.last L)
            (Matrix.mulVec (coeff (Fin.last L) l)
              fun s : Fin (d L) ↦
                (∑ idx : Fin L → Fin m,
                    (∏ j : Fin L, v (idx j) z) * topHomogCoeff coeff' act' x₀ idx s) +
                  ∑ j₀ : Fin L,
                    ∑ idx : Fin (L - (j₀.1 + 1)) → Fin m,
                      (∏ r : Fin (L - (j₀.1 + 1)), v (idx r) z) *
                        biasPropagatedCoeff coeff' act' b₀' j₀ idx s) i =
          (∑ idx : Fin L → Fin m,
              (∏ j : Fin L, v (idx j) z) *
                act (Fin.last L)
                  (Matrix.mulVec (coeff (Fin.last L) l) (topHomogCoeff coeff' act' x₀ idx)) i) +
            ∑ j₀ : Fin L,
              ∑ idx : Fin (L - (j₀.1 + 1)) → Fin m,
                (∏ r : Fin (L - (j₀.1 + 1)), v (idx r) z) *
                  act (Fin.last L)
                    (Matrix.mulVec (coeff (Fin.last L) l)
                      (biasPropagatedCoeff coeff' act' b₀' j₀ idx)) i := by
      have hdecomp :
          Matrix.mulVec (coeff (Fin.last L) l)
              (fun s : Fin (d L) ↦
                (∑ idx : Fin L → Fin m,
                    (∏ j : Fin L, v (idx j) z) * topHomogCoeff coeff' act' x₀ idx s) +
                  ∑ j₀ : Fin L,
                    ∑ idx : Fin (L - (j₀.1 + 1)) → Fin m,
                      (∏ r : Fin (L - (j₀.1 + 1)), v (idx r) z) *
                        biasPropagatedCoeff coeff' act' b₀' j₀ idx s) =
            (∑ idx : Fin L → Fin m,
                (∏ j : Fin L, v (idx j) z) •
                  Matrix.mulVec (coeff (Fin.last L) l) (topHomogCoeff coeff' act' x₀ idx)) +
              ∑ j₀ : Fin L,
                ∑ idx : Fin (L - (j₀.1 + 1)) → Fin m,
                  (∏ r : Fin (L - (j₀.1 + 1)), v (idx r) z) •
                    Matrix.mulVec (coeff (Fin.last L) l)
                      (biasPropagatedCoeff coeff' act' b₀' j₀ idx) := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, mul_add]
        rw [Finset.sum_add_distrib]
        congr 1
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          ring
        · simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          ring
      rw [hdecomp, map_add, map_sum, map_sum]
      simp only [Pi.add_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, map_sum]
    simp_rw [hstep]
    have htop :
        (∑ idx : Fin (L + 1) → Fin m,
            (∏ j : Fin (L + 1), v (idx j) z) * topHomogCoeff coeff act x₀ idx i) =
          ∑ l : Fin m, v l z *
            ∑ idx : Fin L → Fin m,
              (∏ j : Fin L, v (idx j) z) *
                act (Fin.last L)
                  (Matrix.mulVec (coeff (Fin.last L) l) (topHomogCoeff coeff' act' x₀ idx)) i := by
      rw [sum_tuple_split, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [prod_snoc (fun r ↦ v r z), topHomogCoeff_succ]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      change (∏ j : Fin L, v (idx j) z) * v l z *
          act (Fin.last L) (Matrix.mulVec (coeff (Fin.last L) l)
            (topHomogCoeff coeff' act' x₀ idx)) i =
        v l z * ((∏ j : Fin L, v (idx j) z) *
          act (Fin.last L) (Matrix.mulVec (coeff (Fin.last L) l)
            (topHomogCoeff coeff' act' x₀ idx)) i)
      ring
    have hbias :
        (∑ j₀ : Fin (L + 1),
            ∑ idx : Fin (L + 1 - (j₀.1 + 1)) → Fin m,
              (∏ r : Fin (L + 1 - (j₀.1 + 1)), v (idx r) z) *
                biasPropagatedCoeff coeff act b₀ j₀ idx i) =
          (∑ l : Fin m, v l z *
              ∑ j₀ : Fin L,
                ∑ idx : Fin (L - (j₀.1 + 1)) → Fin m,
                  (∏ r : Fin (L - (j₀.1 + 1)), v (idx r) z) *
                    act (Fin.last L)
                      (Matrix.mulVec (coeff (Fin.last L) l)
                        (biasPropagatedCoeff coeff' act' b₀' j₀ idx)) i) +
            act (Fin.last L) (b₀ (Fin.last L)) i := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · symm
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        symm
        refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
        have hk : L + 1 - (j₀.1 + 1) = (L - (j₀.1 + 1)) + 1 := by omega
        set k := L - (j₀.1 + 1)
        let e : (Fin (L + 1 - (j₀.1 + 1)) → Fin m) ≃ (Fin (k + 1) → Fin m) :=
          Equiv.piCongrLeft' (fun _ ↦ Fin m) (finCongr hk)
        trans ∑ idx : Fin (k + 1) → Fin m,
            (∏ r : Fin (L + 1 - (j₀.1 + 1)), v (e.symm idx r) z) *
              biasPropagatedCoeff coeff act b₀ j₀.castSucc (e.symm idx) i
        · exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
        rw [sum_tuple_split, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [biasPropagatedCoeff_castSucc]
        have hlastIdx : e.symm (Fin.snoc (α := fun _ ↦ Fin m) idx l) ⟨k, by omega⟩ = l := by
          simp [e, Equiv.piCongrLeft', finCongr, Fin.snoc]
        have hinitIdx :
            (fun r : Fin k ↦ e.symm (Fin.snoc (α := fun _ ↦ Fin m) idx l) ⟨r.1, by omega⟩) =
              idx := by
          ext r
          simp [e, Equiv.piCongrLeft', finCongr, Fin.snoc, r.2]
        have hprodEq :
            (∏ r : Fin (L + 1 - (j₀.1 + 1)),
                v (e.symm (Fin.snoc (α := fun _ ↦ Fin m) idx l) r) z) =
              ∏ r : Fin (k + 1), v (Fin.snoc (α := fun _ ↦ Fin m) idx l r) z :=
          Fintype.prod_equiv (finCongr hk)
            (fun r ↦ v (e.symm (Fin.snoc (α := fun _ ↦ Fin m) idx l) r) z)
            (fun r ↦ v (Fin.snoc (α := fun _ ↦ Fin m) idx l r) z)
            fun r ↦ by simp [e, Equiv.piCongrLeft', finCongr]
        rw [hprodEq, prod_snoc (fun r ↦ v r z)]
        have hcoeffEq :
            act (Fin.last L)
              (Matrix.mulVec (coeff (Fin.last L)
                  (e.symm (Fin.snoc (α := fun _ ↦ Fin m) idx l) ⟨L - (j₀.1 + 1), by omega⟩))
                (biasPropagatedCoeff (fun j ↦ coeff j.castSucc) (fun j ↦ act j.castSucc)
                  (fun j ↦ b₀ j.castSucc) j₀
                  (fun r : Fin (L - (j₀.1 + 1)) ↦
                    e.symm (Fin.snoc (α := fun _ ↦ Fin m) idx l) ⟨r.1, by omega⟩))) i =
            act (Fin.last L)
              (Matrix.mulVec (coeff (Fin.last L) l)
                (biasPropagatedCoeff coeff' act' b₀' j₀ idx)) i :=
          congrFun (congrArg (act (Fin.last L))
            (congrArg₂ (fun l' idx' ↦ Matrix.mulVec (coeff (Fin.last L) l')
              (biasPropagatedCoeff coeff' act' b₀' j₀ idx')) hlastIdx hinitIdx)) i
        exact (congrArg ((∏ j : Fin k, v (idx j) z) * v l z * ·) hcoeffEq).trans (by ring)
      · simp [biasPropagatedCoeff_last]
    rw [htop, hbias]
    simp only [mul_add, Finset.sum_add_distrib]
    ring

/-- Degree-`L` homogeneous polynomial part of the linearized basis-discretized network output. -/
noncomputable def cstarNetTopPoly {d : ℕ → ℕ} {L m : ℕ}
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (x₀ : Fin (d 0) → ℂ) (i : Fin (d L)) : MvPolynomial (Fin m) ℂ :=
  ∑ idx : Fin L → Fin m,
    MvPolynomial.C (topHomogCoeff coeff act x₀ idx i) * ∏ j : Fin L, MvPolynomial.X (idx j)

/-- Lower-degree bias-propagated polynomial part of the linearized basis-discretized network
output (comprising terms of degrees `L - 1, L - 2, ..., 0`). -/
noncomputable def cstarNetBiasPoly {d : ℕ → ℕ} {L m : ℕ}
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (b₀ : ∀ j : Fin L, Fin (d (j.1 + 1)) → ℂ) (i : Fin (d L)) : MvPolynomial (Fin m) ℂ :=
  ∑ j₀ : Fin L,
    ∑ idx : Fin (L - (j₀.1 + 1)) → Fin m,
      MvPolynomial.C (biasPropagatedCoeff coeff act b₀ j₀ idx i) *
        ∏ r : Fin (L - (j₀.1 + 1)), MvPolynomial.X (idx r)

/-- Explicit multivariate polynomial in `MvPolynomial (Fin m) ℂ` representing the `i`-th output
coordinate of a linearized basis-discretized `C⋆`-algebra network as a polynomial of degree at
most `L` in `(v 0 z, ..., v (m - 1) z)`. -/
noncomputable def cstarNetPoly {d : ℕ → ℕ} {L m : ℕ}
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (x₀ : Fin (d 0) → ℂ) (b₀ : ∀ j : Fin L, Fin (d (j.1 + 1)) → ℂ)
    (i : Fin (d L)) : MvPolynomial (Fin m) ℂ :=
  cstarNetTopPoly coeff act x₀ i + cstarNetBiasPoly coeff act b₀ i

/-- Evaluating `cstarNetPoly` at `(v 0 z, ..., v (m - 1) z)` reproduces the exact `i`-th output
of the linearized basis-discretized `C⋆`-algebra network at `z : Z`. -/
theorem eval_cstarNetPoly {Z : Type*} [TopologicalSpace Z]
    {d : ℕ → ℕ} {L m : ℕ} (v : Fin m → C(Z, ℂ))
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (x₀ : Fin (d 0) → ℂ) (b₀ : ∀ j : Fin L, Fin (d (j.1 + 1)) → ℂ)
    (i : Fin (d L)) (z : Z) :
    MvPolynomial.eval (fun l ↦ v l z) (cstarNetPoly coeff act x₀ b₀ i) =
      evalCStarNet
        (discretizedCStarNet v coeff
          (fun j r ↦ ContinuousMap.const Z (b₀ j r))
          (fun j ↦ pointwiseLinearAct (act j)))
        (fun k ↦ ContinuousMap.const Z (x₀ k)) i z := by
  rw [cstarNet_linear_explicit_expansion]
  simp only [cstarNetPoly, cstarNetTopPoly, cstarNetBiasPoly, map_add, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
  congr 1
  · refine Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _
  · refine Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _

private theorem totalDegree_C_mul_prod_X_le {k m : ℕ} (c : ℂ) (idx : Fin k → Fin m) :
    (MvPolynomial.C c * ∏ j : Fin k, MvPolynomial.X (idx j)).totalDegree ≤ k := by
  calc
    (MvPolynomial.C c * ∏ j : Fin k, MvPolynomial.X (idx j)).totalDegree
      ≤ (MvPolynomial.C c).totalDegree + (∏ j : Fin k, MvPolynomial.X (idx j)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ j : Fin k, (MvPolynomial.X (idx j) : MvPolynomial (Fin m) ℂ).totalDegree := by
        rw [MvPolynomial.totalDegree_C]
        exact Nat.add_le_add_left (MvPolynomial.totalDegree_finsetProd _ _) 0
    _ = k := by
        simp [MvPolynomial.totalDegree_X]

/-- Every bias-propagated polynomial term has total degree strictly less than `L` when `L ≥ 1`. -/
theorem totalDegree_cstarNetBiasPoly_lt {d : ℕ → ℕ} {L m : ℕ} (hL : 1 ≤ L)
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (b₀ : ∀ j : Fin L, Fin (d (j.1 + 1)) → ℂ) (i : Fin (d L)) :
    (cstarNetBiasPoly coeff act b₀ i).totalDegree < L := by
  unfold cstarNetBiasPoly
  refine lt_of_le_of_lt (MvPolynomial.totalDegree_finsetSum_le (d := L - 1) fun j₀ _ ↦ ?_) ?_
  · refine MvPolynomial.totalDegree_finsetSum_le (d := L - 1) fun idx _ ↦ ?_
    exact le_trans (totalDegree_C_mul_prod_X_le _ idx) (by omega)
  · omega

/-- The multivariate polynomial `cstarNetPoly coeff act x₀ b₀ i` has total degree at most `L`. -/
theorem totalDegree_cstarNetPoly_le {d : ℕ → ℕ} {L m : ℕ}
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (x₀ : Fin (d 0) → ℂ) (b₀ : ∀ j : Fin L, Fin (d (j.1 + 1)) → ℂ)
    (i : Fin (d L)) :
    (cstarNetPoly coeff act x₀ b₀ i).totalDegree ≤ L := by
  unfold cstarNetPoly
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
  · exact MvPolynomial.totalDegree_finsetSum_le fun idx _ ↦ totalDegree_C_mul_prod_X_le _ idx
  · by_cases hL0 : L = 0
    · subst hL0
      simp [cstarNetBiasPoly]
    · exact le_of_lt
        (totalDegree_cstarNetBiasPoly_lt (Nat.one_le_iff_ne_zero.mpr hL0) coeff act b₀ i)

/-- Polynomial expressiveness of linearized basis-discretized `C⋆`-algebra networks: there exist
explicit multivariate polynomials `P : Fin (d L) → MvPolynomial (Fin m) ℂ` of total degree at most
`L` whose evaluation at `(v 0 z, ..., v (m - 1) z)` equals the network output at every `z : Z`. -/
theorem exists_mvPolynomial_cstarNet {Z : Type*} [TopologicalSpace Z]
    {d : ℕ → ℕ} {L m : ℕ} (v : Fin m → C(Z, ℂ))
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (x₀ : Fin (d 0) → ℂ) (b₀ : ∀ j : Fin L, Fin (d (j.1 + 1)) → ℂ) :
    ∃ P : Fin (d L) → MvPolynomial (Fin m) ℂ,
      (∀ i, (P i).totalDegree ≤ L) ∧
      ∀ (z : Z) (i : Fin (d L)),
        MvPolynomial.eval (fun l ↦ v l z) (P i) =
          evalCStarNet
            (discretizedCStarNet v coeff
              (fun j r ↦ ContinuousMap.const Z (b₀ j r))
              (fun j ↦ pointwiseLinearAct (act j)))
            (fun k ↦ ContinuousMap.const Z (x₀ k)) i z :=
  ⟨cstarNetPoly coeff act x₀ b₀,
   fun i ↦ totalDegree_cstarNetPoly_le coeff act x₀ b₀ i,
   fun z i ↦ eval_cstarNetPoly v coeff act x₀ b₀ i z⟩

private theorem prod_X_eq_monomial {k m : ℕ} (idx : Fin k → Fin m) :
    (∏ j : Fin k, (MvPolynomial.X (idx j) : MvPolynomial (Fin m) ℂ)) =
      MvPolynomial.monomial (∑ j : Fin k, Finsupp.single (idx j) 1) 1 := by
  induction k with
  | zero =>
    simp [MvPolynomial.monomial_zero']
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, ih (fun j ↦ idx j.castSucc), Fin.sum_univ_castSucc,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

private theorem sum_le_totalDegree_of_mem_support {m : ℕ} (p : MvPolynomial (Fin m) ℂ)
    {α : Fin m →₀ ℕ} (hsupp : α ∈ p.support) :
    (α.sum fun _ e ↦ e) ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree_eq]
  have hsup : Multiset.card (Finsupp.toMultiset α) ≤
      p.support.sup fun s : Fin m →₀ ℕ ↦ Multiset.card (Finsupp.toMultiset s) :=
    Finset.le_sup (f := fun s : Fin m →₀ ℕ ↦ Multiset.card (Finsupp.toMultiset s)) hsupp
  rw [Finsupp.card_toMultiset] at hsup
  exact hsup

/-- Exact total degree `L`: whenever the degree-`L` homogeneous coefficient of a monomial
`α : Fin m →₀ ℕ` of degree `L` is nonzero, the polynomial `cstarNetPoly coeff act x₀ b₀ i` has
total degree equal to `L`. -/
theorem totalDegree_cstarNetPoly_eq_of_coeff_ne_zero {d : ℕ → ℕ} {L m : ℕ}
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (x₀ : Fin (d 0) → ℂ) (b₀ : ∀ j : Fin L, Fin (d (j.1 + 1)) → ℂ)
    (i : Fin (d L)) (α : Fin m →₀ ℕ) (hα : (α.sum fun _ e ↦ e) = L)
    (hcoeff : (∑ idx ∈ Finset.univ.filter (fun idx : Fin L → Fin m ↦
      (∑ j : Fin L, Finsupp.single (idx j) 1) = α),
      topHomogCoeff coeff act x₀ idx i) ≠ 0) :
    (cstarNetPoly coeff act x₀ b₀ i).totalDegree = L := by
  refine le_antisymm (totalDegree_cstarNetPoly_le coeff act x₀ b₀ i) ?_
  have hmem : α ∈ (cstarNetPoly coeff act x₀ b₀ i).support := by
    rw [MvPolynomial.mem_support_iff, cstarNetPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hbiasZero : (cstarNetBiasPoly coeff act b₀ i).coeff α = 0 := by
      by_cases hL0 : L = 0
      · subst hL0
        simp [cstarNetBiasPoly]
      · by_contra hne
        have hsupp : α ∈ (cstarNetBiasPoly coeff act b₀ i).support :=
          MvPolynomial.mem_support_iff.mpr hne
        have hle := sum_le_totalDegree_of_mem_support _ hsupp
        have hlt := totalDegree_cstarNetBiasPoly_lt (Nat.one_le_iff_ne_zero.mpr hL0) coeff act b₀ i
        omega
    have htopCoeff : (cstarNetTopPoly coeff act x₀ i).coeff α =
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin L → Fin m ↦
          (∑ j : Fin L, Finsupp.single (idx j) 1) = α),
          topHomogCoeff coeff act x₀ idx i := by
      unfold cstarNetTopPoly
      simp only [MvPolynomial.coeff_sum, prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
      rw [← Finset.sum_filter]
    rw [htopCoeff, hbiasZero, add_zero]
    exact hcoeff
  calc
    L = α.sum fun _ e ↦ e := hα.symm
    _ ≤ (cstarNetPoly coeff act x₀ b₀ i).totalDegree :=
      sum_le_totalDegree_of_mem_support _ hmem

/-- Pure-power corollary: if the diagonal degree-`L` coefficient
`topHomogCoeff coeff act x₀ (fun _ ↦ l₀) i` for basis element `l₀ : Fin m` is nonzero, then
`cstarNetPoly coeff act x₀ b₀ i` has total degree equal to `L`. -/
theorem totalDegree_cstarNetPoly_eq_of_diag_ne_zero {d : ℕ → ℕ} {L m : ℕ}
    (coeff : ∀ j : Fin L, Fin m → Matrix (Fin (d (j.1 + 1))) (Fin (d j.1)) ℂ)
    (act : ∀ j : Fin L, (Fin (d (j.1 + 1)) → ℂ) →ₗ[ℂ] (Fin (d (j.1 + 1)) → ℂ))
    (x₀ : Fin (d 0) → ℂ) (b₀ : ∀ j : Fin L, Fin (d (j.1 + 1)) → ℂ)
    (i : Fin (d L)) (l₀ : Fin m)
    (hdiag : topHomogCoeff coeff act x₀ (fun _ ↦ l₀) i ≠ 0) :
    (cstarNetPoly coeff act x₀ b₀ i).totalDegree = L := by
  let α : Fin m →₀ ℕ := Finsupp.single l₀ L
  have hα : (α.sum fun _ e ↦ e) = L := by simp [α]
  have hfilter : Finset.univ.filter (fun idx : Fin L → Fin m ↦
      (∑ j : Fin L, Finsupp.single (idx j) 1) = α) = {fun _ ↦ l₀} := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, α]
    constructor
    · intro h
      funext j
      by_contra hne
      have heval : (∑ r : Fin L, Finsupp.single (idx r) 1) (idx j) =
          (Finsupp.single l₀ L) (idx j) := DFunLike.congr_fun h (idx j)
      have hzero : (Finsupp.single l₀ L) (idx j) = 0 :=
        Finsupp.single_eq_of_ne hne
      have hsumApply : ∀ s : Finset (Fin L),
          (∑ r ∈ s, Finsupp.single (idx r) 1) (idx j) =
            ∑ r ∈ s, (Finsupp.single (idx r) 1) (idx j) :=
        fun s ↦ Finset.induction_on s (by simp) fun a s ha _ ↦ by
          simp [Finset.sum_insert ha]
      rw [hzero, hsumApply] at heval
      have hpos : 0 < ∑ r : Fin L, (Finsupp.single (idx r) 1) (idx j) :=
        Finset.sum_pos' (fun r _ ↦ Nat.zero_le _) ⟨j, Finset.mem_univ j, by simp⟩
      omega
    · rintro rfl
      simp [Finset.sum_const]
  refine totalDegree_cstarNetPoly_eq_of_coeff_ne_zero coeff act x₀ b₀ i α hα ?_
  rw [hfilter, Finset.sum_singleton]
  exact hdiag

/-- Non-vacuity witness of genuine degree-`L` growth with depth `L`: a width-`1` linearized
discretized network with unit weights and identity activations realizes the monomial `X 0 ^ L` of
exact total degree `L` for every depth `L : ℕ`. -/
theorem degreeGrowthWitness_totalDegree (L : ℕ) :
    (cstarNetPoly (d := fun _ ↦ 1) (L := L) (m := 1)
      (fun _ _ ↦ 1) (fun _ ↦ LinearMap.id) (fun _ ↦ 1) (fun _ _ ↦ 0) 0).totalDegree = L := by
  refine totalDegree_cstarNetPoly_eq_of_diag_ne_zero _ _ _ _ 0 0 ?_
  induction L with
  | zero => simp [topHomogCoeff]
  | succ L ih =>
    rw [topHomogCoeff_succ]
    simp only [LinearMap.id_apply, Matrix.one_mulVec]
    exact ih

end PolynomialExpressiveness

section InteractionRepresentation

/-- Embed `C(Z, ℂ)` into `MeasureTheory.Lp ℂ ∞ μ` as a unital `⋆`-algebra homomorphism on a
compact Borel space `Z` equipped with a finite Borel measure `μ`. -/
noncomputable def toLpInftyStarAlgHom {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : MeasureTheory.Measure Z)
    [MeasureTheory.IsFiniteMeasure μ] :
    C(Z, ℂ) →⋆ₐ[ℂ] MeasureTheory.Lp ℂ ∞ μ where
  toFun w := ContinuousMap.toLp ∞ μ ℂ w
  map_one' := by
    apply MeasureTheory.Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) (1 : C(Z, ℂ)),
      MeasureTheory.Lp.coeFn_one (E := ℂ) (μ := μ)] with z h1 h2
    rw [h1, h2]
    rfl
  map_mul' w₁ w₂ := by
    apply MeasureTheory.Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) (w₁ * w₂),
      MeasureTheory.Lp.coeFn_mul (ContinuousMap.toLp ∞ μ ℂ w₁) (ContinuousMap.toLp ∞ μ ℂ w₂),
      ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) w₁,
      ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) w₂] with z h12 hm h1 h2
    rw [h12, hm, Pi.mul_apply, h1, h2]
    rfl
  map_zero' := map_zero _
  map_add' w₁ w₂ := map_add _ w₁ w₂
  commutes' c := by
    apply MeasureTheory.Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) (algebraMap ℂ C(Z, ℂ) c),
      MeasureTheory.Lp.coeFn_algebraMap (R := ℂ) (μ := μ) c] with z h1 h2
    rw [h1, h2]
    rfl
  map_star' w := by
    apply MeasureTheory.Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) (star w),
      MeasureTheory.Lp.coeFn_star (ContinuousMap.toLp ∞ μ ℂ w),
      ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) w] with z hs1 hs2 hw
    rw [hs1, hs2, Pi.star_apply, hw]
    rfl

/-- Multiplication operator representation `w ↦ (g ↦ w • g)` realizing `C(Z, ℂ)` as a unital
`⋆`-subalgebra of bounded linear operators `ℬ(L²(Z, μ))`. -/
noncomputable def mulOpStarAlgHom {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : MeasureTheory.Measure Z)
    [MeasureTheory.IsFiniteMeasure μ] :
    C(Z, ℂ) →⋆ₐ[ℂ] (MeasureTheory.Lp ℂ 2 μ →L[ℂ] MeasureTheory.Lp ℂ 2 μ) where
  toFun w := MeasureTheory.Lp.multiplicationOperator (toLpInftyStarAlgHom μ w)
  map_one' := by
    rw [map_one]
    have h1 : (1 : MeasureTheory.Lp ℂ ∞ μ) = algebraMap ℂ (MeasureTheory.Lp ℂ ∞ μ) 1 :=
      (map_one (algebraMap ℂ (MeasureTheory.Lp ℂ ∞ μ))).symm
    rw [h1, MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul]
    rfl
  map_mul' w₁ w₂ := by
    rw [map_mul, ← MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator]
    rfl
  map_zero' := by
    rw [map_zero, MeasureTheory.Lp.multiplicationOperator_zero]
  map_add' w₁ w₂ := by
    rw [map_add, MeasureTheory.Lp.multiplicationOperator_add]
  commutes' c := by
    have hc : toLpInftyStarAlgHom μ (algebraMap ℂ C(Z, ℂ) c) =
        algebraMap ℂ (MeasureTheory.Lp ℂ ∞ μ) c :=
      (toLpInftyStarAlgHom μ).commutes c
    rw [hc, MeasureTheory.Lp.multiplicationOperator_algebraMap]
    rfl
  map_star' w := by
    rw [map_star, ContinuousLinearMap.star_eq_adjoint,
      MeasureTheory.Lp.adjoint_multiplicationOperator]

/-- Action of the multiplication operator `mulOpStarAlgHom μ w` on `g ∈ L²(Z, μ)` via
`ContinuousMap.toLp`. -/
theorem mulOpStarAlgHom_apply {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : MeasureTheory.Measure Z)
    [MeasureTheory.IsFiniteMeasure μ] (w : C(Z, ℂ)) (g : MeasureTheory.Lp ℂ 2 μ) :
    mulOpStarAlgHom μ w g = ContinuousMap.toLp ∞ μ ℂ w • g := by
  unfold mulOpStarAlgHom toLpInftyStarAlgHom
  exact MeasureTheory.Lp.multiplicationOperator_apply (ContinuousMap.toLp ∞ μ ℂ w) g

/-- Almost-everywhere pointwise multiplication action `(mulOpStarAlgHom μ w g) z = w z * g z`. -/
theorem mulOpStarAlgHom_ae {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : MeasureTheory.Measure Z)
    [MeasureTheory.IsFiniteMeasure μ] (w : C(Z, ℂ)) (g : MeasureTheory.Lp ℂ 2 μ) :
    mulOpStarAlgHom μ w g =ᵐ[μ] fun z ↦ w z * g z := by
  have hdef : mulOpStarAlgHom μ w g =
      MeasureTheory.Lp.multiplicationOperator (ContinuousMap.toLp ∞ μ ℂ w) g := by
    unfold mulOpStarAlgHom toLpInftyStarAlgHom
    rfl
  rw [hdef]
  filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (ContinuousMap.toLp ∞ μ ℂ w) g,
    ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) w] with z hm hw
  rw [hm, hw, smul_eq_mul]

/-- Faithfulness of the multiplication operator representation: when `μ` gives positive measure to
nonempty open sets, `mulOpStarAlgHom μ` is injective. -/
theorem mulOpStarAlgHom_injective {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : MeasureTheory.Measure Z)
    [MeasureTheory.IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    Function.Injective (mulOpStarAlgHom μ) := by
  intro w₁ w₂ h
  apply ContinuousMap.toLp_injective (E := ℂ) (p := ∞) (𝕜 := ℂ) μ
  let oneL2 : MeasureTheory.Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ (1 : C(Z, ℂ))
  have h1 : mulOpStarAlgHom μ w₁ oneL2 = mulOpStarAlgHom μ w₂ oneL2 :=
    congrArg (fun T ↦ T oneL2) h
  apply MeasureTheory.Lp.ext
  filter_upwards [mulOpStarAlgHom_ae μ w₁ oneL2, mulOpStarAlgHom_ae μ w₂ oneL2,
    ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) (1 : C(Z, ℂ)),
    ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) w₁,
    ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) w₂] with z ha1 ha2 hone hw1 hw2
  have hz : mulOpStarAlgHom μ w₁ oneL2 z = mulOpStarAlgHom μ w₂ oneL2 z := by
    rw [h1]
  rw [ha1, ha2, hone, ContinuousMap.one_apply, mul_one, mul_one] at hz
  rw [hw1, hw2, hz]

/-- Diagonal matrix embedding `(Z → ℂ) →⋆ₐ[ℂ] Matrix Z Z ℂ` for a finite index space `Z`,
realizing `C(Z)` as diagonal matrices inside full `Z × Z` matrices. -/
def diagMatrixStarAlgHom (Z : Type*) [Fintype Z] [DecidableEq Z] :
    (Z → ℂ) →⋆ₐ[ℂ] Matrix Z Z ℂ where
  toFun w := Matrix.diagonal w
  map_one' := Matrix.diagonal_one
  map_mul' w₁ w₂ := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal, Matrix.mul_apply]
    · simp [Matrix.diagonal, Matrix.mul_apply, hij]
  map_zero' := Matrix.diagonal_zero
  map_add' w₁ w₂ := (Matrix.diagonal_add w₁ w₂).symm
  commutes' c := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal, Matrix.algebraMap_eq_diagonal]
    · simp [Matrix.diagonal, Matrix.algebraMap_eq_diagonal, hij]
  map_star' w := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal]
    · have hji : ¬j = i := Ne.symm hij
      simp [Matrix.diagonal, hij, hji]

/-- The diagonal matrix embedding `diagMatrixStarAlgHom Z` is injective. -/
theorem diagMatrixStarAlgHom_injective (Z : Type*) [Fintype Z] [DecidableEq Z] :
    Function.Injective (diagMatrixStarAlgHom Z) := by
  intro w₁ w₂ h
  funext z
  have hz := congr_fun (congr_fun h z) z
  simpa [diagMatrixStarAlgHom] using hz

/-- Strict enlargement when `2 ≤ Fintype.card Z`: off-diagonal matrices lie outside the image of
`diagMatrixStarAlgHom Z`, enabling noncommutative cross-model interaction. -/
theorem diagMatrixStarAlgHom_not_surjective {Z : Type*} [Fintype Z] [DecidableEq Z]
    (hcard : 2 ≤ Fintype.card Z) :
    ¬ Function.Surjective (diagMatrixStarAlgHom Z) := by
  intro hsurj
  obtain ⟨z₁, z₂, hne⟩ := Fintype.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
  let M : Matrix Z Z ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  obtain ⟨w, hw⟩ := hsurj M
  have h12 : diagMatrixStarAlgHom Z w z₁ z₂ = M z₁ z₂ := congr_fun (congr_fun hw z₁) z₂
  simp only [diagMatrixStarAlgHom, StarAlgHom.coe_mk, Matrix.diagonal_apply_ne _ hne, M,
    Matrix.of_apply, hne, ↓reduceIte, zero_ne_one] at h12

end InteractionRepresentation

end Papers.arxiv_2402_02637
