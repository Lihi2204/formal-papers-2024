module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camille Castera, Peter Ochs, "From Learning
   to Optimize to Learning Optimization Algorithms", arXiv:2405.18222 (v3),
   https://arxiv.org/abs/2405.18222v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.HeavyBall
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2405_18222.Transformations

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Generic Learned Optimization Algorithm Framework and Classical Algorithms

This module formalizes the generic Learned Optimization Algorithm (LOA) framework, its stateful
extension, modular translation and permutation equivariance principles, and the equivariance and
non-equivariance properties summarized in the algorithm comparison table of Castera and Ochs
(`arXiv:2405.18222v3`).

## Main declarations

* Generic LOA and stateful extension:
  `Papers.arxiv_2405_18222.GenericLoa`, `Papers.arxiv_2405_18222.genericLoaStep`,
  `Papers.arxiv_2405_18222.genericLoaPair`, `Papers.arxiv_2405_18222.genericLoaIter`,
  `Papers.arxiv_2405_18222.StateLoa`, `Papers.arxiv_2405_18222.stateLoaStep`,
  `Papers.arxiv_2405_18222.stateLoaPair`, `Papers.arxiv_2405_18222.stateLoaIter`,
  `Papers.arxiv_2405_18222.GenericLoa.toStateLoa`,
  `Papers.arxiv_2405_18222.genericLoaIter_eq_toStateLoaIter`,
  `Papers.arxiv_2405_18222.genericLoaIter_translation_equiv_of_oracle_invariant`,
  `Papers.arxiv_2405_18222.genericLoaIter_perm_equiv_of_equivariant`.
* Gradient Descent and Heavy-Ball:
  `Papers.arxiv_2405_18222.gdStep`, `Papers.arxiv_2405_18222.gdIter`,
  `Papers.arxiv_2405_18222.gdGenericLoa`, `Papers.arxiv_2405_18222.gdGenericLoa_iter_eq`,
  `Papers.arxiv_2405_18222.hbStep`, `Papers.arxiv_2405_18222.hbPair`,
  `Papers.arxiv_2405_18222.hbIter`, `Papers.arxiv_2405_18222.hbGenericLoa`,
  `Papers.arxiv_2405_18222.hbGenericLoa_iter_eq`,
  `Papers.arxiv_2405_18222.hbIter_eq_heavyBallIter`,
  `Papers.arxiv_2405_18222.gdIter_eq_hbIter_zero`,
  plus all five transformation properties (translation, permutation, orthogonal, tuned and untuned
  geometric and function rescaling) for both GD and HB.
* Newton's Method:
  `Papers.arxiv_2405_18222.newtonStep`, `Papers.arxiv_2405_18222.newtonIter`,
  preservation of Hessian invertibility, equivariance under all five transformations, and the
  concrete quadratic benchmark `Papers.arxiv_2405_18222.newtonIter_half_norm_sq`.
* Simplified ADAM:
  `Papers.arxiv_2405_18222.AdamPaperState`,
  `Papers.arxiv_2405_18222.hadamardMul`, `Papers.arxiv_2405_18222.coordSqrt`,
  `Papers.arxiv_2405_18222.coordDiv`,
  `Papers.arxiv_2405_18222.adamPaperStep`, `Papers.arxiv_2405_18222.adamPaperStateIter`,
  `Papers.arxiv_2405_18222.adamPaperIter`, `Papers.arxiv_2405_18222.adamGenericLoa`,
  `Papers.arxiv_2405_18222.adamGenericLoa_iter_eq`,
  translation equivariance, permutation equivariance, orthogonal equivariance failure
  (`Papers.arxiv_2405_18222.not_orthEquiv_adamPaperIter`), tuned geometric rescaling and
  fixed-step-size failure, and function rescaling invariance.

## Source correspondence

From `arxiv.tex`:

* `sec::mathformalism`, `algo::GenL2O`, `eq::HB`: `GenericLoa`, `genericLoaIter`, `hbIter`,
  `hbGenericLoa`.
* `sec::ourL2O` (footnote): `StateLoa`, `GenericLoa.toStateLoa`.
* `sec::principles`, `princ::main`–`princ::scale`, `tab::equiv`:
  `genericLoaIter_translation_equiv_of_oracle_invariant`,
  `genericLoaIter_perm_equiv_of_equivariant`, and the transformation theorems across GD, HB,
  Newton, and ADAM.
* `app:PrincOtherAlgos`, Remark 1: GD, HB, Newton, and simplified ADAM equivariance proofs and
  counterexamples.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_18222

open scoped Gradient InnerProductSpace Matrix

/-! ### Generic LOA Framework and Stateful Extension -/

section GenericLoaFramework

/-- Generic Learned Optimization Algorithm (LOA) architecture with problem dimension `n`, internal
state type `State`, oracle feature count `ni`, model output feature count `m`, learned parameter
dimension `p`, and user hyperparameter count `nh`. -/
structure GenericLoa (n : ℕ) (State : Type*) (ni m p nh : ℕ) where
  /-- Oracle collecting problem features at `(f, x_k, S_k)`. -/
  oracle : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → State →
    Matrix (Fin n) (Fin ni) ℝ
  /-- Parametric model mapping `(θ, I_k)` to prediction `y_k`. -/
  predModel : (Fin p → ℝ) → Matrix (Fin n) (Fin ni) ℝ → Matrix (Fin n) (Fin m) ℝ
  /-- Update rule mapping `(I_k, y_k, Γ)` to the step increment `x_{k+1} - x_k`. -/
  update : Matrix (Fin n) (Fin ni) ℝ → Matrix (Fin n) (Fin m) ℝ → (Fin nh → ℝ) →
    EuclideanSpace ℝ (Fin n)
  /-- Storage rule updating the state from `(S_k, x_k, I_k, y_k)`. -/
  storage : State → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin ni) ℝ →
    Matrix (Fin n) (Fin m) ℝ → State

/-- One iteration step of a `GenericLoa` on `(x_k, S_k)`. -/
def genericLoaStep {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : GenericLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (xs : EuclideanSpace ℝ (Fin n) × State) :
    EuclideanSpace ℝ (Fin n) × State :=
  let I := alg.oracle f xs.1 xs.2
  let y := alg.predModel θ I
  (xs.1 + alg.update I y Γ, alg.storage xs.2 xs.1 I y)

lemma genericLoaStep_def {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : GenericLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (xs : EuclideanSpace ℝ (Fin n) × State) :
    genericLoaStep alg f θ Γ xs =
      let I := alg.oracle f xs.1 xs.2
      let y := alg.predModel θ I
      (xs.1 + alg.update I y Γ, alg.storage xs.2 xs.1 I y) :=
  rfl

@[simp, grind =]
lemma genericLoaStep_fst {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : GenericLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (xs : EuclideanSpace ℝ (Fin n) × State) :
    (genericLoaStep alg f θ Γ xs).1 =
      xs.1 + alg.update (alg.oracle f xs.1 xs.2)
        (alg.predModel θ (alg.oracle f xs.1 xs.2)) Γ :=
  rfl

@[simp, grind =]
lemma genericLoaStep_snd {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : GenericLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (xs : EuclideanSpace ℝ (Fin n) × State) :
    (genericLoaStep alg f θ Γ xs).2 =
      alg.storage xs.2 xs.1 (alg.oracle f xs.1 xs.2)
        (alg.predModel θ (alg.oracle f xs.1 xs.2)) :=
  rfl

/-- Iterate-state pair `(x_k, S_k)` after `k` steps of `GenericLoa`. -/
def genericLoaPair {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : GenericLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : State)
    (k : ℕ) : EuclideanSpace ℝ (Fin n) × State :=
  (genericLoaStep alg f θ Γ)^[k] (x₀, s₀)

lemma genericLoaPair_def {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : GenericLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : State)
    (k : ℕ) :
    genericLoaPair alg f θ Γ x₀ s₀ k = (genericLoaStep alg f θ Γ)^[k] (x₀, s₀) :=
  rfl

@[simp, grind =]
lemma genericLoaPair_zero {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : GenericLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : State) :
    genericLoaPair alg f θ Γ x₀ s₀ 0 = (x₀, s₀) :=
  rfl

lemma genericLoaPair_succ {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : GenericLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : State)
    (k : ℕ) :
    genericLoaPair alg f θ Γ x₀ s₀ (k + 1) =
      genericLoaStep alg f θ Γ (genericLoaPair alg f θ Γ x₀ s₀ k) :=
  Function.iterate_succ_apply' (genericLoaStep alg f θ Γ) k (x₀, s₀)

/-- The `k`-th iterate `x_k` generated by `GenericLoa`. -/
def genericLoaIter {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : GenericLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : State)
    (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (genericLoaPair alg f θ Γ x₀ s₀ k).1

lemma genericLoaIter_def {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : GenericLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : State)
    (k : ℕ) :
    genericLoaIter alg f θ Γ x₀ s₀ k = (genericLoaPair alg f θ Γ x₀ s₀ k).1 :=
  rfl

@[simp, grind =]
lemma genericLoaIter_zero {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : GenericLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : State) :
    genericLoaIter alg f θ Γ x₀ s₀ 0 = x₀ :=
  rfl

/-- Stateful extension of `GenericLoa` where the oracle may access `Γ` and the update and storage
rules may inspect `(f, S_k)`. -/
structure StateLoa (n : ℕ) (State : Type*) (ni m p nh : ℕ) where
  /-- Oracle collecting features from `(f, x_k, S_k, Γ)`. -/
  oracle : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → State →
    (Fin nh → ℝ) → Matrix (Fin n) (Fin ni) ℝ
  /-- Parametric model mapping `(θ, I_k)` to prediction `y_k`. -/
  predModel : (Fin p → ℝ) → Matrix (Fin n) (Fin ni) ℝ → Matrix (Fin n) (Fin m) ℝ
  /-- Update rule mapping `(f, S_k, I_k, y_k, Γ)` to the step increment `x_{k+1} - x_k`. -/
  update : (EuclideanSpace ℝ (Fin n) → ℝ) → State → Matrix (Fin n) (Fin ni) ℝ →
    Matrix (Fin n) (Fin m) ℝ → (Fin nh → ℝ) → EuclideanSpace ℝ (Fin n)
  /-- Storage rule updating the state from `(f, S_k, x_k, I_k, y_k)`. -/
  storage : (EuclideanSpace ℝ (Fin n) → ℝ) → State → EuclideanSpace ℝ (Fin n) →
    Matrix (Fin n) (Fin ni) ℝ → Matrix (Fin n) (Fin m) ℝ → State

/-- One iteration step of a `StateLoa` on `(x_k, S_k)`. -/
def stateLoaStep {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : StateLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (xs : EuclideanSpace ℝ (Fin n) × State) :
    EuclideanSpace ℝ (Fin n) × State :=
  let I := alg.oracle f xs.1 xs.2 Γ
  let y := alg.predModel θ I
  (xs.1 + alg.update f xs.2 I y Γ, alg.storage f xs.2 xs.1 I y)

lemma stateLoaStep_def {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : StateLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (xs : EuclideanSpace ℝ (Fin n) × State) :
    stateLoaStep alg f θ Γ xs =
      let I := alg.oracle f xs.1 xs.2 Γ
      let y := alg.predModel θ I
      (xs.1 + alg.update f xs.2 I y Γ, alg.storage f xs.2 xs.1 I y) :=
  rfl

/-- Iterate-state pair `(x_k, S_k)` after `k` steps of `StateLoa`. -/
def stateLoaPair {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : StateLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : State)
    (k : ℕ) : EuclideanSpace ℝ (Fin n) × State :=
  (stateLoaStep alg f θ Γ)^[k] (x₀, s₀)

lemma stateLoaPair_def {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : StateLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : State)
    (k : ℕ) :
    stateLoaPair alg f θ Γ x₀ s₀ k = (stateLoaStep alg f θ Γ)^[k] (x₀, s₀) :=
  rfl

lemma stateLoaPair_succ {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : StateLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : State)
    (k : ℕ) :
    stateLoaPair alg f θ Γ x₀ s₀ (k + 1) =
      stateLoaStep alg f θ Γ (stateLoaPair alg f θ Γ x₀ s₀ k) :=
  Function.iterate_succ_apply' (stateLoaStep alg f θ Γ) k (x₀, s₀)

/-- The `k`-th iterate `x_k` generated by `StateLoa`. -/
def stateLoaIter {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : StateLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : State)
    (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (stateLoaPair alg f θ Γ x₀ s₀ k).1

lemma stateLoaIter_def {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : StateLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : State)
    (k : ℕ) :
    stateLoaIter alg f θ Γ x₀ s₀ k = (stateLoaPair alg f θ Γ x₀ s₀ k).1 :=
  rfl

/-- Canonical embedding of a `GenericLoa` into `StateLoa`. -/
def GenericLoa.toStateLoa {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : GenericLoa n State ni m p nh) : StateLoa n State ni m p nh where
  oracle f x s _ := alg.oracle f x s
  predModel := alg.predModel
  update _ _ I y Γ := alg.update I y Γ
  storage _ s x I y := alg.storage s x I y

/-- Iterates of a `GenericLoa` coincide with iterates of `alg.toStateLoa`. -/
theorem genericLoaIter_eq_toStateLoaIter {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : GenericLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : State)
    (k : ℕ) :
    genericLoaIter alg f θ Γ x₀ s₀ k = stateLoaIter alg.toStateLoa f θ Γ x₀ s₀ k := by
  have hpair :
      genericLoaPair alg f θ Γ x₀ s₀ k = stateLoaPair alg.toStateLoa f θ Γ x₀ s₀ k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [genericLoaPair_succ, stateLoaPair_succ, ih]
      rfl
  rw [genericLoaIter_def, stateLoaIter_def, hpair]

/-- Modular translation equivariance principle for `GenericLoa`: if the oracle is translation
invariant under a state transformation `tState` and storage commutes with `(· + v)` and `tState`,
then `genericLoaIter` is translation equivariant. -/
theorem genericLoaIter_translation_equiv_of_oracle_invariant
    {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : GenericLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (tState : State → State)
    (horacle : ∀ x s, alg.oracle (translateObj v f) (x + v) (tState s) = alg.oracle f x s)
    (hstorage : ∀ x s I y,
      alg.storage (tState s) (x + v) I y = tState (alg.storage s x I y))
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : State)
    (k : ℕ) :
    genericLoaIter alg (translateObj v f) θ Γ (x₀ + v) (tState s₀) k =
      genericLoaIter alg f θ Γ x₀ s₀ k + v := by
  have hpair :
      genericLoaPair alg (translateObj v f) θ Γ (x₀ + v) (tState s₀) k =
        ((genericLoaPair alg f θ Γ x₀ s₀ k).1 + v,
          tState (genericLoaPair alg f θ Γ x₀ s₀ k).2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [genericLoaPair_succ, genericLoaPair_succ, ih]
      apply Prod.ext
      · simp only [genericLoaStep_fst, horacle]
        abel
      · simp only [genericLoaStep_snd, horacle, hstorage]
  rw [genericLoaIter_def, genericLoaIter_def, hpair]

private lemma permMap_add {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    permMap σ (x + y) = permMap σ x + permMap σ y := by
  ext i
  simp [permMap_apply]

/-- Modular permutation equivariance principle for `GenericLoa`: if oracle, model, update, and
storage are equivariant under coordinate permutation `σ` (with state map `pState`), then
`genericLoaIter` is permutation equivariant. -/
theorem genericLoaIter_perm_equiv_of_equivariant
    {n : ℕ} {State : Type*} {ni m p nh : ℕ}
    (alg : GenericLoa n State ni m p nh) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : Equiv.Perm (Fin n)) (pState : State → State)
    (θ : Fin p → ℝ) (Γ : Fin nh → ℝ)
    (horacle : ∀ x s,
      alg.oracle (permObj σ f) (permMap σ x) (pState s) = σ.permMatrix ℝ * alg.oracle f x s)
    (hmodel : ∀ I,
      alg.predModel θ (σ.permMatrix ℝ * I) = σ.permMatrix ℝ * alg.predModel θ I)
    (hupdate : ∀ I y,
      alg.update (σ.permMatrix ℝ * I) (σ.permMatrix ℝ * y) Γ = permMap σ (alg.update I y Γ))
    (hstorage : ∀ x s I y,
      alg.storage (pState s) (permMap σ x) (σ.permMatrix ℝ * I) (σ.permMatrix ℝ * y) =
        pState (alg.storage s x I y))
    (x₀ : EuclideanSpace ℝ (Fin n)) (s₀ : State) (k : ℕ) :
    genericLoaIter alg (permObj σ f) θ Γ (permMap σ x₀) (pState s₀) k =
      permMap σ (genericLoaIter alg f θ Γ x₀ s₀ k) := by
  have hpair :
      genericLoaPair alg (permObj σ f) θ Γ (permMap σ x₀) (pState s₀) k =
        (permMap σ (genericLoaPair alg f θ Γ x₀ s₀ k).1,
          pState (genericLoaPair alg f θ Γ x₀ s₀ k).2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [genericLoaPair_succ, genericLoaPair_succ, ih]
      apply Prod.ext
      · simp only [genericLoaStep_fst, horacle, hmodel, hupdate, permMap_add]
      · simp only [genericLoaStep_snd, horacle, hmodel, hstorage]
  rw [genericLoaIter_def, genericLoaIter_def, hpair]

end GenericLoaFramework

/-! ### Gradient Descent and Heavy-Ball -/

section GradientDescentAndHeavyBall

/-- One step of Gradient Descent with step-size `γ`. -/
noncomputable def gdStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - γ • ∇ f x

lemma gdStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    gdStep f γ x = x - γ • ∇ f x :=
  rfl

/-- The `k`-th iterate of Gradient Descent initialized at `x₀`. -/
noncomputable def gdIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (gdStep f γ)^[k] x₀

lemma gdIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gdIter f γ x₀ k = (gdStep f γ)^[k] x₀ :=
  rfl

@[simp, grind =]
lemma gdIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    gdIter f γ x₀ 0 = x₀ :=
  rfl

lemma gdIter_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gdIter f γ x₀ (k + 1) = gdStep f γ (gdIter f γ x₀ k) :=
  Function.iterate_succ_apply' (gdStep f γ) k x₀

/-- Gradient Descent expressed as an instance of `GenericLoa`. -/
noncomputable def gdGenericLoa (n : ℕ) : GenericLoa n PUnit 1 0 0 1 where
  oracle f x _ := Matrix.of fun i _ ↦ ∇ f x i
  predModel _ _ := 0
  update I _ Γ := WithLp.toLp 2 (fun i ↦ -(Γ 0 * I i 0))
  storage s _ _ _ := s

/-- `gdGenericLoa` reproduces `gdIter` for hyperparameter `Γ = ![γ]`. -/
theorem gdGenericLoa_iter_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : Fin 0 → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    genericLoaIter (gdGenericLoa n) f θ ![γ] x₀ PUnit.unit k = gdIter f γ x₀ k := by
  have hpair :
      genericLoaPair (gdGenericLoa n) f θ ![γ] x₀ PUnit.unit k = (gdIter f γ x₀ k, PUnit.unit) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [genericLoaPair_succ, ih, gdIter_succ]
      apply Prod.ext
      · ext i
        simp [gdGenericLoa, gdStep_def, sub_eq_add_neg]
      · rfl
  rw [genericLoaIter_def, hpair]

/-- One step of the Heavy-Ball method on `(x_k, x_{k-1})` with momentum `α` and step-size `γ`. -/
noncomputable def hbStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (p.1 + α • (p.1 - p.2) - γ • ∇ f p.1, p.1)

lemma hbStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    hbStep f α γ p = (p.1 + α • (p.1 - p.2) - γ • ∇ f p.1, p.1) :=
  rfl

@[simp, grind =]
lemma hbStep_fst {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (hbStep f α γ p).1 = p.1 + α • (p.1 - p.2) - γ • ∇ f p.1 :=
  rfl

@[simp, grind =]
lemma hbStep_snd {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (hbStep f α γ p).2 = p.1 :=
  rfl

/-- State-pair sequence `(x_k, x_{k-1})` generated by the Heavy-Ball iteration. -/
noncomputable def hbPair {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (hbStep f α γ)^[k] (x₀, xNeg1)

lemma hbPair_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hbPair f α γ x₀ xNeg1 k = (hbStep f α γ)^[k] (x₀, xNeg1) :=
  rfl

@[simp, grind =]
lemma hbPair_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) :
    hbPair f α γ x₀ xNeg1 0 = (x₀, xNeg1) :=
  rfl

lemma hbPair_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hbPair f α γ x₀ xNeg1 (k + 1) = hbStep f α γ (hbPair f α γ x₀ xNeg1 k) :=
  Function.iterate_succ_apply' (hbStep f α γ) k (x₀, xNeg1)

/-- The `k`-th Heavy-Ball iterate `x_k` initialized at `(x₀, xNeg1)`. -/
noncomputable def hbIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (hbPair f α γ x₀ xNeg1 k).1

lemma hbIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hbIter f α γ x₀ xNeg1 k = (hbPair f α γ x₀ xNeg1 k).1 :=
  rfl

@[simp, grind =]
lemma hbIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) :
    hbIter f α γ x₀ xNeg1 0 = x₀ :=
  rfl

lemma hbIter_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hbIter f α γ x₀ xNeg1 (k + 1) =
      (hbPair f α γ x₀ xNeg1 k).1 + α • ((hbPair f α γ x₀ xNeg1 k).1 -
        (hbPair f α γ x₀ xNeg1 k).2) - γ • ∇ f (hbPair f α γ x₀ xNeg1 k).1 := by
  rw [hbIter_def, hbPair_succ, hbStep_fst]

/-- Heavy-Ball method expressed as an instance of `GenericLoa`. -/
noncomputable def hbGenericLoa (n : ℕ) :
    GenericLoa n (EuclideanSpace ℝ (Fin n)) 2 0 0 2 where
  oracle f x xPrev := Matrix.of fun i j ↦ if j = 0 then x i - xPrev i else ∇ f x i
  predModel _ _ := 0
  update I _ Γ := WithLp.toLp 2 (fun i ↦ Γ 0 * I i 0 - Γ 1 * I i 1)
  storage _ x _ _ := x

/-- `hbGenericLoa` reproduces `hbIter` for hyperparameter `Γ = ![α, γ]`. -/
theorem hbGenericLoa_iter_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (θ : Fin 0 → ℝ)
    (α γ : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    genericLoaIter (hbGenericLoa n) f θ ![α, γ] x₀ xNeg1 k = hbIter f α γ x₀ xNeg1 k := by
  have hpair :
      genericLoaPair (hbGenericLoa n) f θ ![α, γ] x₀ xNeg1 k = hbPair f α γ x₀ xNeg1 k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [genericLoaPair_succ, hbPair_succ, ih]
      apply Prod.ext
      · ext i
        simp [hbGenericLoa, hbStep_fst]
        ring
      · rfl
  rw [genericLoaIter_def, hbIter_def, hpair]

/-- Exact equivalence between `hbIter` and `Optimization.heavyBallIter` with swapped parameter
order `(γ, α)`. -/
theorem hbIter_eq_heavyBallIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hbIter f α γ x₀ xNeg1 k = Optimization.heavyBallIter (∇ f) γ α x₀ xNeg1 k := by
  have hpair :
      hbPair f α γ x₀ xNeg1 k = Optimization.heavyBallPair (∇ f) γ α x₀ xNeg1 k := by
    induction k with
    | zero => rw [hbPair_zero, Optimization.heavyBallPair_zero]
    | succ k ih =>
      rw [hbPair_succ, Optimization.heavyBallPair_succ, ih]
      apply Prod.ext
      · rw [hbStep_fst, Optimization.heavyBallStep_fst]
        abel
      · rw [hbStep_snd, Optimization.heavyBallStep_snd]
  rw [hbIter_def, Optimization.heavyBallIter_def, hpair]

/-- Gradient Descent coincides with Heavy-Ball at zero momentum `α = 0`. -/
theorem gdIter_eq_hbIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gdIter f γ x₀ k = hbIter f 0 γ x₀ x₀ k := by
  have hfst : ∀ k, (hbPair f 0 γ x₀ x₀ k).1 = gdIter f γ x₀ k := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [hbPair_succ, hbStep_fst, ih, gdIter_succ, gdStep_def, zero_smul, add_zero]
  exact (hfst k).symm

private lemma orthMap_add {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    orthMap P (x + y) = orthMap P x + orthMap P y := by
  ext i
  simp [orthMap_apply, Matrix.mulVec_add]

private lemma orthMap_sub {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    orthMap P (x - y) = orthMap P x - orthMap P y := by
  ext i
  simp [orthMap_apply, Matrix.mulVec_sub]

private lemma orthMap_smul {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    orthMap P (c • x) = c • orthMap P x := by
  ext i
  simp [orthMap_apply, Matrix.mulVec_smul]

private lemma permMatrix_mul_apply {n m : ℕ} (σ : Equiv.Perm (Fin n))
    (I : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    (σ.permMatrix ℝ * I) i j = I (σ i) j := by
  simp [Matrix.mul_apply]

/-- Translation equivariance of Gradient Descent. -/
theorem gdIter_translateObj {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gdIter (translateObj v f) γ (x₀ + v) k = gdIter f γ x₀ k + v := by
  rw [← gdGenericLoa_iter_eq f Fin.elim0 γ x₀ k,
    ← gdGenericLoa_iter_eq (translateObj v f) Fin.elim0 γ (x₀ + v) k]
  exact genericLoaIter_translation_equiv_of_oracle_invariant (gdGenericLoa n) f v
    (id : PUnit.{1} → PUnit.{1})
    (fun x _ ↦ by
      ext i j
      simp [gdGenericLoa, gradient_translateObj])
    (fun _ _ _ _ ↦ rfl) Fin.elim0 ![γ] x₀ (PUnit.unit : PUnit.{1}) k

/-- Translation equivariance of Heavy-Ball. -/
theorem hbIter_translateObj {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hbIter (translateObj v f) α γ (x₀ + v) (xNeg1 + v) k = hbIter f α γ x₀ xNeg1 k + v := by
  rw [← hbGenericLoa_iter_eq f Fin.elim0 α γ x₀ xNeg1 k,
    ← hbGenericLoa_iter_eq (translateObj v f) Fin.elim0 α γ (x₀ + v) (xNeg1 + v) k]
  exact genericLoaIter_translation_equiv_of_oracle_invariant (hbGenericLoa n) f v (· + v)
    (fun x s ↦ by
      ext i j
      fin_cases j <;> simp [hbGenericLoa, gradient_translateObj])
    (fun _ _ _ _ ↦ rfl) Fin.elim0 ![α, γ] x₀ xNeg1 k

/-- Permutation equivariance of Gradient Descent. -/
theorem gdIter_permObj {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gdIter (permObj σ f) γ (permMap σ x₀) k = permMap σ (gdIter f γ x₀ k) := by
  rw [← gdGenericLoa_iter_eq f Fin.elim0 γ x₀ k,
    ← gdGenericLoa_iter_eq (permObj σ f) Fin.elim0 γ (permMap σ x₀) k]
  exact genericLoaIter_perm_equiv_of_equivariant (gdGenericLoa n) f σ
    (id : PUnit.{1} → PUnit.{1}) Fin.elim0 ![γ]
    (fun x _ ↦ by
      ext i j
      rw [permMatrix_mul_apply]
      simp [gdGenericLoa, gradient_permObj, permMap_apply])
    (fun I ↦ by ext i j; fin_cases j)
    (fun I _ ↦ by
      ext i
      simp [gdGenericLoa, permMap_apply, permMatrix_mul_apply])
    (fun _ _ _ _ ↦ rfl) x₀ (PUnit.unit : PUnit.{1}) k

/-- Permutation equivariance of Heavy-Ball. -/
theorem hbIter_permObj {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α γ : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hbIter (permObj σ f) α γ (permMap σ x₀) (permMap σ xNeg1) k =
      permMap σ (hbIter f α γ x₀ xNeg1 k) := by
  rw [← hbGenericLoa_iter_eq f Fin.elim0 α γ x₀ xNeg1 k,
    ← hbGenericLoa_iter_eq (permObj σ f) Fin.elim0 α γ (permMap σ x₀) (permMap σ xNeg1) k]
  exact genericLoaIter_perm_equiv_of_equivariant (hbGenericLoa n) f σ (permMap σ)
    Fin.elim0 ![α, γ]
    (fun x s ↦ by
      ext i j
      rw [permMatrix_mul_apply]
      fin_cases j <;>
        simp [hbGenericLoa, gradient_permObj, permMap_apply])
    (fun I ↦ by ext i j; fin_cases j)
    (fun I _ ↦ by
      ext i
      simp [hbGenericLoa, permMap_apply, permMatrix_mul_apply])
    (fun _ _ _ _ ↦ rfl) x₀ xNeg1 k

/-- Orthogonal equivariance of Gradient Descent. -/
theorem gdIter_orthObj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gdIter (orthObj P f) γ (orthMap P x₀) k = orthMap P (gdIter f γ x₀ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gdIter_succ, gdIter_succ, ih, gdStep_def, gdStep_def, gradient_orthObj hP,
      orthMap_sub, orthMap_smul]

/-- Orthogonal equivariance of Heavy-Ball. -/
theorem hbIter_orthObj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (α γ : ℝ) (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hbIter (orthObj P f) α γ (orthMap P x₀) (orthMap P xNeg1) k =
      orthMap P (hbIter f α γ x₀ xNeg1 k) := by
  have hpair :
      hbPair (orthObj P f) α γ (orthMap P x₀) (orthMap P xNeg1) k =
        (orthMap P (hbPair f α γ x₀ xNeg1 k).1,
          orthMap P (hbPair f α γ x₀ xNeg1 k).2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hbPair_succ, hbPair_succ, ih]
      apply Prod.ext
      · simp only [hbStep_fst, gradient_orthObj hP, orthMap_add, orthMap_sub, orthMap_smul]
      · simp only [hbStep_snd]
  rw [hbIter_def, hbIter_def, hpair]

/-- Tuned geometric rescaling equivariance of Gradient Descent with step-size `c ^ 2 * γ`. -/
theorem gdIter_geomScale_tuned {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gdIter (geomScaleObj c f) (c ^ 2 * γ) (c • x₀) k = c • gdIter f γ x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gdIter_succ, gdIter_succ, ih, gdStep_def, gdStep_def, gradient_geomScaleObj hc]
    rw [smul_smul, show (c ^ 2 * γ) * c⁻¹ = c * γ by field_simp [hc], ← smul_smul, smul_sub]

/-- Tuned geometric rescaling equivariance of Heavy-Ball with hyperparameters `(α, c ^ 2 * γ)`. -/
theorem hbIter_geomScale_tuned {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hbIter (geomScaleObj c f) α (c ^ 2 * γ) (c • x₀) (c • xNeg1) k =
      c • hbIter f α γ x₀ xNeg1 k := by
  have hpair :
      hbPair (geomScaleObj c f) α (c ^ 2 * γ) (c • x₀) (c • xNeg1) k =
        (c • (hbPair f α γ x₀ xNeg1 k).1, c • (hbPair f α γ x₀ xNeg1 k).2) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hbPair_succ, hbPair_succ, ih]
      apply Prod.ext
      · simp only [hbStep_fst, gradient_geomScaleObj hc]
        rw [smul_smul, show (c ^ 2 * γ) * c⁻¹ = c * γ by field_simp [hc], ← smul_smul,
          ← smul_sub, smul_comm α c, ← smul_add, ← smul_sub]
      · simp only [hbStep_snd]
  rw [hbIter_def, hbIter_def, hpair]

/-- Tuned function rescaling invariance of Gradient Descent with step-size `c⁻¹ * γ`. -/
theorem gdIter_funcScale_tuned {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    gdIter (funcScaleObj c f) (c⁻¹ * γ) x₀ k = gdIter f γ x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gdIter_succ, gdIter_succ, ih, gdStep_def, gdStep_def, gradient_funcScaleObj]
    rw [smul_smul, show (c⁻¹ * γ) * c = γ by field_simp [hc]]

/-- Tuned function rescaling invariance of Heavy-Ball with hyperparameters `(α, c⁻¹ * γ)`. -/
theorem hbIter_funcScale_tuned {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (α γ : ℝ)
    (x₀ xNeg1 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hbIter (funcScaleObj c f) α (c⁻¹ * γ) x₀ xNeg1 k = hbIter f α γ x₀ xNeg1 k := by
  have hpair :
      hbPair (funcScaleObj c f) α (c⁻¹ * γ) x₀ xNeg1 k = hbPair f α γ x₀ xNeg1 k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hbPair_succ, hbPair_succ, ih]
      apply Prod.ext
      · simp only [hbStep_fst, gradient_funcScaleObj]
        rw [smul_smul, show (c⁻¹ * γ) * c = γ by field_simp [hc]]
      · simp only [hbStep_snd]
  rw [hbIter_def, hbIter_def, hpair]

private lemma gradient_half_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = x := by
  have h := TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin n)) 1 0 x
  simpa using h

private noncomputable def stdZeroVec (n : ℕ) (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩

private lemma stdZeroVec_apply (n : ℕ) (hn : 1 ≤ n) : stdZeroVec n hn ⟨0, hn⟩ = 1 := by
  simp [stdZeroVec]

private lemma halfNormSq_witness_ne {n : ℕ} (hn : 1 ≤ n)
    (u v : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : u (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (stdZeroVec n hn) ⟨0, hn⟩ ≠
      v (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (stdZeroVec n hn) ⟨0, hn⟩) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)),
      IsObjFn f ∧ u f x₀ ≠ v f x₀ :=
  ⟨_, _, isObjFn_half_norm_sq, fun hEq ↦ h (congrArg (fun w ↦ w ⟨0, hn⟩) hEq)⟩

/-- Fixed-`γ` geometric rescaling equivariance fails for Gradient Descent whenever `c > 0`,
`c ≠ 1`, `γ ≠ 0`, and `1 ≤ n`. -/
theorem gdIter_geomScale_not_equiv {n : ℕ} (hn : 1 ≤ n) {c γ : ℝ} (hc0 : 0 < c)
    (hc1 : c ≠ 1) (hγ : γ ≠ 0) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)),
      IsObjFn f ∧ gdIter (geomScaleObj c f) γ (c • x₀) 1 ≠ c • gdIter f γ x₀ 1 := by
  refine halfNormSq_witness_ne hn
    (fun f x₀ ↦ gdIter (geomScaleObj c f) γ (c • x₀) 1)
    (fun f x₀ ↦ c • gdIter f γ x₀ 1) fun h0 ↦ ?_
  simp only [Function.iterate_one, gdIter_def, gdStep_def, gradient_geomScaleObj hc0.ne',
    gradient_half_norm_sq, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    stdZeroVec_apply] at h0
  have hfac : γ * ((c ^ 2 - 1) / c) = 0 := by
    have : γ * ((c ^ 2 - 1) / c) = (c * 1 - γ * (c⁻¹ * 1)) - c * (1 - γ * 1) := by
      field_simp [hc0.ne']
      ring
    linarith
  rcases mul_eq_zero.mp hfac with hγ0 | hsq0
  · exact hγ hγ0
  · have hc2 : c ^ 2 = 1 := by
      have hnum : c ^ 2 - 1 = 0 := (div_eq_zero_iff.mp hsq0).resolve_right hc0.ne'
      linarith
    rcases sq_eq_one_iff.mp hc2 with rfl | rfl
    · exact hc1 rfl
    · linarith

/-- Fixed-`γ` geometric rescaling equivariance fails for Heavy-Ball whenever `c > 0`, `c ≠ 1`,
`γ ≠ 0`, and `1 ≤ n`. -/
theorem hbIter_geomScale_not_equiv {n : ℕ} (hn : 1 ≤ n) {c α γ : ℝ} (hc0 : 0 < c)
    (hc1 : c ≠ 1) (hγ : γ ≠ 0) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)),
      IsObjFn f ∧
        hbIter (geomScaleObj c f) α γ (c • x₀) (c • x₀) 1 ≠
          c • hbIter f α γ x₀ x₀ 1 := by
  obtain ⟨f, x₀, hf, hne⟩ := gdIter_geomScale_not_equiv hn hc0 hc1 hγ
  refine ⟨f, x₀, hf, ?_⟩
  have h1 : hbIter (geomScaleObj c f) α γ (c • x₀) (c • x₀) 1 =
      gdIter (geomScaleObj c f) γ (c • x₀) 1 := by
    simp [hbIter_def, hbPair_def, hbStep_def, gdIter_def, gdStep_def]
  have h2 : hbIter f α γ x₀ x₀ 1 = gdIter f γ x₀ 1 := by
    simp [hbIter_def, hbPair_def, hbStep_def, gdIter_def, gdStep_def]
  rw [h1, h2]
  exact hne

/-- Fixed-`γ` function rescaling invariance fails for Gradient Descent whenever `c ≠ 1`, `γ ≠ 0`,
and `1 ≤ n`. -/
theorem gdIter_funcScale_not_equiv {n : ℕ} (hn : 1 ≤ n) {c γ : ℝ} (hc1 : c ≠ 1)
    (hγ : γ ≠ 0) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)),
      IsObjFn f ∧ gdIter (funcScaleObj c f) γ x₀ 1 ≠ gdIter f γ x₀ 1 := by
  refine halfNormSq_witness_ne hn
    (fun f x₀ ↦ gdIter (funcScaleObj c f) γ x₀ 1)
    (fun f x₀ ↦ gdIter f γ x₀ 1) fun h0 ↦ ?_
  simp only [Function.iterate_one, gdIter_def, gdStep_def, gradient_funcScaleObj,
    gradient_half_norm_sq, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    stdZeroVec_apply] at h0
  have hfac : γ * (c - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hγ0 | hc0
  · exact hγ hγ0
  · exact hc1 (sub_eq_zero.mp hc0)

/-- Fixed-`γ` function rescaling invariance fails for Heavy-Ball whenever `c ≠ 1`, `γ ≠ 0`, and
`1 ≤ n`. -/
theorem hbIter_funcScale_not_equiv {n : ℕ} (hn : 1 ≤ n) {c α γ : ℝ} (hc1 : c ≠ 1)
    (hγ : γ ≠ 0) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)),
      IsObjFn f ∧ hbIter (funcScaleObj c f) α γ x₀ x₀ 1 ≠ hbIter f α γ x₀ x₀ 1 := by
  obtain ⟨f, x₀, hf, hne⟩ := gdIter_funcScale_not_equiv hn hc1 hγ
  refine ⟨f, x₀, hf, ?_⟩
  have h1 : hbIter (funcScaleObj c f) α γ x₀ x₀ 1 = gdIter (funcScaleObj c f) γ x₀ 1 := by
    simp [hbIter_def, hbPair_def, hbStep_def, gdIter_def, gdStep_def]
  have h2 : hbIter f α γ x₀ x₀ 1 = gdIter f γ x₀ 1 := by
    simp [hbIter_def, hbPair_def, hbStep_def, gdIter_def, gdStep_def]
  rw [h1, h2]
  exact hne

end GradientDescentAndHeavyBall

/-! ### Newton's Method -/

section NewtonMethod

/-- One step of Newton's method at `x` using the coordinate Hessian matrix. -/
noncomputable def newtonStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - WithLp.toLp 2 ((hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp)

lemma newtonStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    newtonStep f x = x - WithLp.toLp 2 ((hessianMatrix f x)⁻¹ *ᵥ (∇ f x).ofLp) :=
  rfl

/-- The `k`-th iterate of Newton's method initialized at `x₀`. -/
noncomputable def newtonIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (newtonStep f)^[k] x₀

lemma newtonIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    newtonIter f x₀ k = (newtonStep f)^[k] x₀ :=
  rfl

@[simp, grind =]
lemma newtonIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    newtonIter f x₀ 0 = x₀ :=
  rfl

lemma newtonIter_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    newtonIter f x₀ (k + 1) = newtonStep f (newtonIter f x₀ k) :=
  Function.iterate_succ_apply' (newtonStep f) k x₀

private lemma orth_conj_right_inv {n : ℕ} {P H : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hH : IsUnit H.det) :
    (P * H * Pᵀ) * (P * H⁻¹ * Pᵀ) = 1 := by
  have hPPt : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).1 hP
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hP
  have hHHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH
  calc
    (P * H * Pᵀ) * (P * H⁻¹ * Pᵀ)
        = P * H * (Pᵀ * P) * H⁻¹ * Pᵀ := by simp only [Matrix.mul_assoc]
    _ = P * (H * H⁻¹) * Pᵀ := by simp only [hPtP, Matrix.mul_one, Matrix.mul_assoc]
    _ = P * Pᵀ := by simp only [hHHinv, Matrix.mul_one]
    _ = 1 := hPPt

/-- Orthogonal transformation preserves invertibility of the coordinate Hessian matrix. -/
theorem isUnit_det_hessianMatrix_orthObj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hdet : IsUnit (hessianMatrix f x).det) :
    IsUnit (hessianMatrix (orthObj P f) (orthMap P x)).det := by
  rw [hessianMatrix_orthObj hP]
  exact Matrix.isUnit_det_of_right_inverse (orth_conj_right_inv hP hdet)

/-- Coordinate permutation preserves invertibility of the coordinate Hessian matrix. -/
theorem isUnit_det_hessianMatrix_permObj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hdet : IsUnit (hessianMatrix f x).det) :
    IsUnit (hessianMatrix (permObj σ f) (permMap σ x)).det := by
  rw [permObj_eq_orthObj, permMap_def]
  exact isUnit_det_hessianMatrix_orthObj (Matrix.permMatrix_mem_orthogonalGroup ℝ σ) f x hdet

/-- Nonzero geometric rescaling preserves invertibility of the coordinate Hessian matrix. -/
theorem isUnit_det_hessianMatrix_geomScaleObj {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hdet : IsUnit (hessianMatrix f x).det) :
    IsUnit (hessianMatrix (geomScaleObj c f) (c • x)).det := by
  rw [hessianMatrix_geomScaleObj hc]
  refine Matrix.isUnit_det_of_right_inverse (B := (c ^ 2) • (hessianMatrix f x)⁻¹) ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_nonsing_inv _ hdet, show (c ^ 2)⁻¹ * c ^ 2 = 1 by field_simp [hc], one_smul]

/-- Nonzero function rescaling preserves invertibility of the coordinate Hessian matrix. -/
theorem isUnit_det_hessianMatrix_funcScaleObj {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hdet : IsUnit (hessianMatrix f x).det) :
    IsUnit (hessianMatrix (funcScaleObj c f) x).det := by
  rw [hessianMatrix_funcScaleObj]
  refine Matrix.isUnit_det_of_right_inverse (B := c⁻¹ • (hessianMatrix f x)⁻¹) ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_nonsing_inv _ hdet, mul_inv_cancel₀ hc, one_smul]

/-- Translation equivariance of Newton's method. -/
theorem newtonIter_translateObj {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    newtonIter (translateObj v f) (x₀ + v) k = newtonIter f x₀ k + v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [newtonIter_succ, newtonIter_succ, ih, newtonStep_def, newtonStep_def,
      hessianMatrix_translateObj, gradient_translateObj]
    abel

private lemma newtonStep_orthObj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (hdet : IsUnit (hessianMatrix f x).det) :
    newtonStep (orthObj P f) (orthMap P x) = orthMap P (newtonStep f x) := by
  have hinv : (P * hessianMatrix f x * Pᵀ)⁻¹ = P * (hessianMatrix f x)⁻¹ * Pᵀ :=
    Matrix.inv_eq_right_inv (orth_conj_right_inv hP hdet)
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hP
  rw [newtonStep_def, newtonStep_def, orthMap_sub, hessianMatrix_orthObj hP,
    gradient_orthObj hP, hinv]
  congr 1
  ext i
  have hgrad : (orthMap P (∇ f x)).ofLp = P *ᵥ (∇ f x).ofLp := rfl
  rw [orthMap_apply, WithLp.ofLp_toLp, hgrad, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc, hPtP, Matrix.mul_one]

/-- Orthogonal equivariance of Newton's method along iterates with invertible Hessian. -/
theorem newtonIter_orthObj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hdet : ∀ j < k, IsUnit (hessianMatrix f (newtonIter f x₀ j)).det) :
    newtonIter (orthObj P f) (orthMap P x₀) k = orthMap P (newtonIter f x₀ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ihk := ih fun j hj ↦ hdet j (Nat.lt_succ_of_lt hj)
    rw [newtonIter_succ, newtonIter_succ, ihk]
    exact newtonStep_orthObj hP f (newtonIter f x₀ k) (hdet k (Nat.lt_succ_self k))

/-- Permutation equivariance of Newton's method along iterates with invertible Hessian. -/
theorem newtonIter_permObj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hdet : ∀ j < k, IsUnit (hessianMatrix f (newtonIter f x₀ j)).det) :
    newtonIter (permObj σ f) (permMap σ x₀) k = permMap σ (newtonIter f x₀ k) := by
  rw [permObj_eq_orthObj, permMap_def]
  exact newtonIter_orthObj (Matrix.permMatrix_mem_orthogonalGroup ℝ σ) f x₀ k hdet

private lemma newtonStep_geomScaleObj {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hdet : IsUnit (hessianMatrix f x).det) :
    newtonStep (geomScaleObj c f) (c • x) = c • newtonStep f x := by
  have hinv : ((c ^ 2)⁻¹ • hessianMatrix f x)⁻¹ = (c ^ 2) • (hessianMatrix f x)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv _ hdet,
      show (c ^ 2)⁻¹ * c ^ 2 = 1 by field_simp [hc], one_smul]
  rw [newtonStep_def, newtonStep_def, hessianMatrix_geomScaleObj hc, gradient_geomScaleObj hc,
    hinv, smul_sub]
  congr 1
  ext i
  have hsmul : (c⁻¹ • ∇ f x).ofLp = c⁻¹ • (∇ f x).ofLp := rfl
  simp only [PiLp.smul_apply, smul_eq_mul, hsmul, Matrix.smul_mulVec,
    Matrix.mulVec_smul, Pi.smul_apply]
  rw [← mul_assoc, show c⁻¹ * c ^ 2 = c by field_simp [hc]]

/-- Geometric rescaling equivariance of Newton's method for `c ≠ 0` along iterates with invertible
Hessian. -/
theorem newtonIter_geomScaleObj {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hdet : ∀ j < k, IsUnit (hessianMatrix f (newtonIter f x₀ j)).det) :
    newtonIter (geomScaleObj c f) (c • x₀) k = c • newtonIter f x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ihk := ih fun j hj ↦ hdet j (Nat.lt_succ_of_lt hj)
    rw [newtonIter_succ, newtonIter_succ, ihk]
    exact newtonStep_geomScaleObj hc f (newtonIter f x₀ k) (hdet k (Nat.lt_succ_self k))

private lemma newtonStep_funcScaleObj {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hdet : IsUnit (hessianMatrix f x).det) :
    newtonStep (funcScaleObj c f) x = newtonStep f x := by
  have hinv : (c • hessianMatrix f x)⁻¹ = c⁻¹ • (hessianMatrix f x)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv _ hdet,
      mul_inv_cancel₀ hc, one_smul]
  rw [newtonStep_def, newtonStep_def, hessianMatrix_funcScaleObj, gradient_funcScaleObj, hinv]
  congr 1
  ext i
  have hsmul : (c • ∇ f x).ofLp = c • (∇ f x).ofLp := rfl
  simp only [smul_eq_mul, hsmul, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply]
  rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- Function rescaling invariance of Newton's method for `c ≠ 0` along iterates with invertible
Hessian. -/
theorem newtonIter_funcScaleObj {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hdet : ∀ j < k, IsUnit (hessianMatrix f (newtonIter f x₀ j)).det) :
    newtonIter (funcScaleObj c f) x₀ k = newtonIter f x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ihk := ih fun j hj ↦ hdet j (Nat.lt_succ_of_lt hj)
    rw [newtonIter_succ, newtonIter_succ, ihk]
    exact newtonStep_funcScaleObj hc f (newtonIter f x₀ k) (hdet k (Nat.lt_succ_self k))

private lemma hessianMatrix_half_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_hessianMatrix]
  ext v i
  have hfderiv :
      fderiv ℝ (∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)) x =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hgrad :
        ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) = id :=
      funext gradient_half_norm_sq
    rw [hgrad]
    exact fderiv_id
  have h0 := congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
    (T v).ofLp i) (TauCeti.fderiv_gradient
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x)
  rw [hfderiv] at h0
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_one] using h0.symm

/-- Concrete benchmark for Newton's method on `x ↦ (1 / 2) * ‖x‖ ^ 2` in dimension `n = 2`:
the Hessian is everywhere invertible (`det = 1`) and Newton's method reaches the minimizer `0`
in one step. -/
theorem newtonIter_half_norm_sq (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    IsObjFn f ∧ (∀ x, IsUnit (hessianMatrix f x).det) ∧ newtonIter f x₀ 1 = 0 := by
  intro f
  refine ⟨isObjFn_half_norm_sq, fun x ↦ ?_, ?_⟩
  · rw [hessianMatrix_half_norm_sq]
    simp
  · have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (one_mul 1)
    rw [newtonIter_succ, newtonIter_zero, newtonStep_def, hessianMatrix_half_norm_sq,
      gradient_half_norm_sq, h1inv, Matrix.one_mulVec]
    simp

end NewtonMethod

/-! ### Simplified ADAM -/

section SimplifiedAdam

/-- State `(x_k, m_{k-1}, v_{k-1}^2)` of the simplified ADAM algorithm. -/
@[ext]
structure AdamPaperState (n : ℕ) where
  /-- Current iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Previous first moment vector `m_{k-1}`. -/
  m : EuclideanSpace ℝ (Fin n)
  /-- Previous uncentered second moment vector `v_{k-1}^2`. -/
  vSq : EuclideanSpace ℝ (Fin n)

/-- Coordinate-wise (Hadamard) product on `EuclideanSpace ℝ (Fin n)`. -/
def hadamardMul {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ u i * v i)

lemma hadamardMul_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    hadamardMul u v = WithLp.toLp 2 (fun i ↦ u i * v i) := rfl

@[simp, grind =] lemma hadamardMul_apply {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hadamardMul u v i = u i * v i := rfl

/-- Coordinate-wise square root on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordSqrt {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ Real.sqrt (u i))

lemma coordSqrt_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    coordSqrt u = WithLp.toLp 2 (fun i ↦ Real.sqrt (u i)) := rfl

@[simp, grind =] lemma coordSqrt_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordSqrt u i = Real.sqrt (u i) := rfl

/-- Coordinate-wise quotient on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordDiv {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ u i / v i)

lemma coordDiv_def {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    coordDiv u v = WithLp.toLp 2 (fun i ↦ u i / v i) := rfl

@[simp, grind =] lemma coordDiv_apply {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordDiv u v i = u i / v i := rfl

private lemma hadamardMul_permMap {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) :
    hadamardMul (permMap σ u) (permMap σ v) = permMap σ (hadamardMul u v) := by
  ext i; simp [permMap_apply]

private lemma coordSqrt_permMap {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : EuclideanSpace ℝ (Fin n)) :
    coordSqrt (permMap σ u) = permMap σ (coordSqrt u) := by
  ext i; simp [permMap_apply]

private lemma coordDiv_permMap {n : ℕ} (σ : Equiv.Perm (Fin n)) (u v : EuclideanSpace ℝ (Fin n)) :
    coordDiv (permMap σ u) (permMap σ v) = permMap σ (coordDiv u v) := by
  ext i; simp [permMap_apply]

private lemma hadamardMul_smul {n : ℕ} (c : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    hadamardMul (c • u) (c • v) = (c ^ 2) • hadamardMul u v := by
  ext i; simp only [hadamardMul_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma coordSqrt_smul_sq {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : EuclideanSpace ℝ (Fin n)) :
    coordSqrt ((c ^ 2) • u) = c • coordSqrt u := by
  ext i; simp only [coordSqrt_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma coordDiv_smul_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (u v : EuclideanSpace ℝ (Fin n)) : coordDiv (c • u) (c • v) = coordDiv u v := by
  ext i; simp only [coordDiv_apply, PiLp.smul_apply, smul_eq_mul]
  exact mul_div_mul_left (u i) (v i) hc

/-- One iteration step of the simplified ADAM algorithm without bias-correction denominators. -/
noncomputable def adamPaperStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (β₁ β₂ γ : ℝ) (s : AdamPaperState n) : AdamPaperState n :=
  let g := ∇ f s.x
  let mNext := β₁ • s.m + (1 - β₁) • g
  let vSqNext := β₂ • s.vSq + (1 - β₂) • hadamardMul g g
  { x := s.x - γ • coordDiv mNext (coordSqrt vSqNext), m := mNext, vSq := vSqNext }

lemma adamPaperStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (β₁ β₂ γ : ℝ) (s : AdamPaperState n) :
    adamPaperStep f β₁ β₂ γ s =
      let g := ∇ f s.x
      let mNext := β₁ • s.m + (1 - β₁) • g
      let vSqNext := β₂ • s.vSq + (1 - β₂) • hadamardMul g g
      { x := s.x - γ • coordDiv mNext (coordSqrt vSqNext), m := mNext, vSq := vSqNext } := rfl

/-- State sequence `(x_k, m_{k-1}, v_{k-1}^2)` generated by `adamPaperStep`. -/
noncomputable def adamPaperStateIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (β₁ β₂ γ : ℝ) (x₀ m₀ vSq₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : AdamPaperState n :=
  (adamPaperStep f β₁ β₂ γ)^[k] ⟨x₀, m₀, vSq₀⟩

lemma adamPaperStateIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (β₁ β₂ γ : ℝ) (x₀ m₀ vSq₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k =
      (adamPaperStep f β₁ β₂ γ)^[k] ⟨x₀, m₀, vSq₀⟩ := rfl

@[simp, grind =] lemma adamPaperStateIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (β₁ β₂ γ : ℝ) (x₀ m₀ vSq₀ : EuclideanSpace ℝ (Fin n)) :
    adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ 0 = ⟨x₀, m₀, vSq₀⟩ := rfl

lemma adamPaperStateIter_succ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (β₁ β₂ γ : ℝ) (x₀ m₀ vSq₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ (k + 1) =
      adamPaperStep f β₁ β₂ γ (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k) :=
  Function.iterate_succ_apply' (adamPaperStep f β₁ β₂ γ) k ⟨x₀, m₀, vSq₀⟩

/-- The `k`-th iterate `x_k` of the simplified ADAM algorithm. -/
noncomputable def adamPaperIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (β₁ β₂ γ : ℝ) (x₀ m₀ vSq₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) := (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).x

lemma adamPaperIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (β₁ β₂ γ : ℝ) (x₀ m₀ vSq₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adamPaperIter f β₁ β₂ γ x₀ m₀ vSq₀ k =
      (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).x := rfl

@[simp, grind =] lemma adamPaperIter_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (β₁ β₂ γ : ℝ) (x₀ m₀ vSq₀ : EuclideanSpace ℝ (Fin n)) :
    adamPaperIter f β₁ β₂ γ x₀ m₀ vSq₀ 0 = x₀ := rfl

/-- Simplified ADAM expressed as an instance of `GenericLoa` with state `(m_{k-1}, v_{k-1}^2)`.
-/
noncomputable def adamGenericLoa (n : ℕ) (β₁ β₂ : ℝ) :
    GenericLoa n (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) 3 0 0 1 where
  oracle f x s :=
    Matrix.of fun i j ↦
      match j with
      | 0 => s.1 i
      | 1 => s.2 i
      | 2 => ∇ f x i
  predModel _ _ := 0
  update I _ Γ :=
    -(Γ 0) • coordDiv (WithLp.toLp 2 (fun i ↦ β₁ * I i 0 + (1 - β₁) * I i 2))
      (coordSqrt (WithLp.toLp 2 (fun i ↦ β₂ * I i 1 + (1 - β₂) * (I i 2 * I i 2))))
  storage _ _ I _ :=
    (WithLp.toLp 2 (fun i ↦ β₁ * I i 0 + (1 - β₁) * I i 2),
      WithLp.toLp 2 (fun i ↦ β₂ * I i 1 + (1 - β₂) * (I i 2 * I i 2)))

/-- `adamGenericLoa` reproduces `adamPaperIter` for hyperparameter `Γ = ![γ]`. -/
theorem adamGenericLoa_iter_eq {n : ℕ} (β₁ β₂ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : Fin 0 → ℝ) (γ : ℝ) (x₀ m₀ vSq₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    genericLoaIter (adamGenericLoa n β₁ β₂) f θ ![γ] x₀ (m₀, vSq₀) k =
      adamPaperIter f β₁ β₂ γ x₀ m₀ vSq₀ k := by
  have hpair :
      genericLoaPair (adamGenericLoa n β₁ β₂) f θ ![γ] x₀ (m₀, vSq₀) k =
        ((adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).x,
          ((adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).m,
            (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).vSq)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [genericLoaPair_succ, adamPaperStateIter_succ, ih]
      apply Prod.ext
      · ext i
        simp [adamGenericLoa, adamPaperStep_def, sub_eq_add_neg]
      · apply Prod.ext <;> ext i <;> simp [adamGenericLoa, adamPaperStep_def]
  rw [genericLoaIter_def, adamPaperIter_def, hpair]

/-- Translation equivariance of simplified ADAM. -/
theorem adamPaperIter_translateObj {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (β₁ β₂ γ : ℝ)
    (x₀ m₀ vSq₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adamPaperIter (translateObj v f) β₁ β₂ γ (x₀ + v) m₀ vSq₀ k =
      adamPaperIter f β₁ β₂ γ x₀ m₀ vSq₀ k + v := by
  rw [← adamGenericLoa_iter_eq β₁ β₂ f Fin.elim0 γ x₀ m₀ vSq₀ k,
    ← adamGenericLoa_iter_eq β₁ β₂ (translateObj v f) Fin.elim0 γ (x₀ + v) m₀ vSq₀ k]
  exact genericLoaIter_translation_equiv_of_oracle_invariant
    (adamGenericLoa n β₁ β₂) f v id
    (fun x s ↦ by
      ext i j
      fin_cases j <;> simp [adamGenericLoa, gradient_translateObj])
    (fun _ _ _ _ ↦ by simp [adamGenericLoa]) Fin.elim0 ![γ] x₀ (m₀, vSq₀) k

/-- Permutation equivariance of simplified ADAM. -/
theorem adamPaperIter_permObj {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (β₁ β₂ γ : ℝ)
    (x₀ m₀ vSq₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adamPaperIter (permObj σ f) β₁ β₂ γ (permMap σ x₀) (permMap σ m₀) (permMap σ vSq₀) k =
      permMap σ (adamPaperIter f β₁ β₂ γ x₀ m₀ vSq₀ k) := by
  rw [← adamGenericLoa_iter_eq β₁ β₂ f Fin.elim0 γ x₀ m₀ vSq₀ k,
    ← adamGenericLoa_iter_eq β₁ β₂ (permObj σ f) Fin.elim0 γ
      (permMap σ x₀) (permMap σ m₀) (permMap σ vSq₀) k]
  exact genericLoaIter_perm_equiv_of_equivariant (adamGenericLoa n β₁ β₂) f σ
    (fun s ↦ (permMap σ s.1, permMap σ s.2)) Fin.elim0 ![γ]
    (fun x s ↦ by
      ext i j
      rw [permMatrix_mul_apply]
      fin_cases j <;> simp [adamGenericLoa, gradient_permObj, permMap_apply])
    (fun I ↦ by ext i j; fin_cases j)
    (fun I _ ↦ by
      ext i
      simp [adamGenericLoa, permMap_apply, permMatrix_mul_apply])
    (fun x s I y ↦ by
      apply Prod.ext <;> ext i <;>
        simp [adamGenericLoa, permMap_apply, permMatrix_mul_apply])
    x₀ (m₀, vSq₀) k

/-- Nonnegativity invariant for the second-moment accumulator `vSq` in simplified ADAM when
`0 ≤ β₂ ≤ 1` and `∀ i, 0 ≤ vSq₀ i`. -/
theorem adamPaperStateIter_vSq_nonneg {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {β₁ β₂ γ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (x₀ m₀ vSq₀ : EuclideanSpace ℝ (Fin n)) (hv₀ : ∀ i, 0 ≤ vSq₀ i) (k : ℕ) :
    ∀ i, 0 ≤ (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).vSq i := by
  induction k with
  | zero => exact hv₀
  | succ k ih =>
    intro i
    rw [adamPaperStateIter_succ, adamPaperStep_def]
    dsimp only
    exact add_nonneg (mul_nonneg hβ₂0 (ih i))
      (mul_nonneg (sub_nonneg.mpr hβ₂1) (mul_self_nonneg _))

/-- Failure of orthogonal equivariance for simplified ADAM: for all `β₁, β₂ ∈ [0, 1)` and
`γ > 0`, taking `n = 2`, `f(x) = (1 / 2) * ‖x‖ ^ 2`, `x₀ = (1, 1)`, `m₀ = 0`, `vSq₀ = 0`, and
`P = (1 / 5) • [[3, 4], [4, -3]] ∈ O(2)`, all second-moment denominators are strictly positive
and orthogonal equivariance fails at step `k = 1`. -/
theorem not_orthEquiv_adamPaperIter {β₁ β₂ γ : ℝ} (hβ₁ : β₁ ∈ Set.Ico (0 : ℝ) 1)
    (hβ₂ : β₂ ∈ Set.Ico (0 : ℝ) 1) (hγ : 0 < γ) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 5 : ℝ) • Matrix.of ![ ![3, 4], ![4, -3] ]
    IsObjFn f ∧ P ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (∀ i : Fin 2, 0 < (adamPaperStateIter (orthObj P f) β₁ β₂ γ (orthMap P x₀) 0 0 1).vSq i) ∧
      (∀ i : Fin 2, 0 < (adamPaperStateIter f β₁ β₂ γ x₀ 0 0 1).vSq i) ∧
      adamPaperIter (orthObj P f) β₁ β₂ γ (orthMap P x₀) 0 0 1 ≠
        orthMap P (adamPaperIter f β₁ β₂ γ x₀ 0 0 1) := by
  intro f x₀ P
  have hP : P ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hgrad_x₀ : ∇ f x₀ = x₀ := gradient_half_norm_sq x₀
  have hgrad_orth : ∇ (orthObj P f) (orthMap P x₀) = orthMap P x₀ := by
    rw [gradient_orthObj hP, hgrad_x₀]
  have hPx₀0 : orthMap P x₀ 0 = 7 / 5 := by
    norm_num [orthMap_apply, P, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hPx₀1 : orthMap P x₀ 1 = 1 / 5 := by
    norm_num [orthMap_apply, P, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1b₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂.2
  have hv_orth : ∀ i : Fin 2,
      0 < (adamPaperStateIter (orthObj P f) β₁ β₂ γ (orthMap P x₀) 0 0 1).vSq i := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp only [Function.iterate_one, adamPaperStateIter_def, adamPaperStep_def, hgrad_orth,
        PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, hadamardMul_apply, smul_eq_mul,
        mul_zero, zero_add]
    · rw [hPx₀0]; exact mul_pos h1b₂ (by norm_num)
    · rw [hPx₀1]; exact mul_pos h1b₂ (by norm_num)
  have hv_orig : ∀ i : Fin 2, 0 < (adamPaperStateIter f β₁ β₂ γ x₀ 0 0 1).vSq i := fun i ↦ by
    have hx₀i : x₀ i = 1 := by fin_cases i <;> rfl
    simp only [Function.iterate_one, adamPaperStateIter_def, adamPaperStep_def, hgrad_x₀, hx₀i,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, hadamardMul_apply, smul_eq_mul,
      mul_zero, zero_add, mul_one]
    exact h1b₂
  refine ⟨isObjFn_half_norm_sq, hP, hv_orth, hv_orig, fun hEq ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
  have hs_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr h1b₂
  have hs_ne : Real.sqrt (1 - β₂) ≠ 0 := hs_pos.ne'
  have hsqrt_lhs : Real.sqrt ((1 - β₂) * ((7 / 5 : ℝ) * (7 / 5))) =
      (7 / 5 : ℝ) * Real.sqrt (1 - β₂) := by
    rw [show (7 / 5 : ℝ) * (7 / 5) = (7 / 5 : ℝ) ^ 2 by ring,
      mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hLhs0 : adamPaperIter (orthObj P f) β₁ β₂ γ (orthMap P x₀) 0 0 1 0 =
      7 / 5 - γ * ((1 - β₁) / Real.sqrt (1 - β₂)) := by
    simp only [adamPaperIter_def, Function.iterate_one, adamPaperStateIter_def, adamPaperStep_def,
      hgrad_orth, hPx₀0, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply,
      smul_eq_mul, coordDiv_apply, coordSqrt_apply, hadamardMul_apply, mul_zero, zero_add]
    rw [hsqrt_lhs]
    have hdiv : ((1 - β₁) * (7 / 5 : ℝ)) / ((7 / 5 : ℝ) * Real.sqrt (1 - β₂)) =
        (1 - β₁) / Real.sqrt (1 - β₂) := by field_simp [hs_ne]
    rw [hdiv]
  have hRhs_coord : ∀ i : Fin 2, adamPaperIter f β₁ β₂ γ x₀ 0 0 1 i =
      1 - γ * ((1 - β₁) / Real.sqrt (1 - β₂)) := fun i ↦ by
    have hx₀i : x₀ i = 1 := by fin_cases i <;> rfl
    simp [adamPaperIter_def, adamPaperStateIter_def, adamPaperStep_def, hgrad_x₀, hx₀i]
  have hRhs0 : orthMap P (adamPaperIter f β₁ β₂ γ x₀ 0 0 1) 0 =
      (7 / 5 : ℝ) * (1 - γ * ((1 - β₁) / Real.sqrt (1 - β₂))) := by
    have hp00 : P 0 0 = 3 / 5 := by norm_num [P]
    have hp01 : P 0 1 = 4 / 5 := by norm_num [P]
    simp only [orthMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change P 0 0 * adamPaperIter f β₁ β₂ γ x₀ 0 0 1 0 +
        P 0 1 * adamPaperIter f β₁ β₂ γ x₀ 0 0 1 1 = _
    rw [hp00, hp01, hRhs_coord 0, hRhs_coord 1]; ring
  rw [hLhs0, hRhs0] at h0
  have hzero : (2 / 5 : ℝ) * γ * ((1 - β₁) / Real.sqrt (1 - β₂)) = 0 := by linarith
  have hpos : 0 < (2 / 5 : ℝ) * γ * ((1 - β₁) / Real.sqrt (1 - β₂)) :=
    mul_pos (mul_pos (by norm_num) hγ) (div_pos (sub_pos.mpr hβ₁.2) hs_pos)
  linarith

private lemma adam_lincomb_smul {n : ℕ} (a b c : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    a • (c • u) + b • (c • v) = c • (a • u + b • v) := by
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma adam_sqcomb_smul {n : ℕ} (a b c : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    a • ((c ^ 2) • u) + b • hadamardMul (c • v) (c • v) =
      (c ^ 2) • (a • u + b • hadamardMul v v) := by
  rw [hadamardMul_smul]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Tuned geometric rescaling equivariance of simplified ADAM with step-size `c * γ` and initial
moments `(c⁻¹ • m₀, (c ^ 2)⁻¹ • vSq₀)` for `c > 0`. -/
theorem adamPaperIter_geomScale_tuned {n : ℕ} {c : ℝ} (hc : 0 < c)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (β₁ β₂ γ : ℝ)
    (x₀ m₀ vSq₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adamPaperIter (geomScaleObj c f) β₁ β₂ (c * γ) (c • x₀) (c⁻¹ • m₀)
        ((c ^ 2)⁻¹ • vSq₀) k =
      c • adamPaperIter f β₁ β₂ γ x₀ m₀ vSq₀ k := by
  have hstate :
      adamPaperStateIter (geomScaleObj c f) β₁ β₂ (c * γ) (c • x₀) (c⁻¹ • m₀)
          ((c ^ 2)⁻¹ • vSq₀) k =
        { x := c • (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).x
          m := c⁻¹ • (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).m
          vSq := (c ^ 2)⁻¹ • (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).vSq } := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [adamPaperStateIter_succ, adamPaperStateIter_succ, ih]
      simp only [adamPaperStep_def, gradient_geomScaleObj hc.ne']
      have hm := adam_lincomb_smul β₁ (1 - β₁) c⁻¹
        (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).m
        (∇ f (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).x)
      have hv :
          β₂ • ((c ^ 2)⁻¹ • (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).vSq) +
              (1 - β₂) • hadamardMul
                (c⁻¹ • ∇ f (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).x)
                (c⁻¹ • ∇ f (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).x) =
            (c ^ 2)⁻¹ • (β₂ • (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).vSq +
              (1 - β₂) • hadamardMul
                (∇ f (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).x)
                (∇ f (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).x)) := by
        simpa only [inv_pow] using adam_sqcomb_smul β₂ (1 - β₂) c⁻¹
          (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).vSq
          (∇ f (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).x)
      apply AdamPaperState.ext <;> dsimp only
      · rw [hm, hv, ← inv_pow, coordSqrt_smul_sq (inv_nonneg.mpr hc.le),
          coordDiv_smul_smul (inv_ne_zero hc.ne'), smul_sub, smul_smul]
      · exact hm
      · exact hv
  rw [adamPaperIter_def, adamPaperIter_def, hstate]

/-- Specialization of `adamPaperIter_geomScale_tuned` to zero initial moments `m₀ = 0, vSq₀ = 0`.
-/
theorem adamPaperIter_geomScale_tuned_zero {n : ℕ} {c : ℝ} (hc : 0 < c)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (β₁ β₂ γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adamPaperIter (geomScaleObj c f) β₁ β₂ (c * γ) (c • x₀) 0 0 k =
      c • adamPaperIter f β₁ β₂ γ x₀ 0 0 k := by
  simpa only [smul_zero] using adamPaperIter_geomScale_tuned hc f β₁ β₂ γ x₀ 0 0 k

/-- Fixed-`γ` geometric rescaling equivariance fails for simplified ADAM whenever `c > 0`,
`c ≠ 1`, `β₁, β₂ ∈ [0, 1)`, `γ > 0`, and `1 ≤ n`, with strictly positive second-moment
denominators in every coordinate on both trajectories. -/
theorem adamPaperIter_geomScale_not_equiv {n : ℕ} (hn : 1 ≤ n) {c β₁ β₂ γ : ℝ}
    (hc0 : 0 < c) (hc1 : c ≠ 1) (hβ₁ : β₁ ∈ Set.Ico (0 : ℝ) 1)
    (hβ₂ : β₂ ∈ Set.Ico (0 : ℝ) 1) (hγ : 0 < γ) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)),
      IsObjFn f ∧
        (∀ i : Fin n,
          0 < (adamPaperStateIter (geomScaleObj c f) β₁ β₂ γ (c • x₀) 0 0 1).vSq i) ∧
        (∀ i : Fin n, 0 < (adamPaperStateIter f β₁ β₂ γ x₀ 0 0 1).vSq i) ∧
        adamPaperIter (geomScaleObj c f) β₁ β₂ γ (c • x₀) 0 0 1 ≠
          c • adamPaperIter f β₁ β₂ γ x₀ 0 0 1 := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ 1)
  have h1b₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂.2
  have hgrad_x₀ : ∇ f x₀ = x₀ := gradient_half_norm_sq x₀
  have hgrad_sc : ∇ (geomScaleObj c f) (c • x₀) = c⁻¹ • x₀ := by
    rw [gradient_geomScaleObj hc0.ne', hgrad_x₀]
  have hv_sc : ∀ i : Fin n,
      0 < (adamPaperStateIter (geomScaleObj c f) β₁ β₂ γ (c • x₀) 0 0 1).vSq i := fun i ↦ by
    simp only [Function.iterate_one, adamPaperStateIter_def, adamPaperStep_def, hgrad_sc,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, hadamardMul_apply, smul_eq_mul,
      mul_zero, zero_add, x₀, mul_one]
    exact mul_pos h1b₂ (mul_self_pos.mpr (inv_ne_zero hc0.ne'))
  have hv_orig : ∀ i : Fin n, 0 < (adamPaperStateIter f β₁ β₂ γ x₀ 0 0 1).vSq i := fun i ↦ by
    simp only [Function.iterate_one, adamPaperStateIter_def, adamPaperStep_def, hgrad_x₀, x₀,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, hadamardMul_apply, smul_eq_mul,
      mul_zero, zero_add, mul_one]
    exact h1b₂
  refine ⟨f, x₀, isObjFn_half_norm_sq, hv_sc, hv_orig, fun hEq ↦ ?_⟩
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w ⟨0, hn⟩) hEq
  have hs_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr h1b₂
  have hs_ne : Real.sqrt (1 - β₂) ≠ 0 := hs_pos.ne'
  have hsqrt_lhs :
      Real.sqrt ((1 - β₂) * ((c⁻¹ * 1) * (c⁻¹ * 1))) = c⁻¹ * Real.sqrt (1 - β₂) := by
    rw [show (c⁻¹ * 1) * (c⁻¹ * 1) = (c⁻¹) ^ 2 by ring,
      mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc0.le)]
  have hsqrt_rhs : Real.sqrt ((1 - β₂) * ((1 : ℝ) * 1)) = Real.sqrt (1 - β₂) := by simp
  simp only [adamPaperIter_def, Function.iterate_one, adamPaperStateIter_def, adamPaperStep_def,
    hgrad_sc, hgrad_x₀, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply,
    smul_eq_mul, coordDiv_apply, coordSqrt_apply, hadamardMul_apply, mul_zero, zero_add, x₀] at h0
  rw [hsqrt_lhs, hsqrt_rhs] at h0
  have hdiv_lhs : ((1 - β₁) * (c⁻¹ * 1)) / (c⁻¹ * Real.sqrt (1 - β₂)) =
      (1 - β₁) / Real.sqrt (1 - β₂) := by field_simp [hc0.ne', hs_ne]
  have hdiv_rhs : ((1 - β₁) * 1) / Real.sqrt (1 - β₂) = (1 - β₁) / Real.sqrt (1 - β₂) := by ring
  rw [hdiv_lhs, hdiv_rhs] at h0
  have hprod : (c - 1) * (γ * ((1 - β₁) / Real.sqrt (1 - β₂))) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hc_eq | hpos_eq
  · exact hc1 (sub_eq_zero.mp hc_eq)
  · have hpos : 0 < γ * ((1 - β₁) / Real.sqrt (1 - β₂)) :=
      mul_pos hγ (div_pos (sub_pos.mpr hβ₁.2) hs_pos)
    linarith

/-- Function rescaling invariance of simplified ADAM with fixed hyperparameters `(β₁, β₂, γ)`
and scaled initial moments `(c • m₀, c ^ 2 • vSq₀)` for `c > 0`. -/
theorem adamPaperIter_funcScaleObj {n : ℕ} {c : ℝ} (hc : 0 < c)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (β₁ β₂ γ : ℝ)
    (x₀ m₀ vSq₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adamPaperIter (funcScaleObj c f) β₁ β₂ γ x₀ (c • m₀) (c ^ 2 • vSq₀) k =
      adamPaperIter f β₁ β₂ γ x₀ m₀ vSq₀ k := by
  have hstate :
      adamPaperStateIter (funcScaleObj c f) β₁ β₂ γ x₀ (c • m₀) (c ^ 2 • vSq₀) k =
        { x := (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).x
          m := c • (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).m
          vSq := c ^ 2 • (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).vSq } := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [adamPaperStateIter_succ, adamPaperStateIter_succ, ih]
      simp only [adamPaperStep_def, gradient_funcScaleObj]
      have hm := adam_lincomb_smul β₁ (1 - β₁) c
        (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).m
        (∇ f (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).x)
      have hv := adam_sqcomb_smul β₂ (1 - β₂) c
        (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).vSq
        (∇ f (adamPaperStateIter f β₁ β₂ γ x₀ m₀ vSq₀ k).x)
      apply AdamPaperState.ext <;> dsimp only
      · rw [hm, hv, coordSqrt_smul_sq hc.le, coordDiv_smul_smul hc.ne']
      · exact hm
      · exact hv
  rw [adamPaperIter_def, adamPaperIter_def, hstate]

/-- Specialization of `adamPaperIter_funcScaleObj` to zero initial moments `m₀ = 0, vSq₀ = 0`.
-/
theorem adamPaperIter_funcScaleObj_zero {n : ℕ} {c : ℝ} (hc : 0 < c)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (β₁ β₂ γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    adamPaperIter (funcScaleObj c f) β₁ β₂ γ x₀ 0 0 k =
      adamPaperIter f β₁ β₂ γ x₀ 0 0 k := by
  simpa only [smul_zero] using adamPaperIter_funcScaleObj hc f β₁ β₂ γ x₀ 0 0 k

end SimplifiedAdam

end Papers.arxiv_2405_18222
