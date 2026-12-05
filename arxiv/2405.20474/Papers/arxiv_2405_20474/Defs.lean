module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, "Principle of
   structural analogy of solutions and its application to nonlinear PDEs and delay PDEs",
   arXiv:2405.20474 (v1), https://arxiv.org/abs/2405.20474v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Core Definitions for Structural Analogy of Solutions to Nonlinear PDEs

Foundational definitions for spatial derivative jets, generalized and functional separable
ansätze, autonomous and non-autonomous evolution PDEs and ODE systems, linear time-differential
operators, and constant-delay and variable-delay evolution PDEs and ODE systems.

## Main declarations

- `Papers.arxiv_2405_20474.spatialJet`: spatial derivative tuple `(u, u_x, ..., u_x^{(n)})`.
- `Papers.arxiv_2405_20474.generalizedSeparableAnsatz`: additive separated form
  `∑ k, ψ k t * φ k x`.
- `Papers.arxiv_2405_20474.polynomialSeparableAnsatz`: polynomial separated form
  `∑ k, ψ k t * x ^ k`.
- `Papers.arxiv_2405_20474.functionalSeparableAnsatz`: functional separated form
  `U (∑ k, ψ k t * φ k x)`.
- `Papers.arxiv_2405_20474.SolvesAutonomousPDE` and
  `Papers.arxiv_2405_20474.SolvesNonAutonomousPDE`: classical solution predicates for
  evolution PDEs with constant and time-dependent parameters.
- `Papers.arxiv_2405_20474.IsInvariantSpatialSubspace`: invariant-subspace identity for the
  spatial differential operator.
- `Papers.arxiv_2405_20474.SolvesConstDelayPDE` and
  `Papers.arxiv_2405_20474.SolvesVarDelayPDE`: classical solution predicates for evolution
  PDEs with constant delay `τ₀` and variable delay `τ(t)`.

## Source correspondence

- `main.tex` (`arXiv:2405.20474v1`), Sections 2–4: equations
  `\eqref{bla1*}`–`\eqref{bla8*}`, `\eqref{eqg:118}`–`\eqref{eqg:119}`, Remark 1,
  `\eqref{bla1***}`–`\eqref{bla5***}`, Remark 2, and `\eqref{new1}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_20474

/-- Spatial derivative jet `(u(x, t), u_x(x, t), ..., u_x^{(n)}(x, t))` of order `n` at `(x, t)`,
computed via `iteratedDeriv` in the first variable. -/
noncomputable def spatialJet (n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Fin (n + 1) → ℝ :=
  fun j : Fin (n + 1) ↦ iteratedDeriv j.val (fun ξ ↦ u ξ t) x

lemma spatialJet_def (n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spatialJet n u x t = fun j : Fin (n + 1) ↦ iteratedDeriv j.val (fun ξ ↦ u ξ t) x := by
  unfold spatialJet; rfl

@[simp]
lemma spatialJet_apply (n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) (j : Fin (n + 1)) :
    spatialJet n u x t j = iteratedDeriv j.val (fun ξ ↦ u ξ t) x := by
  unfold spatialJet; rfl

lemma spatialJet_zero (n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spatialJet n u x t 0 = u x t := by
  simp [spatialJet]

/-- Spatial derivative jet `(g(x), g'(x), ..., g^{(n)}(x))` of a single-variable function `g`. -/
noncomputable def spatialJetOfFun (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : Fin (n + 1) → ℝ :=
  fun j : Fin (n + 1) ↦ iteratedDeriv j.val g x

lemma spatialJetOfFun_def (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    spatialJetOfFun n g x = fun j : Fin (n + 1) ↦ iteratedDeriv j.val g x := by
  unfold spatialJetOfFun; rfl

@[simp]
lemma spatialJetOfFun_apply (n : ℕ) (g : ℝ → ℝ) (x : ℝ) (j : Fin (n + 1)) :
    spatialJetOfFun n g x j = iteratedDeriv j.val g x := by
  unfold spatialJetOfFun; rfl

lemma spatialJet_eq_spatialJetOfFun (n : ℕ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spatialJet n u x t = spatialJetOfFun n (fun ξ ↦ u ξ t) x := by
  unfold spatialJet spatialJetOfFun; rfl

/-- Generalized separable ansatz `u(x, t) = ∑_{k=1}^m ψ_k(t) φ_k(x)`. -/
def generalizedSeparableAnsatz {m : ℕ} (φ : Fin m → ℝ → ℝ) (ψ : Fin m → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  ∑ k : Fin m, ψ k t * φ k x

lemma generalizedSeparableAnsatz_def {m : ℕ} (φ : Fin m → ℝ → ℝ) (ψ : Fin m → ℝ → ℝ) :
    generalizedSeparableAnsatz φ ψ = fun x t ↦ ∑ k : Fin m, ψ k t * φ k x := by
  unfold generalizedSeparableAnsatz; rfl

@[simp]
lemma generalizedSeparableAnsatz_apply {m : ℕ} (φ : Fin m → ℝ → ℝ) (ψ : Fin m → ℝ → ℝ)
    (x t : ℝ) :
    generalizedSeparableAnsatz φ ψ x t = ∑ k : Fin m, ψ k t * φ k x := by
  unfold generalizedSeparableAnsatz; rfl

/-- Polynomial separable ansatz `u(x, t) = ∑_{k=0}^m ψ_k(t) x^k`. -/
def polynomialSeparableAnsatz {m : ℕ} (ψ : Fin (m + 1) → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑ k : Fin (m + 1), ψ k t * x ^ (k : ℕ)

lemma polynomialSeparableAnsatz_def {m : ℕ} (ψ : Fin (m + 1) → ℝ → ℝ) :
    polynomialSeparableAnsatz ψ = fun x t ↦ ∑ k : Fin (m + 1), ψ k t * x ^ (k : ℕ) := by
  unfold polynomialSeparableAnsatz; rfl

@[simp]
lemma polynomialSeparableAnsatz_apply {m : ℕ} (ψ : Fin (m + 1) → ℝ → ℝ) (x t : ℝ) :
    polynomialSeparableAnsatz ψ x t = ∑ k : Fin (m + 1), ψ k t * x ^ (k : ℕ) := by
  unfold polynomialSeparableAnsatz; rfl

/-- Polynomial separable ansatz is the generalized separable ansatz with monomial basis
`φ_k(x) = x^k`. -/
lemma polynomialSeparableAnsatz_eq_generalized (m : ℕ) (ψ : Fin (m + 1) → ℝ → ℝ) :
    polynomialSeparableAnsatz ψ = generalizedSeparableAnsatz (fun k x ↦ x ^ (k : ℕ)) ψ := by
  unfold polynomialSeparableAnsatz generalizedSeparableAnsatz; rfl

/-- Functional separable ansatz `u(x, t) = U(∑_{k=1}^m ψ_k(t) φ_k(x))`. -/
def functionalSeparableAnsatz {m : ℕ} (U : ℝ → ℝ) (φ : Fin m → ℝ → ℝ) (ψ : Fin m → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  U (generalizedSeparableAnsatz φ ψ x t)

lemma functionalSeparableAnsatz_def {m : ℕ} (U : ℝ → ℝ) (φ : Fin m → ℝ → ℝ)
    (ψ : Fin m → ℝ → ℝ) :
    functionalSeparableAnsatz U φ ψ = fun x t ↦ U (generalizedSeparableAnsatz φ ψ x t) := by
  unfold functionalSeparableAnsatz; rfl

@[simp]
lemma functionalSeparableAnsatz_apply {m : ℕ} (U : ℝ → ℝ) (φ : Fin m → ℝ → ℝ)
    (ψ : Fin m → ℝ → ℝ) (x t : ℝ) :
    functionalSeparableAnsatz U φ ψ x t = U (generalizedSeparableAnsatz φ ψ x t) := by
  unfold functionalSeparableAnsatz; rfl

/-- Polynomial functional separable ansatz `u(x, t) = U(∑_{k=0}^m ψ_k(t) x^k)`. -/
def polynomialFunctionalAnsatz {m : ℕ} (U : ℝ → ℝ) (ψ : Fin (m + 1) → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  U (polynomialSeparableAnsatz ψ x t)

lemma polynomialFunctionalAnsatz_def {m : ℕ} (U : ℝ → ℝ) (ψ : Fin (m + 1) → ℝ → ℝ) :
    polynomialFunctionalAnsatz U ψ = fun x t ↦ U (polynomialSeparableAnsatz ψ x t) := by
  unfold polynomialFunctionalAnsatz; rfl

@[simp]
lemma polynomialFunctionalAnsatz_apply {m : ℕ} (U : ℝ → ℝ) (ψ : Fin (m + 1) → ℝ → ℝ)
    (x t : ℝ) :
    polynomialFunctionalAnsatz U ψ x t = U (polynomialSeparableAnsatz ψ x t) := by
  unfold polynomialFunctionalAnsatz; rfl

lemma polynomialFunctionalAnsatz_eq_functional (m : ℕ) (U : ℝ → ℝ) (ψ : Fin (m + 1) → ℝ → ℝ) :
    polynomialFunctionalAnsatz U ψ =
      functionalSeparableAnsatz U (fun k x ↦ x ^ (k : ℕ)) ψ := by
  unfold polynomialFunctionalAnsatz functionalSeparableAnsatz polynomialSeparableAnsatz
  unfold generalizedSeparableAnsatz; rfl

/-- Classical solution predicate on `Ωx × Ωt` for the autonomous evolution PDE
`u_t = F(x, u, u_x, ..., u_x^{(n)}; a_1, ..., a_p)`. -/
def SolvesAutonomousPDE {n p : ℕ} (F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ)
    (a : Fin p → ℝ) (u : ℝ → ℝ → ℝ) (Ωx Ωt : Set ℝ) : Prop :=
  ∀ x ∈ Ωx, ∀ t ∈ Ωt, HasDerivAt (fun τ ↦ u x τ) (F x (spatialJet n u x t) a) t

@[simp]
lemma solvesAutonomousPDE_iff {n p : ℕ} (F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ)
    (a : Fin p → ℝ) (u : ℝ → ℝ → ℝ) (Ωx Ωt : Set ℝ) :
    SolvesAutonomousPDE F a u Ωx Ωt ↔
      ∀ x ∈ Ωx, ∀ t ∈ Ωt, HasDerivAt (fun τ ↦ u x τ) (F x (spatialJet n u x t) a) t := by
  unfold SolvesAutonomousPDE; rfl

/-- Classical solution predicate on `Ωx × Ωt` for the non-autonomous evolution PDE
`u_t = F(x, u, u_x, ..., u_x^{(n)}; a_1(t), ..., a_p(t))`. -/
def SolvesNonAutonomousPDE {n p : ℕ} (F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ)
    (a : ℝ → Fin p → ℝ) (u : ℝ → ℝ → ℝ) (Ωx Ωt : Set ℝ) : Prop :=
  ∀ x ∈ Ωx, ∀ t ∈ Ωt, HasDerivAt (fun τ ↦ u x τ) (F x (spatialJet n u x t) (a t)) t

@[simp]
lemma solvesNonAutonomousPDE_iff {n p : ℕ} (F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ)
    (a : ℝ → Fin p → ℝ) (u : ℝ → ℝ → ℝ) (Ωx Ωt : Set ℝ) :
    SolvesNonAutonomousPDE F a u Ωx Ωt ↔
      ∀ x ∈ Ωx, ∀ t ∈ Ωt, HasDerivAt (fun τ ↦ u x τ) (F x (spatialJet n u x t) (a t)) t := by
  unfold SolvesNonAutonomousPDE; rfl

/-- Classical solution predicate on `Ωt` for the autonomous ODE system
`ψ_k'(t) = f_k(ψ_1(t), ..., ψ_m(t); a_1, ..., a_p)`. -/
def SolvesAutonomousODE {m p : ℕ} (f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ))
    (a : Fin p → ℝ) (ψ : Fin m → ℝ → ℝ) (Ωt : Set ℝ) : Prop :=
  ∀ t ∈ Ωt, ∀ k : Fin m, HasDerivAt (ψ k) (f (fun i ↦ ψ i t) a k) t

@[simp]
lemma solvesAutonomousODE_iff {m p : ℕ} (f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ))
    (a : Fin p → ℝ) (ψ : Fin m → ℝ → ℝ) (Ωt : Set ℝ) :
    SolvesAutonomousODE f a ψ Ωt ↔
      ∀ t ∈ Ωt, ∀ k : Fin m, HasDerivAt (ψ k) (f (fun i ↦ ψ i t) a k) t := by
  unfold SolvesAutonomousODE; rfl

/-- Classical solution predicate on `Ωt` for the non-autonomous ODE system
`ψ_k'(t) = f_k(ψ_1(t), ..., ψ_m(t); a_1(t), ..., a_p(t))`. -/
def SolvesNonAutonomousODE {m p : ℕ} (f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ))
    (a : ℝ → Fin p → ℝ) (ψ : Fin m → ℝ → ℝ) (Ωt : Set ℝ) : Prop :=
  ∀ t ∈ Ωt, ∀ k : Fin m, HasDerivAt (ψ k) (f (fun i ↦ ψ i t) (a t) k) t

@[simp]
lemma solvesNonAutonomousODE_iff {m p : ℕ} (f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ))
    (a : ℝ → Fin p → ℝ) (ψ : Fin m → ℝ → ℝ) (Ωt : Set ℝ) :
    SolvesNonAutonomousODE f a ψ Ωt ↔
      ∀ t ∈ Ωt, ∀ k : Fin m, HasDerivAt (ψ k) (f (fun i ↦ ψ i t) (a t) k) t := by
  unfold SolvesNonAutonomousODE; rfl

/-- Invariance of the subspace `span {φ_1, ..., φ_m}` under the spatial operator `F[·](·; a)`
with expansion coefficients `f(c; a)` on `Ωx`. -/
def IsInvariantSpatialSubspace {m n p : ℕ} (F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ)
    (φ : Fin m → ℝ → ℝ) (f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ)) (Ωx : Set ℝ) : Prop :=
  ∀ (c : Fin m → ℝ) (a : Fin p → ℝ), ∀ x ∈ Ωx,
    F x (fun j ↦ ∑ k : Fin m, c k * iteratedDeriv (j : ℕ) (φ k) x) a =
      ∑ k : Fin m, f c a k * φ k x

@[simp]
lemma isInvariantSpatialSubspace_iff {m n p : ℕ}
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ)
    (φ : Fin m → ℝ → ℝ) (f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ)) (Ωx : Set ℝ) :
    IsInvariantSpatialSubspace F φ f Ωx ↔
      ∀ (c : Fin m → ℝ) (a : Fin p → ℝ), ∀ x ∈ Ωx,
        F x (fun j ↦ ∑ k : Fin m, c k * iteratedDeriv (j : ℕ) (φ k) x) a =
          ∑ k : Fin m, f c a k * φ k x := by
  unfold IsInvariantSpatialSubspace; rfl

/-- Linear time-differential operator `L[g](t) = ∑_{i=1}^s c_i(t) g^{(i)}(t)`. -/
noncomputable def linearTimeOperator {s : ℕ} (c : Fin s → ℝ → ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin s, c i t * iteratedDeriv ((i : ℕ) + 1) g t

lemma linearTimeOperator_def {s : ℕ} (c : Fin s → ℝ → ℝ) (g : ℝ → ℝ) (t : ℝ) :
    linearTimeOperator c g t = ∑ i : Fin s, c i t * iteratedDeriv ((i : ℕ) + 1) g t := by
  unfold linearTimeOperator; rfl

@[simp]
lemma linearTimeOperator_apply {s : ℕ} (c : Fin s → ℝ → ℝ) (g : ℝ → ℝ) (t : ℝ) :
    linearTimeOperator c g t = ∑ i : Fin s, c i t * iteratedDeriv ((i : ℕ) + 1) g t := by
  unfold linearTimeOperator; rfl

/-- Solution predicate for a non-autonomous PDE with general linear time-differential operator
`L[u](x, t) = F(x, u, ..., u_x^{(n)}; a(t))` on the left-hand side. -/
def SolvesGeneralTimeNonAutonomousPDE {s n p : ℕ} (c : Fin s → ℝ → ℝ)
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ) (a : ℝ → Fin p → ℝ)
    (u : ℝ → ℝ → ℝ) (Ωx Ωt : Set ℝ) : Prop :=
  ∀ x ∈ Ωx, ∀ t ∈ Ωt,
    linearTimeOperator c (fun τ ↦ u x τ) t = F x (spatialJet n u x t) (a t)

@[simp]
lemma solvesGeneralTimeNonAutonomousPDE_iff {s n p : ℕ} (c : Fin s → ℝ → ℝ)
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin p → ℝ) → ℝ) (a : ℝ → Fin p → ℝ)
    (u : ℝ → ℝ → ℝ) (Ωx Ωt : Set ℝ) :
    SolvesGeneralTimeNonAutonomousPDE c F a u Ωx Ωt ↔
      ∀ x ∈ Ωx, ∀ t ∈ Ωt,
        linearTimeOperator c (fun τ ↦ u x τ) t = F x (spatialJet n u x t) (a t) := by
  unfold SolvesGeneralTimeNonAutonomousPDE; rfl

/-- Solution predicate for a non-autonomous ODE system with general linear time-differential
operator `L[ψ_k](t) = f_k(ψ(t); a(t))` on the left-hand side. -/
def SolvesGeneralTimeNonAutonomousODE {s m p : ℕ} (c : Fin s → ℝ → ℝ)
    (f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ)) (a : ℝ → Fin p → ℝ)
    (ψ : Fin m → ℝ → ℝ) (Ωt : Set ℝ) : Prop :=
  ∀ t ∈ Ωt, ∀ k : Fin m, linearTimeOperator c (ψ k) t = f (fun i ↦ ψ i t) (a t) k

@[simp]
lemma solvesGeneralTimeNonAutonomousODE_iff {s m p : ℕ} (c : Fin s → ℝ → ℝ)
    (f : (Fin m → ℝ) → (Fin p → ℝ) → (Fin m → ℝ)) (a : ℝ → Fin p → ℝ)
    (ψ : Fin m → ℝ → ℝ) (Ωt : Set ℝ) :
    SolvesGeneralTimeNonAutonomousODE c f a ψ Ωt ↔
      ∀ t ∈ Ωt, ∀ k : Fin m, linearTimeOperator c (ψ k) t = f (fun i ↦ ψ i t) (a t) k := by
  unfold SolvesGeneralTimeNonAutonomousODE; rfl

/-- Classical solution predicate on `Ωx × Ωt` for the constant-delay evolution PDE
`u_t = F(x, u, ..., u_x^{(n)}; ū, ..., ū_x^{(q)})` with `ū(x, t) = u(x, t - τ₀)`. -/
def SolvesConstDelayPDE {n q : ℕ}
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ) (τ₀ : ℝ)
    (u : ℝ → ℝ → ℝ) (Ωx Ωt : Set ℝ) : Prop :=
  ∀ x ∈ Ωx, ∀ t ∈ Ωt,
    HasDerivAt (fun s ↦ u x s) (F x (spatialJet n u x t) (spatialJet q u x (t - τ₀))) t

@[simp]
lemma solvesConstDelayPDE_iff {n q : ℕ}
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ) (τ₀ : ℝ)
    (u : ℝ → ℝ → ℝ) (Ωx Ωt : Set ℝ) :
    SolvesConstDelayPDE F τ₀ u Ωx Ωt ↔
      ∀ x ∈ Ωx, ∀ t ∈ Ωt,
        HasDerivAt (fun s ↦ u x s) (F x (spatialJet n u x t) (spatialJet q u x (t - τ₀))) t := by
  unfold SolvesConstDelayPDE; rfl

/-- Classical solution predicate on `Ωx × Ωt` for the variable-delay evolution PDE
`u_t = F(x, u, ..., u_x^{(n)}; ū, ..., ū_x^{(q)})` with `ū(x, t) = u(x, t - τ(t))`. -/
def SolvesVarDelayPDE {n q : ℕ}
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ) (τ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (Ωx Ωt : Set ℝ) : Prop :=
  ∀ x ∈ Ωx, ∀ t ∈ Ωt,
    HasDerivAt (fun s ↦ u x s) (F x (spatialJet n u x t) (spatialJet q u x (t - τ t))) t

@[simp]
lemma solvesVarDelayPDE_iff {n q : ℕ}
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ) (τ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (Ωx Ωt : Set ℝ) :
    SolvesVarDelayPDE F τ u Ωx Ωt ↔
      ∀ x ∈ Ωx, ∀ t ∈ Ωt,
        HasDerivAt (fun s ↦ u x s) (F x (spatialJet n u x t) (spatialJet q u x (t - τ t))) t := by
  unfold SolvesVarDelayPDE; rfl

/-- Classical solution predicate on `Ωt` for the constant-delay ODE system
`ψ_k'(t) = f_k(ψ(t); ψ(t - τ₀))`. -/
def SolvesConstDelayODE {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (τ₀ : ℝ) (ψ : Fin m → ℝ → ℝ) (Ωt : Set ℝ) : Prop :=
  ∀ t ∈ Ωt, ∀ k : Fin m, HasDerivAt (ψ k) (f (fun i ↦ ψ i t) (fun i ↦ ψ i (t - τ₀)) k) t

@[simp]
lemma solvesConstDelayODE_iff {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (τ₀ : ℝ) (ψ : Fin m → ℝ → ℝ) (Ωt : Set ℝ) :
    SolvesConstDelayODE f τ₀ ψ Ωt ↔
      ∀ t ∈ Ωt, ∀ k : Fin m, HasDerivAt (ψ k) (f (fun i ↦ ψ i t) (fun i ↦ ψ i (t - τ₀)) k) t := by
  unfold SolvesConstDelayODE; rfl

/-- Classical solution predicate on `Ωt` for the variable-delay ODE system
`ψ_k'(t) = f_k(ψ(t); ψ(t - τ(t)))`. -/
def SolvesVarDelayODE {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (τ : ℝ → ℝ) (ψ : Fin m → ℝ → ℝ) (Ωt : Set ℝ) : Prop :=
  ∀ t ∈ Ωt, ∀ k : Fin m, HasDerivAt (ψ k) (f (fun i ↦ ψ i t) (fun i ↦ ψ i (t - τ t)) k) t

@[simp]
lemma solvesVarDelayODE_iff {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (τ : ℝ → ℝ) (ψ : Fin m → ℝ → ℝ) (Ωt : Set ℝ) :
    SolvesVarDelayODE f τ ψ Ωt ↔
      ∀ t ∈ Ωt, ∀ k : Fin m, HasDerivAt (ψ k) (f (fun i ↦ ψ i t) (fun i ↦ ψ i (t - τ t)) k) t := by
  unfold SolvesVarDelayODE; rfl

/-- Two-argument invariant-subspace identity for a delay spatial operator `F[u; ū]` on
`span {φ_1, ..., φ_m}` with expansion coefficients `f(c; cbar)` on `Ωx`. -/
def IsInvariantDelaySubspace {m n q : ℕ}
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ)
    (φ : Fin m → ℝ → ℝ) (f : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (Ωx : Set ℝ) : Prop :=
  ∀ (c cbar : Fin m → ℝ), ∀ x ∈ Ωx,
    F x (fun j ↦ ∑ k : Fin m, c k * iteratedDeriv (j : ℕ) (φ k) x)
      (fun j ↦ ∑ k : Fin m, cbar k * iteratedDeriv (j : ℕ) (φ k) x) =
      ∑ k : Fin m, f c cbar k * φ k x

@[simp]
lemma isInvariantDelaySubspace_iff {m n q : ℕ}
    (F : ℝ → (Fin (n + 1) → ℝ) → (Fin (q + 1) → ℝ) → ℝ)
    (φ : Fin m → ℝ → ℝ) (f : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (Ωx : Set ℝ) :
    IsInvariantDelaySubspace F φ f Ωx ↔
      ∀ (c cbar : Fin m → ℝ), ∀ x ∈ Ωx,
        F x (fun j ↦ ∑ k : Fin m, c k * iteratedDeriv (j : ℕ) (φ k) x)
          (fun j ↦ ∑ k : Fin m, cbar k * iteratedDeriv (j : ℕ) (φ k) x) =
          ∑ k : Fin m, f c cbar k * φ k x := by
  unfold IsInvariantDelaySubspace; rfl

/-- Spatial jet of a linear combination `∑ k, c_k φ_k(x)` distributes linearly over `k`. -/
lemma spatialJetOfFun_sum {m : ℕ} (n : ℕ) (c : Fin m → ℝ) (φ : Fin m → ℝ → ℝ)
    (hφ : ∀ k : Fin m, ContDiff ℝ n (φ k)) (x : ℝ) :
    spatialJetOfFun n (fun ξ ↦ ∑ k : Fin m, c k * φ k ξ) x =
      fun j : Fin (n + 1) ↦ ∑ k : Fin m, c k * iteratedDeriv (j : ℕ) (φ k) x := by
  ext j
  have hsum :
      (fun ξ ↦ ∑ k : Fin m, c k * φ k ξ) = ∑ k : Fin m, (fun ξ ↦ c k * φ k ξ) := by
    ext ξ
    simp
  rw [spatialJetOfFun_apply, hsum, iteratedDeriv_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact iteratedDeriv_const_mul_field (c k) (φ k)
  · intro k _
    exact (contDiff_const.mul (hφ k)).contDiffAt.of_le (by exact_mod_cast Nat.le_of_lt_succ j.2)

/-- Spatial jet of `generalizedSeparableAnsatz φ ψ` at `(x, t)` equals the linear combination
of spatial derivatives of `φ` weighted by `ψ(t)`. -/
lemma spatialJet_generalizedSeparable {m : ℕ} (n : ℕ) (ψ : Fin m → ℝ → ℝ) (φ : Fin m → ℝ → ℝ)
    (hφ : ∀ k : Fin m, ContDiff ℝ n (φ k)) (x t : ℝ) :
    spatialJet n (generalizedSeparableAnsatz φ ψ) x t =
      fun j : Fin (n + 1) ↦ ∑ k : Fin m, ψ k t * iteratedDeriv (j : ℕ) (φ k) x :=
  spatialJetOfFun_sum n (fun k ↦ ψ k t) φ hφ x

/-- Time derivative of `generalizedSeparableAnsatz φ ψ` at `(x, t)`. -/
lemma hasDerivAt_generalizedSeparable_time {m : ℕ} (φ : Fin m → ℝ → ℝ)
    (ψ ψ' : Fin m → ℝ → ℝ) (x t : ℝ) (hψ : ∀ k : Fin m, HasDerivAt (ψ k) (ψ' k t) t) :
    HasDerivAt (fun τ ↦ generalizedSeparableAnsatz φ ψ x τ)
      (∑ k : Fin m, ψ' k t * φ k x) t := by
  have hfun :
      (fun τ ↦ generalizedSeparableAnsatz φ ψ x τ) =
        ∑ k : Fin m, (fun τ ↦ ψ k τ * φ k x) := by
    ext τ
    simp [generalizedSeparableAnsatz]
  rw [hfun]
  refine HasDerivAt.sum fun k _ ↦ ?_
  exact (hψ k).mul_const (φ k x)

/-- Higher-order time derivative of `generalizedSeparableAnsatz φ ψ` distributes over `k`. -/
lemma iteratedDeriv_generalizedSeparable_time {m : ℕ} (r : ℕ) (φ : Fin m → ℝ → ℝ)
    (ψ : Fin m → ℝ → ℝ) (hψ : ∀ k : Fin m, ContDiff ℝ r (ψ k)) (x t : ℝ) :
    iteratedDeriv r (fun τ ↦ generalizedSeparableAnsatz φ ψ x τ) t =
      ∑ k : Fin m, iteratedDeriv r (ψ k) t * φ k x := by
  have hfun :
      (fun τ ↦ generalizedSeparableAnsatz φ ψ x τ) =
        ∑ k : Fin m, (fun τ ↦ ψ k τ * φ k x) := by
    ext τ
    simp [generalizedSeparableAnsatz]
  rw [hfun, iteratedDeriv_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (fun τ ↦ ψ k τ * φ k x) = (φ k x * ψ k ·) := by
      ext τ
      ring
    rw [hmul, iteratedDeriv_const_mul_field]
    ring
  · intro k _
    exact ((hψ k).mul contDiff_const).contDiffAt

end Papers.arxiv_2405_20474
