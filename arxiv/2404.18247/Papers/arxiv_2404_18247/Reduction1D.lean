module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Lopes Cardoso, Damián Mayorga Peña,
   Suresh Nampuri, "Classical integrability in the presence of a cosmological constant: analytic
   and machine learning results", arXiv:2404.18247 (v1), https://arxiv.org/abs/2404.18247, DOI:
   https://doi.org/10.1002/prop.202400267. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18247.Defs
public import Papers.arxiv_2404_18247.FieldEquations2D
public import Papers.arxiv_2404_18247.Subspace2D
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Effective Action, 4D-to-2D Consistency, and Field Equations (`arXiv:2404.18247v1`)

Formalization of the one-dimensional reduction of 4D Einstein–Maxwell-scalar theory, boundary and
constant-shift invariance, Euler–Lagrange equations and energy constancy `H = β`, and the
4D-to-2D subspace consistency bridge (`(882)-(885)` vs `(330), (342), (348), (352)`), proved under
standard Lean axioms; see `Integrability1D` for canonical Lax pairs and `Π_I` currents.

## Source correspondence

- `fortschr.tex` (`arXiv:2404.18247v1`), Section `\ref{sec:red1d}`
  (lines `862-951`).

## Formalization Notes

None for Section `\ref{sec:red1d}`.
-/

public section

namespace Papers.arxiv_2404_18247

open Matrix
open scoped InnerProductSpace Topology

/-! ### 1. Rescaled vs. Bulk 1D Lagrangian and Boundary / Constant Shifts -/

section ActionEquivalence

/-- Scalar kinetic quadratic form `∑ I J, G I J * v I * v J`. -/
def scalarKinetic {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ I : Fin N, ∑ J : Fin N, G I J * v I * v J

theorem scalarKinetic_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    scalarKinetic G v = ∑ I : Fin N, ∑ J : Fin N, G I J * v I * v J := by
  rfl

/-- Algebraic identity relating the `(U, ψ)` rescaled integrand and the `(A, B)` bulk integrand
under `A = exp(ψ + U)` and `B = exp(ψ - U)`. -/
theorem rescaled_bulk_identity {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ)
    (ψ U ψ' U' : ℝ) (φ φ' : EuclideanSpace ℝ (Fin N)) :
    let A := Real.exp (ψ + U)
    let B := Real.exp (ψ - U)
    let A' := (ψ' + U') * A
    let B' := (ψ' - U') * B
    Real.exp (2 * ψ) * (U' ^ 2 - ψ' ^ 2 + scalarKinetic G φ' +
      V_EM φ * Real.exp (2 * U - 4 * ψ) + Real.exp (-2 * U) * V φ) =
      -(A' * B') + A * B * scalarKinetic G φ' + V_EM φ / B ^ 2 + B ^ 2 * V φ := by
  dsimp only
  have hAB : Real.exp (ψ + U) * Real.exp (ψ - U) = Real.exp (2 * ψ) := by
    rw [← Real.exp_add]; ring_nf
  have hBsq : Real.exp (ψ - U) ^ 2 = Real.exp (2 * ψ - 2 * U) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hdiv : V_EM φ / Real.exp (ψ - U) ^ 2 =
      Real.exp (2 * ψ) * (V_EM φ * Real.exp (2 * U - 4 * ψ)) := by
    rw [hBsq, div_eq_mul_inv, ← Real.exp_neg]
    calc V_EM φ * Real.exp (-(2 * ψ - 2 * U))
        = V_EM φ * Real.exp (2 * ψ + (2 * U - 4 * ψ)) := by congr 2; ring
      _ = Real.exp (2 * ψ) * (V_EM φ * Real.exp (2 * U - 4 * ψ)) := by
          rw [Real.exp_add]; ring
  have hV : Real.exp (ψ - U) ^ 2 * V φ = Real.exp (2 * ψ) * (Real.exp (-2 * U) * V φ) := by
    rw [hBsq]
    calc Real.exp (2 * ψ - 2 * U) * V φ
        = Real.exp (2 * ψ + -2 * U) * V φ := by congr 2; ring
      _ = Real.exp (2 * ψ) * (Real.exp (-2 * U) * V φ) := by
          rw [Real.exp_add, mul_assoc]
  have h1 : -((ψ' + U') * Real.exp (ψ + U) * ((ψ' - U') * Real.exp (ψ - U))) =
      Real.exp (2 * ψ) * (U' ^ 2 - ψ' ^ 2) := by
    calc -((ψ' + U') * Real.exp (ψ + U) * ((ψ' - U') * Real.exp (ψ - U)))
        = (Real.exp (ψ + U) * Real.exp (ψ - U)) * (U' ^ 2 - ψ' ^ 2) := by ring
      _ = Real.exp (2 * ψ) * (U' ^ 2 - ψ' ^ 2) := by rw [hAB]
  calc Real.exp (2 * ψ) * (U' ^ 2 - ψ' ^ 2 + scalarKinetic G φ' +
      V_EM φ * Real.exp (2 * U - 4 * ψ) + Real.exp (-2 * U) * V φ)
      = Real.exp (2 * ψ) * (U' ^ 2 - ψ' ^ 2) +
          Real.exp (2 * ψ) * scalarKinetic G φ' +
          Real.exp (2 * ψ) * (V_EM φ * Real.exp (2 * U - 4 * ψ)) +
          Real.exp (2 * ψ) * (Real.exp (-2 * U) * V φ) := by ring
    _ = -((ψ' + U') * Real.exp (ψ + U) * ((ψ' - U') * Real.exp (ψ - U))) +
          Real.exp (ψ + U) * Real.exp (ψ - U) * scalarKinetic G φ' +
          V_EM φ / Real.exp (ψ - U) ^ 2 + Real.exp (ψ - U) ^ 2 * V φ := by
        rw [h1, hAB, hdiv, hV]

/-- Differential equivalence of the rescaled `(U, ψ, φ)` and bulk `(A, B, φ)` Lagrangians along
differentiable curves `ψ, U : ℝ → ℝ`. -/
theorem rescaledLagrangian_eq_bulkLagrangian {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ)
    {ψ U : ℝ → ℝ} {ψ' U' r : ℝ} {φ φ' : EuclideanSpace ℝ (Fin N)}
    (hψ : HasDerivAt ψ ψ' r) (hU : HasDerivAt U U' r) :
    let A := fun s ↦ Real.exp (ψ s + U s)
    let B := fun s ↦ Real.exp (ψ s - U s)
    ∃ A' B' : ℝ, HasDerivAt A A' r ∧ HasDerivAt B B' r ∧
      Real.exp (2 * ψ r) * (U' ^ 2 - ψ' ^ 2 + scalarKinetic G φ' +
        V_EM φ * Real.exp (2 * U r - 4 * ψ r) + Real.exp (-2 * U r) * V φ) =
        -(A' * B') + A r * B r * scalarKinetic G φ' + V_EM φ / B r ^ 2 + B r ^ 2 * V φ := by
  refine ⟨(ψ' + U') * Real.exp (ψ r + U r), (ψ' - U') * Real.exp (ψ r - U r), ?_, ?_, ?_⟩
  · simpa [mul_comm] using (hψ.add hU).exp
  · simpa [mul_comm] using (hψ.sub hU).exp
  · exact rescaled_bulk_identity G V_EM V (ψ r) (U r) ψ' U' φ φ'

/-- The total-derivative integral of `[exp(2 ψ) (2 ψ' - U')]'` evaluates solely to endpoint
boundary data. -/
theorem integral_totalDeriv_exp_eq_sub {ψ ψ' U' td : ℝ → ℝ} {a b : ℝ}
    (htd : ∀ r ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ Real.exp (2 * ψ s) * (2 * ψ' s - U' s)) (td r) r)
    (hint : IntervalIntegrable td MeasureTheory.volume a b) :
    ∫ r in a..b, td r =
      Real.exp (2 * ψ b) * (2 * ψ' b - U' b) - Real.exp (2 * ψ a) * (2 * ψ' a - U' a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt htd hint

/-- Along any variation preserving `(ψ, ψ', U')` at endpoints `a` and `b`, the total-derivative
integral has zero variation derivative. -/
theorem hasDerivAt_integral_totalDeriv_exp_zero {ψ ψ' U' td : ℝ → ℝ → ℝ} {a b s₀ : ℝ}
    (htd : ∀ s r, r ∈ Set.uIcc a b →
      HasDerivAt (fun t ↦ Real.exp (2 * ψ s t) * (2 * ψ' s t - U' s t)) (td s r) r)
    (hint : ∀ s, IntervalIntegrable (td s) MeasureTheory.volume a b)
    (ha : ∀ s, (ψ s a, ψ' s a, U' s a) = (ψ s₀ a, ψ' s₀ a, U' s₀ a))
    (hb : ∀ s, (ψ s b, ψ' s b, U' s b) = (ψ s₀ b, ψ' s₀ b, U' s₀ b)) :
    HasDerivAt (fun s ↦ ∫ r in a..b, td s r) 0 s₀ := by
  have hconst : (fun s ↦ ∫ r in a..b, td s r) = fun _ ↦ ∫ r in a..b, td s₀ r := by
    ext s
    rw [integral_totalDeriv_exp_eq_sub (htd s) (hint s),
      integral_totalDeriv_exp_eq_sub (htd s₀) (hint s₀)]
    have ha' := ha s; have hb' := hb s
    simp only [Prod.mk.injEq] at ha' hb'
    rcases ha' with ⟨hψa, hψ'a, hU'a⟩; rcases hb' with ⟨hψb, hψ'b, hU'b⟩
    rw [hψa, hψ'a, hU'a, hψb, hψ'b, hU'b]
  rw [hconst]
  exact hasDerivAt_const s₀ _

/-- Dropping `-α` from a Lagrangian shifts `TauCeti.lagrangianAction` by an endpoint constant. -/
theorem lagrangianAction_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ → E × E → ℝ) (α : ℝ) (q : ℝ → E) (a b : ℝ)
    (hint : IntervalIntegrable (fun t ↦ L t (q t, deriv q t)) MeasureTheory.volume a b) :
    TauCeti.lagrangianAction (fun t x ↦ L t x - α) q a b =
      TauCeti.lagrangianAction L q a b - (b - a) * α := by
  rw [TauCeti.lagrangianAction_def, TauCeti.lagrangianAction_def,
    intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul]

/-- Dropping a constant `-α` from a smooth Lagrangian preserves stationarity of the action. -/
theorem isActionStationary_sub_const_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ → E × E → ℝ} {a b : ℝ} {n : WithTop ℕ∞} {q : ℝ → E} (α : ℝ)
    (hn : 2 ≤ n) (hn' : n ≤ (⊤ : ℕ∞))
    (hq : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ n q t)
    (hL : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2 (Function.uncurry L) (t, q t, deriv q t)) :
    TauCeti.IsActionStationary n (fun t x ↦ L t x - α) q a b ↔
      TauCeti.IsActionStationary n L q a b := by
  have hL' : ∀ t ∈ Set.uIcc a b,
      ContDiffAt ℝ 2 (Function.uncurry fun t x ↦ L t x - α) (t, q t, deriv q t) := fun t ht ↦
    (hL t ht).sub contDiffAt_const
  rw [TauCeti.isActionStationary_iff_eulerLagrange hn hn' hq hL',
    TauCeti.isActionStationary_iff_eulerLagrange hn hn' hq hL]
  refine forall₂_congr fun t _ ↦ ?_
  have h1 : (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u) - α) (deriv q s)) =
      fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (deriv q s) := by ext s u; simp [fderiv_sub_const]
  have h2 : fderiv ℝ (fun y ↦ L t (y, deriv q t) - α) (q t) =
      fderiv ℝ (fun y ↦ L t (y, deriv q t)) (q t) := by simp [fderiv_sub_const]
  rw [h1, h2]

end ActionEquivalence

/-! ### 2. General `N`-Scalar Bulk Lagrangian, Euler–Lagrange, and 4D Field Equations -/

section BulkDynamics

/-- Coordinate index of the radial metric variable `A = a² b`. -/
def idxA (N : ℕ) : Fin (2 + N) := Fin.castAdd N 0

/-- Coordinate index of the radial metric variable `B = b`. -/
def idxB (N : ℕ) : Fin (2 + N) := Fin.castAdd N 1

/-- Coordinate index of the `I`-th scalar field `φ^I`. -/
def idxPhi {N : ℕ} (I : Fin N) : Fin (2 + N) := Fin.natAdd 2 I

theorem idxA_def (N : ℕ) : idxA N = Fin.castAdd N 0 := by rfl
theorem idxB_def (N : ℕ) : idxB N = Fin.castAdd N 1 := by rfl
theorem idxPhi_def {N : ℕ} (I : Fin N) : idxPhi I = Fin.natAdd 2 I := by rfl

@[simp] theorem idxA_ne_idxB (N : ℕ) : idxA N ≠ idxB N := by
  intro h; have := congrArg Fin.val h; simp [idxA, idxB] at this
@[simp] theorem idxB_ne_idxA (N : ℕ) : idxB N ≠ idxA N := (idxA_ne_idxB N).symm
@[simp] theorem idxA_ne_idxPhi {N : ℕ} (I : Fin N) : idxA N ≠ idxPhi I := by
  intro h; have := congrArg Fin.val h; simp [idxA, idxPhi] at this; omega
@[simp] theorem idxPhi_ne_idxA {N : ℕ} (I : Fin N) : idxPhi I ≠ idxA N := (idxA_ne_idxPhi I).symm
@[simp] theorem idxB_ne_idxPhi {N : ℕ} (I : Fin N) : idxB N ≠ idxPhi I := by
  intro h; have := congrArg Fin.val h; simp [idxB, idxPhi] at this; omega
@[simp] theorem idxPhi_ne_idxB {N : ℕ} (I : Fin N) : idxPhi I ≠ idxB N := (idxB_ne_idxPhi I).symm
@[simp] theorem idxPhi_inj {N : ℕ} {I J : Fin N} : idxPhi I = idxPhi J ↔ I = J := by
  simp [idxPhi, Fin.ext_iff]

/-- Projection of `EuclideanSpace ℝ (Fin (2 + N))` onto the `N` scalar field coordinates. -/
def scalarProj {N : ℕ} (q : EuclideanSpace ℝ (Fin (2 + N))) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun I ↦ q (idxPhi I))

theorem scalarProj_def {N : ℕ} (q : EuclideanSpace ℝ (Fin (2 + N))) :
    scalarProj q = WithLp.toLp 2 (fun I ↦ q (idxPhi I)) := by rfl

@[simp] theorem scalarProj_apply {N : ℕ} (q : EuclideanSpace ℝ (Fin (2 + N))) (I : Fin N) :
    scalarProj q I = q (idxPhi I) := by rfl

/-- Constructor assembling `(A, B, φ)` into `EuclideanSpace ℝ (Fin (2 + N))`. -/
def configMk {N : ℕ} (A B : ℝ) (φ : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin (2 + N)) :=
  WithLp.toLp 2 (Fin.addCases (fun i : Fin 2 ↦ if i = 0 then A else B) (fun I ↦ φ I))

theorem configMk_def {N : ℕ} (A B : ℝ) (φ : EuclideanSpace ℝ (Fin N)) :
    configMk A B φ =
      WithLp.toLp 2 (Fin.addCases (fun i : Fin 2 ↦ if i = 0 then A else B) (fun I ↦ φ I)) := by
  rfl

@[simp] theorem configMk_idxA {N : ℕ} (A B : ℝ) (φ : EuclideanSpace ℝ (Fin N)) :
    configMk A B φ (idxA N) = A := by simp [configMk, idxA]
@[simp] theorem configMk_idxB {N : ℕ} (A B : ℝ) (φ : EuclideanSpace ℝ (Fin N)) :
    configMk A B φ (idxB N) = B := by simp [configMk, idxB]
@[simp] theorem configMk_idxPhi {N : ℕ} (A B : ℝ) (φ : EuclideanSpace ℝ (Fin N)) (I : Fin N) :
    configMk A B φ (idxPhi I) = φ I := by simp [configMk, idxPhi]
@[simp] theorem scalarProj_configMk {N : ℕ} (A B : ℝ) (φ : EuclideanSpace ℝ (Fin N)) :
    scalarProj (configMk A B φ) = φ := by ext I; simp

private noncomputable def scalarProjCLM (N : ℕ) :
    EuclideanSpace ℝ (Fin (2 + N)) →L[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun := scalarProj
  map_add' x y := by ext I; simp
  map_smul' c x := by ext I; simp
  cont := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun I ↦ (EuclideanSpace.proj (idxPhi I)).continuous)

private lemma scalarProjCLM_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin (2 + N))) :
    scalarProjCLM N x = scalarProj x := rfl

/-- Effective 1D bulk Lagrangian on `EuclideanSpace ℝ (Fin (2 + N))` for `(A, B, φ)`. -/
noncomputable def bulkLagrangian {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin (2 + N)) × EuclideanSpace ℝ (Fin (2 + N))) : ℝ :=
  -(x.2 (idxA N) * x.2 (idxB N)) +
    x.1 (idxA N) * x.1 (idxB N) * scalarKinetic G (scalarProj x.2) +
    V_EM (scalarProj x.1) / (x.1 (idxB N)) ^ 2 + (x.1 (idxB N)) ^ 2 * V (scalarProj x.1)

theorem bulkLagrangian_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin (2 + N)) × EuclideanSpace ℝ (Fin (2 + N))) :
    bulkLagrangian G V_EM V x =
      -(x.2 (idxA N) * x.2 (idxB N)) +
        x.1 (idxA N) * x.1 (idxB N) * scalarKinetic G (scalarProj x.2) +
        V_EM (scalarProj x.1) / (x.1 (idxB N)) ^ 2 +
        (x.1 (idxB N)) ^ 2 * V (scalarProj x.1) := by
  rfl

/-- Specialization of `bulkLagrangian` to `N = 0` recovers `noScalarLagrangian`. -/
theorem bulkLagrangian_zero_eq_noScalarLagrangian (Q₀ h₀ : ℝ) (G : Matrix (Fin 0) (Fin 0) ℝ)
    (x : Config2 × Config2) :
    bulkLagrangian G (fun _ ↦ Q₀ ^ 2 / 4) (fun _ ↦ -(3 / 4 : ℝ) * h₀ ^ 2) x =
      noScalarLagrangian Q₀ h₀ x := by
  rw [bulkLagrangian_def, noScalarLagrangian_def]
  have h0 : idxA 0 = 0 := by rfl
  have h1 : idxB 0 = 1 := by rfl
  simp only [scalarKinetic_def, Finset.univ_eq_empty, Finset.sum_empty,
    mul_zero, add_zero, h0, h1]
  ring

/-- Canonical momentum vector `∂L / ∂v` of `bulkLagrangian`. -/
noncomputable def bulkMomentumVec {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (q v : EuclideanSpace ℝ (Fin (2 + N))) : EuclideanSpace ℝ (Fin (2 + N)) :=
  configMk (-(v (idxB N))) (-(v (idxA N)))
    (WithLp.toLp 2 (fun I ↦ 2 * q (idxA N) * q (idxB N) * ∑ J, G I J * v (idxPhi J)))

theorem bulkMomentumVec_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (q v : EuclideanSpace ℝ (Fin (2 + N))) :
    bulkMomentumVec G q v =
      configMk (-(v (idxB N))) (-(v (idxA N)))
        (WithLp.toLp 2 (fun I ↦ 2 * q (idxA N) * q (idxB N) * ∑ J, G I J * v (idxPhi J))) := by
  rfl

@[simp] theorem bulkMomentumVec_idxA {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (q v : EuclideanSpace ℝ (Fin (2 + N))) : bulkMomentumVec G q v (idxA N) = -(v (idxB N)) := by
  simp [bulkMomentumVec]
@[simp] theorem bulkMomentumVec_idxB {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (q v : EuclideanSpace ℝ (Fin (2 + N))) : bulkMomentumVec G q v (idxB N) = -(v (idxA N)) := by
  simp [bulkMomentumVec]
@[simp] theorem bulkMomentumVec_idxPhi {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (q v : EuclideanSpace ℝ (Fin (2 + N))) (I : Fin N) :
    bulkMomentumVec G q v (idxPhi I) =
      2 * q (idxA N) * q (idxB N) * ∑ J, G I J * v (idxPhi J) := by simp [bulkMomentumVec]

/-- Generalized force vector `∂L / ∂q` of `bulkLagrangian`. -/
noncomputable def bulkForceVec {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ)
    (q v : EuclideanSpace ℝ (Fin (2 + N))) : EuclideanSpace ℝ (Fin (2 + N)) :=
  configMk
    (q (idxB N) * scalarKinetic G (scalarProj v))
    (q (idxA N) * scalarKinetic G (scalarProj v) -
      2 * V_EM (scalarProj q) / (q (idxB N)) ^ 3 + 2 * q (idxB N) * V (scalarProj q))
    (WithLp.toLp 2 (fun I ↦
      fderiv ℝ V_EM (scalarProj q) (EuclideanSpace.single I 1) / (q (idxB N)) ^ 2 +
        (q (idxB N)) ^ 2 * fderiv ℝ V (scalarProj q) (EuclideanSpace.single I 1)))

theorem bulkForceVec_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ)
    (q v : EuclideanSpace ℝ (Fin (2 + N))) :
    bulkForceVec G V_EM V q v =
      configMk
        (q (idxB N) * scalarKinetic G (scalarProj v))
        (q (idxA N) * scalarKinetic G (scalarProj v) -
          2 * V_EM (scalarProj q) / (q (idxB N)) ^ 3 + 2 * q (idxB N) * V (scalarProj q))
        (WithLp.toLp 2 (fun I ↦
          fderiv ℝ V_EM (scalarProj q) (EuclideanSpace.single I 1) / (q (idxB N)) ^ 2 +
            (q (idxB N)) ^ 2 * fderiv ℝ V (scalarProj q) (EuclideanSpace.single I 1))) := by
  rfl

@[simp] theorem bulkForceVec_idxA {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ) (q v : EuclideanSpace ℝ (Fin (2 + N))) :
    bulkForceVec G V_EM V q v (idxA N) = q (idxB N) * scalarKinetic G (scalarProj v) := by
  simp [bulkForceVec]
@[simp] theorem bulkForceVec_idxB {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ) (q v : EuclideanSpace ℝ (Fin (2 + N))) :
    bulkForceVec G V_EM V q v (idxB N) =
      q (idxA N) * scalarKinetic G (scalarProj v) -
        2 * V_EM (scalarProj q) / (q (idxB N)) ^ 3 + 2 * q (idxB N) * V (scalarProj q) := by
  simp [bulkForceVec]
@[simp] theorem bulkForceVec_idxPhi {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ) (q v : EuclideanSpace ℝ (Fin (2 + N))) (I : Fin N) :
    bulkForceVec G V_EM V q v (idxPhi I) =
      fderiv ℝ V_EM (scalarProj q) (EuclideanSpace.single I 1) / (q (idxB N)) ^ 2 +
        (q (idxB N)) ^ 2 * fderiv ℝ V (scalarProj q) (EuclideanSpace.single I 1) := by
  simp [bulkForceVec]

/-- Bulk 1D Hamiltonian energy `H_bulk = ⟨∂L / ∂v, v⟩ - L`. -/
noncomputable def bulkHamiltonian {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ)
    (q v : EuclideanSpace ℝ (Fin (2 + N))) : ℝ :=
  -(v (idxA N) * v (idxB N)) +
    q (idxA N) * q (idxB N) * scalarKinetic G (scalarProj v) -
    V_EM (scalarProj q) / (q (idxB N)) ^ 2 - (q (idxB N)) ^ 2 * V (scalarProj q)

theorem bulkHamiltonian_def {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ)
    (q v : EuclideanSpace ℝ (Fin (2 + N))) :
    bulkHamiltonian G V_EM V q v =
      -(v (idxA N) * v (idxB N)) +
        q (idxA N) * q (idxB N) * scalarKinetic G (scalarProj v) -
        V_EM (scalarProj q) / (q (idxB N)) ^ 2 - (q (idxB N)) ^ 2 * V (scalarProj q) := by
  rfl

/-- Total 1D Hamiltonian `H_total = H_bulk + α`. -/
noncomputable def totalHamiltonian {N : ℕ} (α : ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ)
    (q v : EuclideanSpace ℝ (Fin (2 + N))) : ℝ :=
  bulkHamiltonian G V_EM V q v + α

theorem totalHamiltonian_def {N : ℕ} (α : ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ)
    (q v : EuclideanSpace ℝ (Fin (2 + N))) :
    totalHamiltonian α G V_EM V q v = bulkHamiltonian G V_EM V q v + α := by
  rfl

private lemma inner_euclidean_eq {N : ℕ} (u w : EuclideanSpace ℝ (Fin (2 + N))) :
    inner ℝ u w =
      u (idxA N) * w (idxA N) + u (idxB N) * w (idxB N) +
        ∑ I : Fin N, u (idxPhi I) * w (idxPhi I) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  have h : ∑ k : Fin (2 + N), w.ofLp k * u.ofLp k =
      w (idxA N) * u (idxA N) + w (idxB N) * u (idxB N) +
        ∑ I : Fin N, w (idxPhi I) * u (idxPhi I) := by
    rw [Fin.sum_univ_add, Fin.sum_univ_two]; rfl
  rw [h]; simp only [mul_comm]

private lemma scalarKinetic_deriv_bilin {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (v dv : EuclideanSpace ℝ (Fin (2 + N))) :
    (∑ I : Fin N, ∑ J : Fin N,
        G I J * (v (idxPhi I) * dv (idxPhi J) + v (idxPhi J) * dv (idxPhi I))) =
      ∑ I : Fin N, (2 * ∑ J : Fin N, G I J * v (idxPhi J)) * dv (idxPhi I) := by
  have h1 : (∑ I : Fin N, ∑ J : Fin N, G I J * (v (idxPhi I) * dv (idxPhi J))) =
      ∑ I : Fin N, (∑ J : Fin N, G I J * v (idxPhi J)) * dv (idxPhi I) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hIJ : G J I = G I J := by
      simpa using congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M I J) hG.eq
    rw [hIJ]; ring
  have h2 : (∑ I : Fin N, ∑ J : Fin N, G I J * (v (idxPhi J) * dv (idxPhi I))) =
      ∑ I : Fin N, (∑ J : Fin N, G I J * v (idxPhi J)) * dv (idxPhi I) := by
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun J _ ↦ by ring
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ by ring

private lemma scalarProj_decompose {N : ℕ} (dq : EuclideanSpace ℝ (Fin (2 + N))) :
    scalarProj dq = ∑ I : Fin N, dq (idxPhi I) • EuclideanSpace.single I (1 : ℝ) := by
  ext J; simp [scalarProj, Pi.single_apply]

private lemma hasFDerivAt_scalarKinetic {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (v : EuclideanSpace ℝ (Fin (2 + N))) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (2 + N)) ↦ scalarKinetic G (scalarProj u))
      (∑ I : Fin N, (2 * ∑ J : Fin N, G I J * v (idxPhi J)) •
        (EuclideanSpace.proj (idxPhi I) : EuclideanSpace ℝ (Fin (2 + N)) →L[ℝ] ℝ)) v := by
  let E := EuclideanSpace ℝ (Fin (2 + N))
  let vPhi (I : Fin N) : E × E →L[ℝ] ℝ :=
    (EuclideanSpace.proj (idxPhi I)).comp (ContinuousLinearMap.snd ℝ E E)
  have h1 : HasFDerivAt (fun x : E × E ↦ scalarKinetic G (scalarProj x.2))
      (∑ I : Fin N, ∑ J : Fin N,
        G I J • (v (idxPhi I) • vPhi J + v (idxPhi J) • vPhi I)) (0, v) := by
    refine HasFDerivAt.fun_sum fun I _ ↦ HasFDerivAt.fun_sum fun J _ ↦ ?_
    simpa [mul_assoc, vPhi] using (((vPhi I).hasFDerivAt (x := (0, v))).fun_mul
      ((vPhi J).hasFDerivAt (x := (0, v)))).const_mul (G I J)
  have hp : HasFDerivAt (fun u : E ↦ ((0 : E), u))
      ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) v :=
    (hasFDerivAt_const (0 : E) v).prodMk (hasFDerivAt_id v)
  refine (HasFDerivAt.comp (f := fun u : E ↦ ((0 : E), u)) v h1 hp).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro dv
  have hvp (K : Fin N) : (EuclideanSpace.proj (idxPhi K) : E →L[ℝ] ℝ) dv = dv (idxPhi K) := rfl
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    ContinuousLinearMap.id_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.coe_snd', hvp, vPhi, smul_eq_mul]
  exact scalarKinetic_deriv_bilin hG v dv

/-- Full Fréchet derivative of `bulkLagrangian` at `(q, v)`. -/
theorem hasFDerivAt_bulkLagrangian {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    {V_EM V : EuclideanSpace ℝ (Fin N) → ℝ} {q v : EuclideanSpace ℝ (Fin (2 + N))}
    (hqB : q (idxB N) ≠ 0) (hV_EM : DifferentiableAt ℝ V_EM (scalarProj q))
    (hV : DifferentiableAt ℝ V (scalarProj q)) :
    HasFDerivAt (bulkLagrangian G V_EM V)
      ((innerSL ℝ (bulkForceVec G V_EM V q v)).coprod
        (innerSL ℝ (bulkMomentumVec G q v))) (q, v) := by
  let E := EuclideanSpace ℝ (Fin (2 + N))
  let pA : E × E →L[ℝ] ℝ := (EuclideanSpace.proj (idxA N)).comp (ContinuousLinearMap.fst ℝ E E)
  let pB : E × E →L[ℝ] ℝ := (EuclideanSpace.proj (idxB N)).comp (ContinuousLinearMap.fst ℝ E E)
  let vA : E × E →L[ℝ] ℝ := (EuclideanSpace.proj (idxA N)).comp (ContinuousLinearMap.snd ℝ E E)
  let vB : E × E →L[ℝ] ℝ := (EuclideanSpace.proj (idxB N)).comp (ContinuousLinearMap.snd ℝ E E)
  have h_sc := HasFDerivAt.comp (f := fun x : E × E ↦ x.2) (q, v)
    (hasFDerivAt_scalarKinetic hG v) (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
  have h_proj1 :=
    ((scalarProjCLM N).comp (ContinuousLinearMap.fst ℝ E E)).hasFDerivAt (x := (q, v))
  have h_Bsq : HasFDerivAt (fun x : E × E ↦ (x.1 (idxB N)) ^ 2)
      ((2 * q (idxB N)) • pB) (q, v) := by
    refine ((pB.hasFDerivAt (x := (q, v))).pow 2).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro w; simp [pB, nsmul_eq_mul]
  have h_Binv : HasFDerivAt (fun x : E × E ↦ ((x.1 (idxB N)) ^ 2)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((q (idxB N) ^ 2) ^ 2)⁻¹)).comp
        ((2 * q (idxB N)) • pB)) (q, v) :=
    (hasFDerivAt_inv (pow_ne_zero 2 hqB)).comp (q, v) h_Bsq
  have h_VEM_div : HasFDerivAt (fun x : E × E ↦ V_EM (scalarProj x.1) / (x.1 (idxB N)) ^ 2) _
      (q, v) :=
    ((hV_EM.hasFDerivAt.comp (q, v) h_proj1).fun_mul h_Binv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
  have h_all := (((((vA.hasFDerivAt (x := (q, v))).fun_mul
    (vB.hasFDerivAt (x := (q, v)))).fun_neg).fun_add
    (((pA.hasFDerivAt (x := (q, v))).fun_mul
      (pB.hasFDerivAt (x := (q, v)))).fun_mul h_sc)).fun_add h_VEM_div).fun_add
    (h_Bsq.fun_mul (hV.hasFDerivAt.comp (q, v) h_proj1))
  refine (h_all.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · rw [bulkLagrangian_def]; rfl
  · apply ContinuousLinearMap.ext; rintro ⟨dq, dv⟩
    have h_proj (k : Fin (2 + N)) (x : E) :
        (EuclideanSpace.proj k : E →L[ℝ] ℝ) x = x k := rfl
    simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_euclidean_eq,
      bulkForceVec_idxA, bulkForceVec_idxB, bulkForceVec_idxPhi, bulkMomentumVec_idxA,
      bulkMomentumVec_idxB, bulkMomentumVec_idxPhi, add_apply, neg_apply, smul_apply, sum_apply,
      Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply,
      scalarProjCLM_apply, h_proj, smul_eq_mul, pA, pB, vA, vB]
    have hf1 : (fderiv ℝ V_EM (scalarProj q)) (scalarProj dq) =
        ∑ I : Fin N, dq (idxPhi I) *
          fderiv ℝ V_EM (scalarProj q) (EuclideanSpace.single I 1) := by
      conv_lhs => rw [scalarProj_decompose dq]
      simp [map_sum, map_smul, smul_eq_mul]
    have hf2 : (fderiv ℝ V (scalarProj q)) (scalarProj dq) =
        ∑ I : Fin N, dq (idxPhi I) * fderiv ℝ V (scalarProj q) (EuclideanSpace.single I 1) := by
      conv_lhs => rw [scalarProj_decompose dq]
      simp [map_sum, map_smul, smul_eq_mul]
    have hsum1 : (∑ I : Fin N, (fderiv ℝ V_EM (scalarProj q) (EuclideanSpace.single I 1) /
        q (idxB N) ^ 2 + q (idxB N) ^ 2 * fderiv ℝ V (scalarProj q)
          (EuclideanSpace.single I 1)) * dq (idxPhi I)) =
        ((∑ I : Fin N, dq (idxPhi I) * fderiv ℝ V_EM (scalarProj q) (EuclideanSpace.single I 1)) *
          (q (idxB N) ^ 2)⁻¹ + V_EM (scalarProj q) *
          (2 * q (idxB N) * dq (idxB N) * -((q (idxB N) ^ 2) ^ 2)⁻¹)) +
        2 * q (idxB N) * dq (idxB N) * V (scalarProj q) +
        q (idxB N) ^ 2 * ∑ I : Fin N, dq (idxPhi I) *
          fderiv ℝ V (scalarProj q) (EuclideanSpace.single I 1) -
        (-(2 * V_EM (scalarProj q) / q (idxB N) ^ 3) + 2 * q (idxB N) * V (scalarProj q)) *
          dq (idxB N) := by
      simp_rw [add_mul, div_mul_eq_mul_div, Finset.sum_add_distrib, ← Finset.sum_div]
      have hA2 : (∑ I : Fin N, q (idxB N) ^ 2 * fderiv ℝ V (scalarProj q)
          (EuclideanSpace.single I 1) * dq (idxPhi I)) =
          q (idxB N) ^ 2 * ∑ I : Fin N, dq (idxPhi I) *
            fderiv ℝ V (scalarProj q) (EuclideanSpace.single I 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I _ ↦ by ring
      have hA1 : (∑ I : Fin N, fderiv ℝ V_EM (scalarProj q) (EuclideanSpace.single I 1) *
          dq (idxPhi I)) = ∑ I : Fin N, dq (idxPhi I) *
            fderiv ℝ V_EM (scalarProj q) (EuclideanSpace.single I 1) :=
        Finset.sum_congr rfl fun I _ ↦ by ring
      rw [hA1, hA2]; field_simp [hqB]; ring
    have hsum2 : (∑ I : Fin N, (2 * q (idxA N) * q (idxB N) *
        ∑ J : Fin N, G I J * v (idxPhi J)) * dv (idxPhi I)) =
        q (idxA N) * q (idxB N) * ∑ I : Fin N, (2 * ∑ J : Fin N, G I J * v (idxPhi J)) *
          dv (idxPhi I) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I _ ↦ by ring
    linear_combination (q (idxB N) ^ 2)⁻¹ * hf1 + q (idxB N) ^ 2 * hf2 - hsum1 - hsum2

/-- Velocity partial Fréchet derivative of `bulkLagrangian`. -/
theorem hasFDerivAt_bulkLagrangian_snd {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ) (q v : EuclideanSpace ℝ (Fin (2 + N))) :
    HasFDerivAt (fun u ↦ bulkLagrangian G V_EM V (q, u))
      (innerSL ℝ (bulkMomentumVec G q v)) v := by
  let vA : EuclideanSpace ℝ (Fin (2 + N)) →L[ℝ] ℝ := EuclideanSpace.proj (idxA N)
  let vB : EuclideanSpace ℝ (Fin (2 + N)) →L[ℝ] ℝ := EuclideanSpace.proj (idxB N)
  have h_sc := hasFDerivAt_scalarKinetic hG v
  have h_all := ((((vA.hasFDerivAt (x := v)).fun_mul
    (vB.hasFDerivAt (x := v))).fun_neg).fun_add
    (h_sc.const_mul (q (idxA N) * q (idxB N)))).fun_add
    (hasFDerivAt_const (V_EM (scalarProj q) / (q (idxB N)) ^ 2 +
      (q (idxB N)) ^ 2 * V (scalarProj q)) v)
  have h_proj (k : Fin (2 + N)) (x : EuclideanSpace ℝ (Fin (2 + N))) :
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (2 + N)) →L[ℝ] ℝ) x = x k := rfl
  refine (h_all.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_fderiv ?_
  · rw [bulkLagrangian_def]; simp only [vA, vB, h_proj]; ring
  · apply ContinuousLinearMap.ext; intro dv
    simp only [innerSL_apply_apply, add_apply, neg_apply, smul_apply, sum_apply,
      add_zero, h_proj, smul_eq_mul, vA, vB]
    change _ = inner ℝ (bulkMomentumVec G q v) dv
    rw [inner_euclidean_eq]
    simp only [bulkMomentumVec_idxA, bulkMomentumVec_idxB, bulkMomentumVec_idxPhi]
    have hsum : q (idxA N) * q (idxB N) *
        ∑ I : Fin N, (2 * ∑ J : Fin N, G I J * v (idxPhi J)) * dv (idxPhi I) =
        ∑ I : Fin N, (2 * q (idxA N) * q (idxB N) *
          ∑ J : Fin N, G I J * v (idxPhi J)) * dv (idxPhi I) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun I _ ↦ by ring
    rw [hsum]; ring

/-- Position partial Fréchet derivative of `bulkLagrangian`. -/
theorem hasFDerivAt_bulkLagrangian_fst {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    {V_EM V : EuclideanSpace ℝ (Fin N) → ℝ} {q v : EuclideanSpace ℝ (Fin (2 + N))}
    (hqB : q (idxB N) ≠ 0) (hV_EM : DifferentiableAt ℝ V_EM (scalarProj q))
    (hV : DifferentiableAt ℝ V (scalarProj q)) :
    HasFDerivAt (fun y ↦ bulkLagrangian G V_EM V (y, v))
      (innerSL ℝ (bulkForceVec G V_EM V q v)) q := by
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (2 + N)) ↦ (y, v))
      ((ContinuousLinearMap.id ℝ _).prod 0) q :=
    (hasFDerivAt_id q).prodMk (hasFDerivAt_const v q)
  have h := HasFDerivAt.comp (f := fun y ↦ (y, v)) q
    (hasFDerivAt_bulkLagrangian hG hqB hV_EM hV) hp
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro dq; simp [ContinuousLinearMap.coprod_apply]

/-- Legendre energy of `bulkLagrangian` equals `bulkHamiltonian`. -/
theorem energy_bulkLagrangian_eq {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ) (q v : EuclideanSpace ℝ (Fin (2 + N))) :
    (fderiv ℝ (fun u ↦ bulkLagrangian G V_EM V (q, u)) v) v - bulkLagrangian G V_EM V (q, v) =
      bulkHamiltonian G V_EM V q v := by
  rw [(hasFDerivAt_bulkLagrangian_snd hG V_EM V q v).fderiv]
  simp only [bulkLagrangian_def, bulkHamiltonian_def]
  change inner ℝ (bulkMomentumVec G q v) v - _ = _
  rw [inner_euclidean_eq]
  simp only [bulkMomentumVec_idxA, bulkMomentumVec_idxB, bulkMomentumVec_idxPhi]
  have hkin : (∑ I : Fin N,
      (2 * q (idxA N) * q (idxB N) * ∑ J : Fin N, G I J * v (idxPhi J)) * v (idxPhi I)) =
      2 * q (idxA N) * q (idxB N) * scalarKinetic G (scalarProj v) := by
    rw [scalarKinetic_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hI : (scalarProj v).ofLp I = v (idxPhi I) := scalarProj_apply v I
    have hJ : (scalarProj v).ofLp J = v (idxPhi J) := scalarProj_apply v J
    rw [hI, hJ]; ring
  rw [hkin]; ring

private lemma euclidean_expand {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    x = ∑ k : Fin M, x k • EuclideanSpace.single k (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

private lemma inner_single_right {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) (k : Fin M) :
    inner ℝ x (EuclideanSpace.single k (1 : ℝ)) = x k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, PiLp.single_apply]

private lemma hasDerivAt_euclidean_iff {M : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin M)}
    {f' : EuclideanSpace ℝ (Fin M)} {r : ℝ} :
    HasDerivAt f f' r ↔ ∀ k : Fin M, HasDerivAt (fun s ↦ f s k) (f' k) r := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · simpa [Function.comp_def] using (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivAt r h
  · have hsum : HasDerivAt (fun s ↦ ∑ k : Fin M, f s k • EuclideanSpace.single k (1 : ℝ))
        (∑ k : Fin M, f' k • EuclideanSpace.single k (1 : ℝ)) r :=
      HasDerivAt.fun_sum fun k _ ↦ (h k).smul_const (EuclideanSpace.single k (1 : ℝ))
    exact (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦
      euclidean_expand (f s))).congr_deriv (euclidean_expand f').symm

private lemma fin_two_add_ne {N : ℕ} {k : Fin (2 + N)}
    (h0 : k ≠ idxA N) (h1 : k ≠ idxB N) : ∃ I : Fin N, k = idxPhi I := by
  have hk0 : k.val ≠ 0 := fun hv ↦ h0 (Fin.ext (by simp [idxA, hv]))
  have hk1 : k.val ≠ 1 := fun hv ↦ h1 (Fin.ext (by simp [idxB, hv]))
  exact ⟨⟨k.val - 2, by omega⟩, Fin.ext (by simp [idxPhi]; omega)⟩

/-- Componentwise equivalence of the Euler–Lagrange equations for `bulkLagrangian`. -/
theorem eulerLagrange_bulkLagrangian_iff {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    {V_EM V : EuclideanSpace ℝ (Fin N) → ℝ} {q v : ℝ → EuclideanSpace ℝ (Fin (2 + N))} {r : ℝ}
    (hqB : q r (idxB N) ≠ 0) (hV_EM : DifferentiableAt ℝ V_EM (scalarProj (q r)))
    (hV : DifferentiableAt ℝ V (scalarProj (q r))) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ bulkLagrangian G V_EM V (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ bulkLagrangian G V_EM V (y, v r)) (q r)) r ↔
      (HasDerivAt (fun s ↦ -(v s (idxB N)))
        (q r (idxB N) * scalarKinetic G (scalarProj (v r))) r) ∧
      (HasDerivAt (fun s ↦ -(v s (idxA N)))
        (q r (idxA N) * scalarKinetic G (scalarProj (v r)) -
          2 * V_EM (scalarProj (q r)) / (q r (idxB N)) ^ 3 +
          2 * q r (idxB N) * V (scalarProj (q r))) r) ∧
      (∀ I : Fin N, HasDerivAt
        (fun s ↦ 2 * q s (idxA N) * q s (idxB N) * ∑ J, G I J * v s (idxPhi J))
        (fderiv ℝ V_EM (scalarProj (q r)) (EuclideanSpace.single I 1) / (q r (idxB N)) ^ 2 +
          (q r (idxB N)) ^ 2 * fderiv ℝ V (scalarProj (q r)) (EuclideanSpace.single I 1)) r) := by
  have hm : (fun s ↦ fderiv ℝ (fun u ↦ bulkLagrangian G V_EM V (q s, u)) (v s)) =
      fun s ↦ innerSL ℝ (bulkMomentumVec G (q s) (v s)) := by
    ext s u; rw [(hasFDerivAt_bulkLagrangian_snd hG V_EM V (q s) (v s)).fderiv]
  rw [hm, (hasFDerivAt_bulkLagrangian_fst hG hqB hV_EM hV).fderiv]
  have hiso : HasDerivAt (fun s ↦ innerSL ℝ (bulkMomentumVec G (q s) (v s)))
      (innerSL ℝ (bulkForceVec G V_EM V (q r) (v r))) r ↔
      ∀ k : Fin (2 + N), HasDerivAt (fun s ↦ bulkMomentumVec G (q s) (v s) k)
        (bulkForceVec G V_EM V (q r) (v r) k) r := by
    refine ⟨fun h k ↦ ?_, fun h ↦
      (innerSL ℝ).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_euclidean_iff.mpr h)⟩
    have hev := (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt.comp_hasDerivAt r h
    simpa [Function.comp_def, inner_single_right] using hev
  rw [hiso]
  refine ⟨fun h ↦ ⟨by simpa using h (idxA N), by simpa using h (idxB N),
      fun I ↦ by simpa using h (idxPhi I)⟩, ?_⟩
  rintro ⟨hA, hB, hPhi⟩ k
  by_cases hk0 : k = idxA N
  · subst hk0; simpa using hA
  · by_cases hk1 : k = idxB N
    · subst hk1; simpa using hB
    · rcases fin_two_add_ne hk0 hk1 with ⟨I, rfl⟩
      simpa using hPhi I

/-- Energy conservation: `totalHamiltonian` is constant along any bulk Euler–Lagrange solution,
applying `TauCeti.energy_eq_of_eulerLagrange`. -/
theorem totalHamiltonian_eq_const_of_eulerLagrange {N : ℕ} (α : ℝ)
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    {V_EM V : EuclideanSpace ℝ (Fin N) → ℝ} {q v : ℝ → EuclideanSpace ℝ (Fin (2 + N))}
    (hq : ∀ t, HasDerivAt q (v t) t) (hv : ∀ t, DifferentiableAt ℝ v t)
    (hqB : ∀ t, q t (idxB N) ≠ 0)
    (hV_EM : ∀ t, DifferentiableAt ℝ V_EM (scalarProj (q t)))
    (hV : ∀ t, DifferentiableAt ℝ V (scalarProj (q t)))
    (hEL : ∀ t, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ bulkLagrangian G V_EM V (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ bulkLagrangian G V_EM V (y, v t)) (q t)) t)
    (s t : ℝ) :
    totalHamiltonian α G V_EM V (q s) (v s) = totalHamiltonian α G V_EM V (q t) (v t) := by
  have hL : ∀ r, DifferentiableAt ℝ (bulkLagrangian G V_EM V) (q r, v r) := fun r ↦
    (hasFDerivAt_bulkLagrangian hG (hqB r) (hV_EM r) (hV r)).differentiableAt
  have he := TauCeti.energy_eq_of_eulerLagrange hq hEL hL hv s t
  rw [energy_bulkLagrangian_eq hG, energy_bulkLagrangian_eq hG] at he
  simp [totalHamiltonian_def, he]

/-- Along `A = a² b`, `B = b`, the Hamiltonian condition `H_total = β` is equivalent to the 4D
Hamiltonian constraint with constant `β`. -/
theorem totalHamiltonian_ab_eq_beta_iff {N : ℕ} (α β : ℝ) (G : Matrix (Fin N) (Fin N) ℝ)
    (V_EM V : EuclideanSpace ℝ (Fin N) → ℝ) (a a' b b' : ℝ)
    (φ φ' : EuclideanSpace ℝ (Fin N)) :
    totalHamiltonian α G V_EM V (configMk (a ^ 2 * b) b φ)
        (configMk (2 * a * a' * b + a ^ 2 * b') b' φ') = β ↔
      β - α + a ^ 2 * b' ^ 2 + (1 / 2 : ℝ) * (2 * a * a') * (2 * b * b') =
        -(V_EM φ / b ^ 2) - b ^ 2 * V φ + b ^ 2 * a ^ 2 * scalarKinetic G φ' := by
  rw [totalHamiltonian_def, bulkHamiltonian_def]
  simp only [configMk_idxA, configMk_idxB, scalarProj_configMk]
  constructor <;> intro h <;> linarith

/-- From the bulk Euler–Lagrange equation and `H_total = β`, derive the second-order ODE
`(A B)'' = 2 (α - β - 2 B² V(φ))` at `r`. -/
theorem secondDeriv_AB_of_eulerLagrange {N : ℕ} (α β : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) {V_EM V : EuclideanSpace ℝ (Fin N) → ℝ}
    {q v : ℝ → EuclideanSpace ℝ (Fin (2 + N))} {r : ℝ}
    (hq : HasDerivAt q (v r) r) (hqB : q r (idxB N) ≠ 0)
    (hV_EM : DifferentiableAt ℝ V_EM (scalarProj (q r)))
    (hV : DifferentiableAt ℝ V (scalarProj (q r)))
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ bulkLagrangian G V_EM V (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ bulkLagrangian G V_EM V (y, v r)) (q r)) r)
    (hH : totalHamiltonian α G V_EM V (q r) (v r) = β) :
    HasDerivAt (fun s ↦ q s (idxA N) * q s (idxB N))
      (v r (idxA N) * q r (idxB N) + q r (idxA N) * v r (idxB N)) r ∧
    HasDerivAt (fun s ↦ v s (idxA N) * q s (idxB N) + q s (idxA N) * v s (idxB N))
      (2 * (α - β - 2 * (q r (idxB N)) ^ 2 * V (scalarProj (q r)))) r := by
  have hqA : HasDerivAt (fun s ↦ q s (idxA N)) (v r (idxA N)) r := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (idxA N)).hasFDerivAt.comp_hasDerivAt r hq
  have hqB_d : HasDerivAt (fun s ↦ q s (idxB N)) (v r (idxB N)) r := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (idxB N)).hasFDerivAt.comp_hasDerivAt r hq
  rcases (eulerLagrange_bulkLagrangian_iff hG hqB hV_EM hV).mp hEL with ⟨hEL_A, hEL_B, _⟩
  have hB'' : HasDerivAt (fun s ↦ v s (idxB N))
      (-(q r (idxB N) * scalarKinetic G (scalarProj (v r)))) r := by
    simpa using hEL_A.fun_neg
  have hA'' : HasDerivAt (fun s ↦ v s (idxA N))
      (-(q r (idxA N) * scalarKinetic G (scalarProj (v r)) -
        2 * V_EM (scalarProj (q r)) / (q r (idxB N)) ^ 3 +
        2 * q r (idxB N) * V (scalarProj (q r)))) r := by
    simpa using hEL_B.fun_neg
  refine ⟨hqA.mul hqB_d, ?_⟩
  have hd := (hA''.mul hqB_d).add (hqA.mul hB'')
  refine hd.congr_deriv ?_
  rw [totalHamiltonian_def, bulkHamiltonian_def] at hH
  have hc := congrArg (· * q r (idxB N) ^ 2) hH
  dsimp only at hc
  field_simp [hqB] at hc
  apply mul_right_cancel₀ (pow_ne_zero 2 hqB)
  field_simp [hqB]
  linear_combination -2 * hc

/-- Derivation of all reduced 4D field equations for `(a, b, φ)` from the 1D bulk
Euler–Lagrange equations and `H_total = β` (recovering the `H = 0` system at `β = 0`). -/
theorem fieldEqs4D_of_eulerLagrange {N : ℕ} (α β : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) {V_EM V : EuclideanSpace ℝ (Fin N) → ℝ}
    {a a' b b' b'' : ℝ → ℝ} {φ φ' : ℝ → EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (ha : HasDerivAt a (a' r) r) (hb : HasDerivAt b (b' r) r) (hb' : HasDerivAt b' (b'' r) r)
    (hφ : HasDerivAt φ (φ' r) r) (hb0 : b r ≠ 0)
    (hV_EM : DifferentiableAt ℝ V_EM (φ r)) (hV : DifferentiableAt ℝ V (φ r))
    (hEL : let q := fun s ↦ configMk (a s ^ 2 * b s) (b s) (φ s)
      let v := fun s ↦ configMk (2 * a s * a' s * b s + a s ^ 2 * b' s) (b' s) (φ' s)
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ bulkLagrangian G V_EM V (q s, u)) (v s))
        (fderiv ℝ (fun y ↦ bulkLagrangian G V_EM V (y, v r)) (q r)) r)
    (hH : let q := configMk (a r ^ 2 * b r) (b r) (φ r)
      let v := configMk (2 * a r * a' r * b r + a r ^ 2 * b' r) (b' r) (φ' r)
      totalHamiltonian α G V_EM V q v = β) :
    (b'' r / b r = -scalarKinetic G (φ' r)) ∧
    (∀ I : Fin N, HasDerivAt (fun s ↦ a s ^ 2 * b s ^ 2 * ∑ J, G I J * φ' s J)
      ((1 / 2 : ℝ) * (fderiv ℝ V_EM (φ r) (EuclideanSpace.single I 1) / b r ^ 2 +
        b r ^ 2 * fderiv ℝ V (φ r) (EuclideanSpace.single I 1))) r) ∧
    (HasDerivAt (fun s ↦ (a s ^ 2 * b s) * b s)
      ((2 * a r * a' r * b r + a r ^ 2 * b' r) * b r + (a r ^ 2 * b r) * b' r) r ∧
    HasDerivAt (fun s ↦ (2 * a s * a' s * b s + a s ^ 2 * b' s) * b s + (a s ^ 2 * b s) * b' s)
      (2 * (α - β - 2 * b r ^ 2 * V (φ r))) r) := by
  let q : ℝ → EuclideanSpace ℝ (Fin (2 + N)) := fun s ↦ configMk (a s ^ 2 * b s) (b s) (φ s)
  let v : ℝ → EuclideanSpace ℝ (Fin (2 + N)) :=
    fun s ↦ configMk (2 * a s * a' s * b s + a s ^ 2 * b' s) (b' s) (φ' s)
  have hq : HasDerivAt q (v r) r := by
    have hqA : HasDerivAt (fun s ↦ a s ^ 2 * b s)
        (2 * a r * a' r * b r + a r ^ 2 * b' r) r :=
      ((ha.pow 2).mul hb).congr_deriv (by simp)
    refine hasDerivAt_euclidean_iff.mpr fun k ↦ ?_
    by_cases hk0 : k = idxA N
    · subst hk0; simpa [q, v] using hqA
    · by_cases hk1 : k = idxB N
      · subst hk1; simpa [q, v] using hb
      · rcases fin_two_add_ne hk0 hk1 with ⟨I, rfl⟩
        simpa [q, v, Function.comp_def] using
          (EuclideanSpace.proj I).hasFDerivAt.comp_hasDerivAt r hφ
  have hqB : q r (idxB N) ≠ 0 := by simpa [q] using hb0
  have hV_EM' : DifferentiableAt ℝ V_EM (scalarProj (q r)) := by simpa [q] using hV_EM
  have hV' : DifferentiableAt ℝ V (scalarProj (q r)) := by simpa [q] using hV
  rcases (eulerLagrange_bulkLagrangian_iff hG hqB hV_EM' hV').mp hEL with ⟨hEL_A, _, hEL_Phi⟩
  have h1 : b'' r / b r = -scalarKinetic G (φ' r) := by
    have hneg : HasDerivAt (fun s ↦ -(b' s)) (-(b'' r)) r := hb'.fun_neg
    have heq := hneg.unique (by simpa [q, v] using hEL_A)
    field_simp [hb0]; linarith
  have h2 : ∀ I : Fin N, HasDerivAt (fun s ↦ a s ^ 2 * b s ^ 2 * ∑ J, G I J * φ' s J)
      ((1 / 2 : ℝ) * (fderiv ℝ V_EM (φ r) (EuclideanSpace.single I 1) / b r ^ 2 +
        b r ^ 2 * fderiv ℝ V (φ r) (EuclideanSpace.single I 1))) r := fun I ↦ by
    have hI := (hEL_Phi I).const_mul (1 / 2 : ℝ)
    refine (hI.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [q, configMk_idxA, configMk_idxB, configMk_idxPhi]; ring
    · simp only [q, scalarProj_configMk, configMk_idxB]
  have h3 := secondDeriv_AB_of_eulerLagrange α β hG hq hqB hV_EM' hV' hEL hH
  refine ⟨h1, h2, ?_⟩
  simpa [q, v] using h3

/-- Converse: the reduced 4D field equations together with `H_total = β` imply the 1D bulk
Euler–Lagrange equation at `r`. -/
theorem eulerLagrange_of_fieldEqs4D {N : ℕ} (α β : ℝ) {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) {V_EM V : EuclideanSpace ℝ (Fin N) → ℝ}
    {a a' b b' b'' : ℝ → ℝ} {φ φ' : ℝ → EuclideanSpace ℝ (Fin N)} {A'' : ℝ} {r : ℝ}
    (ha : HasDerivAt a (a' r) r) (hb : HasDerivAt b (b' r) r) (hb' : HasDerivAt b' (b'' r) r)
    (hA' : HasDerivAt (fun s ↦ 2 * a s * a' s * b s + a s ^ 2 * b' s) A'' r)
    (hb0 : b r ≠ 0) (hV_EM : DifferentiableAt ℝ V_EM (φ r)) (hV : DifferentiableAt ℝ V (φ r))
    (hdos : b'' r / b r = -scalarKinetic G (φ' r))
    (htres : ∀ I : Fin N, HasDerivAt (fun s ↦ a s ^ 2 * b s ^ 2 * ∑ J, G I J * φ' s J)
      ((1 / 2 : ℝ) * (fderiv ℝ V_EM (φ r) (EuclideanSpace.single I 1) / b r ^ 2 +
        b r ^ 2 * fderiv ℝ V (φ r) (EuclideanSpace.single I 1))) r)
    (hneweom : HasDerivAt (fun s ↦ (2 * a s * a' s * b s + a s ^ 2 * b' s) * b s +
      (a s ^ 2 * b s) * b' s) (2 * (α - β - 2 * b r ^ 2 * V (φ r))) r)
    (hcuatro : totalHamiltonian α G V_EM V (configMk (a r ^ 2 * b r) (b r) (φ r))
      (configMk (2 * a r * a' r * b r + a r ^ 2 * b' r) (b' r) (φ' r)) = β) :
    let q := fun s ↦ configMk (a s ^ 2 * b s) (b s) (φ s)
    let v := fun s ↦ configMk (2 * a s * a' s * b s + a s ^ 2 * b' s) (b' s) (φ' s)
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ bulkLagrangian G V_EM V (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ bulkLagrangian G V_EM V (y, v r)) (q r)) r := by
  let q : ℝ → EuclideanSpace ℝ (Fin (2 + N)) := fun s ↦ configMk (a s ^ 2 * b s) (b s) (φ s)
  let v : ℝ → EuclideanSpace ℝ (Fin (2 + N)) :=
    fun s ↦ configMk (2 * a s * a' s * b s + a s ^ 2 * b' s) (b' s) (φ' s)
  have hqB : q r (idxB N) ≠ 0 := by simpa [q] using hb0
  have hV_EM' : DifferentiableAt ℝ V_EM (scalarProj (q r)) := by simpa [q] using hV_EM
  have hV' : DifferentiableAt ℝ V (scalarProj (q r)) := by simpa [q] using hV
  refine (eulerLagrange_bulkLagrangian_iff hG hqB hV_EM' hV').mpr ⟨?_, ?_, ?_⟩
  · have h1 : -(b'' r) = b r * scalarKinetic G (φ' r) := by
      have := congrArg (· * b r) hdos; field_simp [hb0] at this; linarith
    simpa [q, v, h1] using hb'.fun_neg
  · have hqA : HasDerivAt (fun s ↦ a s ^ 2 * b s)
        (2 * a r * a' r * b r + a r ^ 2 * b' r) r :=
      ((ha.pow 2).mul hb).congr_deriv (by simp)
    have hprod := (hA'.mul hb).add (hqA.mul hb')
    have heq := hprod.unique hneweom
    rw [totalHamiltonian_def, bulkHamiltonian_def] at hcuatro
    simp only [configMk_idxA, configMk_idxB, scalarProj_configMk] at hcuatro
    have hA'' : -A'' = (a r ^ 2 * b r) * scalarKinetic G (φ' r) -
        2 * V_EM (φ r) / b r ^ 3 + 2 * b r * V (φ r) := by
      have hB'' : b'' r = -b r * scalarKinetic G (φ' r) := by
        have := congrArg (· * b r) hdos; field_simp [hb0] at this; linarith
      rw [hB''] at heq
      have hc := congrArg (· * b r ^ 2) hcuatro
      field_simp [hb0] at hc
      have hmul : -A'' * b r ^ 3 = ((a r ^ 2 * b r) * scalarKinetic G (φ' r) -
          2 * V_EM (φ r) / b r ^ 3 + 2 * b r * V (φ r)) * b r ^ 3 := by
        field_simp [hb0]
        linear_combination -(b r ^ 2) * heq - 2 * hc
      exact mul_right_cancel₀ (pow_ne_zero 3 hb0) hmul
    simpa [q, v, hA''] using hA'.fun_neg
  · intro I
    have hI := (htres I).const_mul 2
    refine (hI.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [q, configMk_idxA, configMk_idxB, configMk_idxPhi]; ring
    · simp only [q, scalarProj_configMk, configMk_idxB]; ring


end BulkDynamics

/-! ### 3. 4D-to-2D Subspace Consistency Bridge `(882)-(885) ↔ (330), (342), (348), (352)` -/

section FourDToTwoDBridge

/-- Angular profile `ℓ_α(θ)` for spherical (`α = 1`), flat (`α = 0`), and hyperbolic
(`α = -1`) horizon geometries (`fortschr.tex:875-879`). -/
noncomputable def ellAlpha (α θ : ℝ) : ℝ :=
  if α = 1 then Real.sin θ else if α = -1 then Real.sinh θ else 1

theorem ellAlpha_def (α θ : ℝ) :
    ellAlpha α θ = if α = 1 then Real.sin θ else if α = -1 then Real.sinh θ else 1 := by
  rfl

@[simp] theorem ellAlpha_one (θ : ℝ) : ellAlpha 1 θ = Real.sin θ := by
  simp [ellAlpha]

@[simp] theorem ellAlpha_neg_one (θ : ℝ) : ellAlpha (-1) θ = Real.sinh θ := by
  rw [ellAlpha_def]
  norm_num

@[simp] theorem ellAlpha_zero (θ : ℝ) : ellAlpha 0 θ = 1 := by
  simp [ellAlpha]

/-- For `α ∈ {1, 0, -1}`, `ellAlpha α` is `C²` and solves `g''(θ) = -α * g(θ)` `(338)`. -/
theorem ellAlpha_ode {α : ℝ} (hα : α = 1 ∨ α = 0 ∨ α = -1) :
    ContDiff ℝ 2 (ellAlpha α) ∧ ∀ θ : ℝ, deriv (deriv (ellAlpha α)) θ = -α * ellAlpha α θ := by
  rcases hα with rfl | rfl | rfl
  · refine ⟨?_, fun θ ↦ ?_⟩
    · simpa [show ellAlpha 1 = Real.sin from funext ellAlpha_one] using Real.contDiff_sin
    · have h1 : deriv (ellAlpha 1) = Real.cos := funext fun t ↦ by
        rw [show ellAlpha 1 = Real.sin from funext ellAlpha_one]
        exact (Real.hasDerivAt_sin t).deriv
      rw [h1, (Real.hasDerivAt_cos θ).deriv, ellAlpha_one]
      ring
  · refine ⟨?_, fun θ ↦ ?_⟩
    · simpa [show ellAlpha 0 = fun _ ↦ (1 : ℝ) from funext ellAlpha_zero] using contDiff_const
    · have h1 : deriv (ellAlpha 0) = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
        rw [show ellAlpha 0 = fun _ ↦ (1 : ℝ) from funext ellAlpha_zero]
        exact deriv_const t (1 : ℝ)
      rw [h1, deriv_const θ (0 : ℝ), ellAlpha_zero]
      ring
  · refine ⟨?_, fun θ ↦ ?_⟩
    · simpa [show ellAlpha (-1) = Real.sinh from funext ellAlpha_neg_one] using
        Real.contDiff_sinh
    · have h1 : deriv (ellAlpha (-1)) = Real.cosh := funext fun t ↦ by
        rw [show ellAlpha (-1) = Real.sinh from funext ellAlpha_neg_one]
        exact (Real.hasDerivAt_sinh t).deriv
      rw [h1, (Real.hasDerivAt_cosh θ).deriv, ellAlpha_neg_one]
      ring

private lemma contDiffAt_eventually_deriv_1d {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ DifferentiableAt ℝ (deriv f) x := by
  have hf1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y := (hf.of_le (by norm_num)).eventually (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt one_ne_zero
  have hd1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y 1) x :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x hd
  have hev : ∀ᶠ y in 𝓝 x, deriv f y = fderiv ℝ f y 1 := hf1.mono fun y hy ↦
    ((hy.differentiableAt one_ne_zero).hasFDerivAt.hasDerivAt).deriv
  exact ⟨hf1.mono fun _ hy ↦ hy.differentiableAt one_ne_zero, hd1.congr_of_eventuallyEq hev⟩

private lemma two_mul_log_abs_eq_log_sq (y : ℝ) : 2 * Real.log |y| = Real.log (y ^ 2) := by
  rw [← sq_abs y, Real.log_pow]
  norm_num

private lemma bridge_partials_helper {α ρ : ℝ} {r a b : ℝ → ℝ}
    (hr_cd : ContDiffAt ℝ 2 r ρ) (ha_cd : ContDiffAt ℝ 2 a (r ρ))
    (hb_cd : ContDiffAt ℝ 2 b (r ρ)) (ha0 : a (r ρ) ≠ 0) (hb0 : b (r ρ) ≠ 0)
    (hr_ode : ∀ᶠ x in 𝓝 ρ, deriv r x = a (r x) * b (r x)) :
    let h := fun x ↦ a (r x) * b (r x)
    let S := fun x ↦ 2 * Real.log |h x|
    ContDiffAt ℝ 2 h ρ ∧ ContDiffAt ℝ 2 S ρ ∧
      h ρ ≠ 0 ∧
      deriv h ρ / h ρ = deriv a (r ρ) * b (r ρ) + a (r ρ) * deriv b (r ρ) ∧
      deriv S ρ = 2 * deriv h ρ / h ρ ∧
      deriv (deriv S) ρ = 2 * (deriv (deriv h) ρ / h ρ) - 2 * (deriv h ρ / h ρ) ^ 2 ∧
      deriv (deriv h) ρ / h ρ = (1 / 2 : ℝ) * deriv (deriv (fun t ↦ a t ^ 2 * b t ^ 2)) (r ρ) ∧
      deriv (fun s ↦ a (r s) ^ 2) ρ / a (r ρ) ^ 2 = 2 * b (r ρ) * deriv a (r ρ) ∧
      deriv (fun t ↦ a t ^ 2) (r ρ) = 2 * a (r ρ) * deriv a (r ρ) ∧
      deriv (fun t ↦ b t ^ 2) (r ρ) = 2 * b (r ρ) * deriv b (r ρ) ∧
      (∀ _ : ℝ, α = α) := by
  intro h S
  have hr_cont : ContinuousAt r ρ := hr_cd.continuousAt
  have hcomp_a : ContDiffAt ℝ 2 (a ∘ r) ρ := ha_cd.comp ρ hr_cd
  have hcomp_b : ContDiffAt ℝ 2 (b ∘ r) ρ := hb_cd.comp ρ hr_cd
  have hh_cd : ContDiffAt ℝ 2 h ρ := hcomp_a.mul hcomp_b
  have hh0 : h ρ ≠ 0 := mul_ne_zero ha0 hb0
  have hS_eq : S = fun x ↦ Real.log (h x ^ 2) := funext fun x ↦ two_mul_log_abs_eq_log_sq (h x)
  have hS_cd : ContDiffAt ℝ 2 S ρ := by
    rw [hS_eq]
    exact (hh_cd.pow 2).log (pow_ne_zero 2 hh0)
  obtain ⟨ha_ev, _⟩ := contDiffAt_eventually_deriv_1d ha_cd
  obtain ⟨hb_ev, _⟩ := contDiffAt_eventually_deriv_1d hb_cd
  obtain ⟨hr_ev, _⟩ := contDiffAt_eventually_deriv_1d hr_cd
  obtain ⟨hh_ev, hh_d2⟩ := contDiffAt_eventually_deriv_1d hh_cd
  let ab2 : ℝ → ℝ := fun t ↦ a t ^ 2 * b t ^ 2
  have hab2_cd : ContDiffAt ℝ 2 ab2 (r ρ) := (ha_cd.pow 2).mul (hb_cd.pow 2)
  obtain ⟨hab2_ev, hab2_d2⟩ := contDiffAt_eventually_deriv_1d hab2_cd
  have ha_ev_x : ∀ᶠ x in 𝓝 ρ, DifferentiableAt ℝ a (r x) := hr_cont.tendsto.eventually ha_ev
  have hb_ev_x : ∀ᶠ x in 𝓝 ρ, DifferentiableAt ℝ b (r x) := hr_cont.tendsto.eventually hb_ev
  have hab2_ev_x : ∀ᶠ x in 𝓝 ρ, DifferentiableAt ℝ ab2 (r x) :=
    hr_cont.tendsto.eventually hab2_ev
  have h_deriv_ab2_rel : ∀ᶠ t in 𝓝 (r ρ),
      deriv ab2 t = 2 * (a t * b t) * (deriv a t * b t + a t * deriv b t) := by
    filter_upwards [ha_ev, hb_ev] with t hat hbt
    have hprod : HasDerivAt (fun s ↦ (a s * b s) ^ 2)
        (2 * (a t * b t) * (deriv a t * b t + a t * deriv b t)) t := by
      have hm := (hat.hasDerivAt.fun_mul hbt.hasDerivAt).fun_pow 2
      refine hm.congr_deriv ?_
      simp only [Nat.reduceSub, pow_one]
      ring
    have heq : ab2 = fun s ↦ (a s * b s) ^ 2 := funext fun s ↦ by dsimp only [ab2]; ring
    rw [heq]
    exact hprod.deriv
  have hh_deriv_x : ∀ᶠ x in 𝓝 ρ, deriv h x = (1 / 2 : ℝ) * deriv ab2 (r x) := by
    filter_upwards [ha_ev_x, hb_ev_x, hr_ev, hr_ode,
      hr_cont.tendsto.eventually h_deriv_ab2_rel] with x hax hbx hrx hode hab2t
    have hm : HasDerivAt h
        ((deriv a (r x) * b (r x) + a (r x) * deriv b (r x)) * deriv r x) x := by
      have ha_comp := hax.hasDerivAt.comp x hrx.hasDerivAt
      have hb_comp := hbx.hasDerivAt.comp x hrx.hasDerivAt
      refine (ha_comp.fun_mul hb_comp).congr_deriv ?_
      dsimp only [Function.comp_def]
      ring
    rw [hm.deriv, hode, hab2t]
    ring
  have hh_div : deriv h ρ / h ρ = deriv a (r ρ) * b (r ρ) + a (r ρ) * deriv b (r ρ) := by
    have hr0 : deriv r ρ = a (r ρ) * b (r ρ) := hr_ode.self_of_nhds
    have h1 := ((ha_ev.self_of_nhds.hasDerivAt.comp ρ hr_ev.self_of_nhds.hasDerivAt).fun_mul
      (hb_ev.self_of_nhds.hasDerivAt.comp ρ hr_ev.self_of_nhds.hasDerivAt)).deriv
    change deriv h ρ = _ at h1
    rw [h1, hr0]
    dsimp only [h, Function.comp_def]
    field_simp [ha0, hb0]
  have hS_deriv_ev : ∀ᶠ x in 𝓝 ρ, deriv S x = 2 * deriv h x / h x := by
    have hne_ev : ∀ᶠ x in 𝓝 ρ, h x ≠ 0 := hh_cd.continuousAt.eventually_ne hh0
    filter_upwards [hh_ev, hne_ev] with x hhx hnx
    have hd : HasDerivAt (fun y ↦ Real.log (h y ^ 2)) (2 * deriv h x / h x) x := by
      have hd2 := ((hhx.hasDerivAt.fun_pow 2).log (pow_ne_zero 2 hnx))
      refine hd2.congr_deriv ?_
      simp only [Nat.reduceSub, pow_one]
      field_simp [hnx]
      ring
    rw [hS_eq]
    exact hd.deriv
  have hS_d2 : deriv (deriv S) ρ = 2 * (deriv (deriv h) ρ / h ρ) - 2 * (deriv h ρ / h ρ) ^ 2 := by
    have hquot : HasDerivAt (fun x ↦ 2 * deriv h x / h x)
        (2 * (deriv (deriv h) ρ * h ρ - deriv h ρ * deriv h ρ) / h ρ ^ 2) ρ := by
      have h1 := (hh_d2.hasDerivAt.const_mul 2).fun_div hh_ev.self_of_nhds.hasDerivAt hh0
      refine h1.congr_deriv ?_
      ring
    rw [Filter.EventuallyEq.deriv_eq hS_deriv_ev, hquot.deriv]
    field_simp [hh0]
  have hh_d2_eq : deriv (deriv h) ρ / h ρ = (1 / 2 : ℝ) * deriv (deriv ab2) (r ρ) := by
    have hab2'_comp : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * deriv ab2 (r x))
        ((1 / 2 : ℝ) * (deriv (deriv ab2) (r ρ) * deriv r ρ)) ρ :=
      ((hab2_d2.hasDerivAt.comp ρ hr_ev.self_of_nhds.hasDerivAt).const_mul
        (1 / 2 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have heq := Filter.EventuallyEq.deriv_eq hh_deriv_x
    rw [heq, hab2'_comp.deriv, hr_ode.self_of_nhds]
    change (1 / 2 : ℝ) * (deriv (deriv ab2) (r ρ) * h ρ) / h ρ =
      (1 / 2 : ℝ) * deriv (deriv ab2) (r ρ)
    field_simp [hh0]
  have ha2_comp_d : deriv (fun s ↦ a (r s) ^ 2) ρ / a (r ρ) ^ 2 = 2 * b (r ρ) * deriv a (r ρ) := by
    have hd : HasDerivAt (fun s ↦ a (r s) ^ 2)
        (2 * a (r ρ) * (deriv a (r ρ) * deriv r ρ)) ρ := by
      have hc := (ha_ev.self_of_nhds.hasDerivAt.comp ρ hr_ev.self_of_nhds.hasDerivAt).fun_pow 2
      refine (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [Function.comp_def, Nat.reduceSub, pow_one]
      ring
    rw [hd.deriv, hr_ode.self_of_nhds]
    field_simp [ha0]
  have ha2_d : deriv (fun t ↦ a t ^ 2) (r ρ) = 2 * a (r ρ) * deriv a (r ρ) := by
    have hd := (ha_ev.self_of_nhds.hasDerivAt.fun_pow 2)
    simpa [Nat.reduceSub, pow_one, mul_comm, mul_assoc] using hd.deriv
  have hb2_d : deriv (fun t ↦ b t ^ 2) (r ρ) = 2 * b (r ρ) * deriv b (r ρ) := by
    have hd := (hb_ev.self_of_nhds.hasDerivAt.fun_pow 2)
    simpa [Nat.reduceSub, pow_one, mul_comm, mul_assoc] using hd.deriv
  exact ⟨hh_cd, hS_cd, hh0, hh_div, hS_deriv_ev.self_of_nhds, hS_d2, hh_d2_eq,
    ha2_comp_d, ha2_d, hb2_d, fun _ ↦ rfl⟩

/-- Equivalence between the 4D Hamiltonian constraint `(885)` and the 2D subspace equation
`(352)` (`\eqref{h22}`) at `lam = 1` (`fortschr.tex:907-909`). -/
theorem bridge_4d_eq_cuatro_iff_h22 {ι : Type*} [Fintype ι] {N : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} {V_EM V : EuclideanSpace ℝ (Fin N) → ℝ}
    {α ρ v : ℝ} (hv0 : ellAlpha α v ≠ 0)
    {r a b : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin N)} {Aρ : ℝ → Matrix ι ι ℝ}
    (hr_cd : ContDiffAt ℝ 2 r ρ) (ha_cd : ContDiffAt ℝ 2 a (r ρ))
    (hb_cd : ContDiffAt ℝ 2 b (r ρ)) (ha0 : a (r ρ) ≠ 0) (hb0 : b (r ρ) ≠ 0)
    (hr_ode : ∀ᶠ x in 𝓝 ρ, deriv r x = a (r x) * b (r x))
    (htr : ∀ x : ℝ, (Aρ x * Aρ x).trace =
      2 * (deriv (fun s ↦ a (r s) ^ 2) x / a (r x) ^ 2) ^ 2 +
        8 * (a (r x) * b (r x)) ^ 2 * scalarKinetic G (deriv φ (r x)) -
        8 * V_EM (φ (r x)) / b (r x) ^ 2) :
    let h := fun x ↦ a (r x) * b (r x)
    let S := fun x ↦ 2 * Real.log |h x|
    let rhot := fun x y ↦ h x * ellAlpha α y
    let calV := fun x y ↦ rhot x y * (2 * b (r x) ^ 2 * V (φ (r x)))
    (-α + a (r ρ) ^ 2 * deriv b (r ρ) ^ 2 +
        (1 / 2 : ℝ) * deriv (fun t ↦ a t ^ 2) (r ρ) * deriv (fun t ↦ b t ^ 2) (r ρ) =
      -(V_EM (φ (r ρ)) / b (r ρ) ^ 2) - b (r ρ) ^ 2 * V (φ (r ρ)) +
        b (r ρ) ^ 2 * a (r ρ) ^ 2 * scalarKinetic G (deriv φ (r ρ))) ↔
      ((deriv h ρ / h ρ) * deriv S ρ - 2 * 1 * α - (1 / 4 : ℝ) * (Aρ ρ * Aρ ρ).trace +
        1 * (calV ρ v / rhot ρ v) = 0) := by
  intro h S rhot calV
  obtain ⟨_, _, hh0, hh_div, hS_d, _, _, ha2_comp_d, ha2_d, hb2_d, _⟩ :=
    bridge_partials_helper (α := α) hr_cd ha_cd hb_cd ha0 hb0 hr_ode
  have htr_ρ := htr ρ
  rw [ha2_comp_d] at htr_ρ
  have hcal : calV ρ v / rhot ρ v = 2 * b (r ρ) ^ 2 * V (φ (r ρ)) := by
    have hr0 : rhot ρ v ≠ 0 := mul_ne_zero hh0 hv0
    dsimp only [calV]
    field_simp [hr0]
  rw [hS_d, hh_div, htr_ρ, hcal, ha2_d, hb2_d]
  have h2d : (deriv a (r ρ) * b (r ρ) + a (r ρ) * deriv b (r ρ)) *
      (2 * deriv h ρ / h ρ) =
      2 * (deriv a (r ρ) * b (r ρ) + a (r ρ) * deriv b (r ρ)) ^ 2 := by
    rw [show 2 * deriv h ρ / h ρ = 2 * (deriv h ρ / h ρ) by ring, hh_div]
    ring
  rw [h2d]
  field_simp [hb0]
  constructor
  · intro h_eq
    linear_combination 8 * h_eq
  · intro h_eq
    linear_combination (1 / 8 : ℝ) * h_eq

/-- Consistency bridge (`fortschr.tex:907-909`): any 4D radial solution `(r, a, b, φ)` of
`(882)-(885)` maps via `Δ = a²`, `h = a b`, `2Σ = 2 log |h|`, `rhot = h ℓ_α`, `lam = 1`
to a `FlatFieldEqs2D` solution on `Subspace2D` (recovering `(342)`, `(348)`, `(352)` through
`FlatFieldEqs2D.subsol_reduced`) together with both the `Δ` and scalar components of `(P1)`
`(330)`. -/
theorem bridge_4d_to_subspace2D {ι : Type*} [Fintype ι] {N : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} {V_EM V : EuclideanSpace ℝ (Fin N) → ℝ}
    {α ρ v : ℝ} (hα : α = 1 ∨ α = 0 ∨ α = -1) (hv0 : ellAlpha α v ≠ 0)
    {r a b : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin N)} {Aρ : ℝ → Matrix ι ι ℝ}
    (hr_cd : ContDiffAt ℝ 2 r ρ) (ha_cd : ContDiffAt ℝ 2 a (r ρ))
    (hb_cd : ContDiffAt ℝ 2 b (r ρ)) (ha0 : a (r ρ) ≠ 0) (hb0 : b (r ρ) ≠ 0)
    (hr_ode : ∀ᶠ x in 𝓝 ρ, deriv r x = a (r x) * b (r x))
    (htr : ∀ x : ℝ, (Aρ x * Aρ x).trace =
      2 * (deriv (fun s ↦ a (r s) ^ 2) x / a (r x) ^ 2) ^ 2 +
        8 * (a (r x) * b (r x)) ^ 2 * scalarKinetic G (deriv φ (r x)) -
        8 * V_EM (φ (r x)) / b (r x) ^ 2)
    (heq1 : deriv (deriv (fun t ↦ a t ^ 2 * b t ^ 2)) (r ρ) =
      2 * (α - 2 * b (r ρ) ^ 2 * V (φ (r ρ))))
    (heq2 : deriv (deriv b) (r ρ) / b (r ρ) = -scalarKinetic G (deriv φ (r ρ)))
    (heq3 : ∀ I : Fin N, HasDerivAt
      (fun t ↦ a t ^ 2 * b t ^ 2 * ∑ J : Fin N, G I J * deriv φ t J)
      ((1 / 2 : ℝ) * (fderiv ℝ V_EM (φ (r ρ)) (EuclideanSpace.single I 1) / b (r ρ) ^ 2 +
        b (r ρ) ^ 2 * fderiv ℝ V (φ (r ρ)) (EuclideanSpace.single I 1))) (r ρ))
    (heq4 : -α + a (r ρ) ^ 2 * deriv b (r ρ) ^ 2 +
        (1 / 2 : ℝ) * deriv (fun t ↦ a t ^ 2) (r ρ) * deriv (fun t ↦ b t ^ 2) (r ρ) =
      -(V_EM (φ (r ρ)) / b (r ρ) ^ 2) - b (r ρ) ^ 2 * V (φ (r ρ)) +
        b (r ρ) ^ 2 * a (r ρ) ^ 2 * scalarKinetic G (deriv φ (r ρ))) :
    let h := fun x ↦ a (r x) * b (r x)
    let Δ := fun x ↦ a (r x) ^ 2
    let S := fun x ↦ 2 * Real.log |h x|
    let rhot := fun x y ↦ h x * ellAlpha α y
    let twoSigma := fun x (_ : ℝ) ↦ S x
    let calV := fun x y ↦ rhot x y * (2 * b (r x) ^ 2 * V (φ (r x)))
    FlatFieldEqs2D (1 : ℝ) rhot twoSigma calV (fun x _ ↦ Aρ x) 0 ρ v ∧
      ((1 : ℝ) * (deriv (deriv h) ρ / h ρ) - α = -(calV ρ v / rhot ρ v)) ∧
      ((1 : ℝ) * deriv (deriv S) ρ =
        -(1 / 4 : ℝ) * 1 * (Aρ ρ * Aρ ρ).trace - calV ρ v / rhot ρ v) ∧
      ((deriv h ρ / h ρ) * deriv S ρ - 2 * 1 * α - (1 / 4 : ℝ) * (Aρ ρ * Aρ ρ).trace +
        1 * (calV ρ v / rhot ρ v) = 0) ∧
      (deriv (fun x ↦ h x * (deriv Δ x / Δ x)) ρ =
        h ρ * (2 * V_EM (φ (r ρ)) / b (r ρ) ^ 2 - 2 * b (r ρ) ^ 2 * V (φ (r ρ)))) ∧
      (∀ I : Fin N, deriv (fun x ↦ h x * (2 * h x * ∑ J : Fin N, G I J * deriv φ (r x) J)) ρ =
        h ρ * (fderiv ℝ V_EM (φ (r ρ)) (EuclideanSpace.single I 1) / b (r ρ) ^ 2 +
          b (r ρ) ^ 2 * fderiv ℝ V (φ (r ρ)) (EuclideanSpace.single I 1))) := by
  intro h Δ S rhot twoSigma calV
  obtain ⟨hh_cd, hS_cd, hh0, hh_div, hS_d, hS_d2, hh_d2_eq, _, ha2_d, hb2_d, _⟩ :=
    bridge_partials_helper (α := α) hr_cd ha_cd hb_cd ha0 hb0 hr_ode
  have hg_ode := ellAlpha_ode hα
  have hcal : calV ρ v / rhot ρ v = 2 * b (r ρ) ^ 2 * V (φ (r ρ)) := by
    have hr0 : rhot ρ v ≠ 0 := mul_ne_zero hh0 hv0
    dsimp only [calV]
    field_simp [hr0]
  have h342 : (1 : ℝ) * (deriv (deriv h) ρ / h ρ) - α = -(calV ρ v / rhot ρ v) := by
    rw [hh_d2_eq, heq1, hcal]
    ring
  have h352 : (deriv h ρ / h ρ) * deriv S ρ - 2 * 1 * α - (1 / 4 : ℝ) * (Aρ ρ * Aρ ρ).trace +
      1 * (calV ρ v / rhot ρ v) = 0 :=
    (bridge_4d_eq_cuatro_iff_h22 hv0 hr_cd ha_cd hb_cd ha0 hb0 hr_ode htr).mp heq4
  have h348 : (1 : ℝ) * deriv (deriv S) ρ =
      -(1 / 4 : ℝ) * 1 * (Aρ ρ * Aρ ρ).trace - calV ρ v / rhot ρ v := by
    rw [one_mul, hS_d2]
    have hs_prod : (deriv h ρ / h ρ) * deriv S ρ = 2 * (deriv h ρ / h ρ) ^ 2 := by
      rw [hS_d]; ring
    rw [hs_prod] at h352
    linear_combination 2 * h342 - h352
  obtain ⟨hr_ρ, hr_v, hr_ρρ, hr_vv, hr_ρv, hS_ρ, hS_v, hS_ρρ, hS_vv⟩ :=
    subsol_partials hh_cd hg_ode.1.contDiffAt (S := S)
  have heqs : FlatFieldEqs2D (1 : ℝ) rhot twoSigma calV (fun x _ ↦ Aρ x) 0 ρ v := by
    have h342' :
        deriv (deriv h) ρ - α * h ρ = -(h ρ * (2 * b (r ρ) ^ 2 * V (φ (r ρ)))) := by
      have h342c := h342
      rw [hcal] at h342c
      have hh0' : h ρ ≠ 0 := hh0
      field_simp [hh0'] at h342c
      linarith
    have h352' :
        deriv h ρ * deriv S ρ - 2 * α * h ρ - (1 / 4 : ℝ) * h ρ * (Aρ ρ * Aρ ρ).trace +
          h ρ * (2 * b (r ρ) ^ 2 * V (φ (r ρ))) = 0 := by
      have h352c := h352
      rw [hcal] at h352c
      have hh0' : h ρ ≠ 0 := hh0
      field_simp [hh0'] at h352c
      linarith
    refine FlatFieldEqs2D.of_independent (lam := (1 : ℝ)) (one_pow 2)
      (mul_ne_zero hh0 hv0) ?_ ?_ ?_ ?_
    · rw [hr_ρρ, hr_vv, hg_ode.2 v]
      dsimp only [h, calV, rhot] at h342' ⊢
      linear_combination ellAlpha α v * h342'
    · rw [hS_ρρ, hS_vv]
      simp only [Pi.zero_apply, zero_mul, add_zero, one_smul]
      linarith [h348]
    · rw [hr_ρ, hr_v, hr_vv, hS_ρ, hS_v, hg_ode.2 v]
      simp only [Pi.zero_apply, mul_zero, sub_zero, smul_zero]
      dsimp only [h, calV, rhot] at h352' ⊢
      linear_combination ellAlpha α v * h352'
    · rw [hr_ρ, hr_v, hr_ρv, hS_ρ, hS_v]
      simp only [Pi.zero_apply, mul_zero, Matrix.trace_zero, sub_zero, zero_add]
      have hs : h ρ * deriv S ρ - 2 * deriv h ρ = 0 := by
        rw [hS_d]
        dsimp only [h]
        field_simp [hh0]
        ring
      linear_combination deriv (ellAlpha α) v * hs
  obtain ⟨_, hsub1, hsub2, hsub3, _⟩ := heqs.subsol_reduced hh_cd hg_ode.1.contDiffAt
    hv0 (hg_ode.2 v) rfl rfl rfl
  have hP1_delta : deriv (fun x ↦ h x * (deriv Δ x / Δ x)) ρ =
      h ρ * (2 * V_EM (φ (r ρ)) / b (r ρ) ^ 2 - 2 * b (r ρ) ^ 2 * V (φ (r ρ))) := by
    have hr_cont : ContinuousAt r ρ := hr_cd.continuousAt
    obtain ⟨ha_ev, ha_d2⟩ := contDiffAt_eventually_deriv_1d ha_cd
    obtain ⟨hb_ev, hb_d2⟩ := contDiffAt_eventually_deriv_1d hb_cd
    obtain ⟨hr_ev, _⟩ := contDiffAt_eventually_deriv_1d hr_cd
    have ha2_cd : ContDiffAt ℝ 2 (fun t ↦ a t ^ 2) (r ρ) := ha_cd.pow 2
    have hb2_cd : ContDiffAt ℝ 2 (fun t ↦ b t ^ 2) (r ρ) := hb_cd.pow 2
    have hab2_cd : ContDiffAt ℝ 2 (fun t ↦ a t ^ 2 * b t ^ 2) (r ρ) := ha2_cd.mul hb2_cd
    obtain ⟨ha2_ev, ha2_d2⟩ := contDiffAt_eventually_deriv_1d ha2_cd
    obtain ⟨hb2_ev, _⟩ := contDiffAt_eventually_deriv_1d hb2_cd
    obtain ⟨hab2_ev, hab2_d2⟩ := contDiffAt_eventually_deriv_1d hab2_cd
    have ha_ne_ev : ∀ᶠ t in 𝓝 (r ρ), a t ≠ 0 := ha_cd.continuousAt.eventually_ne ha0
    have hev_lhs : ∀ᶠ x in 𝓝 ρ,
        h x * (deriv Δ x / Δ x) = deriv (fun t ↦ a t ^ 2) (r x) * b (r x) ^ 2 := by
      filter_upwards [hr_cont.tendsto.eventually ha2_ev, hr_ev, hr_ode,
        hr_cont.tendsto.eventually ha_ne_ev] with x ha2x hrx hode hax_ne
      have hdΔ : HasDerivAt Δ (deriv (fun t ↦ a t ^ 2) (r x) * deriv r x) x :=
        (ha2x.hasDerivAt.comp x hrx.hasDerivAt).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hdΔ.deriv, hode]
      dsimp only [h, Δ]
      field_simp [hax_ne]
    have hcomp_prod : HasDerivAt (fun x ↦ deriv (fun t ↦ a t ^ 2) (r x) * b (r x) ^ 2)
        (deriv (fun t ↦ deriv (fun s ↦ a s ^ 2) t * b t ^ 2) (r ρ) * h ρ) ρ := by
      have hd_prod : DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ a s ^ 2) t * b t ^ 2) (r ρ) :=
        ha2_d2.fun_mul (hb_ev.self_of_nhds.fun_pow 2)
      have hc := hd_prod.hasDerivAt.comp ρ hr_ev.self_of_nhds.hasDerivAt
      exact (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by rw [hr_ode.self_of_nhds])
    have hab2_split : ∀ᶠ t in 𝓝 (r ρ),
        deriv (fun s ↦ a s ^ 2) t * b t ^ 2 =
          deriv (fun s ↦ a s ^ 2 * b s ^ 2) t - 2 * (a t ^ 2 * b t * deriv b t) := by
      filter_upwards [ha_ev, hb_ev, ha2_ev, hb2_ev] with t hat hbt ha2t hb2t
      have h1 : HasDerivAt (fun s ↦ a s ^ 2 * b s ^ 2)
          (deriv (fun s ↦ a s ^ 2) t * b t ^ 2 + a t ^ 2 * deriv (fun s ↦ b s ^ 2) t) t :=
        ha2t.hasDerivAt.fun_mul hb2t.hasDerivAt
      have h2 : HasDerivAt (fun s ↦ b s ^ 2) (2 * b t * deriv b t) t := by
        refine (hbt.hasDerivAt.fun_pow 2).congr_deriv ?_
        simp only [Nat.reduceSub, pow_one]; ring
      rw [h1.deriv, h2.deriv]
      ring
    have hr_diff : deriv (fun t ↦ deriv (fun s ↦ a s ^ 2) t * b t ^ 2) (r ρ) =
        2 * V_EM (φ (r ρ)) / b (r ρ) ^ 2 - 2 * b (r ρ) ^ 2 * V (φ (r ρ)) := by
      have h2t : HasDerivAt (fun t ↦ a t ^ 2 * b t * deriv b t)
          ((deriv (fun t ↦ a t ^ 2) (r ρ) * b (r ρ) + a (r ρ) ^ 2 * deriv b (r ρ)) *
              deriv b (r ρ) +
            (a (r ρ) ^ 2 * b (r ρ)) * deriv (deriv b) (r ρ)) (r ρ) :=
        ((ha2_ev.self_of_nhds.hasDerivAt.fun_mul hb_ev.self_of_nhds.hasDerivAt).fun_mul
          hb_d2.hasDerivAt)
      have hsub := hab2_d2.hasDerivAt.fun_sub (h2t.const_mul 2)
      rw [Filter.EventuallyEq.deriv_eq hab2_split, hsub.deriv, heq1]
      have hb'' : deriv (deriv b) (r ρ) = -b (r ρ) * scalarKinetic G (deriv φ (r ρ)) := by
        field_simp [hb0] at heq2; linarith
      rw [hb'', ha2_d]
      rw [ha2_d, hb2_d] at heq4
      field_simp [hb0] at heq4 ⊢
      linarith
    rw [Filter.EventuallyEq.deriv_eq hev_lhs, hcomp_prod.deriv, hr_diff, mul_comm]
  have hP1_phi : ∀ I : Fin N,
      deriv (fun x ↦ h x * (2 * h x * ∑ J : Fin N, G I J * deriv φ (r x) J)) ρ =
        h ρ * (fderiv ℝ V_EM (φ (r ρ)) (EuclideanSpace.single I 1) / b (r ρ) ^ 2 +
          b (r ρ) ^ 2 * fderiv ℝ V (φ (r ρ)) (EuclideanSpace.single I 1)) := fun I ↦ by
    have hfun : (fun x ↦ h x * (2 * h x * ∑ J : Fin N, G I J * deriv φ (r x) J)) =
        fun x ↦ 2 * (a (r x) ^ 2 * b (r x) ^ 2 * ∑ J : Fin N, G I J * deriv φ (r x) J) := by
      ext x; dsimp only [h]; ring
    rw [hfun]
    have hr_d : HasDerivAt r (h ρ) ρ := by
      have hr0 := (contDiffAt_eventually_deriv_1d hr_cd).1.self_of_nhds.hasDerivAt
      rwa [hr_ode.self_of_nhds] at hr0
    have hcomp : HasDerivAt
        (fun x ↦ 2 * (a (r x) ^ 2 * b (r x) ^ 2 * ∑ J : Fin N, G I J * deriv φ (r x) J))
        (2 * ((1 / 2 : ℝ) * (fderiv ℝ V_EM (φ (r ρ)) (EuclideanSpace.single I 1) / b (r ρ) ^ 2 +
          b (r ρ) ^ 2 * fderiv ℝ V (φ (r ρ)) (EuclideanSpace.single I 1)) * h ρ)) ρ :=
      (((heq3 I).comp ρ hr_d).const_mul 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [hcomp.deriv]
    ring
  exact ⟨heqs, hsub1, hsub2, hsub3, hP1_delta, hP1_phi⟩

end FourDToTwoDBridge

end Papers.arxiv_2404_18247

