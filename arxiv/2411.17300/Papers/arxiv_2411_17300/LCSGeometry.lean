module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serdar Çite, Oğul Esen, "Locally Conformal
   Higher Order Lagrangian Dynamics", arXiv:2411.17300 (v1), https://arxiv.org/abs/2411.17300v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_17300/README.md.
-/

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.TwoForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Symplectic.Cotangent.Liouville
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Locally Conformally Symplectic Geometry and Hamiltonian Dynamics

This module formalizes Section 2 (`\label{sec:lcs}`, Locally Conformally Symplectic Geometry) of
Serdar Çite and Oğul Esen, *Locally Conformal Higher Order Lagrangian Dynamics*
(`arXiv:2411.17300v1`), under standard Lean axioms.

## Main declarations

* `ldrDeriv`, `ldrDeriv_zero`, `ldrDeriv_add`, `ldrDeriv_smul`, `ldrDeriv_ofFunction`,
  `ldrDeriv_ldrDeriv_eq_zero`: the Lichnerowicz–de Rham (LdR) differential `d_φ α = dα - φ ∧ α`
  and its nilpotency `d_φ² = 0` when `φ` is closed.
* `IsLCS`, `isLCS_zero_iff_isSymplectic`: locally conformally symplectic (LCS) structures
  `(M, Ω, φ)` and their reduction to symplectic manifolds when `φ = 0`.
* `IsLCSHamiltonianVectorField`, `isLCSHamiltonianVectorField_zero_iff`: LCS Hamiltonian vector
  fields defined by `ι_{ξ_H} Ω = d_φ H` and their classical reduction when `φ = 0`.
* `cotangentLeeForm`, `isClosed_cotangentLeeForm`, `cotangentLeeForm_semibasic`,
  `cotangentLCSForm`, `cotangentLCSForm_eq_neg_ldrDeriv`, `isNondegenerate_cotangentLCSForm`,
  `isLCS_cotangentLCSForm`: canonical LCS structure `(T*Q, Ω_φ, φ)` on a cotangent bundle induced
  by a closed one-form `ϑ` on `Q` with `φ = π_Q^* ϑ` and `Ω_φ = -d_φ Θ_Q = Ω_Q + φ ∧ Θ_Q`.
* `conformalRescaleTwoForm`, `conformalRescaleHam`, `exactLeeForm`,
  `ldrDeriv_rescaled_symplectic_eq_zero`, `isLCSHamiltonianVectorField_rescaled`,
  `isLCSHamiltonianVectorField_of_openCover`: local-to-global conformal gluing of local symplectic
  forms `e^{σ_α} Ω_α` and local Hamiltonians `e^{σ_α} H_α`.
* `conformalTwistCoeff`, `conformalTwistForm`, `coordLCSForm`, `coordLocalLiouvilleForm`,
  `coordLocalSymplecticForm_eq`, `coordLCSForm_eq_symplectic_add_twist`,
  `lcsHamiltonEquations_iff`, `lcsHamiltonEquations_curve_iff`: Darboux coordinate realization
  and **Proposition 2.1**, deriving the LCS Hamilton equations in coordinates `(q^i, p_i)`.

## Source correspondence

* `\label{eqw}`, `\label{semiglobal+}`
  (`main.tex`): `ldrDeriv`, `IsLCS`, `isLCS_zero_iff_isSymplectic`,
  `IsLCSHamiltonianVectorField`, `isLCSHamiltonianVectorField_zero_iff`.
* `\label{varphi}`, `\label{Omega-phi}`: `cotangentLeeForm`, `cotangentLCSForm`,
  `cotangentLCSForm_eq_neg_ldrDeriv`, `isLCS_cotangentLCSForm`.
* `\label{sympl-rel-}`,
  `\label{glueHamFunc}`: `conformalRescaleTwoForm`, `conformalRescaleHam`, `exactLeeForm`,
  `ldrDeriv_rescaled_symplectic_eq_zero`, `isLCSHamiltonianVectorField_rescaled`,
  `isLCSHamiltonianVectorField_of_openCover`.
* `\label{Aij}`, Proposition 2.1: `conformalTwistCoeff`,
  `conformalTwistForm`, `coordLocalSymplecticForm_eq`, `coordLCSForm_eq_symplectic_add_twist`,
  `lcsHamiltonEquations_iff`, `lcsHamiltonEquations_curve_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bundle Set Filter
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2411_17300

open TauCeti

section ManifoldLCS

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### Lichnerowicz–de Rham differential and LCS manifolds -/

/-- The **Lichnerowicz–de Rham (LdR) differential** `d_φ α := dα - φ ∧ α` associated with a
smooth one-form `φ` on a smooth manifold `M`. -/
def ldrDeriv (φ : SmoothForm I M ℝ 1) {k : ℕ} (α : SmoothForm I M ℝ k) :
    SmoothForm I M ℝ (k + 1) :=
  mextDerivₗ I k α -
    LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
      (Nat.add_comm 1 k) (SmoothForm.wedge φ α)

/-- Defining unfolding of `ldrDeriv`. -/
theorem ldrDeriv_def (φ : SmoothForm I M ℝ 1) {k : ℕ} (α : SmoothForm I M ℝ k) :
    ldrDeriv φ α =
      mextDerivₗ I k α -
        LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
          (Nat.add_comm 1 k) (SmoothForm.wedge φ α) :=
  rfl

/-- Pointwise evaluation of the Lichnerowicz–de Rham differential on tangent vectors. -/
theorem ldrDeriv_apply (φ : SmoothForm I M ℝ 1) {k : ℕ} (α : SmoothForm I M ℝ k)
    (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    (ldrDeriv φ α).1 x v =
      mextDeriv α.1 x v -
        (SmoothForm.wedge φ α).1 x (v ∘ Fin.cast (Nat.add_comm 1 k)) := by
  rw [ldrDeriv_def, Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
    mextDerivₗ_apply, SmoothForm.cast_apply]

/-- When the Lee one-form vanishes, the Lichnerowicz–de Rham differential reduces to the ordinary
exterior derivative. -/
@[simp]
theorem ldrDeriv_zero {k : ℕ} (α : SmoothForm I M ℝ k) :
    ldrDeriv (0 : SmoothForm I M ℝ 1) α = mextDerivₗ I k α := by
  rw [ldrDeriv_def, map_zero, LinearMap.zero_apply, map_zero, sub_zero]

/-- The Lichnerowicz–de Rham differential is additive in the form argument. -/
@[simp]
theorem ldrDeriv_add (φ : SmoothForm I M ℝ 1) {k : ℕ} (α β : SmoothForm I M ℝ k) :
    ldrDeriv φ (α + β) = ldrDeriv φ α + ldrDeriv φ β := by
  simp only [ldrDeriv_def, map_add]
  abel

/-- The Lichnerowicz–de Rham differential commutes with real scalar multiplication. -/
@[simp]
theorem ldrDeriv_smul (φ : SmoothForm I M ℝ 1) {k : ℕ} (c : ℝ) (α : SmoothForm I M ℝ k) :
    ldrDeriv φ (c • α) = c • ldrDeriv φ α := by
  simp only [ldrDeriv_def, map_smul, smul_sub]

/-- The Lichnerowicz–de Rham differential commutes with negation. -/
@[simp]
theorem ldrDeriv_neg (φ : SmoothForm I M ℝ 1) {k : ℕ} (α : SmoothForm I M ℝ k) :
    ldrDeriv φ (-α) = -ldrDeriv φ α := by
  rw [← neg_one_smul ℝ α, ldrDeriv_smul, neg_one_smul ℝ (ldrDeriv φ α)]

/-- The Lichnerowicz–de Rham differential of a smooth function `H` (regarded as a zero-form)
is `dH - H φ`. -/
theorem ldrDeriv_ofFunction (φ : SmoothForm I M ℝ 1) (H : C^∞⟮I, M; ℝ⟯) :
    ldrDeriv φ (SmoothForm.ofFunction H) =
      mextDerivₗ I 0 (SmoothForm.ofFunction H) - SmoothForm.funSMulₗ H φ := by
  ext x v
  rw [ldrDeriv_apply, Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
    mextDerivₗ_apply, SmoothForm.coe_funSMulₗ]
  dsimp only
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_comm (H x)]
  congr 1
  have hcast : v ∘ Fin.cast (Nat.add_comm 1 0) = v := rfl
  rw [hcast, SmoothForm.wedge_apply_zero_right, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply]

/-- Pointwise evaluation of `d_φ H` on a tangent vector `v` gives `dH_x(v) - H(x) φ_x(v)`. -/
@[simp]
theorem ldrDeriv_ofFunction_apply (φ : SmoothForm I M ℝ 1) (H : C^∞⟮I, M; ℝ⟯)
    (x : M) (v : TangentSpace I x) :
    (ldrDeriv φ (SmoothForm.ofFunction H)).1 x ![v] =
      mvfderiv I H x v - H x * φ.1 x ![v] := by
  rw [ldrDeriv_ofFunction, Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
    mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero, SmoothForm.coe_funSMulₗ]
  dsimp only
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]

/-- The wedge product of a one-form with itself vanishes identically. -/
private theorem wedge_self_one_eq_zero (φ : SmoothForm I M ℝ 1) :
    SmoothForm.wedge φ φ = 0 := by
  apply SmoothBundleForm.ext_eval₂
  intro x v w
  rw [SmoothForm.eval₂_wedge_one_one, mul_comm, sub_self, SmoothBundleForm.eval₂_apply,
    Submodule.coe_zero, Pi.zero_apply]
  rfl

/-- **Nilpotency of the Lichnerowicz–de Rham differential**: when the Lee one-form `φ` is closed
(`dφ = 0`), `d_φ(d_φ α) = 0` for every smooth `k`-form `α`. -/
theorem ldrDeriv_ldrDeriv_eq_zero {φ : SmoothForm I M ℝ 1} (hφ : φ.IsClosed) {k : ℕ}
    (α : SmoothForm I M ℝ k) :
    ldrDeriv φ (ldrDeriv φ α) = 0 := by
  ext x v
  rw [ldrDeriv_apply, Submodule.coe_zero, Pi.zero_apply]
  change _ = (0 : ℝ)
  have hd : mextDeriv (ldrDeriv φ α).1 x v =
      (SmoothForm.wedge φ (mextDerivₗ I k α)).1 x
        (v ∘ Fin.cast (show 1 + (k + 1) = k + 1 + 1 by omega)) := by
    have h1 : (ldrDeriv φ α).1 =
        mextDeriv α.1 -
          (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
            (Nat.add_comm 1 k) (SmoothForm.wedge φ α)).1 := by
      ext x v
      rw [ldrDeriv_def, Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
        mextDerivₗ_apply]
      rfl
    have h1_coe : ((mextDerivₗ I k α).1 : RoughForm I M ℝ (k + 1)) = mextDeriv α.1 :=
      mextDerivₗ_apply I k α
    have hdiff₁ : DifferentiableWithinAt ℝ ((mextDeriv α.1).inChartAt x) (range I)
        (extChartAt I x x) := by
      rw [← h1_coe]
      exact ((SmoothForm.isSmoothForm (mextDerivₗ I k α)).contDiffWithinAt_inChartAt_self
        x).differentiableWithinAt (by simp)
    let ψ₂ :=
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
        (Nat.add_comm 1 k) (SmoothForm.wedge φ α)).1
    have hdiff₂ : DifferentiableWithinAt ℝ
        (RoughForm.inChartAt (I := I) (F := ℝ) (k := k + 1) ψ₂ x) (range I)
        (extChartAt I x x) :=
      ((SmoothForm.isSmoothForm
        (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
          (Nat.add_comm 1 k) (SmoothForm.wedge φ α))).contDiffWithinAt_inChartAt_self
        x).differentiableWithinAt (by simp)
    have hdiff₂_neg : DifferentiableWithinAt ℝ
        (RoughForm.inChartAt (I := I) (F := ℝ) (k := k + 1) (-ψ₂) x) (range I)
        (extChartAt I x x) := by
      have heq : RoughForm.inChartAt (I := I) (F := ℝ) (k := k + 1) (-ψ₂) x =
          -RoughForm.inChartAt (I := I) (F := ℝ) (k := k + 1) ψ₂ x := by
        funext y; ext w; simp [RoughForm.inChartAt_apply]
      rw [heq]
      exact hdiff₂.neg
    rw [h1, sub_eq_add_neg, mextDeriv_add hdiff₁ hdiff₂_neg, mextDeriv_neg,
      SmoothForm.mextDeriv_mextDeriv, Pi.zero_apply, zero_add]
    have hcast :
        mextDeriv ((LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
          (Nat.add_comm 1 k) (SmoothForm.wedge φ α)).1) x v =
        mextDeriv (SmoothForm.wedge φ α).1 x
          (v ∘ Fin.cast (show 1 + k + 1 = k + 1 + 1 by omega)) := by
      have h2 := congrArg (fun η : SmoothForm I M ℝ (k + 1 + 1) ↦ η.1 x v)
        (SmoothForm.mextDerivₗ_cast (I := I) (Nat.add_comm 1 k) (SmoothForm.wedge φ α))
      simpa only [mextDerivₗ_apply, SmoothForm.cast_apply] using h2
    rw [SmoothForm.isClosed_def] at hφ
    rw [Pi.neg_apply, ContinuousAlternatingMap.neg_apply, hcast, SmoothForm.coe_wedge,
      SmoothForm.mextDeriv_wedge_apply, hφ,
      RoughForm.wedge_zero_left, Pi.zero_apply]
    change -((0 : ℝ) + (-1 : ℝ) ^ 1 • _) = _
    rw [zero_add, pow_one, neg_one_smul, neg_neg, Function.comp_assoc, SmoothForm.coe_wedge,
      h1_coe]
    rfl
  have hwedge :
      (SmoothForm.wedge φ (ldrDeriv φ α)).1 x (v ∘ Fin.cast (Nat.add_comm 1 (k + 1))) =
        (SmoothForm.wedge φ (mextDerivₗ I k α)).1 x
          (v ∘ Fin.cast (show 1 + (k + 1) = k + 1 + 1 by omega)) := by
    rw [ldrDeriv_def, map_sub, Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
    have hφφα :
        (SmoothForm.wedge φ
          (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
            (Nat.add_comm 1 k) (SmoothForm.wedge φ α))).1 x
          (v ∘ Fin.cast (Nat.add_comm 1 (k + 1))) = 0 := by
      have hcast_wedge : ∀ (m n : ℕ) (hmn : m = n) (ψ : RoughForm I M ℝ m)
          (u : Fin (1 + n) → TangentSpace I x),
          RoughForm.wedge φ.1 (hmn ▸ ψ) x u =
            RoughForm.wedge φ.1 ψ x (u ∘ Fin.cast (congrArg (1 + ·) hmn)) := by
        intro m n hmn ψ u; subst hmn; rfl
      have hpsi_gen : ∀ (m n : ℕ) (hmn : m = n) (η : SmoothForm I M ℝ m),
          ((LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hmn η).1 :
            RoughForm I M ℝ n) = hmn ▸ (η.1 : RoughForm I M ℝ m) := by
        intro m n hmn η; subst hmn; rfl
      rw [SmoothForm.coe_wedge, hpsi_gen (1 + k) (k + 1) (Nat.add_comm 1 k) (SmoothForm.wedge φ α),
        SmoothForm.coe_wedge,
        hcast_wedge (1 + k) (k + 1) (Nat.add_comm 1 k) (RoughForm.wedge φ.1 α.1)]
      have hassoc := RoughForm.wedge_assoc φ.1 φ.1 α.1 x
        (v ∘ Fin.cast (show (1 + 1) + k = k + 1 + 1 by omega))
      rw [← SmoothForm.coe_wedge, wedge_self_one_eq_zero φ,
        Submodule.coe_zero, RoughForm.wedge_zero_left, Pi.zero_apply] at hassoc
      exact hassoc.symm
    rw [hφφα, sub_zero]
  rw [hd, hwedge, sub_self]

/-- A **locally conformally symplectic (LCS) manifold** `(M, Ω, φ)` consists of a smooth
nondegenerate two-form `Ω` and a closed Lee one-form `φ` satisfying `d_φ Ω = 0`. -/
def IsLCS (Ω : SmoothTwoForm I M) (φ : SmoothForm I M ℝ 1) : Prop :=
  Ω.IsNondegenerate ∧ φ.IsClosed ∧ ldrDeriv φ Ω = 0

/-- Defining unfolding of `IsLCS`. -/
theorem isLCS_def (Ω : SmoothTwoForm I M) (φ : SmoothForm I M ℝ 1) :
    IsLCS Ω φ ↔ Ω.IsNondegenerate ∧ φ.IsClosed ∧ ldrDeriv φ Ω = 0 :=
  Iff.rfl

/-- An LCS structure with vanishing Lee one-form (`φ = 0`) is equivalent to a symplectic
structure. -/
theorem isLCS_zero_iff_isSymplectic (Ω : SmoothTwoForm I M) :
    IsLCS Ω (0 : SmoothForm I M ℝ 1) ↔ Ω.IsSymplectic := by
  rw [isLCS_def, ldrDeriv_zero, ← SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
  exact ⟨fun ⟨hnd, _, hcl⟩ ↦ ⟨hcl, hnd⟩,
    fun h ↦ ⟨h.isNondegenerate, SmoothForm.isClosed_zero, h.isClosed⟩⟩

/-- A vector field `ξ` is an **LCS Hamiltonian vector field** of `H` with respect to `(Ω, φ)`
when it satisfies the locally conformal Hamilton equation `ι_ξ Ω = d_φ H`. -/
def IsLCSHamiltonianVectorField (Ω : SmoothTwoForm I M) (φ : SmoothForm I M ℝ 1)
    (H : C^∞⟮I, M; ℝ⟯) (ξ : (x : M) → TangentSpace I x) : Prop :=
  RoughForm.interior ξ Ω.1 = (ldrDeriv φ (SmoothForm.ofFunction H)).1

/-- Pointwise tangent-vector characterization of an LCS Hamiltonian vector field:
`Ω_x(ξ(x), v) = dH_x(v) - H(x) φ_x(v)` for all `x` and `v`. -/
theorem isLCSHamiltonianVectorField_iff (Ω : SmoothTwoForm I M) (φ : SmoothForm I M ℝ 1)
    (H : C^∞⟮I, M; ℝ⟯) (ξ : (x : M) → TangentSpace I x) :
    IsLCSHamiltonianVectorField Ω φ H ξ ↔
      ∀ x v, SmoothBundleForm.eval₂ Ω x (ξ x) v = mvfderiv I H x v - H x * φ.1 x ![v] := by
  constructor
  · intro h x v
    have hx := congrArg (fun η : RoughForm I M ℝ 1 ↦ η x ![v]) h
    simpa only [RoughForm.interior_apply, SmoothBundleForm.eval₂_apply,
      ldrDeriv_ofFunction_apply] using hx
  · intro h
    funext x
    ext u
    have hu : u = ![u 0] := (FinVec.etaExpand_eq u).symm
    rw [hu, RoughForm.interior_apply, ldrDeriv_ofFunction_apply, ← SmoothBundleForm.eval₂_apply]
    exact h x (u 0)

/-- When the Lee one-form vanishes (`φ = 0`), the LCS Hamilton equation reduces to the classical
Hamiltonian vector field equation `ι_ξ Ω = dH`. -/
theorem isLCSHamiltonianVectorField_zero_iff (Ω : SmoothTwoForm I M) (H : C^∞⟮I, M; ℝ⟯)
    (ξ : (x : M) → TangentSpace I x) :
    IsLCSHamiltonianVectorField Ω (0 : SmoothForm I M ℝ 1) H ξ ↔
      Ω.IsHamiltonianVectorField H ξ := by
  simp only [isLCSHamiltonianVectorField_iff, SmoothTwoForm.isHamiltonianVectorField_iff,
    Submodule.coe_zero, Pi.zero_apply]
  change (∀ x v, SmoothBundleForm.eval₂ Ω x (ξ x) v = mvfderiv I H x v - H x * 0) ↔ _
  simp only [mul_zero, sub_zero]

/-- Conformal energy balance along an LCS Hamiltonian vector field: `dH(ξ_H) = H φ(ξ_H)`. -/
theorem IsLCSHamiltonianVectorField.mvfderiv_apply_self {Ω : SmoothTwoForm I M}
    {φ : SmoothForm I M ℝ 1} {H : C^∞⟮I, M; ℝ⟯} {ξ : (x : M) → TangentSpace I x}
    (hξ : IsLCSHamiltonianVectorField Ω φ H ξ) (x : M) :
    mvfderiv I H x (ξ x) = H x * φ.1 x ![ξ x] := by
  have hx := (isLCSHamiltonianVectorField_iff Ω φ H ξ).mp hξ x (ξ x)
  rw [SmoothBundleForm.eval₂_self, eq_comm, sub_eq_zero] at hx
  exact hx

end ManifoldLCS

/-! ### Cotangent bundle LCS structure -/

section CotangentLCS

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (Q : Type*) [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

/-- The **Lee one-form** `φ := (π_Q)^* ϑ` on the cotangent bundle `T*Q`, obtained by pulling a
smooth one-form `ϑ` on `Q` back along the bundle projection `π_Q : T*Q → Q`. -/
def cotangentLeeForm (ϑ : SmoothForm I Q ℝ 1) :
    SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) ℝ 1 :=
  SmoothForm.mpullback (TotalSpace.proj : CotangentBundle I Q → Q)
    (Bundle.contMDiff_proj (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ)) ϑ

/-- Evaluation of the cotangent Lee one-form on a tangent vector to `T*Q`. -/
@[simp]
theorem cotangentLeeForm_apply (ϑ : SmoothForm I Q ℝ 1) (z : CotangentBundle I Q)
    (v : Fin 1 → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    (cotangentLeeForm I Q ϑ).1 z v =
      ϑ.1 z.proj (fun i ↦
        mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
          (TotalSpace.proj : CotangentBundle I Q → Q) z (v i)) := by
  rw [cotangentLeeForm, SmoothForm.coe_mpullback, TauCeti.mpullback_apply]

/-- Pulling back a closed one-form `ϑ` on `Q` yields a closed Lee one-form `φ = π_Q^* ϑ` on
`T*Q`. -/
theorem isClosed_cotangentLeeForm {ϑ : SmoothForm I Q ℝ 1} (hϑ : ϑ.IsClosed) :
    (cotangentLeeForm I Q ϑ).IsClosed := by
  rw [cotangentLeeForm]
  exact hϑ.mpullback (TotalSpace.proj : CotangentBundle I Q → Q)
    (Bundle.contMDiff_proj (fun x : Q ↦ TangentSpace I x →L[ℝ] ℝ))

/-- The cotangent Lee one-form `φ = π_Q^* ϑ` is **semi-basic**: it annihilates every vertical
tangent vector in `ker(dπ_Q)`. -/
theorem cotangentLeeForm_semibasic (ϑ : SmoothForm I Q ℝ 1) (z : CotangentBundle I Q)
    {v : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z}
    (hv : mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (TotalSpace.proj : CotangentBundle I Q → Q) z v = 0) :
    (cotangentLeeForm I Q ϑ).1 z ![v] = 0 := by
  rw [cotangentLeeForm_apply]
  have harg : (fun i : Fin 1 ↦
      mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I Q → Q) z (![v] i)) = 0 := by
    funext i
    fin_cases i
    exact hv
  rw [harg]
  exact (ϑ.1 z.proj).map_zero

/-- The **canonical cotangent LCS two-form** `Ω_φ := Ω_Q + φ ∧ Θ_Q` on `T*Q`, where `Ω_Q` is
the canonical symplectic form, `Θ_Q` is the Liouville one-form, and `φ = π_Q^* ϑ`. -/
def cotangentLCSForm (ϑ : SmoothForm I Q ℝ 1) :
    SmoothTwoForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I Q) :=
  CotangentBundle.symplecticForm I Q +
    SmoothForm.wedge (cotangentLeeForm I Q ϑ) (CotangentBundle.liouvilleForm I Q)

/-- Exactness in the Lichnerowicz–de Rham complex: `Ω_φ = -d_φ Θ_Q`. -/
theorem cotangentLCSForm_eq_neg_ldrDeriv (ϑ : SmoothForm I Q ℝ 1) :
    cotangentLCSForm I Q ϑ =
      -ldrDeriv (cotangentLeeForm I Q ϑ) (CotangentBundle.liouvilleForm I Q) := by
  rw [cotangentLCSForm, ldrDeriv_def, neg_sub, sub_eq_add_neg, add_comm,
    CotangentBundle.symplecticForm_eq_neg_mextDerivₗ]
  rfl

/-- Evaluation of `cotangentLCSForm I Q ϑ` on two tangent vectors at `z : T*Q`. -/
theorem eval₂_cotangentLCSForm (ϑ : SmoothForm I Q ℝ 1) (z : CotangentBundle I Q)
    (v w : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    SmoothBundleForm.eval₂ (cotangentLCSForm I Q ϑ) z v w =
      w.2 v.1 - v.2 w.1 +
        (ϑ.1 z.proj ![v.1] * z.2 w.1 - ϑ.1 z.proj ![w.1] * z.2 v.1) := by
  have hproj (u : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
      mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I Q → Q) z u = u.1 := by
    rw [Bundle.mfderiv_proj]
    rfl
  rw [cotangentLCSForm, SmoothBundleForm.eval₂_add, CotangentBundle.eval₂_symplecticForm,
    SmoothForm.eval₂_wedge_one_one, cotangentLeeForm_apply, cotangentLeeForm_apply,
    CotangentBundle.liouvilleForm_apply, CotangentBundle.liouvilleForm_apply]
  have hv : (fun i : Fin 1 ↦
      mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I Q → Q) z (![v] i)) = ![v.1] := by
    funext i; fin_cases i; exact hproj v
  have hw : (fun i : Fin 1 ↦
      mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I Q → Q) z (![w] i)) = ![w.1] := by
    funext i; fin_cases i; exact hproj w
  let v' : E × StrongDual ℝ E := v
  let w' : E × StrongDual ℝ E := w
  have hsymp : (fun u₁ u₂ : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z ↦
      strongDualCotangentSymplecticForm.toBilinForm u₁ u₂) v w = w.2 v.1 - v.2 w.1 :=
    strongDualCotangentSymplecticForm_apply (V := E) v' w'
  rw [hsymp, hv, hw, Matrix.cons_val_zero, Matrix.cons_val_zero, hproj v, hproj w]
  rfl

/-- The canonical cotangent LCS two-form `Ω_φ = Ω_Q + φ ∧ Θ_Q` is fiberwise nondegenerate on
`T*Q` for every smooth one-form `ϑ` on `Q` (without finite-dimensionality assumptions). -/
theorem isNondegenerate_cotangentLCSForm (ϑ : SmoothForm I Q ℝ 1) :
    (cotangentLCSForm I Q ϑ).IsNondegenerate := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro z v hv
  have hv1 : v.1 = 0 := by
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun β ↦ ?_
    have h0 : (ϑ.1 z.proj) ![0] = 0 := by
      have : (![(0 : TangentSpace I z.proj)] : Fin 1 → TangentSpace I z.proj) = 0 := by
        funext i; fin_cases i; rfl
      rw [this]
      exact (ϑ.1 z.proj).map_zero
    have hw := hv ((0 : TangentSpace I z.proj), (β : TangentSpace I z.proj →L[ℝ] ℝ))
    rw [eval₂_cotangentLCSForm I Q ϑ z v
      ((0 : TangentSpace I z.proj), (β : TangentSpace I z.proj →L[ℝ] ℝ))] at hw
    have hv2_zero : v.2 (0 : TangentSpace I z.proj) = 0 := (v.2).map_zero
    have hz2_zero : z.2 (0 : TangentSpace I z.proj) = 0 := (z.2).map_zero
    simpa only [h0, hv2_zero, hz2_zero, zero_mul, mul_zero,
      sub_self, add_zero, sub_zero] using hw
  have hv2 : v.2 = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    have h0 : (ϑ.1 z.proj) ![v.1] = 0 := by
      have : (![v.1] : Fin 1 → TangentSpace I z.proj) = 0 := by
        funext i; fin_cases i; exact hv1
      rw [this]
      exact (ϑ.1 z.proj).map_zero
    have hw := hv ((u : TangentSpace I z.proj), (0 : TangentSpace I z.proj →L[ℝ] ℝ))
    rw [eval₂_cotangentLCSForm I Q ϑ z v
      ((u : TangentSpace I z.proj), (0 : TangentSpace I z.proj →L[ℝ] ℝ))] at hw
    have hv1' : z.2 v.1 = 0 := by
      rw [hv1]
      exact (z.2).map_zero
    simp only [h0, hv1', zero_mul, mul_zero, sub_self, add_zero] at hw
    change (0 : ℝ) - v.2 u = 0 at hw
    exact (sub_eq_zero.mp hw).symm
  exact Prod.ext hv1 hv2

/-- **Cotangent bundle LCS theorem**: for any closed one-form `ϑ` on `Q`, the triple
`(T*Q, Ω_φ, φ)` with `φ = π_Q^* ϑ` and `Ω_φ = -d_φ Θ_Q = Ω_Q + φ ∧ Θ_Q` is an LCS manifold. -/
theorem isLCS_cotangentLCSForm {ϑ : SmoothForm I Q ℝ 1} (hϑ : ϑ.IsClosed) :
    IsLCS (cotangentLCSForm I Q ϑ) (cotangentLeeForm I Q ϑ) := by
  refine ⟨isNondegenerate_cotangentLCSForm I Q ϑ, isClosed_cotangentLeeForm I Q hϑ, ?_⟩
  rw [cotangentLCSForm_eq_neg_ldrDeriv, ldrDeriv_neg,
    ldrDeriv_ldrDeriv_eq_zero (isClosed_cotangentLeeForm I Q hϑ), neg_zero]

end CotangentLCS

/-! ### Local-to-global conformal gluing -/

section ConformalGluing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The smooth positive conformal factor `x ↦ exp(σ(x))` determined by a smooth function `σ`. -/
def expConformalFactor (σ : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ Real.exp (σ x), Real.contDiff_exp.comp_contMDiff σ.contMDiff⟩

omit [IsManifold I ∞ M] in
@[simp]
theorem expConformalFactor_apply (σ : C^∞⟮I, M; ℝ⟯) (x : M) :
    expConformalFactor σ x = Real.exp (σ x) :=
  rfl

/-- The exact Lee one-form `dσ` associated with a smooth conformal exponent `σ`. -/
def exactLeeForm (σ : C^∞⟮I, M; ℝ⟯) : SmoothForm I M ℝ 1 :=
  mextDerivₗ I 0 (SmoothForm.ofFunction σ)

@[simp]
theorem exactLeeForm_apply (σ : C^∞⟮I, M; ℝ⟯) (x : M) (v : TangentSpace I x) :
    (exactLeeForm σ).1 x ![v] = mvfderiv I σ x v := by
  rw [exactLeeForm, mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero]

/-- The conformally rescaled two-form `Ω|_α = e^{σ_α} Ω_α`. -/
def conformalRescaleTwoForm (σ : C^∞⟮I, M; ℝ⟯) (Ωα : SmoothTwoForm I M) :
    SmoothTwoForm I M :=
  SmoothForm.funSMulₗ (expConformalFactor σ) Ωα

theorem conformalRescaleTwoForm_eval₂ (σ : C^∞⟮I, M; ℝ⟯) (Ωα : SmoothTwoForm I M)
    (x : M) (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂ (conformalRescaleTwoForm σ Ωα) x v w =
      Real.exp (σ x) * SmoothBundleForm.eval₂ Ωα x v w := by
  simp only [conformalRescaleTwoForm, SmoothBundleForm.eval₂_apply, SmoothForm.coe_funSMulₗ,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, expConformalFactor_apply]

omit [IsManifold I ∞ M] in
theorem contMDiff_mul_real {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ f x * g x) := by
  intro x
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × ℝ ↦ p.1 * p.2) (f x, g x) := by
    rw [contMDiffAt_iff]
    refine ⟨(continuous_fst.mul continuous_snd).continuousAt, ?_⟩
    simpa [extChartAt_prod, extChartAt_model_space_eq_id] using
      (contDiff_fst.mul contDiff_snd).contDiffWithinAt
  exact h1.comp x (hf.contMDiffAt.prodMk hg.contMDiffAt)

/-- The conformally rescaled Hamiltonian function `H|_α = e^{σ_α} H_α`. -/
def conformalRescaleHam (σ Hα : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ Real.exp (σ x) * Hα x,
    contMDiff_mul_real (expConformalFactor σ).contMDiff Hα.contMDiff⟩

omit [IsManifold I ∞ M] in
@[simp]
theorem conformalRescaleHam_apply (σ Hα : C^∞⟮I, M; ℝ⟯) (x : M) :
    conformalRescaleHam σ Hα x = Real.exp (σ x) * Hα x :=
  rfl

/-- Chain rule for `mvfderiv` of `exp ∘ σ`. -/
private theorem mvfderiv_exp_comp (σ : C^∞⟮I, M; ℝ⟯) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ Real.exp (σ y)) x v = Real.exp (σ x) * mvfderiv I σ x v := by
  let _ := ‹IsManifold I ∞ M›
  have hexp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Real.exp (σ x)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp (σ x))) :=
    (Real.hasDerivAt_exp (σ x)).hasFDerivAt.hasMFDerivAt
  have hσ : HasMFDerivAt I 𝓘(ℝ, ℝ) σ x (mfderiv I 𝓘(ℝ, ℝ) σ x) :=
    (σ.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt
  have hcomp := (hexp.comp x hσ).mfderiv
  change mfderiv I 𝓘(ℝ, ℝ) (Real.exp ∘ σ) x v = _
  rw [hcomp]
  let df : ℝ := mfderiv I 𝓘(ℝ, ℝ) σ x v
  change (1 : ℝ →L[ℝ] ℝ) df • Real.exp (σ x) = Real.exp (σ x) * df
  simp [smul_eq_mul, mul_comm]

/-- Product rule for `mvfderiv` of `exp(σ) * H`. -/
private theorem mvfderiv_conformalRescaleHam (σ Hα : C^∞⟮I, M; ℝ⟯)
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (conformalRescaleHam σ Hα) x v =
      Real.exp (σ x) * mvfderiv I σ x v * Hα x +
        Real.exp (σ x) * mvfderiv I Hα x v := by
  have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ Real.exp (σ y)) x :=
    (expConformalFactor σ).contMDiff.mdifferentiable (by simp) x
  have hg : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 0]→L[ℝ] ℝ) y (RoughForm.ofFunction I Hα y)) x := by
    have h := (SmoothForm.ofFunction Hα).mdifferentiableAt x
    rwa [SmoothForm.coe_ofFunction] at h
  have hfun : RoughForm.ofFunction I (conformalRescaleHam σ Hα) =
      fun y ↦ Real.exp (σ y) • RoughForm.ofFunction I Hα y := by
    funext y; ext u
    simp only [RoughForm.ofFunction_apply, ContinuousAlternatingMap.smul_apply,
      conformalRescaleHam_apply, smul_eq_mul]
  have hsub (L : TangentSpace I x →L[ℝ] ℝ) :
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) L) ![v] = L v :=
    rfl
  rw [← hsub (mvfderiv I (conformalRescaleHam σ Hα) x),
    ← mextDeriv_ofFunction, hfun, mextDeriv_fun_smul hf hg ![v],
    RoughForm.wedge_apply, mextDeriv_ofFunction, mextDeriv_ofFunction]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (0 + 1 + 0)))]
  · simp only [RoughForm.ofFunction_apply, Function.comp_apply, Equiv.Perm.coe_one, id_eq,
      Equiv.Perm.sign_one, one_smul]
    have h0 : (fun i : Fin 1 ↦ ![v] (Fin.cast (show 0 + 1 + 0 = 0 + 1 by omega)
        (Fin.castAdd 0 i))) = ![v] := by
      funext i; fin_cases i; rfl
    rw [h0, hsub, hsub, mvfderiv_exp_comp]
    simp only [Nat.factorial_zero]
    norm_num
  · intro b _ hb
    exfalso; apply hb; ext i; omega
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exterior derivative of a conformally rescaled closed two-form:
`d(e^σ Ω_α) = dσ ∧ (e^σ Ω_α)`, so `d_{dσ}(e^σ Ω_α) = 0`. -/
theorem ldrDeriv_rescaled_symplectic_eq_zero (σ : C^∞⟮I, M; ℝ⟯) {Ωα : SmoothTwoForm I M}
    (hΩα : Ωα.IsClosed) :
    ldrDeriv (exactLeeForm σ) (conformalRescaleTwoForm σ Ωα) = 0 := by
  ext x v
  rw [ldrDeriv_apply, Submodule.coe_zero, Pi.zero_apply]
  change _ = (0 : ℝ)
  have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ Real.exp (σ y)) x :=
    (expConformalFactor σ).contMDiff.mdifferentiable (by simp) x
  have hΩmd : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (Ωα.1 y)) x :=
    Ωα.mdifferentiableAt x
  have hsmul : (conformalRescaleTwoForm σ Ωα).1 = fun y ↦ Real.exp (σ y) • Ωα.1 y := by
    ext y
    rw [conformalRescaleTwoForm, SmoothForm.coe_funSMulₗ]
    rfl
  rw [SmoothForm.isClosed_def] at hΩα
  rw [hsmul, mextDeriv_fun_smul hf hΩmd v, hΩα, Pi.zero_apply]
  change ((mextDeriv (RoughForm.ofFunction I fun y ↦ Real.exp (σ y))).wedge Ωα.1 x)
        (v ∘ Fin.cast (show 0 + 1 + 2 = 2 + 1 by omega)) +
      Real.exp (σ x) * (0 : ℝ) -
      ((exactLeeForm σ).wedge (conformalRescaleTwoForm σ Ωα)).1 x
        (v ∘ Fin.cast (Nat.add_comm 1 2)) = 0
  rw [mul_zero, add_zero, SmoothForm.coe_wedge, RoughForm.wedge_apply, RoughForm.wedge_apply]
  simp only [smul_eq_mul, Function.comp_apply]
  refine sub_eq_zero.mpr (congrArg (((↑(Nat.factorial 1) * ↑(Nat.factorial 2))⁻¹ : ℝ) * ·) ?_)
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have h1 : mextDeriv (RoughForm.ofFunction I fun y ↦ Real.exp (σ y)) x
      (fun i ↦ v (Fin.cast (show 0 + 1 + 2 = 2 + 1 by omega) (τ (Fin.castAdd 2 i)))) =
      Real.exp (σ x) * (exactLeeForm σ).1 x
        (fun i ↦ v (Fin.cast (Nat.add_comm 1 2) (τ (Fin.castAdd 2 i)))) := by
    have hidx : (fun i : Fin 1 ↦
        v (Fin.cast (show 0 + 1 + 2 = 2 + 1 by omega) (τ (Fin.castAdd 2 i)))) =
        ![v (Fin.cast (Nat.add_comm 1 2) (τ (Fin.castAdd 2 0)))] := by
      funext i; fin_cases i; rfl
    rw [hidx, mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      mvfderiv_exp_comp, exactLeeForm_apply, Matrix.cons_val_zero]
  have h2 : (fun j : Fin 2 ↦
        v (Fin.cast (show 0 + 1 + 2 = 2 + 1 by omega) (τ (Fin.natAdd (0 + 1) j)))) =
      (fun j : Fin 2 ↦ v (Fin.cast (Nat.add_comm 1 2) (τ (Fin.natAdd 1 j)))) := by
    funext j; congr 1
  rw [h1, h2, conformalRescaleTwoForm, SmoothForm.coe_funSMulₗ]
  dsimp only
  rw [ContinuousAlternatingMap.smul_apply, expConformalFactor_apply, smul_eq_mul]
  congr 1
  ring

/-- Local conformal rescaling preserves fiberwise nondegeneracy. -/
theorem isNondegenerate_conformalRescaleTwoForm (σ : C^∞⟮I, M; ℝ⟯) (Ωα : SmoothTwoForm I M) :
    (conformalRescaleTwoForm σ Ωα).IsNondegenerate ↔ Ωα.IsNondegenerate := by
  simp only [SmoothTwoForm.isNondegenerate_iff_separatingLeft, conformalRescaleTwoForm_eval₂,
    mul_eq_zero, Real.exp_ne_zero, false_or]

/-- A locally symplectic two-form `Ω_α` rescaled by `e^σ` defines an LCS structure with Lee
one-form `dσ`. -/
theorem isLCS_conformalRescaleTwoForm (σ : C^∞⟮I, M; ℝ⟯) {Ωα : SmoothTwoForm I M}
    (hΩα : Ωα.IsSymplectic) :
    IsLCS (conformalRescaleTwoForm σ Ωα) (exactLeeForm σ) :=
  ⟨(isNondegenerate_conformalRescaleTwoForm σ Ωα).mpr hΩα.isNondegenerate,
    SmoothForm.isClosed_mextDerivₗ _,
    ldrDeriv_rescaled_symplectic_eq_zero σ hΩα.isClosed⟩

/-- **Local-to-global Hamiltonian gluing**: a vector field `X_α` is a local symplectic
Hamiltonian vector field for `(Ω_α, H_α)` if and only if it is an LCS Hamiltonian vector field
for `(e^σ Ω_α, dσ, e^σ H_α)`. -/
theorem isLCSHamiltonianVectorField_rescaled (σ Hα : C^∞⟮I, M; ℝ⟯)
    (Ωα : SmoothTwoForm I M) (Xα : (x : M) → TangentSpace I x) :
    IsLCSHamiltonianVectorField (conformalRescaleTwoForm σ Ωα) (exactLeeForm σ)
        (conformalRescaleHam σ Hα) Xα ↔
      Ωα.IsHamiltonianVectorField Hα Xα := by
  rw [isLCSHamiltonianVectorField_iff, SmoothTwoForm.isHamiltonianVectorField_iff]
  refine forall₂_congr fun x v ↦ ?_
  rw [conformalRescaleTwoForm_eval₂, mvfderiv_conformalRescaleHam,
    conformalRescaleHam_apply, exactLeeForm_apply]
  have hcancel :
      Real.exp (σ x) * mvfderiv I σ x v * Hα x + Real.exp (σ x) * mvfderiv I Hα x v -
        Real.exp (σ x) * Hα x * mvfderiv I σ x v =
      Real.exp (σ x) * mvfderiv I Hα x v := by
    ring
  rw [hcancel]
  exact mul_right_inj' (Real.exp_ne_zero (σ x))

/-- Global gluing over an open cover: if `(M, Ω, φ, H, ξ)` restricts on every open chart `U_α`
of a cover to conformally rescaled symplectic data `(e^{σ_α} Ω_α, dσ_α, e^{σ_α} H_α, X_α)`
satisfying `ι_{X_α} Ω_α = dH_α`, then `ξ` is a global LCS Hamiltonian vector field for
`(Ω, φ, H)`. -/
theorem isLCSHamiltonianVectorField_of_openCover {ι : Type*} (U : ι → Set M)
    (hU : ∀ α, IsOpen (U α)) (hcover : ∀ x : M, ∃ α : ι, x ∈ U α)
    (Ω : SmoothTwoForm I M) (φ : SmoothForm I M ℝ 1) (H : C^∞⟮I, M; ℝ⟯)
    (ξ : (x : M) → TangentSpace I x)
    (σ : ι → C^∞⟮I, M; ℝ⟯) (Ωα : ι → SmoothTwoForm I M) (Hα : ι → C^∞⟮I, M; ℝ⟯)
    (Xα : ι → (x : M) → TangentSpace I x)
    (hΩ : ∀ α, ∀ x ∈ U α, Ω.1 x = (conformalRescaleTwoForm (σ α) (Ωα α)).1 x)
    (hφ : ∀ α, ∀ x ∈ U α, φ.1 x = (exactLeeForm (σ α)).1 x)
    (hH : ∀ α, ∀ x ∈ U α, H x = conformalRescaleHam (σ α) (Hα α) x)
    (hX : ∀ α, ∀ x ∈ U α, ξ x = Xα α x)
    (hlocal : ∀ α, ∀ x ∈ U α, ∀ v,
      SmoothBundleForm.eval₂ (Ωα α) x (Xα α x) v = mvfderiv I (Hα α) x v) :
    IsLCSHamiltonianVectorField Ω φ H ξ := by
  rw [isLCSHamiltonianVectorField_iff]
  intro x v
  obtain ⟨α, hx⟩ := hcover x
  have heqH : (H : M → ℝ) =ᶠ[𝓝 x] conformalRescaleHam (σ α) (Hα α) :=
    Filter.eventually_of_mem ((hU α).mem_nhds hx) (hH α)
  have h1 : SmoothBundleForm.eval₂ Ω x (ξ x) v =
      SmoothBundleForm.eval₂ (conformalRescaleTwoForm (σ α) (Ωα α)) x (Xα α x) v := by
    simp only [SmoothBundleForm.eval₂_apply, hΩ α x hx, hX α x hx]
  have h2 : mvfderiv I H x v - H x * φ.1 x ![v] =
      mvfderiv I (conformalRescaleHam (σ α) (Hα α)) x v -
        conformalRescaleHam (σ α) (Hα α) x * (exactLeeForm (σ α)).1 x ![v] := by
    have hφ' := congrArg (fun η : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ ↦ η ![v]) (hφ α x hx)
    rw [heqH.mvfderiv_eq, hH α x hx, hφ']
  rw [h1, h2]
  have hloc_pt : SmoothBundleForm.eval₂ (conformalRescaleTwoForm (σ α) (Ωα α)) x (Xα α x) v =
      mvfderiv I (conformalRescaleHam (σ α) (Hα α)) x v -
        conformalRescaleHam (σ α) (Hα α) x * (exactLeeForm (σ α)).1 x ![v] := by
    rw [conformalRescaleTwoForm_eval₂, mvfderiv_conformalRescaleHam,
      conformalRescaleHam_apply, exactLeeForm_apply]
    have hcancel :
        Real.exp (σ α x) * mvfderiv I (σ α) x v * Hα α x +
          Real.exp (σ α x) * mvfderiv I (Hα α) x v -
          Real.exp (σ α x) * Hα α x * mvfderiv I (σ α) x v =
        Real.exp (σ α x) * mvfderiv I (Hα α) x v := by
      ring
    rw [hcancel, hlocal α x hx v]
  exact hloc_pt

end ConformalGluing

/-! ### Darboux coordinate realization and Proposition 2.1 -/

section DarbouxCoordinates

/-- Darboux coordinate space `ℝ^r × ℝ^r` with coordinates `(q^i, p_i)`. -/
abbrev DarbouxSpace (r : ℕ) : Type :=
  (Fin r → ℝ) × (Fin r → ℝ)

/-- Canonical tangent vector at `z : DarbouxSpace r` corresponding to `v : DarbouxSpace r`. -/
abbrev darbouxTangent {r : ℕ} (z v : DarbouxSpace r) :
    TangentSpace 𝓘(ℝ, DarbouxSpace r) z :=
  (NormedSpace.fromTangentSpace z).symm v

/-- Partial derivative `φ_i(q) := ∂σ/∂q^i` of a smooth base conformal exponent `σ(q)`. -/
def coordLeeCoeff {r : ℕ} (σ : (Fin r → ℝ) → ℝ) (q : Fin r → ℝ) (i : Fin r) : ℝ :=
  fderiv ℝ σ q (Pi.single i 1)

/-- Conformal twist coefficients `A_{ij} := φ_i p_j - φ_j p_i`. -/
def conformalTwistCoeff {r : ℕ} (σ : (Fin r → ℝ) → ℝ) (q p : Fin r → ℝ) (i j : Fin r) : ℝ :=
  coordLeeCoeff σ q i * p j - coordLeeCoeff σ q j * p i

/-- Skew-symmetry `A_{ji} = -A_{ij}` of the conformal twist coefficients. -/
theorem conformalTwistCoeff_swap {r : ℕ} (σ : (Fin r → ℝ) → ℝ) (q p : Fin r → ℝ) (i j : Fin r) :
    conformalTwistCoeff σ q p j i = -conformalTwistCoeff σ q p i j := by
  simp only [conformalTwistCoeff]
  ring

/-- The coordinate Lee one-form `φ = ∑_i φ_i(q) dq^i` on `ℝ^r × ℝ^r`. -/
def coordLeeForm {r : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin r → ℝ), Fin r → ℝ; ℝ⟯) :
    SmoothForm 𝓘(ℝ, DarbouxSpace r) (DarbouxSpace r) ℝ 1 :=
  SmoothForm.mpullback (I := 𝓘(ℝ, DarbouxSpace r)) (I' := 𝓘(ℝ, Fin r → ℝ))
    (Prod.fst : DarbouxSpace r → (Fin r → ℝ))
    (by
      change ContMDiff 𝓘(ℝ, DarbouxSpace r) 𝓘(ℝ, Fin r → ℝ) ∞
        ⇑(ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ))
      exact (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ)).contDiff.contMDiff)
    (exactLeeForm σ)

/-- Defining unfolding of `coordLeeForm`. -/
theorem coordLeeForm_def {r : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin r → ℝ), Fin r → ℝ; ℝ⟯) :
    coordLeeForm σ =
      SmoothForm.mpullback (I := 𝓘(ℝ, DarbouxSpace r)) (I' := 𝓘(ℝ, Fin r → ℝ))
        (Prod.fst : DarbouxSpace r → (Fin r → ℝ))
        (by
          change ContMDiff 𝓘(ℝ, DarbouxSpace r) 𝓘(ℝ, Fin r → ℝ) ∞
            ⇑(ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ))
          exact (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ)).contDiff.contMDiff)
        (exactLeeForm σ) :=
  rfl

@[simp]
theorem coordLeeForm_apply {r : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin r → ℝ), Fin r → ℝ; ℝ⟯)
    (z v : DarbouxSpace r) :
    (coordLeeForm σ).1 z ![darbouxTangent z v] =
      ∑ i : Fin r, coordLeeCoeff σ z.1 i * v.1 i := by
  rw [coordLeeForm_def,
    SmoothForm.coe_mpullback (I := 𝓘(ℝ, DarbouxSpace r)) (I' := 𝓘(ℝ, Fin r → ℝ)),
    TauCeti.mpullback_apply]
  have hfst : mfderiv 𝓘(ℝ, DarbouxSpace r) 𝓘(ℝ, Fin r → ℝ) Prod.fst z
      (darbouxTangent z v) = v.1 := by
    rw [← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]
    have htan : (darbouxTangent z v : DarbouxSpace r) = v :=
      NormedSpace.fromTangentSpace_symm_apply z v
    rw [htan]
    change fderiv ℝ (⇑(ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ))) z v = v.1
    rw [ContinuousLinearMap.fderiv]
    rfl
  let v1 : TangentSpace 𝓘(ℝ, Fin r → ℝ) z.1 := v.1
  have harg : (fun i : Fin 1 ↦
      mfderiv 𝓘(ℝ, DarbouxSpace r) 𝓘(ℝ, Fin r → ℝ) Prod.fst z (![darbouxTangent z v] i)) =
      ![v1] := by
    funext i; fin_cases i; exact hfst
  rw [harg, exactLeeForm_apply, TauCeti.mvfderiv_eq_fderiv_apply]
  have hv1 : (v.1 : Fin r → ℝ) = ∑ i : Fin r, v.1 i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  have hcast : ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := Fin r → ℝ) z.1).symm v1 : Fin r → ℝ) =
      v.1 := rfl
  change (fderiv ℝ (⇑σ) z.1)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := Fin r → ℝ) z.1).symm v1) = _
  rw [hcast]
  conv_lhs => rw [hv1, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, coordLeeCoeff]

/-- The linear Liouville one-form `Θ_Q = ∑_i p_i dq^i` on `ℝ^r × ℝ^r`, packaged as a continuous
linear map of `(q, p)`. -/
def coordLiouvilleCLM (r : ℕ) :
    DarbouxSpace r →L[ℝ] (DarbouxSpace r [⋀^Fin 1]→L[ℝ] ℝ) :=
  (LinearIsometryEquiv.toContinuousLinearEquiv <|
    ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
      (E := DarbouxSpace r) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap.comp <|
    ∑ i : Fin r,
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin r → ℝ))).smulRight
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ)))

/-- The `i`-th momentum coordinate function `p_i` on `ℝ^r × ℝ^r`. -/
def coordP (r : ℕ) (i : Fin r) : C^∞⟮𝓘(ℝ, DarbouxSpace r), DarbouxSpace r; ℝ⟯ :=
  ⟨⇑((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin r → ℝ))),
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin r → ℝ))).contDiff.contMDiff⟩

/-- The `i`-th configuration coordinate function `q^i` on `ℝ^r × ℝ^r`. -/
def coordQ (r : ℕ) (i : Fin r) : C^∞⟮𝓘(ℝ, DarbouxSpace r), DarbouxSpace r; ℝ⟯ :=
  ⟨⇑((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ))),
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ))).contDiff.contMDiff⟩

/-- The canonical Liouville one-form `Θ_Q = ∑_i p_i dq^i` in Darboux coordinates `(q^i, p_i)`. -/
def coordLiouvilleForm (r : ℕ) :
    SmoothForm 𝓘(ℝ, DarbouxSpace r) (DarbouxSpace r) ℝ 1 :=
  ∑ i : Fin r, SmoothForm.funSMulₗ (coordP r i) (exactLeeForm (coordQ r i))

/-- Defining unfolding of `coordLiouvilleForm`. -/
theorem coordLiouvilleForm_def (r : ℕ) :
    coordLiouvilleForm r =
      ∑ i : Fin r, SmoothForm.funSMulₗ (coordP r i) (exactLeeForm (coordQ r i)) :=
  rfl

@[simp]
theorem coordLiouvilleForm_apply (r : ℕ) (z v : DarbouxSpace r) :
    (coordLiouvilleForm r).1 z ![darbouxTangent z v] = ∑ i : Fin r, z.2 i * v.1 i := by
  have htan : (darbouxTangent z v : DarbouxSpace r) = v := rfl
  rw [coordLiouvilleForm_def, Submodule.coe_sum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SmoothForm.coe_funSMulₗ]
  dsimp only
  rw [ContinuousAlternatingMap.smul_apply,
    exactLeeForm_apply, TauCeti.mvfderiv_eq_fderiv_apply, smul_eq_mul, htan]
  change z.2 i *
    (fderiv ℝ (⇑((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ)))) z v) = z.2 i * v.1 i
  rw [ContinuousLinearMap.fderiv]
  rfl

private theorem coordLiouvilleForm_coe (r : ℕ) :
    ((coordLiouvilleForm r).1 :
      RoughForm 𝓘(ℝ, DarbouxSpace r) (DarbouxSpace r) ℝ 1) = ⇑(coordLiouvilleCLM r) := by
  ext z v
  let v0 : DarbouxSpace r := v 0
  have hv : v = ![darbouxTangent z v0] := by
    funext i; fin_cases i; rfl
  have hval_lhs : (coordLiouvilleForm r).1 z v = ∑ i : Fin r, z.2 i * v0.1 i := by
    rw [hv]; exact coordLiouvilleForm_apply r z v0
  rw [hval_lhs]
  have hv' : (v : Fin 1 → DarbouxSpace r) = ![v0] := by
    funext i; fin_cases i; rfl
  change ∑ i : Fin r, z.2 i * v0.1 i = coordLiouvilleCLM r z (v : Fin 1 → DarbouxSpace r)
  rw [hv']
  simp [coordLiouvilleCLM]

/-- The canonical symplectic two-form `Ω_Q = -dΘ_Q = ∑_i dq^i ∧ dp_i` in Darboux coordinates. -/
def coordSymplecticForm (r : ℕ) :
    SmoothTwoForm 𝓘(ℝ, DarbouxSpace r) (DarbouxSpace r) :=
  -mextDerivₗ 𝓘(ℝ, DarbouxSpace r) 1 (coordLiouvilleForm r)

theorem eval₂_coordSymplecticForm (r : ℕ) (z v w : DarbouxSpace r) :
    SmoothBundleForm.eval₂ (coordSymplecticForm r) z
      (darbouxTangent z v) (darbouxTangent z w) =
      ∑ i : Fin r, (v.1 i * w.2 i - w.1 i * v.2 i) := by
  have hval : (coordSymplecticForm r).1 z ![darbouxTangent z v, darbouxTangent z w] =
      ∑ i : Fin r, (v.1 i * w.2 i - w.1 i * v.2 i) := by
    have hchart : RoughForm.inChartAt
        ((coordLiouvilleForm r).1 : RoughForm 𝓘(ℝ, DarbouxSpace r) (DarbouxSpace r) ℝ 1) z =
        ⇑(coordLiouvilleCLM r) := by
      rw [coordLiouvilleForm_coe]; exact RoughForm.inChartAt_modelSpace (⇑(coordLiouvilleCLM r)) z
    rw [coordSymplecticForm, Submodule.coe_neg, Pi.neg_apply,
      ContinuousAlternatingMap.neg_apply, mextDerivₗ_apply, mextDeriv_def,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe,
      Set.range_id, extDerivWithin_univ, hchart]
    change -(extDeriv (⇑(coordLiouvilleCLM r)) z ![v, w] : ℝ) =
      ∑ i : Fin r, (v.1 i * w.2 i - w.1 i * v.2 i)
    rw [extDeriv_apply (coordLiouvilleCLM r).differentiableAt, Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul]
    have hfderiv (u : DarbouxSpace r) :
        fderiv ℝ (fun y : DarbouxSpace r ↦ coordLiouvilleCLM r y ![u]) z =
          ∑ i : Fin r, u.1 i •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).comp
              (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin r → ℝ))) := by
      have hlin : (fun y : DarbouxSpace r ↦ coordLiouvilleCLM r y ![u]) =
          ⇑(∑ i : Fin r, u.1 i •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i).comp
              (ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin r → ℝ)))) := by
        funext y
        have happly : coordLiouvilleCLM r y ![u] = ∑ i : Fin r, y.2 i * u.1 i := by
          rw [← coordLiouvilleForm_coe]; exact coordLiouvilleForm_apply r y u
        simp only [happly, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change y.2 i * u.1 i = u.1 i * y.2 i
        ring
      rw [hlin, ContinuousLinearMap.fderiv]
    have hrem0 : Fin.removeNth (0 : Fin 2) ![v, w] = ![w] := by
      funext i; fin_cases i; rfl
    have hrem1 : Fin.removeNth (1 : Fin 2) ![v, w] = ![v] := by
      funext i; fin_cases i; rfl
    rw [hrem0, hrem1, hfderiv w, hfderiv v]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    conv_lhs => rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change -(w.1 i * v.2 i + -(v.1 i * w.2 i)) = v.1 i * w.2 i - w.1 i * v.2 i
    ring
  rw [SmoothBundleForm.eval₂_apply]
  exact hval

/-- The **coordinate LCS two-form** `Ω_φ = -d_φ Θ_Q = Ω_Q + φ ∧ Θ_Q` on `ℝ^r × ℝ^r`. -/
def coordLCSForm {r : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin r → ℝ), Fin r → ℝ; ℝ⟯) :
    SmoothTwoForm 𝓘(ℝ, DarbouxSpace r) (DarbouxSpace r) :=
  -ldrDeriv (coordLeeForm σ) (coordLiouvilleForm r)

/-- The **conformal twist two-form** `½ A_{ij} dq^i ∧ dq^j = φ ∧ Θ_Q`. -/
def conformalTwistForm {r : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin r → ℝ), Fin r → ℝ; ℝ⟯) :
    SmoothTwoForm 𝓘(ℝ, DarbouxSpace r) (DarbouxSpace r) :=
  SmoothForm.wedge (coordLeeForm σ) (coordLiouvilleForm r)

/-- Evaluation of the conformal twist two-form `½ A_{ij} dq^i ∧ dq^j` on tangent vectors
`v = (δq₁, δp₁)` and `w = (δq₂, δp₂)`. -/
theorem eval₂_conformalTwistForm {r : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin r → ℝ), Fin r → ℝ; ℝ⟯)
    (z v w : DarbouxSpace r) :
    SmoothBundleForm.eval₂ (conformalTwistForm σ) z
      (darbouxTangent z v) (darbouxTangent z w) =
      2⁻¹ * ∑ i : Fin r, ∑ j : Fin r,
        conformalTwistCoeff σ z.1 z.2 i j * (v.1 i * w.1 j - w.1 i * v.1 j) := by
  rw [conformalTwistForm, SmoothForm.eval₂_wedge_one_one, coordLeeForm_apply,
    coordLeeForm_apply, coordLiouvilleForm_apply, coordLiouvilleForm_apply]
  simp only [conformalTwistCoeff, Finset.sum_mul, Finset.mul_sum]
  have h1 : ∑ i : Fin r, ∑ j : Fin r,
      (coordLeeCoeff σ z.1 i * z.2 j - coordLeeCoeff σ z.1 j * z.2 i) * (v.1 i * w.1 j) =
      ∑ i : Fin r, (∑ j : Fin r, coordLeeCoeff σ z.1 i * v.1 i * (z.2 j * w.1 j) -
        ∑ j : Fin r, coordLeeCoeff σ z.1 j * w.1 j * (z.2 i * v.1 i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 : ∑ i : Fin r, ∑ j : Fin r,
      (coordLeeCoeff σ z.1 i * z.2 j - coordLeeCoeff σ z.1 j * z.2 i) * (w.1 i * v.1 j) =
      ∑ i : Fin r, (∑ j : Fin r, coordLeeCoeff σ z.1 i * w.1 i * (z.2 j * v.1 j) -
        ∑ j : Fin r, coordLeeCoeff σ z.1 j * v.1 j * (z.2 i * w.1 i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, h2]
  simp_rw [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin r)))
    (f := fun i j ↦ coordLeeCoeff σ z.1 j * w.1 j * (z.2 i * v.1 i))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin r)))
    (f := fun i j ↦ coordLeeCoeff σ z.1 j * v.1 j * (z.2 i * w.1 i))]
  ring

/-- **Coordinate decomposition of `Ω_φ`**:
`Ω_φ|_α = dq^i ∧ dp_i + ½ A_{ij} dq^i ∧ dq^j`. -/
theorem coordLCSForm_eq_symplectic_add_twist {r : ℕ}
    (σ : C^∞⟮𝓘(ℝ, Fin r → ℝ), Fin r → ℝ; ℝ⟯) :
    coordLCSForm σ = coordSymplecticForm r + conformalTwistForm σ := by
  ext z v
  rw [coordLCSForm, ldrDeriv_def, Submodule.coe_neg, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, Submodule.coe_sub, Pi.sub_apply,
    ContinuousAlternatingMap.sub_apply, Submodule.coe_add, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, coordSymplecticForm, Submodule.coe_neg,
    Pi.neg_apply, ContinuousAlternatingMap.neg_apply, conformalTwistForm, SmoothForm.cast_apply]
  have hv : v ∘ Fin.cast (Nat.add_comm 1 1) = v := rfl
  rw [hv]
  ring

/-- Base-pulled-back exponential factor `exp(-σ(q))` on `ℝ^r × ℝ^r`. -/
def coordNegExpFactor {r : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin r → ℝ), Fin r → ℝ; ℝ⟯) :
    C^∞⟮𝓘(ℝ, DarbouxSpace r), DarbouxSpace r; ℝ⟯ :=
  ⟨fun z ↦ Real.exp (-σ z.1),
    (Real.contDiff_exp.comp_contMDiff σ.contMDiff.neg).comp
      (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ)).contDiff.contMDiff⟩

/-- The local Liouville one-form `Θ_α = r_i dq^i = e^{-σ(q)} p_i dq^i`. -/
def coordLocalLiouvilleForm {r : ℕ} (σ : C^∞⟮𝓘(ℝ, Fin r → ℝ), Fin r → ℝ; ℝ⟯) :
    SmoothForm 𝓘(ℝ, DarbouxSpace r) (DarbouxSpace r) ℝ 1 :=
  SmoothForm.funSMulₗ (coordNegExpFactor σ) (coordLiouvilleForm r)

/-- **Local symplectic form in Darboux coordinates `(q^i, p_i)`**:
`Ω_α = -dΘ_α = e^{-σ(q)} (dq^i ∧ dp_i + ½ A_{ij} dq^i ∧ dq^j)`. -/
theorem coordLocalSymplecticForm_eq {r : ℕ}
    (σ : C^∞⟮𝓘(ℝ, Fin r → ℝ), Fin r → ℝ; ℝ⟯) :
    -mextDerivₗ 𝓘(ℝ, DarbouxSpace r) 1 (coordLocalLiouvilleForm σ) =
      SmoothForm.funSMulₗ (coordNegExpFactor σ)
        (coordSymplecticForm r + conformalTwistForm σ) := by
  ext z v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv]
  have hf : MDifferentiableAt 𝓘(ℝ, DarbouxSpace r) 𝓘(ℝ, ℝ)
      (fun y : DarbouxSpace r ↦ Real.exp (-σ y.1)) z :=
    (coordNegExpFactor σ).contMDiff.mdifferentiable (by simp) z
  have hΘ : MDifferentiableAt 𝓘(ℝ, DarbouxSpace r)
      (𝓘(ℝ, DarbouxSpace r).prod 𝓘(ℝ, DarbouxSpace r [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (DarbouxSpace r [⋀^Fin 1]→L[ℝ] ℝ) y ((coordLiouvilleForm r).1 y)) z :=
    (coordLiouvilleForm r).mdifferentiableAt z
  rw [Submodule.coe_neg, Pi.neg_apply, ContinuousAlternatingMap.neg_apply, mextDerivₗ_apply]
  have hsmul : (coordLocalLiouvilleForm σ).1 =
      fun y : DarbouxSpace r ↦ Real.exp (-σ y.1) • (coordLiouvilleForm r).1 y := by
    rw [coordLocalLiouvilleForm, SmoothForm.coe_funSMulₗ]
    rfl
  rw [hsmul, mextDeriv_fun_smul_apply hf hΘ (v 0) (v 1)]
  have hderiv (u : DarbouxSpace r) :
      mvfderiv 𝓘(ℝ, DarbouxSpace r) (fun y : DarbouxSpace r ↦ Real.exp (-σ y.1)) z
        (darbouxTangent z u) =
        -Real.exp (-σ z.1) * (coordLeeForm σ).1 z ![darbouxTangent z u] := by
    have hσdiff : DifferentiableAt ℝ σ z.1 :=
      mdifferentiableAt_iff_differentiableAt.mp (σ.contMDiff.mdifferentiable (by simp) z.1)
    have hσ1 : HasFDerivAt (fun y : DarbouxSpace r ↦ σ y.1)
        ((fderiv ℝ σ z.1).comp (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ))) z :=
      hσdiff.hasFDerivAt.comp z
        (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ)).hasFDerivAt
    have hneg : HasFDerivAt (fun y : DarbouxSpace r ↦ -σ y.1)
        (-((fderiv ℝ σ z.1).comp (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ)))) z :=
      hσ1.neg
    have hexp := (Real.hasDerivAt_exp (-σ z.1)).hasFDerivAt.comp z hneg
    rw [TauCeti.mvfderiv_eq_fderiv_apply]
    have hfderiv_eq : fderiv ℝ (fun y : DarbouxSpace r ↦ Real.exp (-σ y.1)) z =
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp (-σ z.1))).comp
          (-((fderiv ℝ σ z.1).comp (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ)))) :=
      hexp.fderiv
    rw [hfderiv_eq]
    have heval :
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp (-σ z.1))).comp
          (-((fderiv ℝ σ z.1).comp (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ))))) u =
        -Real.exp (-σ z.1) * fderiv ℝ σ z.1 u.1 := by
      simp [mul_comm]
    change
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp (-σ z.1))).comp
        (-((fderiv ℝ σ z.1).comp (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin r → ℝ))))) u =
      -Real.exp (-σ z.1) * (coordLeeForm σ).1 z ![darbouxTangent z u]
    rw [heval, coordLeeForm_apply]
    have hu1 : u.1 = ∑ i : Fin r, u.1 i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hu1]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, coordLeeCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hv0 : v 0 = darbouxTangent z (v 0) := rfl
  have hv1 : v 1 = darbouxTangent z (v 1) := rfl
  rw [hv0, hv1, hderiv (v 0), hderiv (v 1)]
  have hsymp : -mextDeriv (coordLiouvilleForm r).1 z
      ![darbouxTangent z (v 0), darbouxTangent z (v 1)] =
      (coordSymplecticForm r).1 z ![darbouxTangent z (v 0), darbouxTangent z (v 1)] := by
    rw [coordSymplecticForm, Submodule.coe_neg, Pi.neg_apply,
      ContinuousAlternatingMap.neg_apply, mextDerivₗ_apply]
  have htwist : (coordLeeForm σ).1 z ![darbouxTangent z (v 0)] *
      (coordLiouvilleForm r).1 z ![darbouxTangent z (v 1)] -
      (coordLeeForm σ).1 z ![darbouxTangent z (v 1)] *
      (coordLiouvilleForm r).1 z ![darbouxTangent z (v 0)] =
      (conformalTwistForm σ).1 z ![darbouxTangent z (v 0), darbouxTangent z (v 1)] := by
    rw [conformalTwistForm, SmoothForm.wedge_apply_one_one]
  rw [SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    ← hsymp, ← htwist]
  change
    -(-Real.exp (-σ z.1) * (coordLeeForm σ).1 z ![darbouxTangent z (v 0)] *
        (coordLiouvilleForm r).1 z ![darbouxTangent z (v 1)] -
      -Real.exp (-σ z.1) * (coordLeeForm σ).1 z ![darbouxTangent z (v 1)] *
        (coordLiouvilleForm r).1 z ![darbouxTangent z (v 0)] +
      Real.exp (-σ z.1) * mextDeriv (coordLiouvilleForm r).1 z
        ![darbouxTangent z (v 0), darbouxTangent z (v 1)]) =
    Real.exp (-σ z.1) *
      (-mextDeriv (coordLiouvilleForm r).1 z ![darbouxTangent z (v 0), darbouxTangent z (v 1)] +
        ((coordLeeForm σ).1 z ![darbouxTangent z (v 0)] *
            (coordLiouvilleForm r).1 z ![darbouxTangent z (v 1)] -
          (coordLeeForm σ).1 z ![darbouxTangent z (v 1)] *
            (coordLiouvilleForm r).1 z ![darbouxTangent z (v 0)]))
  ring

/-- **Proposition 2.1 (Darboux-coordinate LCS Hamilton equations)**:
In Darboux coordinates `(q^i, p_i)` on `ℝ^r × ℝ^r`, a tangent vector `(dq, dp)` at `(q, p)`
satisfies the LCS Hamilton equation `ι_{(dq, dp)} Ω_φ = d_φ H` if and only if
`dq^i = ∂H/∂p_i` and `dp_i = -∂H/∂q^i - ∑_j A_{ij} ∂H/∂p_j + H φ_i`. -/
theorem lcsHamiltonEquations_iff {r : ℕ}
    (σ : C^∞⟮𝓘(ℝ, Fin r → ℝ), Fin r → ℝ; ℝ⟯)
    (H : C^∞⟮𝓘(ℝ, DarbouxSpace r), DarbouxSpace r; ℝ⟯)
    (q p dq dp : Fin r → ℝ) :
    (∀ w : DarbouxSpace r,
      SmoothBundleForm.eval₂ (coordLCSForm σ) (q, p)
        (darbouxTangent (q, p) (dq, dp)) (darbouxTangent (q, p) w) =
        mvfderiv 𝓘(ℝ, DarbouxSpace r) H (q, p) (darbouxTangent (q, p) w) -
          H (q, p) * (coordLeeForm σ).1 (q, p) ![darbouxTangent (q, p) w]) ↔
      (∀ i : Fin r, dq i = fderiv ℝ H (q, p) ((0, Pi.single i 1) : DarbouxSpace r)) ∧
      (∀ i : Fin r, dp i =
        -fderiv ℝ H (q, p) ((Pi.single i 1, 0) : DarbouxSpace r) -
          ∑ j : Fin r, conformalTwistCoeff σ q p i j *
            fderiv ℝ H (q, p) ((0, Pi.single j 1) : DarbouxSpace r) +
          H (q, p) * coordLeeCoeff σ q i) := by
  have hlhs (w : DarbouxSpace r) :
      SmoothBundleForm.eval₂ (coordLCSForm σ) (q, p)
        (darbouxTangent (q, p) (dq, dp)) (darbouxTangent (q, p) w) =
        ∑ i : Fin r, dq i * w.2 i +
          ∑ i : Fin r, (-dp i - ∑ j : Fin r, conformalTwistCoeff σ q p i j * dq j) * w.1 i := by
    rw [coordLCSForm_eq_symplectic_add_twist, SmoothBundleForm.eval₂_add,
      eval₂_coordSymplecticForm, eval₂_conformalTwistForm]
    have hswap : ∑ i : Fin r, ∑ j : Fin r,
        conformalTwistCoeff σ q p i j * (dq i * w.1 j) =
      ∑ i : Fin r, ∑ j : Fin r,
        -(conformalTwistCoeff σ q p i j * (w.1 i * dq j)) := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin r)))
        (t := (Finset.univ : Finset (Fin r)))]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [conformalTwistCoeff_swap σ q p j i]
      ring
    have htwist_sum :
        2⁻¹ * ∑ i : Fin r, ∑ j : Fin r,
          conformalTwistCoeff σ q p i j * (dq i * w.1 j - w.1 i * dq j) =
        ∑ i : Fin r, (-∑ j : Fin r, conformalTwistCoeff σ q p i j * dq j) * w.1 i := by
      have hinner : ∑ i : Fin r, ∑ j : Fin r,
          conformalTwistCoeff σ q p i j * (dq i * w.1 j - w.1 i * dq j) =
        2 * ∑ i : Fin r, (-∑ j : Fin r, conformalTwistCoeff σ q p i j * dq j) * w.1 i := by
        calc
          ∑ i : Fin r, ∑ j : Fin r,
              conformalTwistCoeff σ q p i j * (dq i * w.1 j - w.1 i * dq j) =
            ∑ i : Fin r, ∑ j : Fin r,
              (conformalTwistCoeff σ q p i j * (dq i * w.1 j) -
                conformalTwistCoeff σ q p i j * (w.1 i * dq j)) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ i : Fin r, ∑ j : Fin r, conformalTwistCoeff σ q p i j * (dq i * w.1 j)) -
                (∑ i : Fin r, ∑ j : Fin r, conformalTwistCoeff σ q p i j * (w.1 i * dq j)) := by
              simp only [Finset.sum_sub_distrib]
          _ = (∑ i : Fin r, ∑ j : Fin r, -(conformalTwistCoeff σ q p i j * (w.1 i * dq j))) -
                (∑ i : Fin r, ∑ j : Fin r, conformalTwistCoeff σ q p i j * (w.1 i * dq j)) := by
              rw [hswap]
          _ = ∑ i : Fin r, ∑ j : Fin r,
                (-2 * (conformalTwistCoeff σ q p i j * (w.1 i * dq j))) := by
              simp only [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 2 * ∑ i : Fin r, (-∑ j : Fin r, conformalTwistCoeff σ q p i j * dq j) * w.1 i := by
              simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, mul_neg]
              simp_rw [Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hinner]
      ring
    rw [htwist_sum]
    calc
      ∑ i : Fin r, (dq i * w.2 i - w.1 i * dp i) +
          ∑ i : Fin r, (-∑ j : Fin r, conformalTwistCoeff σ q p i j * dq j) * w.1 i =
        ∑ i : Fin r, ((dq i * w.2 i - w.1 i * dp i) +
          (-∑ j : Fin r, conformalTwistCoeff σ q p i j * dq j) * w.1 i) := by
          rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin r, (dq i * w.2 i +
            (-dp i - ∑ j : Fin r, conformalTwistCoeff σ q p i j * dq j) * w.1 i) := by
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin r, dq i * w.2 i +
            ∑ i : Fin r, (-dp i - ∑ j : Fin r, conformalTwistCoeff σ q p i j * dq j) * w.1 i := by
          rw [Finset.sum_add_distrib]
  have hrhs (w : DarbouxSpace r) :
      mvfderiv 𝓘(ℝ, DarbouxSpace r) H (q, p) (darbouxTangent (q, p) w) -
          H (q, p) * (coordLeeForm σ).1 (q, p) ![darbouxTangent (q, p) w] =
        ∑ i : Fin r, fderiv ℝ H (q, p) ((0, Pi.single i 1) : DarbouxSpace r) * w.2 i +
          ∑ i : Fin r,
            (fderiv ℝ H (q, p) ((Pi.single i 1, 0) : DarbouxSpace r) -
              H (q, p) * coordLeeCoeff σ q i) * w.1 i := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply, coordLeeForm_apply]
    have hcast : (darbouxTangent (q, p) w : DarbouxSpace r) = w := rfl
    have hw : w = ∑ i : Fin r, w.1 i • ((Pi.single i 1, 0) : DarbouxSpace r) +
        ∑ i : Fin r, w.2 i • ((0, Pi.single i 1) : DarbouxSpace r) := by
      ext j
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hcast]
    conv_lhs => enter [1, 2]; rw [hw]
    rw [map_add, map_sum, map_sum, Finset.mul_sum]
    simp only [map_smul, smul_eq_mul]
    rw [add_comm, add_sub_assoc, ← Finset.sum_sub_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  constructor
  · intro heq
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h0 := heq ((0, Pi.single i 1) : DarbouxSpace r)
      rw [hlhs, hrhs] at h0
      simpa [Pi.single_apply] using h0
    · have hq : ∀ j : Fin r, dq j = fderiv ℝ H (q, p) ((0, Pi.single j 1) : DarbouxSpace r) := by
        intro j
        have hj := heq ((0, Pi.single j 1) : DarbouxSpace r)
        rw [hlhs, hrhs] at hj
        simpa [Pi.single_apply] using hj
      have h0 := heq ((Pi.single i 1, 0) : DarbouxSpace r)
      rw [hlhs, hrhs] at h0
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at h0
      simp only [hq] at h0
      linarith
  · rintro ⟨hq, hp⟩ w
    rw [hlhs, hrhs]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ ↦ by rw [hq i]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : -dp i - ∑ j : Fin r, conformalTwistCoeff σ q p i j * dq j =
          fderiv ℝ H (q, p) ((Pi.single i 1, 0) : DarbouxSpace r) -
            H (q, p) * coordLeeCoeff σ q i := by
        simp only [hp i, hq]
        ring
      rw [hterm]

/-- **Time-parametrized Proposition 2.1**: along a differentiable curve `t ↦ (q(t), p(t))` with
velocities `(dq/dt, dp/dt)`, the LCS Hamilton equation at `t` holds if and only if
`dq^i/dt = ∂H/∂p_i` and `dp_i/dt = -∂H/∂q^i - ∑_j A_{ij} ∂H/∂p_j + H φ_i`. -/
theorem lcsHamiltonEquations_curve_iff {r : ℕ}
    (σ : C^∞⟮𝓘(ℝ, Fin r → ℝ), Fin r → ℝ; ℝ⟯)
    (H : C^∞⟮𝓘(ℝ, DarbouxSpace r), DarbouxSpace r; ℝ⟯)
    {q p : ℝ → Fin r → ℝ} {dq dp : Fin r → ℝ} {t : ℝ}
    (hq : HasDerivAt q dq t) (hp : HasDerivAt p dp t) :
    (∀ w : DarbouxSpace r,
      SmoothBundleForm.eval₂ (coordLCSForm σ) (q t, p t)
        (darbouxTangent (q t, p t) (deriv (fun s ↦ (q s, p s)) t))
        (darbouxTangent (q t, p t) w) =
        mvfderiv 𝓘(ℝ, DarbouxSpace r) H (q t, p t) (darbouxTangent (q t, p t) w) -
          H (q t, p t) * (coordLeeForm σ).1 (q t, p t) ![darbouxTangent (q t, p t) w]) ↔
      (∀ i : Fin r, dq i = fderiv ℝ H (q t, p t) ((0, Pi.single i 1) : DarbouxSpace r)) ∧
      (∀ i : Fin r, dp i =
        -fderiv ℝ H (q t, p t) ((Pi.single i 1, 0) : DarbouxSpace r) -
          ∑ j : Fin r, conformalTwistCoeff σ (q t) (p t) i j *
            fderiv ℝ H (q t, p t) ((0, Pi.single j 1) : DarbouxSpace r) +
          H (q t, p t) * coordLeeCoeff σ (q t) i) := by
  have hderiv : deriv (fun s ↦ (q s, p s)) t = (dq, dp) := HasDerivAt.deriv (hq.prodMk hp)
  rw [hderiv]
  exact lcsHamiltonEquations_iff σ H (q t) (p t) dq dp

end DarbouxCoordinates

end Papers.arxiv_2411_17300

end
