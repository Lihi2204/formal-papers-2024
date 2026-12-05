module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon vom Dahl, Christian Kanzow, "An
   Inexact Regularized Proximal Newton Method without Line Search", arXiv:2404.02635,
   https://arxiv.org/abs/2404.02635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import PaperLib.Optimization.VariationalAnalysis.ProximalStepSize
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Composite Problem Setup, Stationarity Conditions, and Proximal Residual

Core definitions and Section 1–2 preliminaries for composite optimization problems of the form
$\min_{x \in \mathbb{R}^n} F(x) := \psi(Ax - b) + \varphi(x)$, following vom Dahl–Kanzow
(`arXiv:2404.02635`).

## Main declarations

- `CompositeProblem`: matrix-vector composite problem `(A, b, ψ, φ)` over `EuclideanSpace ℝ`.
- `AssumptionGeneral`: standing regularity, convexity, continuity on `dom φ`, and lower
  boundedness assumptions.
- `CompositeProblem.gradF_eq_transpose_mulVec_gradPsi`,
  `CompositeProblem.hessFMat_eq_transpose_mul_hessPsiMat_mul`: chain rule for gradient and
  Hessian of `f(x) = ψ(Ax - b)`.
- `CompositeProblem.IsStationary`, `CompositeProblem.IsStronglyStationary`,
  `CompositeProblem.stationarySet`, `CompositeProblem.stronglyStationarySet`, closedness, and
  `CompositeProblem.isStationary_of_isLocalMin`.
- `CompositeProblem.prox`, `CompositeProblem.proxRes`, `eq_prox_iff_mem_subdifferential`,
  `isStationary_iff_prox_eq_self`, `isStationary_iff_proxRes_eq_zero`, and Taylor formulas.

## Source correspondence

Compiled source `RegProxNewton_PP.tex` (`arXiv:2404.02635`):
- Problem `\eqref{problem}`, `Assumption 1`:
  `CompositeProblem`, `AssumptionGeneral`.
- `\eqref{eq_grad_hess_f}`: `gradF_eq_transpose_mulVec_gradPsi`,
  `hessFMat_eq_transpose_mul_hessPsiMat_mul`.
- `Definition 1` and immediate remark: `IsStationary`,
  `IsStronglyStationary`, `stationarySet`, `stronglyStationarySet`, `isClosed_stationarySet`,
  `isClosed_stronglyStationarySet`, `isStationary_of_isLocalMin`.
- `\eqref{eq_prox_subdiff}`, `\eqref{eq_stat_point_char}`, `\eqref{Eq:Residual-function}`:
  `eq_prox_iff_mem_subdifferential`, `isStationary_iff_prox_eq_self`,
  `isStationary_iff_proxRes_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02635

section ProblemDefinitions

/-- A composite optimization problem `min_{x ∈ ℝⁿ} ψ(A x - b) + φ(x)` with matrix
`A : Matrix (Fin m) (Fin n) ℝ`, shift `b : EuclideanSpace ℝ (Fin m)`, smooth outer potential
`ψ`, and convex nonsmooth regularizer `φ`. -/
@[ext]
structure CompositeProblem (m n : ℕ) where
  /-- Linear operator `A ∈ ℝ^{m × n}`. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Target offset vector `b ∈ ℝ^m`. -/
  b : EuclideanSpace ℝ (Fin m)
  /-- Outer potential `ψ : ℝ^m → ℝ ∪ {±∞}`. -/
  ψ : EuclideanSpace ℝ (Fin m) → EReal
  /-- Nonsmooth convex regularizer `φ : ℝ^n → ℝ ∪ {±∞}`. -/
  φ : EuclideanSpace ℝ (Fin n) → EReal

namespace CompositeProblem

variable {m n : ℕ} (P : CompositeProblem m n)

/-- Affine map `x ↦ A x - b` in Euclidean space. -/
noncomputable def affineMap (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  P.A.toEuclideanLin x - P.b

lemma affineMap_def (x : EuclideanSpace ℝ (Fin n)) :
    P.affineMap x = P.A.toEuclideanLin x - P.b := rfl

/-- Smooth composite term `f(x) = ψ(A x - b)` as an extended-real function. -/
noncomputable def f (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  P.ψ (P.affineMap x)

lemma f_def (x : EuclideanSpace ℝ (Fin n)) : P.f x = P.ψ (P.affineMap x) := rfl

/-- Composite objective `F(x) = ψ(A x - b) + φ(x)`. -/
noncomputable def obj (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  P.f x + P.φ x

lemma obj_def (x : EuclideanSpace ℝ (Fin n)) : P.obj x = P.f x + P.φ x := rfl

/-- Effective domain `dom φ = {x | φ(x) < ∞}`. -/
def domPhi : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | P.φ x < ⊤}

lemma domPhi_def : P.domPhi = {x | P.φ x < ⊤} := rfl

@[simp, grind =]
lemma mem_domPhi_iff {x : EuclideanSpace ℝ (Fin n)} : x ∈ P.domPhi ↔ P.φ x < ⊤ := Iff.rfl

/-- Real representative of `ψ` (`toReal`). -/
noncomputable def psiReal (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (P.ψ y).toReal

lemma psiReal_def (y : EuclideanSpace ℝ (Fin m)) : P.psiReal y = (P.ψ y).toReal := rfl

/-- Real representative of `f(x) = ψ(A x - b)`. -/
noncomputable def fReal (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.psiReal (P.affineMap x)

lemma fReal_def (x : EuclideanSpace ℝ (Fin n)) :
    P.fReal x = P.psiReal (P.affineMap x) := rfl

/-- Gradient `∇ψ(y)` of the real representative of `ψ`. -/
noncomputable def gradPsi (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  gradient P.psiReal y

lemma gradPsi_def (y : EuclideanSpace ℝ (Fin m)) : P.gradPsi y = gradient P.psiReal y := rfl

/-- Hessian matrix `∇²ψ(y)` represented in the standard basis of `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def hessPsiMat (y : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm (Optimization.gradHessian P.psiReal y)

lemma hessPsiMat_def (y : EuclideanSpace ℝ (Fin m)) :
    P.hessPsiMat y =
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm
        (Optimization.gradHessian P.psiReal y) := rfl

/-- Gradient `∇f(x)` of `x ↦ (ψ(Ax - b)).toReal`. -/
noncomputable def gradF (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient P.fReal x

lemma gradF_def (x : EuclideanSpace ℝ (Fin n)) : P.gradF x = gradient P.fReal x := rfl

/-- Hessian matrix `∇²f(x)` represented in the standard basis of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hessFMat (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (Optimization.gradHessian P.fReal x)

lemma hessFMat_def (x : EuclideanSpace ℝ (Fin n)) :
    P.hessFMat x =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
        (Optimization.gradHessian P.fReal x) := rfl

/-- Proximal operator `prox_φ(x)` with unit parameter `τ = 1`. -/
noncomputable def prox (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  VariationalAnalysis.proximalOp P.φ 1 x

lemma prox_def (x : EuclideanSpace ℝ (Fin n)) :
    P.prox x = VariationalAnalysis.proximalOp P.φ 1 x := rfl

/-- Prox-gradient residual `r(x) = x - prox_φ(x - ∇f(x))`. -/
noncomputable def proxRes (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - P.prox (x - P.gradF x)

lemma proxRes_def (x : EuclideanSpace ℝ (Fin n)) :
    P.proxRes x = x - P.prox (x - P.gradF x) := rfl

/-- Stationary point predicate: `x ∈ dom φ` and `-∇f(x) ∈ ∂φ(x)`. -/
def IsStationary (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ P.domPhi ∧ -P.gradF x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.φ x

lemma isStationary_def (x : EuclideanSpace ℝ (Fin n)) :
    P.IsStationary x = (x ∈ P.domPhi ∧
      -P.gradF x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.φ x) := rfl

@[simp, grind =]
lemma isStationary_iff {x : EuclideanSpace ℝ (Fin n)} :
    P.IsStationary x ↔ x ∈ P.domPhi ∧
      -P.gradF x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.φ x := Iff.rfl

/-- Strongly stationary point predicate: `x` is stationary and `∇²ψ(Ax - b) ⪰ 0`. -/
def IsStronglyStationary (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsStationary x ∧ (P.hessPsiMat (P.affineMap x)).PosSemidef

lemma isStronglyStationary_def (x : EuclideanSpace ℝ (Fin n)) :
    P.IsStronglyStationary x =
      (P.IsStationary x ∧ (P.hessPsiMat (P.affineMap x)).PosSemidef) := rfl

@[simp, grind =]
lemma isStronglyStationary_iff {x : EuclideanSpace ℝ (Fin n)} :
    P.IsStronglyStationary x ↔
      P.IsStationary x ∧ (P.hessPsiMat (P.affineMap x)).PosSemidef := Iff.rfl

/-- Set `S*` of all stationary points. -/
def stationarySet : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | P.IsStationary x}

lemma stationarySet_def : P.stationarySet = {x | P.IsStationary x} := rfl

@[simp, grind =]
lemma mem_stationarySet_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.stationarySet ↔ P.IsStationary x := Iff.rfl

/-- Set `X*` of all strongly stationary points. -/
def stronglyStationarySet : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | P.IsStronglyStationary x}

lemma stronglyStationarySet_def : P.stronglyStationarySet = {x | P.IsStronglyStationary x} := rfl

@[simp, grind =]
lemma mem_stronglyStationarySet_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.stronglyStationarySet ↔ P.IsStronglyStationary x := Iff.rfl

end CompositeProblem

/-- Standing composite optimization assumptions: proper lsc potentials `ψ, φ`, twice
continuously differentiable `ψ` on an open set containing `A(Ω) - b` (`Ω ⊇ dom φ` closed),
convexity and domain continuity of `φ`, and lower boundedness of `F`. -/
structure AssumptionGeneral {m n : ℕ} (P : CompositeProblem m n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop where
  /-- `ψ` is proper. -/
  psi_proper : VariationalAnalysis.IsProperPotential P.ψ
  /-- `ψ` is lower semicontinuous. -/
  psi_lsc : LowerSemicontinuous P.ψ
  /-- `φ` is proper. -/
  phi_proper : VariationalAnalysis.IsProperPotential P.φ
  /-- `φ` is lower semicontinuous. -/
  phi_lsc : LowerSemicontinuous P.φ
  /-- `Ω` is closed. -/
  omega_closed : IsClosed Ω
  /-- `dom φ ⊆ Ω`. -/
  domPhi_subset_omega : P.domPhi ⊆ Ω
  /-- `ψ` is finite and `C²` on an open neighborhood `U` of `A(Ω) - b`. -/
  exists_open_contDiff : ∃ U : Set (EuclideanSpace ℝ (Fin m)),
    IsOpen U ∧ (∀ x ∈ Ω, P.affineMap x ∈ U) ∧
    (∀ y ∈ U, P.ψ y ≠ ⊥ ∧ P.ψ y ≠ ⊤) ∧ ContDiffOn ℝ 2 P.psiReal U
  /-- `φ` has convex real epigraph. -/
  phi_convex : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | P.φ p.1 ≤ p.2}
  /-- `φ` is continuous relative to `dom φ`. -/
  phi_continuousOn : ContinuousOn P.φ P.domPhi
  /-- `F` is bounded below on `ℝ^n`. -/
  bddBelow_obj : ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), (M : EReal) ≤ P.obj x

end ProblemDefinitions

section ChainRuleAndCalculus

variable {m n : ℕ} {P : CompositeProblem m n} {Ω : Set (EuclideanSpace ℝ (Fin n))}

lemma CompositeProblem.mem_domPhi_iff_ne_top
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ P.domPhi ↔ P.φ x ≠ ⊤ := by
  rw [P.mem_domPhi_iff, lt_top_iff_ne_top]

lemma CompositeProblem.convex_domPhi (hAss : AssumptionGeneral P Ω) :
    Convex ℝ P.domPhi := by
  have h := TauCeti.convex_setOf_ne_top hAss.phi_convex
  convert h using 1
  ext x
  exact P.mem_domPhi_iff_ne_top

lemma CompositeProblem.phi_continuousOn_toReal (hAss : AssumptionGeneral P Ω) :
    ContinuousOn (fun x ↦ (P.φ x).toReal) P.domPhi := by
  have hsub : Set.MapsTo P.φ P.domPhi ({⊥, ⊤}ᶜ : Set EReal) := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hAss.phi_proper.ne_bot x, P.mem_domPhi_iff_ne_top.mp hx⟩
  exact EReal.continuousOn_toReal.comp hAss.phi_continuousOn hsub

lemma CompositeProblem.continuous_affineMap : Continuous P.affineMap := by
  have hlin : Continuous (Matrix.toEuclideanLin P.A :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :=
    LinearMap.continuous_of_finiteDimensional _
  exact hlin.sub continuous_const

private lemma inner_transpose_mulVec (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪Aᵀ.toEuclideanLin u, v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma toEuclideanCLM_transpose_mul_mul (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Aᵀ * M * A) =
      (Matrix.toEuclideanLin Aᵀ).toContinuousLinearMap ∘L
        Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M ∘L
          (Matrix.toEuclideanLin A).toContinuousLinearMap := by
  ext v i
  change ((Aᵀ * M * A).toEuclideanLin v) i =
    (Aᵀ.toEuclideanLin (M.toEuclideanLin (A.toEuclideanLin v))) i
  have hvec : (Aᵀ * M * A) *ᵥ v.ofLp = Aᵀ *ᵥ (M *ᵥ (A *ᵥ v.ofLp)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact congr_fun hvec i

/-- Open neighborhood `V` of `Ω` where `f` is finite and `C²`. -/
theorem AssumptionGeneral.exists_open_contDiff_f (hAss : AssumptionGeneral P Ω) :
    ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ Ω ⊆ V ∧
      (∀ x ∈ V, P.f x = (P.fReal x : EReal)) ∧ ContDiffOn ℝ 2 P.fReal V := by
  obtain ⟨U, hU_open, hΩ_U, hU_fin, hU_c2⟩ := hAss.exists_open_contDiff
  refine ⟨P.affineMap ⁻¹' U, hU_open.preimage P.continuous_affineMap, fun x hx ↦ hΩ_U x hx,
    fun x hx ↦ ?_, ?_⟩
  · rw [P.f_def, P.fReal_def, P.psiReal_def]
    exact (EReal.coe_toReal (hU_fin _ hx).2 (hU_fin _ hx).1).symm
  · set Aclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      (Matrix.toEuclideanLin P.A).toContinuousLinearMap
    have haff : ContDiff ℝ 2 P.affineMap :=
      (Aclm.contDiff).sub contDiff_const
    exact hU_c2.comp haff.contDiffOn fun x hx ↦ hx

lemma CompositeProblem.f_eq_coe_of_mem_omega (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : P.f x = (P.fReal x : EReal) := by
  obtain ⟨V, _, hΩV, hVf, _⟩ := hAss.exists_open_contDiff_f
  exact hVf x (hΩV hx)

lemma CompositeProblem.obj_eq_coe_of_mem_domPhi (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.domPhi) :
    P.obj x = ((P.fReal x + (P.φ x).toReal : ℝ) : EReal) := by
  conv_lhs =>
    rw [P.obj_def, P.f_eq_coe_of_mem_omega hAss (hAss.domPhi_subset_omega hx),
      ← EReal.coe_toReal (P.mem_domPhi_iff_ne_top.mp hx) (hAss.phi_proper.ne_bot x),
      ← EReal.coe_add]

lemma CompositeProblem.obj_ne_bot (hAss : AssumptionGeneral P Ω)
    (x : EuclideanSpace ℝ (Fin n)) : P.obj x ≠ ⊥ := by
  rw [P.obj_def]
  exact EReal.add_ne_bot_iff.mpr ⟨hAss.psi_proper.ne_bot _, hAss.phi_proper.ne_bot x⟩

lemma CompositeProblem.obj_ne_top_iff_mem_domPhi (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} : P.obj x ≠ ⊤ ↔ x ∈ P.domPhi := by
  rw [P.obj_def, P.mem_domPhi_iff_ne_top]
  constructor
  · intro h hxtop
    apply h
    rw [hxtop]
    exact EReal.add_top_of_ne_bot (hAss.psi_proper.ne_bot _)
  · intro hx
    have hxΩ : x ∈ Ω := hAss.domPhi_subset_omega (P.mem_domPhi_iff_ne_top.mpr hx)
    rw [P.f_eq_coe_of_mem_omega hAss hxΩ]
    exact EReal.add_ne_top (EReal.coe_ne_top _) hx

lemma CompositeProblem.toReal_obj_of_mem_domPhi (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.domPhi) :
    (P.obj x).toReal = P.fReal x + (P.φ x).toReal := by
  rw [P.obj_eq_coe_of_mem_domPhi hAss hx, EReal.toReal_coe]

lemma CompositeProblem.continuousOn_obj_toReal (hAss : AssumptionGeneral P Ω) :
    ContinuousOn (fun x ↦ (P.obj x).toReal) P.domPhi := by
  obtain ⟨V, _, hΩV, _, hVc2⟩ := hAss.exists_open_contDiff_f
  have hf_cont : ContinuousOn P.fReal P.domPhi :=
    hVc2.continuousOn.mono (hAss.domPhi_subset_omega.trans hΩV)
  have hsum : ContinuousOn (fun x ↦ P.fReal x + (P.φ x).toReal) P.domPhi :=
    hf_cont.add (P.phi_continuousOn_toReal hAss)
  exact hsum.congr fun x hx ↦ P.toReal_obj_of_mem_domPhi hAss hx

lemma CompositeProblem.contDiffAt_fReal (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : ContDiffAt ℝ 2 P.fReal x := by
  obtain ⟨V, hVopen, hΩV, _, hVc2⟩ := hAss.exists_open_contDiff_f
  exact hVc2.contDiffAt (hVopen.mem_nhds (hΩV hx))

private lemma hasFDerivAt_affineMap (P : CompositeProblem m n)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt P.affineMap (Matrix.toEuclideanLin P.A).toContinuousLinearMap x := by
  set Aclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin P.A).toContinuousLinearMap
  have h : HasFDerivAt (fun z ↦ Aclm z - P.b) Aclm x := by
    convert Aclm.hasFDerivAt.sub_const P.b
  exact h

private lemma hasFDerivAt_fReal_at_mem_omega (hAss : AssumptionGeneral P Ω)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Ω) :
    HasFDerivAt P.fReal
      (innerSL ℝ (P.Aᵀ.toEuclideanLin (P.gradPsi (P.affineMap z)))) z := by
  obtain ⟨U, hUopen, hΩU, _, hUc2⟩ := hAss.exists_open_contDiff
  have hψ_cd : ContDiffAt ℝ 2 P.psiReal (P.affineMap z) :=
    hUc2.contDiffAt (hUopen.mem_nhds (hΩU z hz))
  have hψ_diff : DifferentiableAt ℝ P.psiReal (P.affineMap z) :=
    hψ_cd.differentiableAt (by simp)
  have hψ_grad : HasFDerivAt P.psiReal (innerSL ℝ (P.gradPsi (P.affineMap z))) (P.affineMap z) :=
    hasGradientAt_iff_hasFDerivAt.mp hψ_diff.hasGradientAt
  set Aclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin P.A).toContinuousLinearMap
  have hcomp : HasFDerivAt P.fReal
      ((innerSL ℝ (P.gradPsi (P.affineMap z))).comp Aclm) z :=
    hψ_grad.comp z (hasFDerivAt_affineMap P z)
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  change ⟪P.gradPsi (P.affineMap z), P.A.toEuclideanLin v⟫_ℝ = _
  exact inner_transpose_mulVec P.A (P.gradPsi (P.affineMap z)) v

/-- Chain rule for `∇f(x)` on `Ω`: `∇f(x) = Aᵀ ∇ψ(A x - b)`. -/
theorem CompositeProblem.gradF_eq_transpose_mulVec_gradPsi (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    P.gradF x = P.Aᵀ.toEuclideanLin (P.gradPsi (P.affineMap x)) :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_fReal_at_mem_omega hAss hx)).gradient

/-- Chain rule for `∇²f(x)` on `Ω`: `∇²f(x) = Aᵀ ∇²ψ(A x - b) A`. -/
theorem CompositeProblem.hessFMat_eq_transpose_mul_hessPsiMat_mul (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    P.hessFMat x = P.Aᵀ * P.hessPsiMat (P.affineMap x) * P.A := by
  obtain ⟨U, hUopen, hΩU, _, hUc2⟩ := hAss.exists_open_contDiff
  set V : Set (EuclideanSpace ℝ (Fin n)) := P.affineMap ⁻¹' U
  have hVopen : IsOpen V := hUopen.preimage P.continuous_affineMap
  have hxV : x ∈ V := hΩU x hx
  have hgradPsi_diff : DifferentiableAt ℝ P.gradPsi (P.affineMap x) := by
    change DifferentiableAt ℝ (gradient P.psiReal) (P.affineMap x)
    rw [Optimization.differentiableAt_gradient_iff_differentiableAt_fderiv]
    have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ P.psiReal) (P.affineMap x) :=
      ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hUopen).mp hUc2).2.2.contDiffAt
        (hUopen.mem_nhds (hΩU x hx))
    exact hfd_cd.differentiableAt one_ne_zero
  set Aclm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin P.A).toContinuousLinearMap
  set ATclm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin P.Aᵀ).toContinuousLinearMap
  have hψ_fderiv : HasFDerivAt P.gradPsi (Optimization.gradHessian P.psiReal (P.affineMap x))
      (P.affineMap x) :=
    Optimization.hasFDerivAt_gradHessian hgradPsi_diff
  have hcomp_deriv : HasFDerivAt (fun z ↦ ATclm (P.gradPsi (P.affineMap z)))
      (ATclm ∘L Optimization.gradHessian P.psiReal (P.affineMap x) ∘L Aclm) x :=
    ATclm.hasFDerivAt.comp x (hψ_fderiv.comp x (hasFDerivAt_affineMap P x))
  have heq_on_V : P.gradF =ᶠ[𝓝 x] (fun z ↦ ATclm (P.gradPsi (P.affineMap z))) := by
    filter_upwards [hVopen.mem_nhds hxV] with z hz
    have hψz := (hUc2.contDiffAt (hUopen.mem_nhds hz)).differentiableAt (by simp)
    have hψg := hasGradientAt_iff_hasFDerivAt.mp hψz.hasGradientAt
    have hfz : HasFDerivAt P.fReal
        (innerSL ℝ (P.Aᵀ.toEuclideanLin (P.gradPsi (P.affineMap z)))) z := by
      refine (hψg.comp z (hasFDerivAt_affineMap P z)).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      change ⟪P.gradPsi (P.affineMap z), P.A.toEuclideanLin v⟫_ℝ = _
      exact inner_transpose_mulVec P.A (P.gradPsi (P.affineMap z)) v
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfz).gradient
  have hf_hess : Optimization.gradHessian P.fReal x =
      ATclm ∘L Optimization.gradHessian P.psiReal (P.affineMap x) ∘L Aclm := by
    rw [Optimization.gradHessian_def]
    exact (heq_on_V.hasFDerivAt_iff.mpr hcomp_deriv).fderiv
  rw [P.hessFMat_def, hf_hess]
  refine EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) ?_
  calc Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
          (ATclm ∘L Optimization.gradHessian P.psiReal (P.affineMap x) ∘L Aclm))
      = ATclm ∘L Optimization.gradHessian P.psiReal (P.affineMap x) ∘L Aclm :=
        Matrix.toEuclideanCLM.apply_symm_apply _
    _ = ATclm ∘L Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
          (P.hessPsiMat (P.affineMap x)) ∘L Aclm := by
        rw [P.hessPsiMat_def, Matrix.toEuclideanCLM.apply_symm_apply]
    _ = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          (P.Aᵀ * P.hessPsiMat (P.affineMap x) * P.A) :=
        (toEuclideanCLM_transpose_mul_mul P.A _).symm

lemma CompositeProblem.isSymm_hessPsiMat_of_mem_omega (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (P.hessPsiMat (P.affineMap x)).IsSymm := by
  obtain ⟨U, hUopen, hΩU, _, hUc2⟩ := hAss.exists_open_contDiff
  have hsym := Optimization.isSymmetric_gradHessian
    (hUc2.contDiffAt (hUopen.mem_nhds (hΩU x hx))) le_rfl
  rw [← Matrix.toEuclideanCLM.apply_symm_apply
      (Optimization.gradHessian P.psiReal (P.affineMap x)),
    ← P.hessPsiMat_def, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at hsym
  exact Matrix.isHermitian_iff_isSymm.mp (Matrix.isSymmetric_toEuclideanLin_iff.mp hsym)

lemma CompositeProblem.isSymm_hessFMat_of_mem_omega (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (P.hessFMat x).IsSymm := by
  have hsym := Optimization.isSymmetric_gradHessian (P.contDiffAt_fReal hAss hx) le_rfl
  rw [← Matrix.toEuclideanCLM.apply_symm_apply (Optimization.gradHessian P.fReal x),
    ← P.hessFMat_def, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at hsym
  exact Matrix.isHermitian_iff_isSymm.mp (Matrix.isSymmetric_toEuclideanLin_iff.mp hsym)

private lemma contDiffOn_gradient_of_contDiffOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → ℝ} {W : Set H}
    (hW : IsOpen W) (hg : ContDiffOn ℝ 2 g W) :
    ContDiffOn ℝ 1 (gradient g) W := by
  have hcd1 : ContDiffOn ℝ 1 (fderiv ℝ g) W :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) hW).mp hg).2.2
  set e : StrongDual ℝ H →L[ℝ] H :=
    (InnerProductSpace.toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_eq : EqOn (gradient g) (fun z ↦ e (fderiv ℝ g z)) W := fun z _ ↦
    (LinearIsometryEquiv.symm_apply_apply _ _).symm.trans
      (congrArg e (toDual_gradient (𝕜 := ℝ) (f := g) (x := z)))
  exact (e.contDiff.comp_contDiffOn hcd1).congr hgrad_eq

private lemma continuousOn_hessMat_of_contDiffOn {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : IsOpen W) (hg : ContDiffOn ℝ 2 g W) :
    ContinuousOn (fun y ↦
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm (Optimization.gradHessian g y)) W := by
  have hgrad_cd1 : ContDiffOn ℝ 1 (gradient g) W :=
    contDiffOn_gradient_of_contDiffOn hW hg
  have hhess_cont : ContinuousOn (fderiv ℝ (gradient g)) W :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hW).mp hgrad_cd1).2.2.continuousOn
  exact Matrix.continuous_toEuclideanCLM_symm.comp_continuousOn hhess_cont

lemma CompositeProblem.continuousOn_gradF_omega (hAss : AssumptionGeneral P Ω) :
    ContinuousOn P.gradF Ω := by
  obtain ⟨V, hVopen, hΩV, _, hVc2⟩ := hAss.exists_open_contDiff_f
  exact (contDiffOn_gradient_of_contDiffOn hVopen hVc2).continuousOn.mono hΩV

lemma CompositeProblem.continuousAt_gradF_of_mem_omega (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : ContinuousAt P.gradF x := by
  obtain ⟨V, hVopen, hΩV, _, hVc2⟩ := hAss.exists_open_contDiff_f
  exact (contDiffOn_gradient_of_contDiffOn hVopen hVc2).continuousOn.continuousAt
    (hVopen.mem_nhds (hΩV hx))

lemma CompositeProblem.continuousOn_hessPsiMat (hAss : AssumptionGeneral P Ω) :
    ContinuousOn P.hessPsiMat (P.affineMap '' Ω) := by
  obtain ⟨U, hUopen, hΩU, _, hUc2⟩ := hAss.exists_open_contDiff
  exact (continuousOn_hessMat_of_contDiffOn hUopen hUc2).mono
    (by rintro _ ⟨x, hx, rfl⟩; exact hΩU x hx)

lemma CompositeProblem.continuousAt_hessPsiMat_of_mem_omega (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ContinuousAt P.hessPsiMat (P.affineMap x) := by
  obtain ⟨U, hUopen, hΩU, _, hUc2⟩ := hAss.exists_open_contDiff
  exact (continuousOn_hessMat_of_contDiffOn hUopen hUc2).continuousAt
    (hUopen.mem_nhds (hΩU x hx))

lemma CompositeProblem.continuousOn_hessFMat_omega (hAss : AssumptionGeneral P Ω) :
    ContinuousOn P.hessFMat Ω := by
  obtain ⟨V, hVopen, hΩV, _, hVc2⟩ := hAss.exists_open_contDiff_f
  exact (continuousOn_hessMat_of_contDiffOn hVopen hVc2).mono hΩV

lemma CompositeProblem.continuousAt_hessFMat_of_mem_omega (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : ContinuousAt P.hessFMat x := by
  obtain ⟨V, hVopen, hΩV, _, hVc2⟩ := hAss.exists_open_contDiff_f
  exact (continuousOn_hessMat_of_contDiffOn hVopen hVc2).continuousAt (hVopen.mem_nhds (hΩV hx))

private lemma hasDerivAt_fReal_line (hAss : AssumptionGeneral P Ω)
    {x y : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : (1 - t) • x + t • y ∈ Ω) :
    HasDerivAt (fun s ↦ P.fReal (x + s • (y - x)))
      ⟪P.gradF (x + t • (y - x)), y - x⟫_ℝ t := by
  have hγ_eq : (1 - t) • x + t • y = x + t • (y - x) := by module
  have htΩ : x + t • (y - x) ∈ Ω := hγ_eq ▸ ht
  have hf_diff : DifferentiableAt ℝ P.fReal (x + t • (y - x)) :=
    (P.contDiffAt_fReal hAss htΩ).differentiableAt (by simp)
  have hline : HasDerivAt (fun s ↦ x + s • (y - x)) (y - x) t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hfd := hf_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, P.gradF_def] using hfd

/-- First-order Lagrange mean-value remainder along a convex segment in `Ω`. -/
theorem CompositeProblem.exists_segment_gradF_eq (hAss : AssumptionGeneral P Ω)
    {x y : EuclideanSpace ℝ (Fin n)} (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ Ω) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      P.fReal y - P.fReal x = ⟪P.gradF ((1 - t) • x + t • y), y - x⟫_ℝ := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (y - x)
  have hγ_eq : ∀ t, (1 - t) • x + t • y = γ t := fun t ↦ by dsimp [γ]; module
  let g : ℝ → ℝ := fun t ↦ P.fReal (γ t)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g ⟪P.gradF (γ t), y - x⟫_ℝ t :=
    fun t ht ↦ hasDerivAt_fReal_line hAss (hseg t ht)
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ ⟪P.gradF (γ t), y - x⟫_ℝ)
    zero_lt_one (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_deriv t (Set.Ioo_subset_Icc_self ht))
  refine ⟨t, Set.Ioo_subset_Icc_self ht, ?_⟩
  rw [hγ_eq t]
  have h0 : γ 0 = x := by simp [γ]
  have h1 : γ 1 = y := by simp [γ]
  dsimp only [g] at hslope
  rw [h0, h1, sub_zero, div_one] at hslope
  exact hslope.symm

/-- Second-order Lagrange Taylor remainder along a convex segment in `Ω`. -/
theorem CompositeProblem.exists_segment_taylor_second (hAss : AssumptionGeneral P Ω)
    {x y : EuclideanSpace ℝ (Fin n)} (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ Ω) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      P.fReal y - P.fReal x - ⟪P.gradF x, y - x⟫_ℝ =
        (1 / 2 : ℝ) * ⟪y - x, (P.hessFMat ((1 - t) • x + t • y)).toEuclideanLin (y - x)⟫_ℝ := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩
  obtain ⟨V, hVopen, hΩV, _, hVc2⟩ := hAss.exists_open_contDiff_f
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (y - x)
  have hγ_eq : ∀ t, (1 - t) • x + t • y = γ t := fun t ↦ by dsimp [γ]; module
  let g : ℝ → ℝ := fun t ↦ P.fReal (γ t)
  have hγ_cd : ContDiff ℝ 2 γ := (contDiff_const).add ((contDiff_id).smul contDiff_const)
  have hg_cd : ContDiffOn ℝ 2 g (Set.Icc 0 1) :=
    hVc2.comp hγ_cd.contDiffOn fun t ht ↦ hΩV (hγ_eq t ▸ hseg t ht)
  rw [show Set.Icc (0 : ℝ) 1 = Set.uIcc 0 1 from (Set.uIcc_of_le zero_le_one).symm] at hg_cd
  obtain ⟨t, ht, htay⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) zero_ne_one hg_cd
  rw [Set.uIoo_of_le zero_le_one] at ht
  refine ⟨t, Set.Ioo_subset_Icc_self ht, ?_⟩
  have hg1 : g 1 = P.fReal y := by simp [g, γ]
  have hg0 : g 0 = P.fReal x := by simp [g, γ]
  have hd_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g ⟪P.gradF (γ s), y - x⟫_ℝ s :=
    fun s hs ↦ hasDerivAt_fReal_line hAss (hseg s hs)
  have hd0 : deriv g 0 = ⟪P.gradF x, y - x⟫_ℝ := by
    simpa [γ] using (hd_eq 0 (Set.left_mem_Icc.mpr zero_le_one)).deriv
  have hd_nhds : deriv g =ᶠ[𝓝 t] fun s ↦ ⟪P.gradF (γ s), y - x⟫_ℝ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (hd_eq s (Set.Ioo_subset_Icc_self hs)).deriv
  have hgrad_cd1 : ContDiffAt ℝ 1 P.gradF (γ t) :=
    (contDiffOn_gradient_of_contDiffOn hVopen hVc2).contDiffAt
      (hVopen.mem_nhds (hΩV (hγ_eq t ▸ hseg t (Set.Ioo_subset_Icc_self ht))))
  have hgrad_diff : DifferentiableAt ℝ P.gradF (γ t) := hgrad_cd1.differentiableAt one_ne_zero
  have hline_t : HasDerivAt γ (y - x) t := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hd2_fun : HasDerivAt (fun s ↦ ⟪P.gradF (γ s), y - x⟫_ℝ)
      ⟪(P.hessFMat (γ t)).toEuclideanLin (y - x), y - x⟫_ℝ t := by
    have hcomp := (innerSL ℝ (y - x)).hasFDerivAt.comp (γ t)
      (Optimization.hasFDerivAt_gradHessian hgrad_diff) |>.comp_hasDerivAt t hline_t
    have hfun : ((innerSL ℝ (y - x) ∘ gradient P.fReal) ∘ γ) =
        fun s ↦ ⟪P.gradF (γ s), y - x⟫_ℝ := by
      ext s
      simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm, P.gradF_def]
    have hder : ((innerSL ℝ (y - x) ∘L Optimization.gradHessian P.fReal (γ t)) (y - x)) =
        ⟪(P.hessFMat (γ t)).toEuclideanLin (y - x), y - x⟫_ℝ := by
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
      rw [← Matrix.toEuclideanCLM_apply (P.hessFMat (γ t)), P.hessFMat_def,
        Matrix.toEuclideanCLM.apply_symm_apply]
    rw [hfun, hder] at hcomp
    exact hcomp
  have hd2 : iteratedDeriv 2 g t =
      ⟪y - x, (P.hessFMat (γ t)).toEuclideanLin (y - x)⟫_ℝ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have heq := (hd_nhds.hasDerivAt_iff.mpr hd2_fun).deriv
    rw [heq, real_inner_comm]
  have htay_eval : taylorWithinEval g 1 (Set.uIcc 0 1) 0 1 = g 0 + deriv g 0 := by
    have hdw : derivWithin g (Set.uIcc 0 1) 0 = deriv g 0 := by
      rw [hd0, (hd_eq 0 (Set.left_mem_Icc.mpr zero_le_one)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_uIcc zero_ne_one |>.uniqueDiffWithinAt Set.left_mem_uIcc)]
      simp [γ]
    rw [taylorWithinEval_succ, taylor_within_zero_eval, zero_add, iteratedDerivWithin_one, hdw]
    simp
  rw [htay_eval, hg1, hg0, hd0, hd2] at htay
  rw [hγ_eq t]
  have hfac : (1 - 0 : ℝ) ^ (1 + 1) / ((Nat.factorial (1 + 1) : ℕ) : ℝ) = (1 / 2 : ℝ) := by
    norm_num [Nat.factorial]
  rw [mul_div_assoc, hfac, mul_comm] at htay
  linarith

end ChainRuleAndCalculus

section StationarityAndProximal

variable {m n : ℕ} {P : CompositeProblem m n} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Subdifferential characterization of `prox_φ`:
`y = prox_φ(x) ↔ x - y ∈ ∂φ(y)`. -/
theorem CompositeProblem.eq_prox_iff_mem_subdifferential (hAss : AssumptionGeneral P Ω)
    {x y : EuclideanSpace ℝ (Fin n)} :
    y = P.prox x ↔
      x - y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) P.φ y := by
  rw [P.prox_def, VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    hAss.phi_proper hAss.phi_convex hAss.phi_lsc zero_lt_one]
  simp

/-- The proximal point `prox_φ(x)` always lies in `dom φ`. -/
theorem CompositeProblem.prox_mem_domPhi (hAss : AssumptionGeneral P Ω)
    (x : EuclideanSpace ℝ (Fin n)) : P.prox x ∈ P.domPhi := by
  rw [P.mem_domPhi_iff_ne_top, P.prox_def]
  exact VariationalAnalysis.apply_proximalOp_ne_top
    hAss.phi_proper hAss.phi_convex hAss.phi_lsc zero_lt_one x

/-- The proximal operator `prox_φ` is nonexpansive (`1`-Lipschitz). -/
theorem CompositeProblem.lipschitzWith_one_prox (hAss : AssumptionGeneral P Ω) :
    LipschitzWith 1 P.prox :=
  VariationalAnalysis.lipschitzWith_one_proximalOp
    hAss.phi_proper hAss.phi_convex hAss.phi_lsc zero_lt_one

/-- Continuity of the proximal operator `prox_φ`. -/
theorem CompositeProblem.continuous_prox (hAss : AssumptionGeneral P Ω) :
    Continuous P.prox :=
  (P.lipschitzWith_one_prox hAss).continuous

/-- Stationary point characterization via fixed point of the proximal gradient map:
`x ∈ S* ↔ x = prox_φ(x - ∇f(x))`. -/
theorem CompositeProblem.isStationary_iff_prox_eq_self (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} :
    P.IsStationary x ↔ x = P.prox (x - P.gradF x) := by
  rw [P.isStationary_iff, P.eq_prox_iff_mem_subdifferential hAss, sub_sub_cancel_left]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [P.mem_domPhi_iff_ne_top]
  exact TauCeti.ne_top_of_mem_subdifferential (innerₗ _) h

/-- Residual characterization of stationarity: `x ∈ S* ↔ r(x) = 0`. -/
theorem CompositeProblem.isStationary_iff_proxRes_eq_zero (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} :
    P.IsStationary x ↔ P.proxRes x = 0 := by
  rw [P.isStationary_iff_prox_eq_self hAss, P.proxRes_def, sub_eq_zero]

/-- Every local minimizer of the composite objective `F` in `dom φ` is a stationary point. -/
theorem CompositeProblem.isStationary_of_isLocalMin (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.domPhi) (hmin : IsLocalMin P.obj x) :
    P.IsStationary x := by
  rw [P.isStationary_iff]
  refine ⟨hx, (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ _)
    hAss.phi_proper.ne_bot (P.mem_domPhi_iff_ne_top.mp hx)).mpr fun z hz_top ↦ ?_⟩
  have hz_dom : z ∈ P.domPhi := P.mem_domPhi_iff_ne_top.mpr hz_top
  rw [innerₗ_apply_apply]
  let w : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • (z - x)
  have hw_tendsto : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hw_cont : Continuous w := by fun_prop
    simpa [w] using (hw_cont.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto
  have hev_min : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), P.obj x ≤ P.obj (w t) := hw_tendsto.eventually hmin
  have hev_slope : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (P.φ x).toReal - (P.φ z).toReal ≤ t⁻¹ * (P.fReal (w t) - P.fReal x) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hev_min] with t ht hobj
    have hw_eq : (1 - t) • x + t • z = w t := by dsimp [w]; module
    have hw_dom : w t ∈ P.domPhi :=
      hw_eq ▸ P.convex_domPhi hAss hx hz_dom (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [P.obj_eq_coe_of_mem_domPhi hAss hx, P.obj_eq_coe_of_mem_domPhi hAss hw_dom,
      EReal.coe_le_coe_iff] at hobj
    have hphi_conv : (P.φ (w t)).toReal ≤ (1 - t) * (P.φ x).toReal + t * (P.φ z).toReal := by
      rw [← hw_eq]
      have hconv := TauCeti.convexOn_toReal hAss.phi_convex hAss.phi_proper.ne_bot
      simpa only [smul_eq_mul] using
        hconv.2 (P.mem_domPhi_iff_ne_top.mp hx) hz_top
          (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hmul : t * ((P.φ x).toReal - (P.φ z).toReal) ≤ P.fReal (w t) - P.fReal x := by
      linarith [hobj, hphi_conv]
    rwa [inv_mul_eq_div, le_div_iff₀' ht.1]
  have hx_omega : (1 - (0 : ℝ)) • x + (0 : ℝ) • z ∈ Ω := by
    simpa using hAss.domPhi_subset_omega hx
  have hderiv0 : HasDerivAt (fun s ↦ P.fReal (w s)) ⟪P.gradF x, z - x⟫_ℝ 0 := by
    simpa [w] using hasDerivAt_fReal_line hAss hx_omega
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (P.fReal (w t) - P.fReal x))
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪P.gradF x, z - x⟫_ℝ) := by
    simpa [w, smul_eq_mul] using hderiv0.tendsto_slope_zero_right
  have hle : (P.φ x).toReal - (P.φ z).toReal ≤ ⟪P.gradF x, z - x⟫_ℝ :=
    ge_of_tendsto hlim hev_slope
  rw [inner_neg_right, real_inner_comm]
  linarith

/-- Continuity of the proximal-gradient residual `r` on `Ω`. -/
theorem CompositeProblem.continuousOn_proxRes_omega (hAss : AssumptionGeneral P Ω) :
    ContinuousOn P.proxRes Ω :=
  continuousOn_id.sub ((P.continuous_prox hAss).comp_continuousOn
    (continuousOn_id.sub (P.continuousOn_gradF_omega hAss)))

/-- Pointwise continuity of the proximal-gradient residual `r` at every point of `Ω`. -/
theorem CompositeProblem.continuousAt_proxRes_of_mem_omega (hAss : AssumptionGeneral P Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : ContinuousAt P.proxRes x :=
  continuousAt_id.sub ((P.continuous_prox hAss).continuousAt.comp
    (continuousAt_id.sub (P.continuousAt_gradF_of_mem_omega hAss hx)))

/-- `S*` is a closed subset of `ℝ^n`. -/
theorem CompositeProblem.isClosed_stationarySet (hAss : AssumptionGeneral P Ω) :
    IsClosed P.stationarySet := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hS_sub : P.stationarySet ⊆ Ω := fun y hy ↦ hAss.domPhi_subset_omega hy.1
  have hxΩ : x ∈ Ω := hAss.omega_closed.closure_subset (closure_mono hS_sub hx)
  have hcont : ContinuousAt P.proxRes x := P.continuousAt_proxRes_of_mem_omega hAss hxΩ
  have hzero : P.proxRes x = 0 := by
    rw [mem_closure_iff_nhdsWithin_neBot] at hx
    refine tendsto_nhds_unique (hcont.continuousWithinAt (s := P.stationarySet)) ?_
    have hmem : ∀ y ∈ P.stationarySet, P.proxRes y = 0 := fun y hy ↦
      (P.isStationary_iff_proxRes_eq_zero hAss).mp hy
    exact (tendsto_const_nhds : Tendsto (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n)))
      (𝓝[P.stationarySet] x) (𝓝 0)).congr'
      (eventually_nhdsWithin_of_forall fun y hy ↦ (hmem y hy).symm)
  exact (P.isStationary_iff_proxRes_eq_zero hAss).mpr hzero

/-- `X*` is a closed subset of `ℝ^n`. -/
theorem CompositeProblem.isClosed_stronglyStationarySet (hAss : AssumptionGeneral P Ω) :
    IsClosed P.stronglyStationarySet := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hsub : P.stronglyStationarySet ⊆ P.stationarySet := fun y hy ↦ hy.1
  have hxS : x ∈ P.stationarySet :=
    (P.isClosed_stationarySet hAss).closure_subset (closure_mono hsub hx)
  have hxΩ : x ∈ Ω := hAss.domPhi_subset_omega hxS.1
  refine ⟨hxS, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (P.isSymm_hessPsiMat_of_mem_omega hAss hxΩ) fun v ↦ ?_⟩
  rw [star_trivial]
  have hcont_mat : ContinuousAt (fun z ↦ P.hessPsiMat (P.affineMap z)) x :=
    (P.continuousAt_hessPsiMat_of_mem_omega hAss hxΩ).comp P.continuous_affineMap.continuousAt
  have hcont_entry : ∀ i j : Fin m,
      ContinuousAt (fun z ↦ P.hessPsiMat (P.affineMap z) i j) x := fun i j ↦
    (continuous_id.matrix_elem i j).continuousAt.comp hcont_mat
  have hcont_quad : ContinuousAt (fun z ↦ v ⬝ᵥ (P.hessPsiMat (P.affineMap z) *ᵥ v)) x := by
    change ContinuousAt (fun z ↦
      ∑ i : Fin m, v i * ∑ j : Fin m, P.hessPsiMat (P.affineMap z) i j * v j) x
    exact tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_const_nhds.mul
      (tendsto_finsetSum Finset.univ fun j _ ↦ (hcont_entry i j).tendsto.mul tendsto_const_nhds)
  rw [mem_closure_iff_nhdsWithin_neBot] at hx
  refine ge_of_tendsto (hcont_quad.continuousWithinAt (s := P.stronglyStationarySet)) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simpa using hz.2.dotProduct_mulVec_nonneg v

end StationarityAndProximal

end Papers.arxiv_2404_02635

end
