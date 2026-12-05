module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Brilli, Ana L. Custódio, Giampaolo
   Liuzzi, Everton J. Silva, "Nonlinear Derivative-free Constrained Optimization with a
   Penalty-Interior Point Method and Direct Search", arXiv:2407.21634,
   https://arxiv.org/abs/2407.21634. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21634.Problem
public import Papers.arxiv_2407_21634.Appendix
public import Mathlib.Order.Filter.Extr

import TauCeti.Geometry.Convex.Cone.FiniteDuality
import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# MFCQ, KKT Stationarity, Feasibility Step, and Merit Gradient

Formalizes the Mangasarian–Fromovitz constraint qualification (MFCQ), the nonlinear Lagrangian and
KKT stationarity conditions, KKT necessity at MFCQ local minima (`prop_bert`), the feasible merit
step extraction lemma (`prop_feasibility`), and exact differentiability/gradient formulas for the
real-valued penalty-barrier merit function `meritReal`.

## Main declarations

- **Active/violated inequality indices & MFCQ**: `ProblemP.IPlus`, `ProblemP.IPlus_def`,
  `ProblemP.mem_IPlus_iff`, `ProblemP.HasMFCQ`, `ProblemP.hasMFCQ_def`, `ProblemP.hasMFCQ_iff`.
- **Nonlinear Lagrangian & stationarity**: `ProblemP.lagrangian`, `ProblemP.lagrangian_def`,
  `ProblemP.lagrangian_apply`, `ProblemP.hasGradientAt_lagrangian`, `ProblemP.gradient_lagrangian`,
  `ProblemP.IsStationaryPoint`, `ProblemP.isStationaryPoint_def`,
  `ProblemP.isStationaryPoint_iff`, `ProblemP.isStationaryPoint_of_tangentCone`.
- **Optimality & feasibility results**: `ProblemP.prop_bert`, `ProblemP.prop_feasibility`.
- **Merit gradient & mean value theorem**: `ProblemP.hasGradientAt_meritReal`,
  `ProblemP.gradient_meritReal`, `ProblemP.exists_Ioo_meritReal_sub_eq`.

## Source correspondence

Anchored to `Brilli_Custodio_Liuzzi_Silva_2025.tex`:
- Section 3 (`MFCQ`): `ProblemP.IPlus`, `ProblemP.HasMFCQ`.
- Section 3 (`bert`, `derdir`, `cmp`): `ProblemP.lagrangian`, `ProblemP.IsStationaryPoint`,
  `ProblemP.prop_bert`.
- Section 3 (`feasibility`): `ProblemP.prop_feasibility`.
- Section 3 (`eq:grad_Z` inside `main_theorem`): `ProblemP.hasGradientAt_meritReal`,
  `ProblemP.gradient_meritReal`, `ProblemP.exists_Ioo_meritReal_sub_eq`.

## Formalization Notes

None for the optimality and feasibility results in this module. (The gradient formula for
`meritReal` includes the exact factor `Real.sign (P.eqCon j x)` in the equality penalty term,
making the sign explicit in `hasGradientAt_meritReal` and `gradient_meritReal`.)
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace

noncomputable section

namespace Papers.arxiv_2407_21634

namespace ProblemP

section Definitions

variable {n m p q : ℕ}

/-! ### 1. Index Set `IPlus`, MFCQ, Lagrangian, and Stationarity -/

/-- Index set of nonlinear inequality constraints active or violated at `x` (`0 ≤ P.ineq l x`). -/
def IPlus (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun l ↦ 0 ≤ P.ineq l x

/-- Definitional unfolding of `ProblemP.IPlus`. -/
theorem IPlus_def (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) :
    P.IPlus x = Finset.univ.filter fun l ↦ 0 ≤ P.ineq l x :=
  rfl

/-- Membership characterization for `ProblemP.IPlus`. -/
@[simp, grind =]
theorem mem_IPlus_iff (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) {l : Fin m} :
    l ∈ P.IPlus x ↔ 0 ≤ P.ineq l x := by
  simp [IPlus]

/-- At a feasible point `x`, every inequality index in `P.IPlus x` is active (`P.ineq l x = 0`). -/
theorem ineq_eq_zero_of_mem_IPlus {P : ProblemP n m p q} {x : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsFeasible x) {l : Fin m} (hl : l ∈ P.IPlus x) : P.ineq l x = 0 :=
  le_antisymm (hx.2.1 l) ((mem_IPlus_iff P x).1 hl)

/-- Extended Mangasarian–Fromovitz constraint qualification (MFCQ) at `x`:
(a) no nonzero `α` gives `0 ≤ ⟪∑ j, α j • ∇ (P.eqCon j) x, d⟫` for all `d ∈ P.tangentCone x`;
(b) there exists `d ∈ P.tangentCone x` with `⟪∇ (P.ineq l) x, d⟫ < 0` for all `l ∈ P.IPlus x`
and `⟪∇ (P.eqCon j) x, d⟫ = 0` for all `j`. -/
def HasMFCQ (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ α : Fin p → ℝ,
    (∀ d ∈ P.tangentCone x, 0 ≤ ⟪∑ j, α j • gradient (P.eqCon j) x, d⟫_ℝ) → α = 0) ∧
  (∃ d ∈ P.tangentCone x,
    (∀ l ∈ P.IPlus x, ⟪gradient (P.ineq l) x, d⟫_ℝ < 0) ∧
    (∀ j : Fin p, ⟪gradient (P.eqCon j) x, d⟫_ℝ = 0))

/-- Definitional unfolding of `ProblemP.HasMFCQ`. -/
theorem hasMFCQ_def (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) :
    P.HasMFCQ x =
      ((∀ α : Fin p → ℝ,
        (∀ d ∈ P.tangentCone x, 0 ≤ ⟪∑ j, α j • gradient (P.eqCon j) x, d⟫_ℝ) → α = 0) ∧
      (∃ d ∈ P.tangentCone x,
        (∀ l ∈ P.IPlus x, ⟪gradient (P.ineq l) x, d⟫_ℝ < 0) ∧
        (∀ j : Fin p, ⟪gradient (P.eqCon j) x, d⟫_ℝ = 0))) :=
  rfl

/-- Logical equivalence unfolding `ProblemP.HasMFCQ`. -/
@[simp, grind =]
theorem hasMFCQ_iff (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) :
    P.HasMFCQ x ↔
      (∀ α : Fin p → ℝ,
        (∀ d ∈ P.tangentCone x, 0 ≤ ⟪∑ j, α j • gradient (P.eqCon j) x, d⟫_ℝ) → α = 0) ∧
      (∃ d ∈ P.tangentCone x,
        (∀ l ∈ P.IPlus x, ⟪gradient (P.ineq l) x, d⟫_ℝ < 0) ∧
        (∀ j : Fin p, ⟪gradient (P.eqCon j) x, d⟫_ℝ = 0)) :=
  Iff.rfl

/-- Nonlinear Lagrangian `L(x, lam, μ) = f(x) + ∑ l, lam l * g_l(x) + ∑ j, μ j * h_j(x)`. -/
def lagrangian (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ)
    (μ : Fin p → ℝ) : ℝ :=
  P.obj x + ∑ l, lam l * P.ineq l x + ∑ j, μ j * P.eqCon j x

/-- Definitional unfolding of `ProblemP.lagrangian`. -/
theorem lagrangian_def (P : ProblemP n m p q) :
    P.lagrangian = fun x lam μ ↦ P.obj x + ∑ l, lam l * P.ineq l x + ∑ j, μ j * P.eqCon j x :=
  rfl

/-- Pointwise evaluation of `ProblemP.lagrangian`. -/
@[simp, grind =]
theorem lagrangian_apply (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ)
    (μ : Fin p → ℝ) :
    P.lagrangian x lam μ = P.obj x + ∑ l, lam l * P.ineq l x + ∑ j, μ j * P.eqCon j x :=
  rfl

/-- Gradient rule (`HasGradientAt`) for `fun z ↦ P.lagrangian z lam μ`. -/
theorem hasGradientAt_lagrangian (P : ProblemP n m p q) {x : EuclideanSpace ℝ (Fin n)}
    {lam : Fin m → ℝ} {μ : Fin p → ℝ} {f' : EuclideanSpace ℝ (Fin n)}
    {g' : Fin m → EuclideanSpace ℝ (Fin n)} {h' : Fin p → EuclideanSpace ℝ (Fin n)}
    (hf : HasGradientAt P.obj f' x) (hIneq : ∀ l, HasGradientAt (P.ineq l) (g' l) x)
    (hEq : ∀ j, HasGradientAt (P.eqCon j) (h' j) x) :
    HasGradientAt (fun z ↦ P.lagrangian z lam μ)
      (f' + ∑ l, lam l • g' l + ∑ j, μ j • h' j) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add, map_sum, map_sum]
  simp only [map_smul]
  exact ((hasGradientAt_iff_hasFDerivAt.1 hf).fun_add
    (HasFDerivAt.fun_sum fun l _ ↦
      (hasGradientAt_iff_hasFDerivAt.1 (hIneq l)).const_mul (lam l))).fun_add
    (HasFDerivAt.fun_sum fun j _ ↦ (hasGradientAt_iff_hasFDerivAt.1 (hEq j)).const_mul (μ j))

/-- Gradient formula for `fun z ↦ P.lagrangian z lam μ`. -/
theorem gradient_lagrangian (P : ProblemP n m p q) {x : EuclideanSpace ℝ (Fin n)}
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hIneq : ∀ l, DifferentiableAt ℝ (P.ineq l) x)
    (hEq : ∀ j, DifferentiableAt ℝ (P.eqCon j) x) :
    gradient (fun z ↦ P.lagrangian z lam μ) x =
      gradient P.obj x + ∑ l, lam l • gradient (P.ineq l) x +
        ∑ j, μ j • gradient (P.eqCon j) x :=
  (P.hasGradientAt_lagrangian hf.hasGradientAt (fun l ↦ (hIneq l).hasGradientAt)
    (fun j ↦ (hEq j).hasGradientAt)).gradient

/-- KKT stationarity for `ProblemP` at `x`: primal feasibility together with multipliers
`lam ≥ 0` and `μ` satisfying complementary slackness `∑ l, lam l * P.ineq l x = 0` and
first-order optimality over `P.polyhedron`. -/
def IsStationaryPoint (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsFeasible x ∧ ∃ (lam : Fin m → ℝ) (μ : Fin p → ℝ),
    (∀ l, 0 ≤ lam l) ∧ (∑ l, lam l * P.ineq l x = 0) ∧
    (∀ y ∈ P.polyhedron, 0 ≤ ⟪gradient (fun z ↦ P.lagrangian z lam μ) x, y - x⟫_ℝ)

/-- Definitional unfolding of `ProblemP.IsStationaryPoint`. -/
theorem isStationaryPoint_def (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsStationaryPoint x =
      (P.IsFeasible x ∧ ∃ (lam : Fin m → ℝ) (μ : Fin p → ℝ),
        (∀ l, 0 ≤ lam l) ∧ (∑ l, lam l * P.ineq l x = 0) ∧
        (∀ y ∈ P.polyhedron, 0 ≤ ⟪gradient (fun z ↦ P.lagrangian z lam μ) x, y - x⟫_ℝ)) :=
  rfl

/-- Logical equivalence unfolding `ProblemP.IsStationaryPoint`. -/
@[simp, grind =]
theorem isStationaryPoint_iff (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsStationaryPoint x ↔
      P.IsFeasible x ∧ ∃ (lam : Fin m → ℝ) (μ : Fin p → ℝ),
        (∀ l, 0 ≤ lam l) ∧ (∑ l, lam l * P.ineq l x = 0) ∧
        (∀ y ∈ P.polyhedron, 0 ≤ ⟪gradient (fun z ↦ P.lagrangian z lam μ) x, y - x⟫_ℝ) :=
  Iff.rfl

/-- Tangent-cone criterion for KKT stationarity: verifying `0 ≤ ⟪∇_x L(x, lam, μ), d⟫` for all
`d ∈ P.tangentCone x` together with feasibility, multiplier nonnegativity, and complementarity
implies `P.IsStationaryPoint x`. -/
theorem isStationaryPoint_of_tangentCone (P : ProblemP n m p q) {x : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsFeasible x) {lam : Fin m → ℝ} {μ : Fin p → ℝ} (hlam : ∀ l, 0 ≤ lam l)
    (hcomp : ∀ l, lam l * P.ineq l x = 0)
    (hgrad : ∀ d ∈ P.tangentCone x, 0 ≤ ⟪gradient (fun z ↦ P.lagrangian z lam μ) x, d⟫_ℝ) :
    P.IsStationaryPoint x :=
  ⟨hx, lam, μ, hlam, Finset.sum_eq_zero fun l _ ↦ hcomp l,
    fun _ hy ↦ hgrad _ (P.sub_mem_tangentCone_of_mem_polyhedron hy)⟩

/-- Variant of `isStationaryPoint_of_tangentCone` deriving complementary slackness from
`∀ l ∉ P.IPlus x, lam l = 0`. -/
theorem isStationaryPoint_of_tangentCone_of_not_mem_IPlus (P : ProblemP n m p q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : P.IsFeasible x) {lam : Fin m → ℝ} {μ : Fin p → ℝ}
    (hlam : ∀ l, 0 ≤ lam l) (hzero : ∀ l ∉ P.IPlus x, lam l = 0)
    (hgrad : ∀ d ∈ P.tangentCone x, 0 ≤ ⟪gradient (fun z ↦ P.lagrangian z lam μ) x, d⟫_ℝ) :
    P.IsStationaryPoint x := by
  refine P.isStationaryPoint_of_tangentCone hx hlam (fun l ↦ ?_) hgrad
  by_cases hl : l ∈ P.IPlus x
  · rw [ineq_eq_zero_of_mem_IPlus hx hl, mul_zero]
  · rw [hzero l hl, zero_mul]

end Definitions

/-! ### 2. KKT Necessity under MFCQ -/

section BertsekasKKT

variable {n m p q : ℕ}

private theorem euclideanSpace_sum_single (d : EuclideanSpace ℝ (Fin n)) :
    d = ∑ k : Fin n, d k • EuclideanSpace.single k (1 : ℝ) := by
  simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr d).symm

private theorem exists_mem_tangentCone_eq_jacobian (P : ProblemP n m p q)
    {xStar : EuclideanSpace ℝ (Fin n)} (hmfcq : P.HasMFCQ xStar) (β : Fin p → ℝ) :
    ∃ w ∈ P.tangentCone xStar,
      (fun j : Fin p ↦ ⟪gradient (P.eqCon j) xStar, w⟫_ℝ) = β := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let A := {i : Fin q // i ∈ P.activeSet xStar}
  let V := (A → ℝ) × (Fin p → ℝ)
  let J : E →ₗ[ℝ] (Fin p → ℝ) :=
    { toFun := fun d j ↦ ⟪gradient (P.eqCon j) xStar, d⟫_ℝ
      map_add' := fun u v ↦ by ext j; exact inner_add_right _ _ _
      map_smul' := fun c v ↦ by ext j; simp }
  let M : E →ₗ[ℝ] V :=
    { toFun := fun d ↦ (fun i : A ↦ ⟪P.linA i.1, d⟫_ℝ, J d)
      map_add' := fun u v ↦ Prod.ext (funext fun i ↦ inner_add_right _ _ _) (J.map_add u v)
      map_smul' := fun c v ↦ Prod.ext (funext fun i ↦ real_inner_smul_right _ _ _)
        (J.map_smul c v) }
  let e : Fin n → E := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  let κ := (Fin n ⊕ Fin n) ⊕ A
  let gen : κ → V := Sum.elim (Sum.elim (fun k ↦ M (e k)) (fun k ↦ -M (e k)))
    (fun i ↦ (Pi.single i (1 : ℝ), (0 : Fin p → ℝ)))
  let C : PointedCone ℝ V := PointedCone.hull ℝ (Set.range gen)
  have hmem : ((0 : A → ℝ), β) ∈ C := by
    by_contra hnot
    obtain ⟨ψ, hψ_nonneg, hψ_neg⟩ :=
      (Submodule.fg_span (Set.finite_range gen)).exists_cone_dual_nonneg_and_lt_zero hnot
    have hMe : ∀ k : Fin n, ψ (M (e k)) = 0 := fun k ↦ by
      have h1 : 0 ≤ ψ (M (e k)) :=
        hψ_nonneg _ (PointedCone.subset_hull ⟨Sum.inl (Sum.inl k), rfl⟩)
      have h2 : 0 ≤ ψ (-M (e k)) :=
        hψ_nonneg _ (PointedCone.subset_hull ⟨Sum.inl (Sum.inr k), rfl⟩)
      rw [map_neg] at h2
      linarith
    have hMd : ∀ d : E, ψ (M d) = 0 := fun d ↦ by
      conv_lhs => rw [euclideanSpace_sum_single d]
      rw [map_sum, map_sum]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [map_smul, map_smul, smul_eq_mul,
          show EuclideanSpace.single k (1 : ℝ) = e k from rfl, hMe k, mul_zero]
    let γ : A → ℝ := fun i ↦ ψ (Pi.single i (1 : ℝ), (0 : Fin p → ℝ))
    have hγ : ∀ i : A, 0 ≤ γ i := fun i ↦
      hψ_nonneg _ (PointedCone.subset_hull ⟨Sum.inr i, rfl⟩)
    let α : Fin p → ℝ := fun j ↦ ψ ((0 : A → ℝ), Pi.single j (1 : ℝ))
    have hψ_eval : ∀ (u : A → ℝ) (w : Fin p → ℝ),
        ψ (u, w) = (∑ i : A, u i * γ i) + ∑ j : Fin p, w j * α j := fun u w ↦ by
      have hu_eq : ∑ i : A, u i • (Pi.single i (1 : ℝ), (0 : Fin p → ℝ)) = (u, 0) := by
        have hlin : (∑ i : A, u i • (Pi.single i (1 : ℝ), (0 : Fin p → ℝ))) =
            LinearMap.inl ℝ (A → ℝ) (Fin p → ℝ) (∑ i : A, u i • Pi.single i (1 : ℝ)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul]
          rfl
        have hs : ∑ i : A, u i • Pi.single i (1 : ℝ) = u := by
          ext i'
          simp [Finset.sum_apply, Pi.single_apply]
        rw [hlin, hs]
        rfl
      have hw_eq : ∑ j : Fin p, w j • ((0 : A → ℝ), Pi.single j (1 : ℝ)) = (0, w) := by
        have hlin : (∑ j : Fin p, w j • ((0 : A → ℝ), Pi.single j (1 : ℝ))) =
            LinearMap.inr ℝ (A → ℝ) (Fin p → ℝ) (∑ j : Fin p, w j • Pi.single j (1 : ℝ)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul]
          rfl
        have hs : ∑ j : Fin p, w j • Pi.single j (1 : ℝ) = w := by
          ext j'
          simp [Finset.sum_apply, Pi.single_apply]
        rw [hlin, hs]
        rfl
      have huw : (u, w) = (∑ i : A, u i • (Pi.single i (1 : ℝ), (0 : Fin p → ℝ))) +
          ∑ j : Fin p, w j • ((0 : A → ℝ), Pi.single j (1 : ℝ)) := by
        rw [hu_eq, hw_eq]
        exact Prod.ext (add_zero u).symm (zero_add w).symm
      conv_lhs => rw [huw]
      rw [map_add, map_sum, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul]
    have hα_zero : α = 0 := by
      refine hmfcq.1 α fun d hd ↦ ?_
      have h0 := hMd d
      change ψ (fun i : A ↦ ⟪P.linA i.1, d⟫_ℝ, fun j ↦ ⟪gradient (P.eqCon j) xStar, d⟫_ℝ) = 0
        at h0
      rw [hψ_eval] at h0
      have hle : ∑ i : A, ⟪P.linA i.1, d⟫_ℝ * γ i ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hd i.1 i.2) (hγ i)
      have hge : 0 ≤ ∑ j : Fin p, ⟪gradient (P.eqCon j) xStar, d⟫_ℝ * α j := by linarith
      have hdot : ∑ j : Fin p, ⟪gradient (P.eqCon j) xStar, d⟫_ℝ * α j =
          ⟪∑ j : Fin p, α j • gradient (P.eqCon j) xStar, d⟫_ℝ := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, mul_comm]
      linarith [hdot]
    have hβ0 : ψ ((0 : A → ℝ), β) = 0 := by
      rw [hψ_eval, hα_zero]
      simp
    linarith
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).1 hmem
  let d : E := ∑ k : Fin n,
    ((c (Sum.inl (Sum.inl k)) : ℝ) - (c (Sum.inl (Sum.inr k)) : ℝ)) • e k
  have hc_sum : ∑ x : κ, (c x : ℝ) • gen x = ((0 : A → ℝ), β) := by
    simpa [Nonneg.coe_smul] using hc
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hc_sum
  have hM_part :
      (∑ k : Fin n, (c (Sum.inl (Sum.inl k)) : ℝ) • M (e k)) +
        (∑ k : Fin n, (c (Sum.inl (Sum.inr k)) : ℝ) • (-M (e k))) = M d := by
    dsimp only [d]
    rw [map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, sub_smul, smul_neg, sub_eq_add_neg]
  have hA_part :
      ∑ i : A, (c (Sum.inr i) : ℝ) • (Pi.single i (1 : ℝ), (0 : Fin p → ℝ)) =
        (fun i : A ↦ (c (Sum.inr i) : ℝ), (0 : Fin p → ℝ)) := by
    let a : A → ℝ := fun i ↦ (c (Sum.inr i) : ℝ)
    have hlin : (∑ i : A, a i • (Pi.single i (1 : ℝ), (0 : Fin p → ℝ))) =
        LinearMap.inl ℝ (A → ℝ) (Fin p → ℝ) (∑ i : A, a i • Pi.single i (1 : ℝ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      rfl
    have hs : ∑ i : A, a i • Pi.single i (1 : ℝ) = a := by
      ext i'
      simp [Finset.sum_apply, Pi.single_apply]
    rw [show (∑ i : A, (c (Sum.inr i) : ℝ) • (Pi.single i (1 : ℝ), (0 : Fin p → ℝ))) =
        ∑ i : A, a i • (Pi.single i (1 : ℝ), (0 : Fin p → ℝ)) from rfl, hlin, hs]
    rfl
  simp only [gen, Sum.elim_inl, Sum.elim_inr] at hc_sum
  rw [hM_part, hA_part] at hc_sum
  refine ⟨d, fun i hi ↦ ?_, ?_⟩
  · have hfst := congr_fun (congr_arg Prod.fst hc_sum) ⟨i, hi⟩
    change ⟪P.linA i, d⟫_ℝ + (c (Sum.inr ⟨i, hi⟩) : ℝ) = 0 at hfst
    linarith [(c (Sum.inr ⟨i, hi⟩)).2]
  · have hsnd : J d + 0 = β := congr_arg Prod.snd hc_sum
    rw [add_zero] at hsnd
    exact hsnd

private theorem inner_gradient_obj_nonneg_of_tangent_pos_dir (P : ProblemP n m p q)
    (hReg : P.IsRegularProblem) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ P.feasibleSet)
    (hmin : IsLocalMinOn P.obj P.feasibleSet xStar)
    (w : Fin p → EuclideanSpace ℝ (Fin n)) (dEps : EuclideanSpace ℝ (Fin n))
    (hw : ∀ k, w k ∈ P.tangentCone xStar)
    (hJ_w : ∀ k j, ⟪gradient (P.eqCon j) xStar, w k⟫_ℝ = (Pi.single k (1 : ℝ) : Fin p → ℝ) j)
    (hJ_dEps : ∀ j, ⟪gradient (P.eqCon j) xStar, dEps⟫_ℝ = 0)
    (hdEps_I : ∀ l ∈ P.IPlus xStar, ⟪gradient (P.ineq l) xStar, dEps⟫_ℝ < 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hdecomp : ∀ t : ℝ, xStar + t • dEps =
      xStar + t • (dEps - δ • ∑ k, w k) + ∑ k, (δ * t) • w k)
    (hdRem_T : dEps - δ • ∑ k, w k ∈ P.tangentCone xStar) :
    0 ≤ ⟪gradient P.obj xStar, dEps⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin n)
  let aff : ℝ × (Fin p → ℝ) → E := fun q ↦ xStar + q.1 • dEps + ∑ k : Fin p, q.2 k • w k
  let L : ℝ × (Fin p → ℝ) →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin p → ℝ)).smulRight dEps +
      ∑ k : Fin p,
        ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin p) (φ := fun _ ↦ ℝ) k).comp
          (ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ))).smulRight (w k)
  have haff_eq : ∀ q, aff q = xStar + L q := fun q ↦ by
    dsimp only [aff, L]
    simp only [add_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply]
    abel
  have haff0 : aff (0, 0) = xStar := by simp [aff]
  have haff_deriv : HasStrictFDerivAt aff L (0, 0) := by
    have h : HasStrictFDerivAt (fun q ↦ xStar + L q) (0 + L) (0, 0) :=
      (hasStrictFDerivAt_const xStar (0, 0)).fun_add L.hasStrictFDerivAt
    have hfun : (fun q ↦ xStar + L q) = aff := funext fun q ↦ (haff_eq q).symm
    rwa [hfun, zero_add] at h
  let Φ : ℝ × (Fin p → ℝ) → (Fin p → ℝ) := fun q j ↦ P.eqCon j (aff q)
  have hΦ_deriv : HasStrictFDerivAt Φ (ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ)) (0, 0) := by
    have hpi : HasStrictFDerivAt Φ
        (ContinuousLinearMap.pi fun j : Fin p ↦
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin p) (φ := fun _ ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ))) (0, 0) := by
      refine hasStrictFDerivAt_pi.2 fun j ↦ ?_
      have heq_j : HasStrictFDerivAt (P.eqCon j) (fderiv ℝ (P.eqCon j) xStar) (aff (0, 0)) := by
        rw [haff0]
        exact (hReg.2.2 j).contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
      have hcomp := heq_j.comp (0, 0) haff_deriv
      have hlin : (fderiv ℝ (P.eqCon j) xStar).comp L =
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin p) (φ := fun _ ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ)) := by
        refine ContinuousLinearMap.ext fun ⟨t, u⟩ ↦ ?_
        have hL : L (t, u) = t • dEps + ∑ k : Fin p, u k • w k := by
          dsimp only [L]
          simp [add_apply, sum_apply]
        have hR : ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin p) (φ := fun _ ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ))) (t, u) = u j := rfl
        rw [ContinuousLinearMap.comp_apply, hL, hR,
          (hReg.differentiable_eqCon j xStar).hasGradientAt.fderiv_apply,
          inner_add_right, real_inner_smul_right, hJ_dEps j, mul_zero, zero_add, inner_sum]
        simp only [real_inner_smul_right, hJ_w, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simpa [Φ, hlin] using hcomp
    have hderiv_eq : ContinuousLinearMap.pi (fun j : Fin p ↦
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin p) (φ := fun _ ↦ ℝ) j).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ))) =
        ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ) := by
      refine ContinuousLinearMap.ext fun ⟨t, u⟩ ↦ ?_
      funext j
      simp
    rwa [hderiv_eq] at hpi
  let φ : ImplicitFunctionData ℝ (ℝ × (Fin p → ℝ)) (Fin p → ℝ) ℝ :=
    { leftFun := Φ
      leftDeriv := ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ)
      rightFun := Prod.fst
      rightDeriv := ContinuousLinearMap.fst ℝ ℝ (Fin p → ℝ)
      pt := (0, 0)
      hasStrictFDerivAt_leftFun := hΦ_deriv
      hasStrictFDerivAt_rightFun :=
        (ContinuousLinearMap.fst ℝ ℝ (Fin p → ℝ)).hasStrictFDerivAt
      range_leftDeriv := LinearMap.range_eq_top.2 fun u ↦ ⟨(0, u), rfl⟩
      range_rightDeriv := LinearMap.range_eq_top.2 fun t ↦ ⟨(t, 0), rfl⟩
      isCompl_ker := by
        constructor
        · rw [disjoint_iff_inf_le]
          rintro ⟨t, u⟩ ⟨ht, hu⟩
          change u = 0 at ht
          change t = 0 at hu
          exact Prod.ext hu ht
        · rw [codisjoint_iff_le_sup]
          rintro ⟨t, u⟩ _
          rw [Submodule.mem_sup]
          refine ⟨(t, 0), rfl, (0, u), rfl, Prod.ext (add_zero t) (zero_add u)⟩ }
  have hΦ0 : Φ (0, 0) = 0 := by
    funext j
    simp only [Φ, haff0]
    exact hxStar.2.2 j
  let ψ : ℝ → ℝ × (Fin p → ℝ) := φ.implicitFunction (0 : Fin p → ℝ)
  have hψ0 : ψ 0 = (0, 0) := by
    have h0 : φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun φ.pt) = φ.pt :=
      φ.implicitFunction_apply_image.self_of_nhds
    simpa [ψ, φ, hΦ0] using h0
  have hψ_deriv : HasStrictFDerivAt ψ (ContinuousLinearMap.inl ℝ ℝ (Fin p → ℝ)) 0 := by
    have h := φ.hasStrictFDerivAt_implicitFunction (ContinuousLinearMap.inl ℝ ℝ (Fin p → ℝ))
      (by ext; simp [φ]) (by ext; simp [φ])
    simpa [ψ, φ, hΦ0] using h
  let u : ℝ → Fin p → ℝ := fun t ↦ (ψ t).2
  have hu0 : u 0 = 0 := by simp [u, hψ0]
  have hu_deriv : HasDerivAt u 0 0 := by
    have h := (ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ)).hasStrictFDerivAt.comp 0 hψ_deriv
    have h0 : ((ContinuousLinearMap.snd ℝ ℝ (Fin p → ℝ)).comp
        (ContinuousLinearMap.inl ℝ ℝ (Fin p → ℝ))) = 0 := by ext; simp
    rw [h0] at h
    exact h.hasFDerivAt.hasDerivAt
  have hψ_eq : ∀ᶠ t in 𝓝 (0 : ℝ), ψ t = (t, u t) ∧ Φ (t, u t) = 0 := by
    have htend : Tendsto (fun t : ℝ ↦ ((0 : Fin p → ℝ), t)) (𝓝 0) (𝓝 (φ.prodFun φ.pt)) := by
      have h0 : φ.prodFun φ.pt = ((0 : Fin p → ℝ), (0 : ℝ)) := by simp [φ, hΦ0]
      rw [h0]
      exact tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [htend.eventually φ.leftFun_implicitFunction,
      htend.eventually φ.rightFun_implicitFunction] with t hl hr
    have hfst : (ψ t).1 = t := hr
    have hpair : ψ t = (t, u t) := Prod.ext hfst rfl
    refine ⟨hpair, ?_⟩
    simpa [φ, ψ, hpair] using hl
  let γ : ℝ → E := fun t ↦ aff (t, u t)
  have hγ0 : γ 0 = xStar := by simp [γ, aff, hu0]
  have hγ_deriv : HasDerivAt γ dEps 0 := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ xStar + t • dEps) dEps 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const dEps).const_add xStar
      simpa using h
    have hd2 : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin p, u t k • w k) 0 0 := by
      have hk : ∀ k : Fin p, HasDerivAt (fun t : ℝ ↦ u t k • w k) 0 0 := fun k ↦ by
        have huk : HasDerivAt (fun t : ℝ ↦ u t k) 0 0 := by
          have h := ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin p) (φ := fun _ ↦ ℝ)
            k).hasFDerivAt.comp 0 hu_deriv.hasFDerivAt).hasDerivAt
          simpa [Function.comp_def] using h
        simpa using huk.smul_const (w k)
      simpa using HasDerivAt.fun_sum fun k _ ↦ hk k
    simpa [γ, aff] using hd1.fun_add hd2
  have hγ_cont : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 xStar) := by
    simpa [hγ0] using hγ_deriv.continuousAt.tendsto
  have hu_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k : Fin p, 0 ≤ δ * t + u t k := by
    refine Filter.eventually_all.2 fun k ↦ ?_
    have huk : HasDerivAt (fun t : ℝ ↦ u t k) 0 0 := by
      have h := ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin p) (φ := fun _ ↦ ℝ)
        k).hasFDerivAt.comp 0 hu_deriv.hasFDerivAt).hasDerivAt
      simpa [Function.comp_def] using h
    have hslope : Tendsto (fun t : ℝ ↦ u t k / t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine ((hasDerivAt_iff_tendsto_slope.1 huk).mono_left
        (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _
      simp [slope_def_field, hu0]
    filter_upwards [hslope.eventually (Ioi_mem_nhds (neg_lt_zero.2 hδ)),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hlt ht
    have h1 : -δ * t < (u t k / t) * t := mul_lt_mul_of_pos_right hlt ht
    rw [div_mul_cancel₀ _ ht.ne'] at h1
    linarith
  have hγ_poly : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ P.polyhedron := by
    have hinact : ∀ i : Fin q, i ∉ P.activeSet xStar →
        ∀ᶠ t in 𝓝 (0 : ℝ), ⟪P.linA i, γ t⟫_ℝ ≤ P.linB i := fun i hi ↦ by
      have hlt : ⟪P.linA i, xStar⟫_ℝ < P.linB i :=
        lt_of_le_of_ne (hxStar.1 i) fun heq ↦ hi ((mem_activeSet_iff P xStar).2 heq)
      have hc : Tendsto (fun t ↦ ⟪P.linA i, γ t⟫_ℝ) (𝓝 0) (𝓝 ⟪P.linA i, xStar⟫_ℝ) :=
        ((continuous_const.inner continuous_id).tendsto xStar).comp hγ_cont
      exact (hc.eventually (Iio_mem_nhds hlt)).mono fun _ h ↦ h.le
    have hall_inact : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : Fin q, i ∉ P.activeSet xStar →
        ⟪P.linA i, γ t⟫_ℝ ≤ P.linB i :=
      nhdsWithin_le_nhds (Filter.eventually_all.2 fun i ↦ by
        by_cases hi : i ∈ P.activeSet xStar
        · exact Eventually.of_forall fun _ hnot ↦ absurd hi hnot
        · exact (hinact i hi).mono fun _ h _ ↦ h)
    filter_upwards [hu_pos, hall_inact, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with
      t hut hinact_t ht i
    by_cases hi : i ∈ P.activeSet xStar
    · have hγ_eq : γ t = xStar + t • (dEps - δ • ∑ k, w k) + ∑ k, (δ * t + u t k) • w k := by
        calc
          γ t = (xStar + t • dEps) + ∑ k, u t k • w k := rfl
          _ = xStar + t • (dEps - δ • ∑ k, w k) +
                ((∑ k, (δ * t) • w k) + ∑ k, u t k • w k) := by
              rw [hdecomp t, add_assoc]
          _ = xStar + t • (dEps - δ • ∑ k, w k) + ∑ k, (δ * t + u t k) • w k := by
              rw [← Finset.sum_add_distrib]
              congr 1
              exact Finset.sum_congr rfl fun k _ ↦ (add_smul _ _ _).symm
      rw [hγ_eq, inner_add_right, inner_add_right, (mem_activeSet_iff P xStar).1 hi,
        real_inner_smul_right, inner_sum]
      have h1 : t * ⟪P.linA i, dEps - δ • ∑ k, w k⟫_ℝ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht.le (hdRem_T i hi)
      have h2 : ∑ k : Fin p, ⟪P.linA i, (δ * t + u t k) • w k⟫_ℝ ≤ 0 :=
        Finset.sum_nonpos fun k _ ↦ by
          rw [real_inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos (hut k) (hw k i hi)
      linarith
    · exact hinact_t i hi
  have hγ_ineq : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ l : Fin m, P.ineq l (γ t) ≤ 0 := by
    refine Filter.eventually_all.2 fun l ↦ ?_
    by_cases hl : l ∈ P.IPlus xStar
    · have hl0 : P.ineq l xStar = 0 := ineq_eq_zero_of_mem_IPlus hxStar hl
      have hd : HasDerivAt (fun t ↦ P.ineq l (γ t)) ⟪gradient (P.ineq l) xStar, dEps⟫_ℝ 0 := by
        have hf : HasFDerivAt (P.ineq l) (fderiv ℝ (P.ineq l) xStar) (γ 0) := by
          rw [hγ0]
          exact (hReg.differentiable_ineq l xStar).hasFDerivAt
        have hcomp := hf.comp_hasDerivAt 0 hγ_deriv
        rwa [(hReg.differentiable_ineq l xStar).hasGradientAt.fderiv_apply] at hcomp
      have hslope : Tendsto (fun t : ℝ ↦ P.ineq l (γ t) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient (P.ineq l) xStar, dEps⟫_ℝ) := by
        refine ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
          (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr' ?_
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _
        simp [slope_def_field, hγ0, hl0]
      filter_upwards [hslope.eventually (Iio_mem_nhds (hdEps_I l hl)),
        self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hlt ht
      have := mul_lt_mul_of_pos_right hlt ht
      rw [div_mul_cancel₀ _ ht.ne', zero_mul] at this
      exact this.le
    · have hl_lt : P.ineq l xStar < 0 := lt_of_not_ge (by simpa [mem_IPlus_iff] using hl)
      have hc : Tendsto (fun t ↦ P.ineq l (γ t)) (𝓝 0) (𝓝 (P.ineq l xStar)) :=
        ((hReg.continuous_ineq l).tendsto xStar).comp hγ_cont
      exact nhdsWithin_le_nhds ((hc.eventually (Iio_mem_nhds hl_lt)).mono fun _ h ↦ h.le)
  have hγ_feas : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ P.feasibleSet := by
    filter_upwards [hγ_poly, hγ_ineq, nhdsWithin_le_nhds hψ_eq] with t htP htI ⟨_, htE⟩
    exact ⟨htP, htI, fun j ↦ congr_fun htE j⟩
  have hobj_deriv : HasDerivAt (P.obj ∘ γ) ⟪gradient P.obj xStar, dEps⟫_ℝ 0 := by
    have hf : HasFDerivAt P.obj (fderiv ℝ P.obj xStar) (γ 0) := by
      rw [hγ0]
      exact (hReg.differentiable_obj xStar).hasFDerivAt
    have hcomp := hf.comp_hasDerivAt 0 hγ_deriv
    rwa [(hReg.differentiable_obj xStar).hasGradientAt.fderiv_apply] at hcomp
  have hslope : Tendsto (fun t : ℝ ↦ (P.obj (γ t) - P.obj xStar) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient P.obj xStar, dEps⟫_ℝ) := by
    refine ((hasDerivAt_iff_tendsto_slope.1 hobj_deriv).mono_left
      (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _
    simp [slope_def_field, hγ0]
  have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝[P.feasibleSet] xStar) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ_cont.mono_left nhdsWithin_le_nhds, hγ_feas⟩
  refine ge_of_tendsto hslope ?_
  filter_upwards [htend.eventually hmin, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht0
  exact div_nonneg (sub_nonneg.2 ht) ht0.le

private theorem inner_gradient_obj_nonneg_of_cone (P : ProblemP n m p q) (hReg : P.IsRegularProblem)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ P.feasibleSet)
    (hmin : IsLocalMinOn P.obj P.feasibleSet xStar) (hmfcq : P.HasMFCQ xStar)
    {d : EuclideanSpace ℝ (Fin n)} (hdT : d ∈ P.tangentCone xStar)
    (hdI : ∀ l ∈ P.IPlus xStar, ⟪gradient (P.ineq l) xStar, d⟫_ℝ ≤ 0)
    (hdE : ∀ j : Fin p, ⟪gradient (P.eqCon j) xStar, d⟫_ℝ = 0) :
    0 ≤ ⟪gradient P.obj xStar, d⟫_ℝ := by
  have hw_ex : ∀ k : Fin p, ∃ w ∈ P.tangentCone xStar,
      (fun j : Fin p ↦ ⟪gradient (P.eqCon j) xStar, w⟫_ℝ) = Pi.single k (1 : ℝ) :=
    fun k ↦ exists_mem_tangentCone_eq_jacobian P hmfcq (Pi.single k (1 : ℝ))
  choose w hwT hwJ using hw_ex
  obtain ⟨w₀, hw₀T, hw₀J⟩ :=
    exists_mem_tangentCone_eq_jacobian P hmfcq (-∑ k : Fin p, Pi.single k (1 : ℝ))
  obtain ⟨d₀, hd₀T, hd₀I, hd₀E⟩ := hmfcq.2
  let wSum := w₀ + ∑ k : Fin p, w k
  have hwSumE : ∀ j : Fin p, ⟪gradient (P.eqCon j) xStar, wSum⟫_ℝ = 0 := fun j ↦ by
    dsimp only [wSum]
    rw [inner_add_right, inner_sum]
    have h1 := congr_fun hw₀J j
    have h2 : ∑ k : Fin p, ⟪gradient (P.eqCon j) xStar, w k⟫_ℝ =
        ∑ k : Fin p, (Pi.single k (1 : ℝ) : Fin p → ℝ) j :=
      Finset.sum_congr rfl fun k _ ↦ congr_fun (hwJ k) j
    rw [h1, h2, Pi.neg_apply, Finset.sum_apply, neg_add_cancel]
  have hε_pos : ∀ ε : ℝ, 0 < ε → 0 ≤ ⟪gradient P.obj xStar, d + ε • d₀⟫_ℝ := by
    intro ε hε
    have hstrict : ∀ l ∈ P.IPlus xStar,
        ⟪gradient (P.ineq l) xStar, d + ε • d₀⟫_ℝ < 0 := fun l hl ↦ by
      rw [inner_add_right, real_inner_smul_right]
      exact add_lt_of_le_of_neg (hdI l hl) (mul_neg_of_pos_of_neg hε (hd₀I l hl))
    have hev_I : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ l ∈ P.IPlus xStar,
        ⟪gradient (P.ineq l) xStar, d + ε • d₀ + δ • wSum⟫_ℝ < 0 :=
      Filter.eventually_all.2 fun l ↦ by
        by_cases hl : l ∈ P.IPlus xStar
        · have hc : Continuous (fun δ : ℝ ↦
              ⟪gradient (P.ineq l) xStar, d + ε • d₀ + δ • wSum⟫_ℝ) :=
            continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
          have ht : Tendsto
              (fun δ : ℝ ↦ ⟪gradient (P.ineq l) xStar, d + ε • d₀ + δ • wSum⟫_ℝ)
              (𝓝 (0 : ℝ)) (𝓝 ⟪gradient (P.ineq l) xStar, d + ε • d₀⟫_ℝ) := by
            simpa using hc.tendsto (0 : ℝ)
          exact nhdsWithin_le_nhds ((ht.eventually (Iio_mem_nhds (hstrict l hl))).mono
            fun _ h _ ↦ h)
        · exact Eventually.of_forall fun _ hnot ↦ absurd hnot hl
    have hev_nonneg : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        0 ≤ ⟪gradient P.obj xStar, d + ε • d₀ + δ • wSum⟫_ℝ := by
      filter_upwards [hev_I, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδI hδ
      let dEps := d + ε • d₀ + δ • wSum
      have hJ_dEps : ∀ j : Fin p, ⟪gradient (P.eqCon j) xStar, dEps⟫_ℝ = 0 := fun j ↦ by
        dsimp only [dEps]
        rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hdE j, hd₀E j, hwSumE j, mul_zero, mul_zero, add_zero, add_zero]
      have hdRem_T : dEps - δ • ∑ k, w k ∈ P.tangentCone xStar := by
        have hrem : dEps - δ • ∑ k, w k = d + ε • d₀ + δ • w₀ := by
          dsimp only [dEps, wSum]
          rw [smul_add]
          abel
        rw [hrem]
        exact P.add_mem_tangentCone xStar
          (P.add_mem_tangentCone xStar hdT (P.smul_mem_tangentCone xStar hε.le hd₀T))
          (P.smul_mem_tangentCone xStar hδ.le hw₀T)
      have hdecomp : ∀ t : ℝ, xStar + t • dEps =
          xStar + t • (dEps - δ • ∑ k, w k) + ∑ k, (δ * t) • w k := fun t ↦ by
        rw [smul_sub, sub_eq_add_neg, add_assoc, add_assoc]
        congr 1
        have hsum_w : (∑ k : Fin p, (δ * t) • w k) = t • δ • ∑ k : Fin p, w k := by
          rw [Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_smul, mul_comm δ t]
        rw [hsum_w]
        abel
      exact inner_gradient_obj_nonneg_of_tangent_pos_dir P hReg hxStar hmin w dEps hwT
        (fun k j ↦ congr_fun (hwJ k) j) hJ_dEps hδI hδ hdecomp hdRem_T
    have hc_obj : Tendsto (fun δ : ℝ ↦ ⟪gradient P.obj xStar, d + ε • d₀ + δ • wSum⟫_ℝ)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient P.obj xStar, d + ε • d₀⟫_ℝ) := by
      have hc : Continuous (fun δ : ℝ ↦ ⟪gradient P.obj xStar, d + ε • d₀ + δ • wSum⟫_ℝ) :=
        continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
      have ht : Tendsto (fun δ : ℝ ↦ ⟪gradient P.obj xStar, d + ε • d₀ + δ • wSum⟫_ℝ)
          (𝓝 (0 : ℝ)) (𝓝 ⟪gradient P.obj xStar, d + ε • d₀⟫_ℝ) := by
        simpa using hc.tendsto (0 : ℝ)
      exact ht.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hc_obj hev_nonneg
  have hc_eps : Tendsto (fun ε : ℝ ↦ ⟪gradient P.obj xStar, d + ε • d₀⟫_ℝ)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient P.obj xStar, d⟫_ℝ) := by
    have hc : Continuous (fun ε : ℝ ↦ ⟪gradient P.obj xStar, d + ε • d₀⟫_ℝ) :=
      continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
    have ht : Tendsto (fun ε : ℝ ↦ ⟪gradient P.obj xStar, d + ε • d₀⟫_ℝ)
        (𝓝 (0 : ℝ)) (𝓝 ⟪gradient P.obj xStar, d⟫_ℝ) := by
      simpa using hc.tendsto (0 : ℝ)
    exact ht.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hc_eps ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
  exact hε_pos ε hε

/-- **KKT first-order necessity under MFCQ**: every local minimizer `xStar ∈ P.feasibleSet`
of a `C¹` problem satisfying `P.HasMFCQ xStar` is a KKT stationary point. -/
theorem prop_bert (P : ProblemP n m p q) (hReg : P.IsRegularProblem)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ P.feasibleSet)
    (hmin : IsLocalMinOn P.obj P.feasibleSet xStar) (hmfcq : P.HasMFCQ xStar) :
    P.IsStationaryPoint xStar := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let A := {i : Fin q // i ∈ P.activeSet xStar}
  let I := {l : Fin m // l ∈ P.IPlus xStar}
  let κ := (A ⊕ I) ⊕ (Fin p ⊕ Fin p)
  let toDual := InnerProductSpace.toDual ℝ E
  let f : κ → StrongDual ℝ E :=
    Sum.elim
      (Sum.elim (fun i : A ↦ toDual (-P.linA i.1))
        (fun l : I ↦ toDual (-gradient (P.ineq l.1) xStar)))
      (Sum.elim (fun j : Fin p ↦ toDual (gradient (P.eqCon j) xStar))
        (fun j : Fin p ↦ toDual (-gradient (P.eqCon j) xStar)))
  let g : StrongDual ℝ E := toDual (gradient P.obj xStar)
  have hnonneg : ∀ d : E, (∀ k : κ, 0 ≤ f k d) → 0 ≤ g d := by
    intro d hd
    have hdT : d ∈ P.tangentCone xStar := fun i hi ↦ by
      have h := hd (Sum.inl (Sum.inl ⟨i, hi⟩))
      simp only [f, Sum.elim_inl, toDual, InnerProductSpace.toDual_apply_apply,
        inner_neg_left] at h
      linarith
    have hdI : ∀ l ∈ P.IPlus xStar, ⟪gradient (P.ineq l) xStar, d⟫_ℝ ≤ 0 := fun l hl ↦ by
      have h := hd (Sum.inl (Sum.inr ⟨l, hl⟩))
      simp only [f, Sum.elim_inl, Sum.elim_inr, toDual, InnerProductSpace.toDual_apply_apply,
        inner_neg_left] at h
      linarith
    have hdE : ∀ j : Fin p, ⟪gradient (P.eqCon j) xStar, d⟫_ℝ = 0 := fun j ↦ by
      have h1 := hd (Sum.inr (Sum.inl j))
      have h2 := hd (Sum.inr (Sum.inr j))
      simp only [f, Sum.elim_inr, Sum.elim_inl, toDual, InnerProductSpace.toDual_apply_apply,
        inner_neg_left] at h1 h2
      linarith
    dsimp only [g]
    rw [InnerProductSpace.toDual_apply_apply]
    exact inner_gradient_obj_nonneg_of_cone P hReg hxStar hmin hmfcq hdT hdI hdE
  obtain ⟨c, hc_nonneg, hcsum⟩ :=
    Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg f g hnonneg
  have hgrad_sum :
      (∑ i : A, c (Sum.inl (Sum.inl i)) • (-P.linA i.1)) +
        (∑ l : I, c (Sum.inl (Sum.inr l)) • (-gradient (P.ineq l.1) xStar)) +
        ((∑ j : Fin p, c (Sum.inr (Sum.inl j)) • gradient (P.eqCon j) xStar) +
          (∑ j : Fin p, c (Sum.inr (Sum.inr j)) • (-gradient (P.eqCon j) xStar))) =
        gradient P.obj xStar := by
    apply toDual.injective
    rw [map_add, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
    simp only [map_smul]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hcsum
    simpa [f, g] using hcsum
  let lam : Fin m → ℝ := fun l ↦
    if hl : l ∈ P.IPlus xStar then c (Sum.inl (Sum.inr ⟨l, hl⟩)) else 0
  let μ : Fin p → ℝ := fun j ↦ c (Sum.inr (Sum.inr j)) - c (Sum.inr (Sum.inl j))
  have hlam_nonneg : ∀ l, 0 ≤ lam l := fun l ↦ by
    dsimp only [lam]
    split_ifs with hl
    · exact hc_nonneg _
    · exact le_rfl
  have hlam_zero : ∀ l ∉ P.IPlus xStar, lam l = 0 := fun l hl ↦ by
    dsimp only [lam]
    exact dite_eq_right hl
  have hsum_ineq : ∑ l : Fin m, lam l • gradient (P.ineq l) xStar =
      ∑ l : I, c (Sum.inl (Sum.inr l)) • gradient (P.ineq l.1) xStar := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin m ↦ l ∈ P.IPlus xStar)]
    have h0 : ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ l ∉ P.IPlus xStar),
        lam l • gradient (P.ineq l) xStar = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        rw [hlam_zero l (Finset.mem_filter.1 hl).2, zero_smul]
    rw [h0, add_zero]
    have hsub : ∑ l ∈ P.IPlus xStar, lam l • gradient (P.ineq l) xStar =
        ∑ l : I, lam l.1 • gradient (P.ineq l.1) xStar :=
      Finset.sum_subtype (P.IPlus xStar) (fun _ ↦ Iff.rfl)
        (fun l ↦ lam l • gradient (P.ineq l) xStar)
    have hsub' : ∑ l : I, lam l.1 • gradient (P.ineq l.1) xStar =
        ∑ l : I, c (Sum.inl (Sum.inr l)) • gradient (P.ineq l.1) xStar :=
      Finset.sum_congr rfl fun l _ ↦ by
        dsimp only [lam]
        rw [dite_eq_left l.2]
    have hfilt : Finset.univ.filter (fun l : Fin m ↦ l ∈ P.IPlus xStar) = P.IPlus xStar := by
      ext l
      simp
    rw [hfilt, hsub, hsub']
  have hsum_eq : ∑ j : Fin p, μ j • gradient (P.eqCon j) xStar =
      (∑ j : Fin p, c (Sum.inr (Sum.inr j)) • gradient (P.eqCon j) xStar) -
        (∑ j : Fin p, c (Sum.inr (Sum.inl j)) • gradient (P.eqCon j) xStar) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [μ]
    rw [sub_smul]
  have hL_eq : gradient (fun z ↦ P.lagrangian z lam μ) xStar =
      ∑ i : A, c (Sum.inl (Sum.inl i)) • (-P.linA i.1) := by
    rw [P.gradient_lagrangian lam μ (hReg.differentiable_obj xStar)
      (fun l ↦ hReg.differentiable_ineq l xStar) (fun j ↦ hReg.differentiable_eqCon j xStar)]
    rw [hsum_ineq, hsum_eq]
    have h1 : (∑ l : I, c (Sum.inl (Sum.inr l)) • (-gradient (P.ineq l.1) xStar)) =
        -(∑ l : I, c (Sum.inl (Sum.inr l)) • gradient (P.ineq l.1) xStar) := by
      simp [Finset.sum_neg_distrib]
    have h2 : (∑ j : Fin p, c (Sum.inr (Sum.inr j)) • (-gradient (P.eqCon j) xStar)) =
        -(∑ j : Fin p, c (Sum.inr (Sum.inr j)) • gradient (P.eqCon j) xStar) := by
      simp [Finset.sum_neg_distrib]
    have hobj_eq : gradient P.obj xStar =
        (∑ i : A, c (Sum.inl (Sum.inl i)) • (-P.linA i.1)) -
          (∑ l : I, c (Sum.inl (Sum.inr l)) • gradient (P.ineq l.1) xStar) +
          ((∑ j : Fin p, c (Sum.inr (Sum.inl j)) • gradient (P.eqCon j) xStar) -
            (∑ j : Fin p, c (Sum.inr (Sum.inr j)) • gradient (P.eqCon j) xStar)) := by
      rw [← hgrad_sum, h1, h2]
      abel
    rw [hobj_eq]
    abel
  refine P.isStationaryPoint_of_tangentCone_of_not_mem_IPlus (μ := μ) hxStar hlam_nonneg hlam_zero
    fun d hd ↦ ?_
  rw [hL_eq, sum_inner]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [real_inner_smul_left, inner_neg_left]
  exact mul_nonneg (hc_nonneg _) (neg_nonneg.2 (hd i.1 i.2))

end BertsekasKKT

/-! ### 3. Feasible Step Extraction on Merit Failure -/

section Feasibility

variable {n m p q : ℕ}

/-- Given an iterate `x ∈ P.polyhedron ∩ P.strictOmegaInt x₀` and a step `αBar ≥ 0` with
`x + αBar • d ∈ P.polyhedron` whose trial point fails sufficient decrease
`Z(x; ρBar) - ξ(αBar) < Z(x + αBar • d; ρBar)` (including the case `Z = +∞`), there exists a
positive step `αHat ∈ (0, αBar]` such that `x + α • d ∈ P.polyhedron ∩ P.strictOmegaInt x₀` for
all `α ∈ (0, αHat]` and `Z(x; ρBar) - ξ(αHat) < Z(x + αHat • d; ρBar)`. -/
theorem prop_feasibility (P : ProblemP n m p q) (hObj : Continuous P.obj)
    (hIneq : ∀ l, Continuous (P.ineq l))
    {x₀ x d : EuclideanSpace ℝ (Fin n)} {ρBar ν αBar : ℝ} {ξ : ℝ → ℝ}
    (hρ : 0 < ρBar) (hξ : IsForcingFunction ξ)
    (hxP : x ∈ P.polyhedron) (hxI : x ∈ P.strictOmegaInt x₀) (hαBar : 0 ≤ αBar)
    (hxdP : x + αBar • d ∈ P.polyhedron)
    (hfail : P.meritFunction x₀ ρBar ν x - (ξ αBar : EReal) <
      P.meritFunction x₀ ρBar ν (x + αBar • d)) :
    ∃ αHat : ℝ, 0 < αHat ∧ αHat ≤ αBar ∧
      (∀ α ∈ Set.Ioc 0 αHat, x + α • d ∈ P.polyhedron) ∧
      (∀ α ∈ Set.Ioc 0 αHat, x + α • d ∈ P.strictOmegaInt x₀) ∧
      P.meritFunction x₀ ρBar ν x - (ξ αHat : EReal) <
        P.meritFunction x₀ ρBar ν (x + αHat • d) := by
  rcases eq_or_lt_of_le hαBar with rfl | hαBar_pos
  · exfalso
    rw [zero_smul, add_zero, hξ.zero_eq] at hfail
    simp only [EReal.coe_zero, sub_zero] at hfail
    exact lt_irrefl _ hfail
  have hseg_poly : ∀ α ∈ Set.Icc (0 : ℝ) αBar, x + α • d ∈ P.polyhedron := by
    intro α hα
    have hcomb : (1 - α / αBar) • x + (α / αBar) • (x + αBar • d) = x + α • d := by
      rw [smul_add, smul_smul, div_mul_cancel₀ α hαBar_pos.ne', ← add_assoc, ← add_smul,
        sub_add_cancel, one_smul]
    rw [← hcomb]
    exact P.convex_polyhedron hxP hxdP (sub_nonneg.2 (div_le_one_of_le₀ hα.2 hαBar_pos.le))
      (div_nonneg hα.1 hαBar_pos.le) (sub_add_cancel _ _)
  by_cases hall : ∀ α ∈ Set.Ioc (0 : ℝ) αBar, x + α • d ∈ P.strictOmegaInt x₀
  · exact ⟨αBar, hαBar_pos, le_rfl, fun α hα ↦ hseg_poly α ⟨hα.1.le, hα.2⟩, hall, hfail⟩
  push Not at hall
  obtain ⟨αBad, hαBad_mem, hαBad_not⟩ := hall
  simp only [mem_strictOmegaInt_iff, not_forall, not_lt] at hαBad_not
  obtain ⟨lBad, hlBad, hleBad⟩ := hαBad_not
  let S : Set ℝ := {α ∈ Set.Icc (0 : ℝ) αBar | ∃ l ∈ P.Gint x₀, 0 ≤ P.ineq l (x + α • d)}
  have hS_ne : S.Nonempty := ⟨αBad, ⟨hαBad_mem.1.le, hαBad_mem.2⟩, lBad, hlBad, hleBad⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hα ↦ hα.1.1⟩
  have hseg_cont : Continuous (fun α : ℝ ↦ x + α • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hS_closed : IsClosed S := by
    have hEqS : S = Set.Icc (0 : ℝ) αBar ∩
        ⋃ l ∈ P.Gint x₀, {α : ℝ | 0 ≤ P.ineq l (x + α • d)} := by
      ext α; simp [S]
    rw [hEqS]
    refine isClosed_Icc.inter ((P.Gint x₀).finite_toSet.isClosed_biUnion fun l _ ↦ ?_)
    exact isClosed_le continuous_const ((hIneq l).comp hseg_cont)
  let αTilde : ℝ := sInf S
  have hαTilde_mem : αTilde ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have h0_not_mem : (0 : ℝ) ∉ S := by
    rintro ⟨_, l, hl, hle⟩
    rw [zero_smul, add_zero] at hle
    exact (hxI l hl).not_ge hle
  have hαTilde_pos : 0 < αTilde :=
    lt_of_le_of_ne hαTilde_mem.1.1 fun h0 ↦ h0_not_mem (h0 ▸ hαTilde_mem)
  have hαTilde_le : αTilde ≤ αBar := hαTilde_mem.1.2
  have hstrict_lt : ∀ α ∈ Set.Ico (0 : ℝ) αTilde, x + α • d ∈ P.strictOmegaInt x₀ := by
    intro α hα l hl
    by_contra hnot
    have hmem : α ∈ S := ⟨⟨hα.1, hα.2.le.trans hαTilde_le⟩, l, hl, not_lt.1 hnot⟩
    exact (csInf_le hS_bdd hmem).not_gt hα.2
  obtain ⟨l₀, hl₀, hl₀_nonneg⟩ := hαTilde_mem.2
  have hl₀_eq : P.ineq l₀ (x + αTilde • d) = 0 := by
    have hcont_l₀ : Continuous (fun α : ℝ ↦ P.ineq l₀ (x + α • d)) :=
      (hIneq l₀).comp hseg_cont
    have htend : Tendsto (fun α : ℝ ↦ P.ineq l₀ (x + α • d)) (𝓝[<] αTilde)
        (𝓝 (P.ineq l₀ (x + αTilde • d))) :=
      (hcont_l₀.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hle0 : P.ineq l₀ (x + αTilde • d) ≤ 0 := by
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hαTilde_pos] with α hα
      exact (hstrict_lt α ⟨hα.1.le, hα.2⟩ l₀ hl₀).le
    exact le_antisymm hle0 hl₀_nonneg
  let K : Set (EuclideanSpace ℝ (Fin n)) := (fun α : ℝ ↦ x + α • d) '' Set.Icc 0 αTilde
  have hK_compact : IsCompact K := isCompact_Icc.image hseg_cont
  have hK_ne : K.Nonempty := ⟨x, 0, ⟨le_rfl, hαTilde_pos.le⟩, by simp⟩
  obtain ⟨Bf, hBf⟩ := (hK_compact.image hObj).bddBelow
  have hMg_ex : ∀ l : Fin m, ∃ Mg : ℝ, 1 ≤ Mg ∧ ∀ y ∈ K, -P.ineq l y ≤ Mg := by
    intro l
    obtain ⟨M0, hM0⟩ := (hK_compact.image (hIneq l).neg).bddAbove
    refine ⟨max M0 1, le_max_right _ _, fun y hy ↦ ?_⟩
    exact (hM0 (Set.mem_image_of_mem _ hy)).trans (le_max_left _ _)
  choose Mg hMg_ge hMg_le using hMg_ex
  let Mlog : ℝ := ∑ l ∈ P.Gint x₀, Real.log (Mg l)
  have hlog_nonneg : ∀ l, 0 ≤ Real.log (Mg l) := fun l ↦ Real.log_nonneg (hMg_ge l)
  let M : ℝ := P.meritReal x₀ ρBar ν x + 1
  let ε : ℝ := Real.exp ((Bf - ρBar * Mlog - M) / ρBar)
  have hcont_l₀ : ContinuousAt (fun α : ℝ ↦ -P.ineq l₀ (x + α • d)) αTilde :=
    ((hIneq l₀).neg.comp hseg_cont).continuousAt
  have h0_val : -P.ineq l₀ (x + αTilde • d) = 0 := by simp [hl₀_eq]
  obtain ⟨r, hr_pos, hr_lt⟩ := Metric.continuousAt_iff.1 hcont_l₀ ε (Real.exp_pos _)
  let αHat : ℝ := max (αTilde / 2) (αTilde - r / 2)
  have hαHat_pos : 0 < αHat := lt_of_lt_of_le (half_pos hαTilde_pos) (le_max_left _ _)
  have hαHat_lt : αHat < αTilde :=
    max_lt (half_lt_self hαTilde_pos) (sub_lt_self αTilde (half_pos hr_pos))
  have hdist_r : dist αHat αTilde < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hαHat_lt), neg_sub]
    have h1 : αTilde - r / 2 ≤ αHat := le_max_right _ _
    linarith
  have hneg_lt_ε : -P.ineq l₀ (x + αHat • d) < ε := by
    have hd := hr_lt hdist_r
    rwa [h0_val, Real.dist_eq, sub_zero, abs_of_pos
      (neg_pos.2 (hstrict_lt αHat ⟨hαHat_pos.le, hαHat_lt⟩ l₀ hl₀))] at hd
  have hxHat_K : x + αHat • d ∈ K := ⟨αHat, ⟨hαHat_pos.le, hαHat_lt.le⟩, rfl⟩
  have hxHat_I : x + αHat • d ∈ P.strictOmegaInt x₀ := hstrict_lt αHat ⟨hαHat_pos.le, hαHat_lt⟩
  have hxHat_P : x + αHat • d ∈ P.polyhedron :=
    hseg_poly αHat ⟨hαHat_pos.le, hαHat_lt.le.trans hαTilde_le⟩
  have hlog_l₀ : Real.log (-P.ineq l₀ (x + αHat • d)) ≤ (Bf - ρBar * Mlog - M) / ρBar :=
    (Real.log_le_iff_le_exp (neg_pos.2 (hxHat_I l₀ hl₀))).2 hneg_lt_ε.le
  have hlog_erase : ∑ l ∈ (P.Gint x₀).erase l₀, Real.log (-P.ineq l (x + αHat • d)) ≤ Mlog := by
    have h1 : ∑ l ∈ (P.Gint x₀).erase l₀, Real.log (-P.ineq l (x + αHat • d)) ≤
        ∑ l ∈ (P.Gint x₀).erase l₀, Real.log (Mg l) :=
      Finset.sum_le_sum fun l hl ↦
        Real.log_le_log (neg_pos.2 (hxHat_I l (Finset.mem_of_mem_erase hl)))
          (hMg_le l _ hxHat_K)
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun l _ _ ↦ hlog_nonneg l)
  have hlog_sum : ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l (x + αHat • d)) ≤
      (Bf - ρBar * Mlog - M) / ρBar + Mlog := by
    rw [← Finset.add_sum_erase (P.Gint x₀) (fun l ↦ Real.log (-P.ineq l (x + αHat • d))) hl₀]
    exact add_le_add hlog_l₀ hlog_erase
  have hBf_x : Bf ≤ P.obj (x + αHat • d) := hBf (Set.mem_image_of_mem _ hxHat_K)
  have hinv_nonneg : 0 ≤ 1 / ρBar ^ (ν - 1) :=
    div_nonneg zero_le_one (Real.rpow_nonneg hρ.le _)
  have hext1 : 0 ≤ (1 / ρBar ^ (ν - 1)) *
      ∑ l ∈ P.Gext x₀, (max (P.ineq l (x + αHat • d)) 0) ^ ν :=
    mul_nonneg hinv_nonneg (Finset.sum_nonneg fun l _ ↦ Real.rpow_nonneg (le_max_right _ _) _)
  have hext2 : 0 ≤ (1 / ρBar ^ (ν - 1)) *
      ∑ j : Fin p, |P.eqCon j (x + αHat • d)| ^ ν :=
    mul_nonneg hinv_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hmul : ρBar * ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l (x + αHat • d)) ≤ Bf - M := by
    have := mul_le_mul_of_nonneg_left hlog_sum hρ.le
    rw [mul_add, mul_div_cancel₀ _ hρ.ne'] at this
    linarith
  have hM_le : M ≤ P.meritReal x₀ ρBar ν (x + αHat • d) := by
    rw [P.meritReal_def]
    linarith
  refine ⟨αHat, hαHat_pos, hαHat_lt.le.trans hαTilde_le,
    fun α hα ↦ hseg_poly α ⟨hα.1.le, hα.2.trans (hαHat_lt.le.trans hαTilde_le)⟩,
    fun α hα ↦ hstrict_lt α ⟨hα.1.le, hα.2.trans_lt hαHat_lt⟩, ?_⟩
  rw [P.meritFunction_of_mem x₀ ρBar ν hxP hxI,
    P.meritFunction_of_mem x₀ ρBar ν hxHat_P hxHat_I, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have hξ_nonneg : 0 ≤ ξ αHat := hξ.nonneg hαHat_pos.le
  dsimp only [M] at hM_le
  linarith

end Feasibility

/-! ### 4. Gradient of `meritReal` and Directional Mean Value Formula -/

section MeritGradient

variable {n m p q : ℕ}

/-- Exact gradient (`HasGradientAt`) of the real-valued merit function `P.meritReal x₀ ρ ν`
at `x ∈ P.strictOmegaInt x₀` for a `C¹` problem with `0 < ρ` and `1 < ν`. -/
theorem hasGradientAt_meritReal (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (hReg : P.IsRegularProblem) {ρ ν : ℝ} (hρ : 0 < ρ) (hν : 1 < ν)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.strictOmegaInt x₀) :
    HasGradientAt (P.meritReal x₀ ρ ν)
      (gradient P.obj x +
        ∑ l ∈ P.Gint x₀, (ρ / (-P.ineq l x)) • gradient (P.ineq l) x +
        ∑ l ∈ P.Gext x₀, (ν * ((max (P.ineq l x) 0) / ρ) ^ (ν - 1)) • gradient (P.ineq l) x +
        ∑ j : Fin p,
          (ν * Real.sign (P.eqCon j x) * (|P.eqCon j x| / ρ) ^ (ν - 1)) •
            gradient (P.eqCon j) x) x := by
  let E := EuclideanSpace ℝ (Fin n)
  let toDual := InnerProductSpace.toDual ℝ E
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add, map_add, map_sum, map_sum, map_sum]
  simp only [map_smul, toDual_gradient]
  have hobj : HasFDerivAt P.obj (fderiv ℝ P.obj x) x :=
    (hReg.differentiable_obj x).hasFDerivAt
  have hlog : HasFDerivAt (fun y ↦ ρ * ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l y))
      (∑ l ∈ P.Gint x₀, (-(ρ / (-P.ineq l x))) • fderiv ℝ (P.ineq l) x) x := by
    have hterm : ∀ l ∈ P.Gint x₀, HasFDerivAt (fun y ↦ Real.log (-P.ineq l y))
        ((-(1 / (-P.ineq l x))) • fderiv ℝ (P.ineq l) x) x := fun l hl ↦ by
      have hneg : -P.ineq l x ≠ 0 := neg_ne_zero.2 (hx l hl).ne
      have hd_log : HasDerivAt Real.log (-P.ineq l x)⁻¹ (-P.ineq l x) :=
        Real.hasDerivAt_log hneg
      have hf_neg : HasFDerivAt (fun y ↦ -P.ineq l y) (-fderiv ℝ (P.ineq l) x) x :=
        (hReg.differentiable_ineq l x).hasFDerivAt.neg
      have hcomp := hd_log.comp_hasFDerivAt x hf_neg
      have hcoef : (-P.ineq l x)⁻¹ • (-fderiv ℝ (P.ineq l) x) =
          (-(1 / (-P.ineq l x))) • fderiv ℝ (P.ineq l) x := by
        ext v
        simp only [smul_apply, neg_apply, smul_eq_mul]
        ring
      rwa [hcoef] at hcomp
    have hsum := (HasFDerivAt.fun_sum fun l hl ↦ hterm l hl).const_mul ρ
    have hsum_eq : ρ • ∑ l ∈ P.Gint x₀, (-(1 / (-P.ineq l x))) • fderiv ℝ (P.ineq l) x =
        ∑ l ∈ P.Gint x₀, (-(ρ / (-P.ineq l x))) • fderiv ℝ (P.ineq l) x := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [smul_smul]
      congr 1
      ring
    rwa [hsum_eq] at hsum
  have hext_ineq : HasFDerivAt
      (fun y ↦ (1 / ρ ^ (ν - 1)) * ∑ l ∈ P.Gext x₀, (max (P.ineq l y) 0) ^ ν)
      (∑ l ∈ P.Gext x₀,
        (ν * ((max (P.ineq l x) 0) / ρ) ^ (ν - 1)) • fderiv ℝ (P.ineq l) x) x := by
    have hterm : ∀ l ∈ P.Gext x₀, HasFDerivAt (fun y ↦ (max (P.ineq l y) 0) ^ ν)
        ((ν * (max (P.ineq l x) 0) ^ (ν - 1)) • fderiv ℝ (P.ineq l) x) x := fun l _ ↦ by
      have hd_max : HasDerivAt (fun t : ℝ ↦ (max t 0) ^ ν)
          (ν * (max (P.ineq l x) 0) ^ (ν - 1)) (P.ineq l x) :=
        hasDerivAt_max_zero_rpow hν (P.ineq l x)
      exact hd_max.comp_hasFDerivAt x (hReg.differentiable_ineq l x).hasFDerivAt
    have hsum := (HasFDerivAt.fun_sum fun l hl ↦ hterm l hl).const_mul (1 / ρ ^ (ν - 1))
    have hsum_eq : (1 / ρ ^ (ν - 1)) •
        ∑ l ∈ P.Gext x₀, (ν * (max (P.ineq l x) 0) ^ (ν - 1)) • fderiv ℝ (P.ineq l) x =
        ∑ l ∈ P.Gext x₀,
          (ν * ((max (P.ineq l x) 0) / ρ) ^ (ν - 1)) • fderiv ℝ (P.ineq l) x := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [smul_smul, Real.div_rpow (le_max_right _ _) hρ.le (ν - 1)]
      congr 1
      ring
    rwa [hsum_eq] at hsum
  have hext_eq : HasFDerivAt
      (fun y ↦ (1 / ρ ^ (ν - 1)) * ∑ j : Fin p, |P.eqCon j y| ^ ν)
      (∑ j : Fin p,
        (ν * Real.sign (P.eqCon j x) * (|P.eqCon j x| / ρ) ^ (ν - 1)) •
          fderiv ℝ (P.eqCon j) x) x := by
    have hterm : ∀ j : Fin p, HasFDerivAt (fun y ↦ |P.eqCon j y| ^ ν)
        ((ν * Real.sign (P.eqCon j x) * |P.eqCon j x| ^ (ν - 1)) •
          fderiv ℝ (P.eqCon j) x) x := fun j ↦ by
      have hd_abs : HasDerivAt (fun t : ℝ ↦ |t| ^ ν)
          (ν * Real.sign (P.eqCon j x) * |P.eqCon j x| ^ (ν - 1)) (P.eqCon j x) :=
        hasDerivAt_abs_rpow hν (P.eqCon j x)
      exact hd_abs.comp_hasFDerivAt x (hReg.differentiable_eqCon j x).hasFDerivAt
    have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).const_mul
      (1 / ρ ^ (ν - 1))
    have hsum_eq : (1 / ρ ^ (ν - 1)) •
        ∑ j : Fin p,
          (ν * Real.sign (P.eqCon j x) * |P.eqCon j x| ^ (ν - 1)) • fderiv ℝ (P.eqCon j) x =
        ∑ j : Fin p,
          (ν * Real.sign (P.eqCon j x) * (|P.eqCon j x| / ρ) ^ (ν - 1)) •
            fderiv ℝ (P.eqCon j) x := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, Real.div_rpow (abs_nonneg _) hρ.le (ν - 1)]
      congr 1
      ring
    rwa [hsum_eq] at hsum
  have hcomb := ((hobj.fun_sub hlog).fun_add hext_ineq).fun_add hext_eq
  have hderiv_eq : fderiv ℝ P.obj x -
      (∑ l ∈ P.Gint x₀, (-(ρ / (-P.ineq l x))) • fderiv ℝ (P.ineq l) x) =
      fderiv ℝ P.obj x + ∑ l ∈ P.Gint x₀, (ρ / (-P.ineq l x)) • fderiv ℝ (P.ineq l) x := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [neg_smul, neg_neg]
  have hmerit : P.meritReal x₀ ρ ν = fun y ↦
      P.obj y - ρ * ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l y) +
        (1 / ρ ^ (ν - 1)) * ∑ l ∈ P.Gext x₀, (max (P.ineq l y) 0) ^ ν +
        (1 / ρ ^ (ν - 1)) * ∑ j : Fin p, |P.eqCon j y| ^ ν :=
    funext fun _ ↦ rfl
  rw [hmerit, ← hderiv_eq]
  exact hcomb

/-- Exact gradient formula for `P.meritReal x₀ ρ ν` at `x ∈ P.strictOmegaInt x₀`. -/
theorem gradient_meritReal (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (hReg : P.IsRegularProblem) {ρ ν : ℝ} (hρ : 0 < ρ) (hν : 1 < ν)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.strictOmegaInt x₀) :
    gradient (P.meritReal x₀ ρ ν) x =
      gradient P.obj x +
        ∑ l ∈ P.Gint x₀, (ρ / (-P.ineq l x)) • gradient (P.ineq l) x +
        ∑ l ∈ P.Gext x₀, (ν * ((max (P.ineq l x) 0) / ρ) ^ (ν - 1)) • gradient (P.ineq l) x +
        ∑ j : Fin p,
          (ν * Real.sign (P.eqCon j x) * (|P.eqCon j x| / ρ) ^ (ν - 1)) •
            gradient (P.eqCon j) x :=
  (P.hasGradientAt_meritReal x₀ hReg hρ hν hx).gradient

/-- Directional mean value theorem for `P.meritReal x₀ ρ ν` along a segment remaining inside
`P.strictOmegaInt x₀`. -/
theorem exists_Ioo_meritReal_sub_eq (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (hReg : P.IsRegularProblem) {ρ ν : ℝ} (hρ : 0 < ρ) (hν : 1 < ν)
    {x d : EuclideanSpace ℝ (Fin n)} {α : ℝ} (hα : 0 < α) (hx : x ∈ P.strictOmegaInt x₀)
    (hseg : ∀ t ∈ Set.Ioc 0 α, x + t • d ∈ P.strictOmegaInt x₀) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      P.meritReal x₀ ρ ν (x + α • d) - P.meritReal x₀ ρ ν x =
        α * ⟪gradient (P.meritReal x₀ ρ ν) (x + (t * α) • d), d⟫_ℝ := by
  let φ : ℝ → ℝ := fun s ↦ P.meritReal x₀ ρ ν (x + (s * α) • d)
  have hseg_unit : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + (s * α) • d ∈ P.strictOmegaInt x₀ := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simpa using hx
    · exact hseg (s * α) ⟨mul_pos hs_pos hα, mul_le_of_le_one_left hα.le hs.2⟩
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (α * ⟪gradient (P.meritReal x₀ ρ ν) (x + (s * α) • d), d⟫_ℝ) s := by
    intro s hs
    have hZ := (P.hasGradientAt_meritReal x₀ hReg hρ hν
      (hseg_unit s hs)).differentiableAt.hasGradientAt.hasFDerivAt
    have hline : HasDerivAt (fun r : ℝ ↦ x + (r * α) • d) (α • d) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r * α) α s := by
        simpa using (hasDerivAt_id s).mul_const α
      have h2 := h1.smul_const d
      exact h2.const_add x
    have hcomp := hZ.comp_hasDerivAt s hline
    have hinner : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (gradient (P.meritReal x₀ ρ ν) (x + (s * α) • d)) (α • d) =
        α * ⟪gradient (P.meritReal x₀ ρ ν) (x + (s * α) • d), d⟫_ℝ := by
      rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_right]
    simpa [φ, Function.comp_def, hinner] using hcomp
  have hcont : ContinuousOn φ (Set.Icc 0 1) := fun s hs ↦
    (hderiv s hs).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun s ↦ α * ⟪gradient (P.meritReal x₀ ρ ν) (x + (s * α) • d), d⟫_ℝ)
    zero_lt_one hcont (fun s hs ↦ hderiv s ⟨hs.1.le, hs.2.le⟩)
  have hφ0 : φ 0 = P.meritReal x₀ ρ ν x := by simp [φ]
  have hφ1 : φ 1 = P.meritReal x₀ ρ ν (x + α • d) := by simp [φ]
  rw [sub_zero, div_one, hφ0, hφ1] at hslope
  exact ⟨t, ht, hslope.symm⟩

end MeritGradient

end ProblemP

end Papers.arxiv_2407_21634
