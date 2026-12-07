module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v2, https://arxiv.org/abs/2408.09661v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import Papers.arxiv_2408_09661.ProblemDefs

/-!
# Implicit Sensitivity Operators and Single-Level Stationarity Concepts

Implicit sensitivity linear operators $\mathcal{A}(x, W)$ and $a(x, W)$, Bouligand and Clarke
subdifferential upper-bound sets $M^B(x), M(x), M_y^B(x), M_y(x)$, the extended no nonzero
abnormal multiplier constraint qualification (ENNAMCQ), and Clarke/Bouligand stationarity for
the single-level reformulation $(SP)$.

## Main declarations

- `Papers.arxiv_2408_09661.BilevelProblem.kktOperatorA`, `kktOperatorRhs`: implicit sensitivity
  operators $\mathcal{A}(x, W)$ and $a(x, W)$.
- `Papers.arxiv_2408_09661.BilevelProblem.bouligandBoundSet`, `clarkeBoundSet`,
  `bouligandPrimalBoundSet`, `clarkePrimalBoundSet`: Bouligand and Clarke upper-bound sets
  $M^B(x)$, $M(x)$, $M_y^B(x)$, and $M_y(x)$.
- `Papers.arxiv_2408_09661.BilevelProblem.HasENNAMCQ`, `IsCStationarySP`, `IsBStationarySP`:
  extended NNAMCQ and Clarke/Bouligand stationarity of $(SP)$.

## Source correspondence

- `arXiv:2408.09661v2`, Section 2.1 (`\label{implicit-sub}`,
  lines 600-693).

## Formalization Notes

None in this file.
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators
open scoped Gradient

namespace BilevelProblem

variable {d l m p q : ℕ}

/-- Implicit sensitivity operator $\mathcal{A}(x, W)$ associated with $(x, y, u)$ and an element
$W : \mathbb{R}^m \to \mathbb{R}^m$. -/
noncomputable def kktOperatorA (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m))
    (W : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
  blockCLM
    (P.lowerLagrangianHessianYY x y u)
    (fderiv ℝ (P.lowerIneq x) y).adjoint
    ((W - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).comp
      (fderiv ℝ (P.lowerIneq x) y))
    W

theorem kktOperatorA_def (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m))
    (W : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    P.kktOperatorA x y u W =
      blockCLM
        (P.lowerLagrangianHessianYY x y u)
        (fderiv ℝ (P.lowerIneq x) y).adjoint
        ((W - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).comp
          (fderiv ℝ (P.lowerIneq x) y))
        W := by
  rfl

@[simp, grind =]
theorem kktOperatorA_apply (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m))
    (W : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) :
    P.kktOperatorA x y u W v =
      WithLp.toLp 2
        (P.lowerLagrangianHessianYY x y u v.ofLp.1 +
            (fderiv ℝ (P.lowerIneq x) y).adjoint v.ofLp.2,
          (W - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
              (fderiv ℝ (P.lowerIneq x) y v.ofLp.1) +
            W v.ofLp.2) := by
  simp [kktOperatorA_def]

/-- Implicit sensitivity right-hand-side operator $a(x, W)$ associated with $(x, y, u)$ and
$W : \mathbb{R}^m \to \mathbb{R}^m$. -/
noncomputable def kktOperatorRhs (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m))
    (W : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) :=
  colCLM
    (P.lowerLagrangianHessianXY x y u)
    ((W - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).comp
      (fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x))

theorem kktOperatorRhs_def (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m))
    (W : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    P.kktOperatorRhs x y u W =
      colCLM
        (P.lowerLagrangianHessianXY x y u)
        ((W - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).comp
          (fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x)) := by
  rfl

@[simp, grind =]
theorem kktOperatorRhs_apply (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m))
    (W : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (dx : EuclideanSpace ℝ (Fin d)) :
    P.kktOperatorRhs x y u W dx =
      WithLp.toLp 2
        (P.lowerLagrangianHessianXY x y u dx,
          (W - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
            (fderiv ℝ (fun x' ↦ P.lowerIneq x' y) x dx)) := by
  simp [kktOperatorRhs_def]

/-- Bouligand upper-bound set $M^B(x) = \{-\mathcal{A}(x, W)^{-1} a(x, W) :
W \in \partial_B \Pi_{\mathbb{R}_-^m}(u + g(x, y))\}$ at $(x, y, u)$. -/
def bouligandBoundSet (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin d) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) :=
  {V | ∃ W ∈ VariationalAnalysis.bouligandJacobian (negOrthantProj m) (u + P.lowerIneq x y),
    ∃ e : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      e.toContinuousLinearMap = P.kktOperatorA x y u W ∧
        V = -e.symm.toContinuousLinearMap.comp (P.kktOperatorRhs x y u W)}

theorem bouligandBoundSet_def (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    P.bouligandBoundSet x y u =
      {V | ∃ W ∈ VariationalAnalysis.bouligandJacobian (negOrthantProj m) (u + P.lowerIneq x y),
        ∃ e : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
            WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
          e.toContinuousLinearMap = P.kktOperatorA x y u W ∧
            V = -e.symm.toContinuousLinearMap.comp (P.kktOperatorRhs x y u W)} := by
  rfl

@[simp, grind =]
theorem mem_bouligandBoundSet_iff (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)}
    {V : EuclideanSpace ℝ (Fin d) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))} :
    V ∈ P.bouligandBoundSet x y u ↔
      ∃ W ∈ VariationalAnalysis.bouligandJacobian (negOrthantProj m) (u + P.lowerIneq x y),
        ∃ e : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
            WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
          e.toContinuousLinearMap = P.kktOperatorA x y u W ∧
            V = -e.symm.toContinuousLinearMap.comp (P.kktOperatorRhs x y u W) := by
  rfl

/-- Set $M(x) = \{-\mathcal{A}(x, W)^{-1} a(x, W) :
W \in \partial_C \Pi_{\mathbb{R}_-^m}(u + g(x, y))\}$ parameterized by Clarke generalized
Jacobians of $\Pi_{\mathbb{R}_-^m}$ at $(x, y, u)$. -/
def clarkeBoundSet (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin d) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) :=
  {V | ∃ W ∈ VariationalAnalysis.clarkeJacobian (negOrthantProj m) (u + P.lowerIneq x y),
    ∃ e : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      e.toContinuousLinearMap = P.kktOperatorA x y u W ∧
        V = -e.symm.toContinuousLinearMap.comp (P.kktOperatorRhs x y u W)}

theorem clarkeBoundSet_def (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    P.clarkeBoundSet x y u =
      {V | ∃ W ∈ VariationalAnalysis.clarkeJacobian (negOrthantProj m) (u + P.lowerIneq x y),
        ∃ e : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
            WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
          e.toContinuousLinearMap = P.kktOperatorA x y u W ∧
            V = -e.symm.toContinuousLinearMap.comp (P.kktOperatorRhs x y u W)} := by
  rfl

@[simp, grind =]
theorem mem_clarkeBoundSet_iff (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)}
    {V : EuclideanSpace ℝ (Fin d) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))} :
    V ∈ P.clarkeBoundSet x y u ↔
      ∃ W ∈ VariationalAnalysis.clarkeJacobian (negOrthantProj m) (u + P.lowerIneq x y),
        ∃ e : WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
            WithLp 2 (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
          e.toContinuousLinearMap = P.kktOperatorA x y u W ∧
            V = -e.symm.toContinuousLinearMap.comp (P.kktOperatorRhs x y u W) := by
  rfl

theorem bouligandBoundSet_subset_clarkeBoundSet (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    P.bouligandBoundSet x y u ⊆ P.clarkeBoundSet x y u := by
  rintro V ⟨W, hW, e, he, rfl⟩
  exact ⟨W, VariationalAnalysis.bouligandJacobian_subset_clarkeJacobian _ _ hW, e, he, rfl⟩

/-- Primal projection $M_y^B(x) = \{-(I_l, 0) \mathcal{A}(x, W)^{-1} a(x, W) :
W \in \partial_B \Pi_{\mathbb{R}_-^m}(u + g(x, y))\}$ of `bouligandBoundSet`. -/
noncomputable def bouligandPrimalBoundSet (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin l)) :=
  (fun V ↦ (primalProjCLM (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))).comp V) ''
    P.bouligandBoundSet x y u

theorem bouligandPrimalBoundSet_def (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    P.bouligandPrimalBoundSet x y u =
      (fun V ↦ (primalProjCLM (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))).comp V) ''
        P.bouligandBoundSet x y u := by
  rfl

@[simp, grind =]
theorem mem_bouligandPrimalBoundSet_iff (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)}
    {Vy : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin l)} :
    Vy ∈ P.bouligandPrimalBoundSet x y u ↔
      ∃ V ∈ P.bouligandBoundSet x y u,
        (primalProjCLM (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))).comp V = Vy := by
  rfl

/-- Primal projection $M_y(x) = \{-(I_l, 0) \mathcal{A}(x, W)^{-1} a(x, W) :
W \in \partial_C \Pi_{\mathbb{R}_-^m}(u + g(x, y))\}$ of `clarkeBoundSet`. -/
noncomputable def clarkePrimalBoundSet (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin l)) :=
  (fun V ↦ (primalProjCLM (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))).comp V) ''
    P.clarkeBoundSet x y u

theorem clarkePrimalBoundSet_def (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    P.clarkePrimalBoundSet x y u =
      (fun V ↦ (primalProjCLM (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))).comp V) ''
        P.clarkeBoundSet x y u := by
  rfl

@[simp, grind =]
theorem mem_clarkePrimalBoundSet_iff (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)}
    {Vy : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin l)} :
    Vy ∈ P.clarkePrimalBoundSet x y u ↔
      ∃ V ∈ P.clarkeBoundSet x y u,
        (primalProjCLM (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin m))).comp V = Vy := by
  rfl

theorem bouligandPrimalBoundSet_subset_clarkePrimalBoundSet (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    P.bouligandPrimalBoundSet x y u ⊆ P.clarkePrimalBoundSet x y u :=
  Set.image_mono (P.bouligandBoundSet_subset_clarkeBoundSet x y u)

/-- Extended no nonzero abnormal multiplier constraint qualification (ENNAMCQ) for $(SP)$ at
$(\bar{x}, \bar{y}, \bar{u})$. -/
def HasENNAMCQ (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l))
    (uBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q)),
    (∀ i : Fin p, 0 ≤ lam i) →
    (∃ V ∈ P.clarkePrimalBoundSet xBar yBar uBar,
      (fderiv ℝ (fun x ↦ P.upperIneq x yBar) xBar).adjoint lam +
        (fderiv ℝ (fun x ↦ P.upperEq x yBar) xBar).adjoint mu +
        V.adjoint ((fderiv ℝ (P.upperIneq xBar) yBar).adjoint lam +
          (fderiv ℝ (P.upperEq xBar) yBar).adjoint mu) = 0) →
    0 ≤ (∑ i : Fin p, lam i * P.upperIneq xBar yBar i) +
      (∑ j : Fin q, mu j * P.upperEq xBar yBar j) →
    lam = 0 ∧ mu = 0

theorem hasENNAMCQ_def (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l))
    (uBar : EuclideanSpace ℝ (Fin m)) :
    P.HasENNAMCQ xBar yBar uBar =
      ∀ (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q)),
        (∀ i : Fin p, 0 ≤ lam i) →
        (∃ V ∈ P.clarkePrimalBoundSet xBar yBar uBar,
          (fderiv ℝ (fun x ↦ P.upperIneq x yBar) xBar).adjoint lam +
            (fderiv ℝ (fun x ↦ P.upperEq x yBar) xBar).adjoint mu +
            V.adjoint ((fderiv ℝ (P.upperIneq xBar) yBar).adjoint lam +
              (fderiv ℝ (P.upperEq xBar) yBar).adjoint mu) = 0) →
        0 ≤ (∑ i : Fin p, lam i * P.upperIneq xBar yBar i) +
          (∑ j : Fin q, mu j * P.upperEq xBar yBar j) →
        lam = 0 ∧ mu = 0 := by
  rfl

/-- Clarke stationary point (C-stationary point) of $(SP)$ at $(\bar{x}, \bar{y})$ with
lower-level KKT multiplier $\bar{u}$. -/
def IsCStationarySP (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l))
    (uBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ i : Fin p, P.upperIneq xBar yBar i ≤ 0) ∧
    P.upperEq xBar yBar = 0 ∧
    P.IsLowerKKT xBar yBar uBar ∧
    ∃ (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q)),
      (∀ i : Fin p, 0 ≤ lam i) ∧
      (∀ i : Fin p, lam i * P.upperIneq xBar yBar i = 0) ∧
      ∃ V ∈ P.clarkePrimalBoundSet xBar yBar uBar,
        ∇ (fun x ↦ P.upperObj x yBar) xBar +
          (fderiv ℝ (fun x ↦ P.upperIneq x yBar) xBar).adjoint lam +
          (fderiv ℝ (fun x ↦ P.upperEq x yBar) xBar).adjoint mu +
          V.adjoint (∇ (P.upperObj xBar) yBar +
            (fderiv ℝ (P.upperIneq xBar) yBar).adjoint lam +
            (fderiv ℝ (P.upperEq xBar) yBar).adjoint mu) = 0

theorem isCStationarySP_def (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l))
    (uBar : EuclideanSpace ℝ (Fin m)) :
    P.IsCStationarySP xBar yBar uBar =
      ((∀ i : Fin p, P.upperIneq xBar yBar i ≤ 0) ∧
        P.upperEq xBar yBar = 0 ∧
        P.IsLowerKKT xBar yBar uBar ∧
        ∃ (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q)),
          (∀ i : Fin p, 0 ≤ lam i) ∧
          (∀ i : Fin p, lam i * P.upperIneq xBar yBar i = 0) ∧
          ∃ V ∈ P.clarkePrimalBoundSet xBar yBar uBar,
            ∇ (fun x ↦ P.upperObj x yBar) xBar +
              (fderiv ℝ (fun x ↦ P.upperIneq x yBar) xBar).adjoint lam +
              (fderiv ℝ (fun x ↦ P.upperEq x yBar) xBar).adjoint mu +
              V.adjoint (∇ (P.upperObj xBar) yBar +
                (fderiv ℝ (P.upperIneq xBar) yBar).adjoint lam +
                (fderiv ℝ (P.upperEq xBar) yBar).adjoint mu) = 0) := by
  rfl

/-- Bouligand stationary point (B-stationary point) of $(SP)$ at $(\bar{x}, \bar{y})$ with
lower-level KKT multiplier $\bar{u}$. -/
def IsBStationarySP (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l))
    (uBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ i : Fin p, P.upperIneq xBar yBar i ≤ 0) ∧
    P.upperEq xBar yBar = 0 ∧
    P.IsLowerKKT xBar yBar uBar ∧
    ∃ (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q)),
      (∀ i : Fin p, 0 ≤ lam i) ∧
      (∀ i : Fin p, lam i * P.upperIneq xBar yBar i = 0) ∧
      ∃ V ∈ P.bouligandPrimalBoundSet xBar yBar uBar,
        ∇ (fun x ↦ P.upperObj x yBar) xBar +
          (fderiv ℝ (fun x ↦ P.upperIneq x yBar) xBar).adjoint lam +
          (fderiv ℝ (fun x ↦ P.upperEq x yBar) xBar).adjoint mu +
          V.adjoint (∇ (P.upperObj xBar) yBar +
            (fderiv ℝ (P.upperIneq xBar) yBar).adjoint lam +
            (fderiv ℝ (P.upperEq xBar) yBar).adjoint mu) = 0

theorem isBStationarySP_def (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l))
    (uBar : EuclideanSpace ℝ (Fin m)) :
    P.IsBStationarySP xBar yBar uBar =
      ((∀ i : Fin p, P.upperIneq xBar yBar i ≤ 0) ∧
        P.upperEq xBar yBar = 0 ∧
        P.IsLowerKKT xBar yBar uBar ∧
        ∃ (lam : EuclideanSpace ℝ (Fin p)) (mu : EuclideanSpace ℝ (Fin q)),
          (∀ i : Fin p, 0 ≤ lam i) ∧
          (∀ i : Fin p, lam i * P.upperIneq xBar yBar i = 0) ∧
          ∃ V ∈ P.bouligandPrimalBoundSet xBar yBar uBar,
            ∇ (fun x ↦ P.upperObj x yBar) xBar +
              (fderiv ℝ (fun x ↦ P.upperIneq x yBar) xBar).adjoint lam +
              (fderiv ℝ (fun x ↦ P.upperEq x yBar) xBar).adjoint mu +
              V.adjoint (∇ (P.upperObj xBar) yBar +
                (fderiv ℝ (P.upperIneq xBar) yBar).adjoint lam +
                (fderiv ℝ (P.upperEq xBar) yBar).adjoint mu) = 0) := by
  rfl

theorem IsBStationarySP.isCStationarySP {P : BilevelProblem d l m p q}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} (h : P.IsBStationarySP xBar yBar uBar) :
    P.IsCStationarySP xBar yBar uBar := by
  rcases h with ⟨hG, hH, hkkt, lam, mu, hlam, hcompl, V, hV, hstat⟩
  exact ⟨hG, hH, hkkt, lam, mu, hlam, hcompl, V,
    P.bouligandPrimalBoundSet_subset_clarkePrimalBoundSet xBar yBar uBar hV, hstat⟩

end BilevelProblem

end Papers.arxiv_2408_09661
