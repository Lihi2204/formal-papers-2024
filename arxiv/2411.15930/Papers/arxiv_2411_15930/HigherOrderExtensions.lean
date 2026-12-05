module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Giles, "Strong convergence of
   path sensitivities", arXiv:2411.15930, https://arxiv.org/abs/2411.15930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_15930.HigherOrderProduct
public import «Papers».arxiv_2411_15930.Setup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Vector SDEs, Parameter Vectors, and Higher-Order Pathwise Sensitivity Extensions

Formalizes Section 4 (`Extensions`, `SDE_analysis.tex:476-581`) of Michael B. Giles,
*Strong convergence of path sensitivities* (`arXiv:2411.15930v1`):
1. **Section 4.1 (`Vector SDEs and vector parameters`, `SDE_analysis.tex:478-490`)**:
   * Componentwise vector state SDE predicate `IsVectorStateSDE` for $d$-dimensional state
     $S_t : \Omega \to (\mathrm{Fin}\,d \to \mathbb{R})$ driven by $m$-dimensional Brownian motion
     $W_t : \Omega \to (\mathrm{Fin}\,m \to \mathbb{R})$ and vector parameter
     $\theta : \mathrm{Fin}\,r \to \mathbb{R}$.
   * First-order Jacobian sensitivity matrix SDE predicate `IsVectorFirstSensitivitySDE` for
     $J_{i,j}(t) = \partial (S_t)_i / \partial \theta_j$ (`SDE_analysis.tex:484`).
   * Second-order Hessian sensitivity tensor SDE predicate `IsVectorSecondSensitivitySDE` for
     $H_{i,j,k}(t) = \partial^2 (S_t)_i / (\partial \theta_j \partial \theta_k)$
     (`SDE_analysis.tex:485`), together with `vectorSecondSensitivityDrift` and
     `vectorSecondSensitivityDiff`.
   * Exact scalar specialization equivalences when $d = m = r = 1$ recovering `IsStateSDE`,
     `IsSensitivitySDE`, `secondOrderSensitivityDrift`, `secondOrderSensitivityDiff`, and
     `IsSecondOrderSensitivitySDE`.
2. **Section 4.2 (`Higher order sensitivities`, `SDE_analysis.tex:491-581`)**:
   * Second-order scalar sensitivity SDE predicate `IsSecondOrderSensitivitySDE`
     (`SDE_analysis.tex:504-505`) and continuous Euler–Maruyama discretization
     `IsEulerSecondOrderSensitivitySDE` (`SDE_analysis.tex:523-525`).
   * General $k$-th order sensitivity SDE predicate `IsHigherOrderSensitivitySDE`
     (`SDE_analysis.tex:511-521`) and continuous Euler–Maruyama counterpart
     `IsEulerHigherOrderSensitivitySDE` (`SDE_analysis.tex:523-525`).
   * Explicit $O(h^{p/2})$ $L^p$ forcing-difference bounds (`SDE_analysis.tex:537-540`) proved
     inductively via `integral_abs_prod_sub_prod_rpow_le` for both time-discretization differences
     $\mathbb{E}[|a_t^{(k)} - a_{\underline{t}}^{(k)}|^p]$ and Euler–Maruyama differences
     $\mathbb{E}[|a_{\underline{t}}^{(k)} - \widehat{a}_{\underline{t}}^{(k)}|^p]$, together
     with their concrete $k = 2$ specializations.

## Main declarations

* `Papers.«arxiv-2411.15930».IsVectorStateSDE`,
  `Papers.«arxiv-2411.15930».IsVectorFirstSensitivitySDE`,
  `Papers.«arxiv-2411.15930».vectorSecondSensitivityDrift`,
  `Papers.«arxiv-2411.15930».vectorSecondSensitivityDiff`,
  `Papers.«arxiv-2411.15930».IsVectorSecondSensitivitySDE`.
* `Papers.«arxiv-2411.15930».isVectorStateSDE_finOne_iff`,
  `Papers.«arxiv-2411.15930».isVectorFirstSensitivitySDE_finOne_iff`,
  `Papers.«arxiv-2411.15930».isVectorSecondSensitivitySDE_finOne_iff`.
* `Papers.«arxiv-2411.15930».IsSecondOrderSensitivitySDE`,
  `Papers.«arxiv-2411.15930».IsEulerSecondOrderSensitivitySDE`,
  `Papers.«arxiv-2411.15930».HigherOrderForcingTerm`,
  `Papers.«arxiv-2411.15930».higherOrderSensitivityForcing`,
  `Papers.«arxiv-2411.15930».IsHigherOrderSensitivitySDE`,
  `Papers.«arxiv-2411.15930».IsEulerHigherOrderSensitivitySDE`,
  `Papers.«arxiv-2411.15930».isHigherOrderSensitivitySDE_two_iff`,
  `Papers.«arxiv-2411.15930».isEulerHigherOrderSensitivitySDE_two_iff`.
* `Papers.«arxiv-2411.15930».integral_abs_forcingTerm_sub_rpow_le`,
  `Papers.«arxiv-2411.15930».integral_abs_higherOrderForcing_sub_floorStep_rpow_le`,
  `Papers.«arxiv-2411.15930».integral_abs_higherOrderForcing_sub_euler_rpow_le`,
  `Papers.«arxiv-2411.15930».integral_abs_secondOrderDrift_sub_floorStep_rpow_le`,
  `Papers.«arxiv-2411.15930».integral_abs_secondOrderDrift_sub_euler_rpow_le`.

## Source correspondence

* `SDE_analysis.tex` (`arXiv:2411.15930v1`):
  * Section 4.1 (`SDE_analysis.tex:478-490`): `IsVectorStateSDE`,
    `IsVectorFirstSensitivitySDE`, `vectorSecondSensitivityDrift`, `vectorSecondSensitivityDiff`,
    `IsVectorSecondSensitivitySDE`, and scalar reduction equivalences.
  * Section 4.2 (`SDE_analysis.tex:491-581`): `IsSecondOrderSensitivitySDE`,
    `IsEulerSecondOrderSensitivitySDE`, `HigherOrderForcingTerm`, `higherOrderSensitivityForcing`,
    `IsHigherOrderSensitivitySDE`, `IsEulerHigherOrderSensitivitySDE`, and inductive $L^p$
    forcing-difference theorems (`SDE_analysis.tex:537-540`).

## Formalization notes

Two minor Section 4.2 statement discrepancies in `SDE_analysis.tex` (`arXiv:2411.15930v1`) are
repaired here and witnessed by formal counterexamples in `SecondOrderConvergence` (see
`README.md#formalization-notes`):
1. `SDE_analysis.tex:520` writes "positive integers $i, j, q_l$"; `HigherOrderForcingTerm` uses
   nonnegative integers $i, j, q_l \in \mathbb{N}$ so that pure $\theta$-derivatives ($j = 0$,
   $q_l = 0$, e.g. $\ddot{a}_t$ at $k = 2$), pure state-derivative terms ($i = 0$, e.g.
   $a''_t \dot{S}_t^2$), and higher-order monomials omitting some $S_t^{(l)}$ ($q_l = 0$) are
   included (`secondOrderForcingTerms`).
2. `SDE_analysis.tex:527-528` states that partial derivatives of $a$ and $b$ up to the $k$-th
   order are uniformly bounded, whereas Lipschitz continuity in $S$ of
   $\partial_\theta^i \partial_S^j f(\theta, S)$ for $i + j = k$ requires uniform bounds on the
   $(k + 1)$-st order state derivatives $\partial_\theta^i \partial_S^{j+1} f$ (`BoundedCoeff`,
   `SecondOrderForcingBounds`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Real TauCeti TauCeti.Probability
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2411_15930

/-! ### Section 4.1: Vector SDEs and vector parameters (`SDE_analysis.tex:478-490`) -/

section VectorExtensions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- Scalar coordinate Itô process driven by $m$ filtered Brownian coordinates
$W_l$ ($l \in \mathrm{Fin}\,m$):
$$X_t = X_0 + \int_0^t a_s\,\mathrm{d}s + \sum_{l=1}^m \int_0^t b_{l,s}\,\mathrm{d}(W_s)_l.$$ -/
def IsComponentMultiItoProcess {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (X₀ : Ω → ℝ) (a : ℝ≥0 → Ω → ℝ) (b : Fin m → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyMeasurable[ℱ 0] X₀ ∧ MemLp X₀ 2 P ∧
    BrownianIntegrable ℱ P a ∧ (∀ l : Fin m, BrownianIntegrable ℱ P (b l)) ∧
    StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
    ∀ t : ℝ≥0, X t =ᵐ[P] fun ω ↦
      X₀ ω + (∫ s, a s ω ∂(timeMeasure t)) +
        ∑ l : Fin m, (hW l).itoIntegral (b l) t ω

/-- Unfolding lemma for `IsComponentMultiItoProcess`. -/
@[simp] theorem isComponentMultiItoProcess_iff {m : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (X₀ : Ω → ℝ) (a : ℝ≥0 → Ω → ℝ) (b : Fin m → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → ℝ) :
    IsComponentMultiItoProcess hW X₀ a b X ↔
      StronglyMeasurable[ℱ 0] X₀ ∧ MemLp X₀ 2 P ∧
        BrownianIntegrable ℱ P a ∧ (∀ l : Fin m, BrownianIntegrable ℱ P (b l)) ∧
        StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
        ∀ t : ℝ≥0, X t =ᵐ[P] fun ω ↦
          X₀ ω + (∫ s, a s ω ∂(timeMeasure t)) +
            ∑ l : Fin m, (hW l).itoIntegral (b l) t ω := Iff.rfl

private lemma isComponentMultiItoProcess_finOne_iff {W : ℝ≥0 → Ω → ℝ}
    {hW : ∀ _ : Fin 1, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω) P}
    {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : Fin 1 → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} :
    IsComponentMultiItoProcess hW X₀ a b X ↔
      IsBrownianItoProcess (hW 0) X₀ a (b 0) X := by
  simp only [isComponentMultiItoProcess_iff, isBrownianItoProcess_iff, Fin.forall_fin_one,
    Fin.sum_univ_one]

/-- Componentwise $d$-dimensional state SDE driven by an $m$-dimensional Brownian motion $W_t$
and vector parameter $\theta \in \mathbb{R}^r$ (`SDE_analysis.tex:480-489`):
$$\mathrm{d}(S_t)_i = a_i(\theta, S_t)\,\mathrm{d}t
  + \sum_{l=1}^m b_{i,l}(\theta, S_t)\,\mathrm{d}(W_t)_l, \qquad i \in \mathrm{Fin}\,d.$$ -/
def IsVectorStateSDE {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (a : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → ℝ)
    (b : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → ℝ)
    (θ : Fin r → ℝ) (S₀ : Ω → Fin d → ℝ) (S : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  ∀ i : Fin d,
    IsComponentMultiItoProcess hW
      (fun ω ↦ S₀ ω i)
      (fun t ω ↦ a θ (S t ω) i)
      (fun l t ω ↦ b θ (S t ω) i l)
      (fun t ω ↦ S t ω i)

/-- Unfolding characterization for `IsVectorStateSDE`. -/
@[simp] theorem isVectorStateSDE_iff {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (a : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → ℝ)
    (b : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → ℝ)
    (θ : Fin r → ℝ) (S₀ : Ω → Fin d → ℝ) (S : ℝ≥0 → Ω → Fin d → ℝ) :
    IsVectorStateSDE hW a b θ S₀ S ↔
      ∀ i : Fin d,
        IsComponentMultiItoProcess hW
          (fun ω ↦ S₀ ω i)
          (fun t ω ↦ a θ (S t ω) i)
          (fun l t ω ↦ b θ (S t ω) i l)
          (fun t ω ↦ S t ω i) := Iff.rfl

/-- First-order Jacobian sensitivity matrix SDE for
$J_{i,j}(t) = \partial (S_t)_i / \partial \theta_j$ (`SDE_analysis.tex:484`):
$$\mathrm{d}J_{i,j}(t)
  = \left(\frac{\partial a_i}{\partial \theta_j}(\theta, S_t)
      + \sum_{q=1}^d \frac{\partial a_i}{\partial S_q}(\theta, S_t) J_{q,j}(t)\right)\mathrm{d}t
    + \sum_{l=1}^m \left(\frac{\partial b_{i,l}}{\partial \theta_j}(\theta, S_t)
      + \sum_{q=1}^d \frac{\partial b_{i,l}}{\partial S_q}(\theta, S_t) J_{q,j}(t)\right)
      \mathrm{d}(W_t)_l.$$ -/
def IsVectorFirstSensitivitySDE {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (da : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → ℝ)
    (b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ)
    (db : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → ℝ)
    (θ : Fin r → ℝ) (S : ℝ≥0 → Ω → Fin d → ℝ)
    (J₀ : Ω → Fin d → Fin r → ℝ) (J : ℝ≥0 → Ω → Fin d → Fin r → ℝ) : Prop :=
  ∀ (i : Fin d) (j : Fin r),
    IsComponentMultiItoProcess hW
      (fun ω ↦ J₀ ω i j)
      (fun t ω ↦ da θ (S t ω) i j + ∑ q : Fin d, a' θ (S t ω) i q * J t ω q j)
      (fun l t ω ↦ db θ (S t ω) i l j + ∑ q : Fin d, b' θ (S t ω) i l q * J t ω q j)
      (fun t ω ↦ J t ω i j)

/-- Unfolding characterization for `IsVectorFirstSensitivitySDE`. -/
@[simp] theorem isVectorFirstSensitivitySDE_iff {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (da : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → ℝ)
    (b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ)
    (db : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → ℝ)
    (θ : Fin r → ℝ) (S : ℝ≥0 → Ω → Fin d → ℝ)
    (J₀ : Ω → Fin d → Fin r → ℝ) (J : ℝ≥0 → Ω → Fin d → Fin r → ℝ) :
    IsVectorFirstSensitivitySDE hW a' da b' db θ S J₀ J ↔
      ∀ (i : Fin d) (j : Fin r),
        IsComponentMultiItoProcess hW
          (fun ω ↦ J₀ ω i j)
          (fun t ω ↦ da θ (S t ω) i j + ∑ q : Fin d, a' θ (S t ω) i q * J t ω q j)
          (fun l t ω ↦ db θ (S t ω) i l j + ∑ q : Fin d, b' θ (S t ω) i l q * J t ω q j)
          (fun t ω ↦ J t ω i j) :=
  Iff.rfl

/-- Drift coefficient for the second-order Hessian sensitivity tensor
$H_{i,j,k}(t) = \partial^2 (S_t)_i / (\partial \theta_j \partial \theta_k)$
(`SDE_analysis.tex:485`). -/
def vectorSecondSensitivityDrift {d r : ℕ}
    (a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (a'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (da' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin r → ℝ)
    (dda : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → Fin r → ℝ)
    (θ : Fin r → ℝ) (S : Fin d → ℝ)
    (J : Fin d → Fin r → ℝ) (H : Fin d → Fin r → Fin r → ℝ)
    (i : Fin d) (j k : Fin r) : ℝ :=
  dda θ S i j k +
    ∑ q : Fin d, da' θ S i q j * J q k +
    ∑ q : Fin d, da' θ S i q k * J q j +
    ∑ p : Fin d, ∑ q : Fin d, a'' θ S i p q * J p k * J q j +
    ∑ q : Fin d, a' θ S i q * H q j k

/-- Unapplied definition of `vectorSecondSensitivityDrift`. -/
lemma vectorSecondSensitivityDrift_def {d r : ℕ}
    (a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (a'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (da' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin r → ℝ)
    (dda : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → Fin r → ℝ) :
    vectorSecondSensitivityDrift a' a'' da' dda =
      fun θ S J H i j k ↦
        dda θ S i j k +
          ∑ q : Fin d, da' θ S i q j * J q k +
          ∑ q : Fin d, da' θ S i q k * J q j +
          ∑ p : Fin d, ∑ q : Fin d, a'' θ S i p q * J p k * J q j +
          ∑ q : Fin d, a' θ S i q * H q j k := rfl

/-- Pointwise evaluation of `vectorSecondSensitivityDrift`. -/
@[simp] theorem vectorSecondSensitivityDrift_apply {d r : ℕ}
    (a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (a'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (da' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin r → ℝ)
    (dda : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → Fin r → ℝ)
    (θ : Fin r → ℝ) (S : Fin d → ℝ)
    (J : Fin d → Fin r → ℝ) (H : Fin d → Fin r → Fin r → ℝ)
    (i : Fin d) (j k : Fin r) :
    vectorSecondSensitivityDrift a' a'' da' dda θ S J H i j k =
      dda θ S i j k +
        ∑ q : Fin d, da' θ S i q j * J q k +
        ∑ q : Fin d, da' θ S i q k * J q j +
        ∑ p : Fin d, ∑ q : Fin d, a'' θ S i p q * J p k * J q j +
        ∑ q : Fin d, a' θ S i q * H q j k := rfl

/-- Diffusion coefficient for the second-order Hessian sensitivity tensor
$H_{i,j,k}(t) = \partial^2 (S_t)_i / (\partial \theta_j \partial \theta_k)$
along Brownian channel $l \in \mathrm{Fin}\,m$ (`SDE_analysis.tex:485`). -/
def vectorSecondSensitivityDiff {d m r : ℕ}
    (b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ)
    (b'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin d → ℝ)
    (db' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin r → ℝ)
    (ddb : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → Fin r → ℝ)
    (θ : Fin r → ℝ) (S : Fin d → ℝ)
    (J : Fin d → Fin r → ℝ) (H : Fin d → Fin r → Fin r → ℝ)
    (i : Fin d) (l : Fin m) (j k : Fin r) : ℝ :=
  ddb θ S i l j k +
    ∑ q : Fin d, db' θ S i l q j * J q k +
    ∑ q : Fin d, db' θ S i l q k * J q j +
    ∑ p : Fin d, ∑ q : Fin d, b'' θ S i l p q * J p k * J q j +
    ∑ q : Fin d, b' θ S i l q * H q j k

/-- Unapplied definition of `vectorSecondSensitivityDiff`. -/
lemma vectorSecondSensitivityDiff_def {d m r : ℕ}
    (b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ)
    (b'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin d → ℝ)
    (db' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin r → ℝ)
    (ddb : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → Fin r → ℝ) :
    vectorSecondSensitivityDiff b' b'' db' ddb =
      fun θ S J H i l j k ↦
        ddb θ S i l j k +
          ∑ q : Fin d, db' θ S i l q j * J q k +
          ∑ q : Fin d, db' θ S i l q k * J q j +
          ∑ p : Fin d, ∑ q : Fin d, b'' θ S i l p q * J p k * J q j +
          ∑ q : Fin d, b' θ S i l q * H q j k := rfl

/-- Pointwise evaluation of `vectorSecondSensitivityDiff`. -/
@[simp] theorem vectorSecondSensitivityDiff_apply {d m r : ℕ}
    (b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ)
    (b'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin d → ℝ)
    (db' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin r → ℝ)
    (ddb : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → Fin r → ℝ)
    (θ : Fin r → ℝ) (S : Fin d → ℝ)
    (J : Fin d → Fin r → ℝ) (H : Fin d → Fin r → Fin r → ℝ)
    (i : Fin d) (l : Fin m) (j k : Fin r) :
    vectorSecondSensitivityDiff b' b'' db' ddb θ S J H i l j k =
      ddb θ S i l j k +
        ∑ q : Fin d, db' θ S i l q j * J q k +
        ∑ q : Fin d, db' θ S i l q k * J q j +
        ∑ p : Fin d, ∑ q : Fin d, b'' θ S i l p q * J p k * J q j +
        ∑ q : Fin d, b' θ S i l q * H q j k := rfl

/-- Second-order Hessian sensitivity tensor SDE for
$H_{i,j,k}(t) = \partial^2 (S_t)_i / (\partial \theta_j \partial \theta_k)$
(`SDE_analysis.tex:485`). -/
def IsVectorSecondSensitivitySDE {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (a'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (da' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin r → ℝ)
    (dda : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → Fin r → ℝ)
    (b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ)
    (b'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin d → ℝ)
    (db' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin r → ℝ)
    (ddb : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → Fin r → ℝ)
    (θ : Fin r → ℝ) (S : ℝ≥0 → Ω → Fin d → ℝ)
    (J : ℝ≥0 → Ω → Fin d → Fin r → ℝ)
    (H₀ : Ω → Fin d → Fin r → Fin r → ℝ)
    (H : ℝ≥0 → Ω → Fin d → Fin r → Fin r → ℝ) : Prop :=
  ∀ (i : Fin d) (j k : Fin r),
    IsComponentMultiItoProcess hW
      (fun ω ↦ H₀ ω i j k)
      (fun t ω ↦ vectorSecondSensitivityDrift a' a'' da' dda θ (S t ω) (J t ω) (H t ω) i j k)
      (fun l t ω ↦ vectorSecondSensitivityDiff b' b'' db' ddb θ (S t ω) (J t ω) (H t ω) i l j k)
      (fun t ω ↦ H t ω i j k)

/-- Unfolding characterization for `IsVectorSecondSensitivitySDE`. -/
@[simp] theorem isVectorSecondSensitivitySDE_iff {d m r : ℕ} {W : ℝ≥0 → Ω → Fin m → ℝ}
    (hW : ∀ l : Fin m, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω l) P)
    (a' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → ℝ)
    (a'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (da' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin d → Fin r → ℝ)
    (dda : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin r → Fin r → ℝ)
    (b' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → ℝ)
    (b'' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin d → ℝ)
    (db' : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin d → Fin r → ℝ)
    (ddb : (Fin r → ℝ) → (Fin d → ℝ) → Fin d → Fin m → Fin r → Fin r → ℝ)
    (θ : Fin r → ℝ) (S : ℝ≥0 → Ω → Fin d → ℝ)
    (J : ℝ≥0 → Ω → Fin d → Fin r → ℝ)
    (H₀ : Ω → Fin d → Fin r → Fin r → ℝ)
    (H : ℝ≥0 → Ω → Fin d → Fin r → Fin r → ℝ) :
    IsVectorSecondSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ S J H₀ H ↔
      ∀ (i : Fin d) (j k : Fin r),
        IsComponentMultiItoProcess hW
          (fun ω ↦ H₀ ω i j k)
          (fun t ω ↦ vectorSecondSensitivityDrift a' a'' da' dda θ (S t ω) (J t ω) (H t ω) i j k)
          (fun l t ω ↦
            vectorSecondSensitivityDiff b' b'' db' ddb θ (S t ω) (J t ω) (H t ω) i l j k)
          (fun t ω ↦ H t ω i j k) :=
  Iff.rfl

/-- Exact reduction of `IsVectorStateSDE` with $d = m = r = 1$ to scalar `IsStateSDE`
(`SDE_analysis.tex:480-489`). -/
theorem isVectorStateSDE_finOne_iff {W : ℝ≥0 → Ω → ℝ}
    {hW : ∀ _ : Fin 1, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω) P}
    {a b : ℝ → ℝ → ℝ} {θ : ℝ} {S₀ : Ω → ℝ} {S : ℝ≥0 → Ω → ℝ} :
    IsVectorStateSDE (d := 1) (m := 1) (r := 1) hW
      (fun θ' S' _ ↦ a (θ' 0) (S' 0))
      (fun θ' S' _ _ ↦ b (θ' 0) (S' 0))
      (fun _ ↦ θ) (fun ω _ ↦ S₀ ω) (fun t ω _ ↦ S t ω) ↔
    IsStateSDE (hW 0) a b θ S₀ S := by
  simp only [isVectorStateSDE_iff, Fin.forall_fin_one, isComponentMultiItoProcess_finOne_iff,
    isStateSDE_iff]

/-- Exact reduction of `IsVectorFirstSensitivitySDE` with $d = m = r = 1$ to scalar
`IsSensitivitySDE` (`SDE_analysis.tex:484`). -/
theorem isVectorFirstSensitivitySDE_finOne_iff {W : ℝ≥0 → Ω → ℝ}
    {hW : ∀ _ : Fin 1, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω) P}
    {a' da b' db : ℝ → ℝ → ℝ} {θ : ℝ}
    {S : ℝ≥0 → Ω → ℝ} {dS₀ : Ω → ℝ} {dS : ℝ≥0 → Ω → ℝ} :
    IsVectorFirstSensitivitySDE (d := 1) (m := 1) (r := 1) hW
      (fun θ' S' _ _ ↦ a' (θ' 0) (S' 0))
      (fun θ' S' _ _ ↦ da (θ' 0) (S' 0))
      (fun θ' S' _ _ _ ↦ b' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ ↦ db (θ' 0) (S' 0))
      (fun _ ↦ θ) (fun t ω _ ↦ S t ω)
      (fun ω _ _ ↦ dS₀ ω) (fun t ω _ _ ↦ dS t ω) ↔
    IsSensitivitySDE (hW 0) a' da b' db θ S dS₀ dS := by
  simp only [isVectorFirstSensitivitySDE_iff, Fin.forall_fin_one,
    isComponentMultiItoProcess_finOne_iff, isSensitivitySDE_iff, Fin.sum_univ_one]

/-- Specialization of `vectorSecondSensitivityDrift` with $d = r = 1$ to
`secondOrderSensitivityDrift`. -/
theorem vectorSecondSensitivityDrift_finOne
    (a' a'' da' dda : ℝ → ℝ → ℝ) (θ S dS ddS : ℝ) :
    vectorSecondSensitivityDrift (d := 1) (r := 1)
      (fun θ' S' _ _ ↦ a' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ ↦ a'' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ ↦ da' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ ↦ dda (θ' 0) (S' 0))
      (fun _ ↦ θ) (fun _ ↦ S) (fun _ _ ↦ dS) (fun _ _ _ ↦ ddS) 0 0 0 =
      secondOrderSensitivityDrift a' a'' da' dda θ S dS ddS := by
  simp only [vectorSecondSensitivityDrift_apply, secondOrderSensitivityDrift_apply,
    Fin.sum_univ_one]
  ring

/-- Specialization of `vectorSecondSensitivityDiff` with $d = m = r = 1$ to
`secondOrderSensitivityDiff`. -/
theorem vectorSecondSensitivityDiff_finOne
    (b' b'' db' ddb : ℝ → ℝ → ℝ) (θ S dS ddS : ℝ) :
    vectorSecondSensitivityDiff (d := 1) (m := 1) (r := 1)
      (fun θ' S' _ _ _ ↦ b' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ _ ↦ b'' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ _ ↦ db' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ _ ↦ ddb (θ' 0) (S' 0))
      (fun _ ↦ θ) (fun _ ↦ S) (fun _ _ ↦ dS) (fun _ _ _ ↦ ddS) 0 0 0 0 =
      secondOrderSensitivityDiff b' b'' db' ddb θ S dS ddS := by
  simp only [vectorSecondSensitivityDiff_apply, secondOrderSensitivityDiff_apply,
    Fin.sum_univ_one]
  ring

end VectorExtensions

/-! ### Section 4.2: Second-order and $k$-th order sensitivity SDEs (`SDE_analysis.tex:501-525`) -/

section HigherOrderSDEs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Second-order pathwise sensitivity SDE solution $\ddot{S}_t$ (`SDE_analysis.tex:504-505`):
$$\mathrm{d}\ddot{S}_t
  = \bigl(\ddot{a}_t + 2\dot{a}'_t \dot{S}_t + a''_t (\dot{S}_t)^2 + a'_t \ddot{S}_t\bigr)
      \,\mathrm{d}t
    + \bigl(\ddot{b}_t + 2\dot{b}'_t \dot{S}_t + b''_t (\dot{S}_t)^2 + b'_t \ddot{S}_t\bigr)
      \,\mathrm{d}W_t.$$ -/
def IsSecondOrderSensitivitySDE (hW : IsFilteredPreBrownianReal ℱ W P)
    (a' a'' da' dda b' b'' db' ddb : ℝ → ℝ → ℝ) (θ : ℝ)
    (S dS : ℝ≥0 → Ω → ℝ) (ddS₀ : Ω → ℝ) (ddS : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianItoProcess hW ddS₀
    (fun t ω ↦ secondOrderSensitivityDrift a' a'' da' dda θ (S t ω) (dS t ω) (ddS t ω))
    (fun t ω ↦ secondOrderSensitivityDiff b' b'' db' ddb θ (S t ω) (dS t ω) (ddS t ω))
    ddS

/-- Unfolding lemma for `IsSecondOrderSensitivitySDE`. -/
@[simp] theorem isSecondOrderSensitivitySDE_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    (a' a'' da' dda b' b'' db' ddb : ℝ → ℝ → ℝ) (θ : ℝ)
    (S dS : ℝ≥0 → Ω → ℝ) (ddS₀ : Ω → ℝ) (ddS : ℝ≥0 → Ω → ℝ) :
    IsSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ S dS ddS₀ ddS ↔
      IsBrownianItoProcess hW ddS₀
        (fun t ω ↦ secondOrderSensitivityDrift a' a'' da' dda θ (S t ω) (dS t ω) (ddS t ω))
        (fun t ω ↦ secondOrderSensitivityDiff b' b'' db' ddb θ (S t ω) (dS t ω) (ddS t ω))
        ddS := Iff.rfl

/-- Exact reduction of `IsVectorSecondSensitivitySDE` with $d = m = r = 1$ to scalar
`IsSecondOrderSensitivitySDE` (`SDE_analysis.tex:485, 504-505`). -/
theorem isVectorSecondSensitivitySDE_finOne_iff
    {hW : ∀ _ : Fin 1, IsFilteredPreBrownianReal ℱ (fun t ω ↦ W t ω) P}
    {a' a'' da' dda b' b'' db' ddb : ℝ → ℝ → ℝ} {θ : ℝ}
    {S dS : ℝ≥0 → Ω → ℝ} {ddS₀ : Ω → ℝ} {ddS : ℝ≥0 → Ω → ℝ} :
    IsVectorSecondSensitivitySDE (d := 1) (m := 1) (r := 1) hW
      (fun θ' S' _ _ ↦ a' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ ↦ a'' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ ↦ da' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ ↦ dda (θ' 0) (S' 0))
      (fun θ' S' _ _ _ ↦ b' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ _ ↦ b'' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ _ ↦ db' (θ' 0) (S' 0))
      (fun θ' S' _ _ _ _ ↦ ddb (θ' 0) (S' 0))
      (fun _ ↦ θ) (fun t ω _ ↦ S t ω) (fun t ω _ _ ↦ dS t ω)
      (fun ω _ _ _ ↦ ddS₀ ω) (fun t ω _ _ _ ↦ ddS t ω) ↔
    IsSecondOrderSensitivitySDE (hW 0) a' a'' da' dda b' b'' db' ddb θ S dS ddS₀ ddS := by
  simp only [isVectorSecondSensitivitySDE_iff, Fin.forall_fin_one,
    isComponentMultiItoProcess_finOne_iff, vectorSecondSensitivityDrift_finOne,
    vectorSecondSensitivityDiff_finOne, isSecondOrderSensitivitySDE_iff]

/-- Continuous Euler–Maruyama discretization $\widehat{\ddot{S}}_t$ of the second-order
sensitivity SDE with uniform timestep $h$ (`SDE_analysis.tex:523-525`):
$$\mathrm{d}\widehat{\ddot{S}}_t
  = \bigl(\widehat{\ddot{a}}_{\underline{t}}
      + 2\widehat{\dot{a}}'_{\underline{t}}\widehat{\dot{S}}_{\underline{t}}
      + \widehat{a}''_{\underline{t}}(\widehat{\dot{S}}_{\underline{t}})^2
      + \widehat{a}'_{\underline{t}}\widehat{\ddot{S}}_{\underline{t}}\bigr)\,\mathrm{d}t
    + \bigl(\widehat{\ddot{b}}_{\underline{t}}
      + 2\widehat{\dot{b}}'_{\underline{t}}\widehat{\dot{S}}_{\underline{t}}
      + \widehat{b}''_{\underline{t}}(\widehat{\dot{S}}_{\underline{t}})^2
      + \widehat{b}'_{\underline{t}}\widehat{\ddot{S}}_{\underline{t}}\bigr)\,\mathrm{d}W_t.$$ -/
def IsEulerSecondOrderSensitivitySDE (hW : IsFilteredPreBrownianReal ℱ W P)
    (a' a'' da' dda b' b'' db' ddb : ℝ → ℝ → ℝ) (θ : ℝ) (h : ℝ≥0)
    (Shat hdS : ℝ≥0 → Ω → ℝ) (hddS₀ : Ω → ℝ) (hddS : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianItoProcess hW hddS₀
    (fun t ω ↦ secondOrderSensitivityDrift a' a'' da' dda θ
      (Shat (floorStep h t) ω) (hdS (floorStep h t) ω) (hddS (floorStep h t) ω))
    (fun t ω ↦ secondOrderSensitivityDiff b' b'' db' ddb θ
      (Shat (floorStep h t) ω) (hdS (floorStep h t) ω) (hddS (floorStep h t) ω))
    hddS

/-- Unfolding lemma for `IsEulerSecondOrderSensitivitySDE`. -/
@[simp] theorem isEulerSecondOrderSensitivitySDE_iff (hW : IsFilteredPreBrownianReal ℱ W P)
    (a' a'' da' dda b' b'' db' ddb : ℝ → ℝ → ℝ) (θ : ℝ) (h : ℝ≥0)
    (Shat hdS : ℝ≥0 → Ω → ℝ) (hddS₀ : Ω → ℝ) (hddS : ℝ≥0 → Ω → ℝ) :
    IsEulerSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ h Shat hdS hddS₀ hddS ↔
      IsBrownianItoProcess hW hddS₀
        (fun t ω ↦ secondOrderSensitivityDrift a' a'' da' dda θ
          (Shat (floorStep h t) ω) (hdS (floorStep h t) ω) (hddS (floorStep h t) ω))
        (fun t ω ↦ secondOrderSensitivityDiff b' b'' db' ddb θ
          (Shat (floorStep h t) ω) (hdS (floorStep h t) ω) (hddS (floorStep h t) ω))
        hddS := Iff.rfl

/-- A single monomial summand
$$c_m \, \frac{\partial^{i+j} f}{\partial \theta^i \partial S^j}(\theta, S)
  \prod_{l=1}^{k-1} (S^{(l)})^{q_l}$$
in the $k$-th order sensitivity forcing expansion (`SDE_analysis.tex:515-521`), with
$2 \le i + j \le k$ and $\sum_{l=1}^{k-1} q_l = j$. -/
structure HigherOrderForcingTerm (k : ℕ) where
  /-- Combinatorial multiplier $c_m$ in the $k$-th order sensitivity forcing sum. -/
  coeff : ℝ
  /-- Order $i$ of partial differentiation with respect to $\theta$. -/
  i : ℕ
  /-- Order $j$ of partial differentiation with respect to $S$. -/
  j : ℕ
  /-- Exponents $q_1, \dots, q_{k-1}$ of lower-order sensitivities $S^{(1)}, \dots, S^{(k-1)}$. -/
  q : Fin (k - 1) → ℕ
  /-- Coefficient partial derivative $\frac{\partial^{i+j} f}{\partial \theta^i \partial S^j}$. -/
  delf : ℝ → ℝ → ℝ
  /-- State derivative $\frac{\partial^{i+j+1} f}{\partial \theta^i \partial S^{j+1}}$. -/
  delf' : ℝ → ℝ → ℝ
  /-- Lower bound $2 \le i + j$ (`SDE_analysis.tex:520`). -/
  hij_lower : 2 ≤ i + j
  /-- Upper bound $i + j \le k$ (`SDE_analysis.tex:520`). -/
  hij_upper : i + j ≤ k
  /-- Partition identity $\sum_{l=1}^{k-1} q_l = j$ (`SDE_analysis.tex:521`). -/
  hsum_q : ∑ l : Fin (k - 1), q l = j

/-- Evaluate a single $k$-th order sensitivity forcing term using `higherOrderSensitivityMonomial`
(`SDE_analysis.tex:517-518`). -/
def HigherOrderForcingTerm.eval {k : ℕ} (m : HigherOrderForcingTerm k)
    (θ S : ℝ) (Sderiv : Fin (k - 1) → ℝ) : ℝ :=
  m.coeff * higherOrderSensitivityMonomial m.delf m.q θ S Sderiv

/-- Unapplied definition of `HigherOrderForcingTerm.eval`. -/
lemma HigherOrderForcingTerm.eval_def {k : ℕ} (m : HigherOrderForcingTerm k) :
    m.eval = fun θ S Sderiv ↦
      m.coeff * higherOrderSensitivityMonomial m.delf m.q θ S Sderiv := rfl

/-- Pointwise evaluation of `HigherOrderForcingTerm.eval`. -/
@[simp] theorem HigherOrderForcingTerm.eval_apply {k : ℕ} (m : HigherOrderForcingTerm k)
    (θ S : ℝ) (Sderiv : Fin (k - 1) → ℝ) :
    m.eval θ S Sderiv =
      m.coeff * (m.delf θ S * ∏ l : Fin (k - 1), Sderiv l ^ m.q l) := rfl

/-- Total $k$-th order sensitivity forcing $a_t^{(k)}$ (or $b_t^{(k)}$) obtained by summing a
finite collection of forcing terms (`SDE_analysis.tex:515-521`). -/
def higherOrderSensitivityForcing {k : ℕ} {ι : Type*} (s : Finset ι)
    (terms : ι → HigherOrderForcingTerm k) (θ S : ℝ) (Sderiv : Fin (k - 1) → ℝ) : ℝ :=
  ∑ m ∈ s, (terms m).eval θ S Sderiv

/-- Unapplied definition of `higherOrderSensitivityForcing`. -/
lemma higherOrderSensitivityForcing_def {k : ℕ} {ι : Type*} (s : Finset ι)
    (terms : ι → HigherOrderForcingTerm k) :
    higherOrderSensitivityForcing s terms =
      fun θ S Sderiv ↦ ∑ m ∈ s, (terms m).eval θ S Sderiv := rfl

/-- Pointwise evaluation of `higherOrderSensitivityForcing`. -/
@[simp] theorem higherOrderSensitivityForcing_apply {k : ℕ} {ι : Type*} (s : Finset ι)
    (terms : ι → HigherOrderForcingTerm k) (θ S : ℝ) (Sderiv : Fin (k - 1) → ℝ) :
    higherOrderSensitivityForcing s terms θ S Sderiv =
      ∑ m ∈ s, (terms m).eval θ S Sderiv := rfl

/-- General $k$-th order pathwise sensitivity SDE (`SDE_analysis.tex:511-521`):
$$\mathrm{d}S_t^{(k)} = \bigl(a_t^{(k)} + a'(\theta, S_t) S_t^{(k)}\bigr)\,\mathrm{d}t
  + \bigl(b_t^{(k)} + b'(\theta, S_t) S_t^{(k)}\bigr)\,\mathrm{d}W_t,$$
where $a_t^{(k)}$ and $b_t^{(k)}$ are finite sums of lower-order sensitivity monomials. -/
def IsHigherOrderSensitivitySDE {k : ℕ} {ι_a ι_b : Type*}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (s_a : Finset ι_a) (terms_a : ι_a → HigherOrderForcingTerm k)
    (s_b : Finset ι_b) (terms_b : ι_b → HigherOrderForcingTerm k)
    (a' b' : ℝ → ℝ → ℝ) (θ : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (Sderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ)
    (Sk₀ : Ω → ℝ) (Sk : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianItoProcess hW Sk₀
    (fun t ω ↦
      higherOrderSensitivityForcing s_a terms_a θ (S t ω) (fun l ↦ Sderiv l t ω) +
        a' θ (S t ω) * Sk t ω)
    (fun t ω ↦
      higherOrderSensitivityForcing s_b terms_b θ (S t ω) (fun l ↦ Sderiv l t ω) +
        b' θ (S t ω) * Sk t ω)
    Sk

/-- Unfolding lemma for `IsHigherOrderSensitivitySDE`. -/
@[simp] theorem isHigherOrderSensitivitySDE_iff {k : ℕ} {ι_a ι_b : Type*}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (s_a : Finset ι_a) (terms_a : ι_a → HigherOrderForcingTerm k)
    (s_b : Finset ι_b) (terms_b : ι_b → HigherOrderForcingTerm k)
    (a' b' : ℝ → ℝ → ℝ) (θ : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (Sderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ)
    (Sk₀ : Ω → ℝ) (Sk : ℝ≥0 → Ω → ℝ) :
    IsHigherOrderSensitivitySDE hW s_a terms_a s_b terms_b a' b' θ S Sderiv Sk₀ Sk ↔
      IsBrownianItoProcess hW Sk₀
        (fun t ω ↦
          higherOrderSensitivityForcing s_a terms_a θ (S t ω) (fun l ↦ Sderiv l t ω) +
            a' θ (S t ω) * Sk t ω)
        (fun t ω ↦
          higherOrderSensitivityForcing s_b terms_b θ (S t ω) (fun l ↦ Sderiv l t ω) +
            b' θ (S t ω) * Sk t ω)
        Sk := Iff.rfl

/-- Continuous Euler–Maruyama discretization $\widehat{S}_t^{(k)}$ of the $k$-th order
sensitivity SDE (`SDE_analysis.tex:523-525`):
$$\mathrm{d}\widehat{S}_t^{(k)}
  = \bigl(\widehat{a}_{\underline{t}}^{(k)}
      + a'(\theta, \widehat{S}_{\underline{t}}) \widehat{S}_{\underline{t}}^{(k)}\bigr)\,\mathrm{d}t
    + \bigl(\widehat{b}_{\underline{t}}^{(k)}
      + b'(\theta, \widehat{S}_{\underline{t}}) \widehat{S}_{\underline{t}}^{(k)}\bigr)
      \,\mathrm{d}W_t.$$ -/
def IsEulerHigherOrderSensitivitySDE {k : ℕ} {ι_a ι_b : Type*}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (s_a : Finset ι_a) (terms_a : ι_a → HigherOrderForcingTerm k)
    (s_b : Finset ι_b) (terms_b : ι_b → HigherOrderForcingTerm k)
    (a' b' : ℝ → ℝ → ℝ) (θ : ℝ) (h : ℝ≥0)
    (Shat : ℝ≥0 → Ω → ℝ) (hSderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ)
    (hSk₀ : Ω → ℝ) (hSk : ℝ≥0 → Ω → ℝ) : Prop :=
  IsBrownianItoProcess hW hSk₀
    (fun t ω ↦
      higherOrderSensitivityForcing s_a terms_a θ (Shat (floorStep h t) ω)
          (fun l ↦ hSderiv l (floorStep h t) ω) +
        a' θ (Shat (floorStep h t) ω) * hSk (floorStep h t) ω)
    (fun t ω ↦
      higherOrderSensitivityForcing s_b terms_b θ (Shat (floorStep h t) ω)
          (fun l ↦ hSderiv l (floorStep h t) ω) +
        b' θ (Shat (floorStep h t) ω) * hSk (floorStep h t) ω)
    hSk

/-- Unfolding lemma for `IsEulerHigherOrderSensitivitySDE`. -/
@[simp] theorem isEulerHigherOrderSensitivitySDE_iff {k : ℕ} {ι_a ι_b : Type*}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (s_a : Finset ι_a) (terms_a : ι_a → HigherOrderForcingTerm k)
    (s_b : Finset ι_b) (terms_b : ι_b → HigherOrderForcingTerm k)
    (a' b' : ℝ → ℝ → ℝ) (θ : ℝ) (h : ℝ≥0)
    (Shat : ℝ≥0 → Ω → ℝ) (hSderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ)
    (hSk₀ : Ω → ℝ) (hSk : ℝ≥0 → Ω → ℝ) :
    IsEulerHigherOrderSensitivitySDE hW s_a terms_a s_b terms_b a' b' θ h Shat hSderiv hSk₀ hSk ↔
      IsBrownianItoProcess hW hSk₀
        (fun t ω ↦
          higherOrderSensitivityForcing s_a terms_a θ (Shat (floorStep h t) ω)
              (fun l ↦ hSderiv l (floorStep h t) ω) +
            a' θ (Shat (floorStep h t) ω) * hSk (floorStep h t) ω)
        (fun t ω ↦
          higherOrderSensitivityForcing s_b terms_b θ (Shat (floorStep h t) ω)
              (fun l ↦ hSderiv l (floorStep h t) ω) +
            b' θ (Shat (floorStep h t) ω) * hSk (floorStep h t) ω)
        hSk := Iff.rfl

/-- Canonical three-term forcing family for $k = 2$ (`SDE_analysis.tex:504-505`):
$\ddot{f}(\theta, S) + 2 \dot{f}'(\theta, S) \dot{S} + f''(\theta, S) \dot{S}^2$. -/
def secondOrderForcingTerms (f'' df' ddf f''' ddf' dddf : ℝ → ℝ → ℝ) :
    Fin 3 → HigherOrderForcingTerm 2
  | ⟨0, _⟩ => {
      coeff := 1
      i := 2
      j := 0
      q := fun _ ↦ 0
      delf := ddf
      delf' := dddf
      hij_lower := le_rfl
      hij_upper := le_rfl
      hsum_q := by simp
    }
  | ⟨1, _⟩ => {
      coeff := 2
      i := 1
      j := 1
      q := fun _ ↦ 1
      delf := df'
      delf' := ddf'
      hij_lower := le_rfl
      hij_upper := le_rfl
      hsum_q := by simp
    }
  | ⟨2, _⟩ => {
      coeff := 1
      i := 0
      j := 2
      q := fun _ ↦ 2
      delf := f''
      delf' := f'''
      hij_lower := le_rfl
      hij_upper := le_rfl
      hsum_q := by simp
    }

/-- Exact algebraic equivalence between the $k = 2$ forcing sum plus $f' \ddot{S}$ and
`secondOrderSensitivityDrift` (`SDE_analysis.tex:504, 511-521`). -/
theorem higherOrderSensitivityForcing_two_add_eq_secondOrderDrift
    (f' f'' df' ddf f''' ddf' dddf : ℝ → ℝ → ℝ) (θ S dS ddS : ℝ) :
    higherOrderSensitivityForcing Finset.univ
        (secondOrderForcingTerms f'' df' ddf f''' ddf' dddf) θ S (fun _ ↦ dS) +
      f' θ S * ddS =
      secondOrderSensitivityDrift f' f'' df' ddf θ S dS ddS := by
  simp only [higherOrderSensitivityForcing_apply, Fin.sum_univ_three,
    HigherOrderForcingTerm.eval_apply, secondOrderForcingTerms, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.reduceSub, pow_one,
    secondOrderSensitivityDrift_apply]
  ring

/-- Exact algebraic equivalence between the $k = 2$ forcing sum plus $f' \ddot{S}$ and
`secondOrderSensitivityDiff` (`SDE_analysis.tex:505, 511-521`). -/
theorem higherOrderSensitivityForcing_two_add_eq_secondOrderDiff
    (f' f'' df' ddf f''' ddf' dddf : ℝ → ℝ → ℝ) (θ S dS ddS : ℝ) :
    higherOrderSensitivityForcing Finset.univ
        (secondOrderForcingTerms f'' df' ddf f''' ddf' dddf) θ S (fun _ ↦ dS) +
      f' θ S * ddS =
      secondOrderSensitivityDiff f' f'' df' ddf θ S dS ddS := by
  simp only [higherOrderSensitivityForcing_apply, Fin.sum_univ_three,
    HigherOrderForcingTerm.eval_apply, secondOrderForcingTerms, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.reduceSub, pow_one,
    secondOrderSensitivityDiff_apply]
  ring

/-- Equivalence between `IsHigherOrderSensitivitySDE` at $k = 2$ and
`IsSecondOrderSensitivitySDE` (`SDE_analysis.tex:504-521`). -/
theorem isHigherOrderSensitivitySDE_two_iff
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (a' a'' da' dda a''' dda' ddda b' b'' db' ddb b''' ddb' dddb : ℝ → ℝ → ℝ)
    (θ : ℝ) (S dS : ℝ≥0 → Ω → ℝ) (ddS₀ : Ω → ℝ) (ddS : ℝ≥0 → Ω → ℝ) :
    IsHigherOrderSensitivitySDE hW
        Finset.univ (secondOrderForcingTerms a'' da' dda a''' dda' ddda)
        Finset.univ (secondOrderForcingTerms b'' db' ddb b''' ddb' dddb)
        a' b' θ S (fun _ ↦ dS) ddS₀ ddS ↔
      IsSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ S dS ddS₀ ddS := by
  rw [isHigherOrderSensitivitySDE_iff, isSecondOrderSensitivitySDE_iff]
  have h1 : (fun t ω ↦ higherOrderSensitivityForcing Finset.univ
      (secondOrderForcingTerms a'' da' dda a''' dda' ddda) θ (S t ω) (fun _ ↦ dS t ω) +
    a' θ (S t ω) * ddS t ω) =
      fun t ω ↦ secondOrderSensitivityDrift a' a'' da' dda θ (S t ω) (dS t ω) (ddS t ω) := by
    ext t ω
    exact higherOrderSensitivityForcing_two_add_eq_secondOrderDrift _ _ _ _ _ _ _ _ _ _ _
  have h2 : (fun t ω ↦ higherOrderSensitivityForcing Finset.univ
      (secondOrderForcingTerms b'' db' ddb b''' ddb' dddb) θ (S t ω) (fun _ ↦ dS t ω) +
    b' θ (S t ω) * ddS t ω) =
      fun t ω ↦ secondOrderSensitivityDiff b' b'' db' ddb θ (S t ω) (dS t ω) (ddS t ω) := by
    ext t ω
    exact higherOrderSensitivityForcing_two_add_eq_secondOrderDiff _ _ _ _ _ _ _ _ _ _ _
  rw [h1, h2]

/-- Equivalence between `IsEulerHigherOrderSensitivitySDE` at $k = 2$ and
`IsEulerSecondOrderSensitivitySDE` (`SDE_analysis.tex:504-525`). -/
theorem isEulerHigherOrderSensitivitySDE_two_iff
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (a' a'' da' dda a''' dda' ddda b' b'' db' ddb b''' ddb' dddb : ℝ → ℝ → ℝ)
    (θ : ℝ) (h : ℝ≥0) (Shat hdS : ℝ≥0 → Ω → ℝ) (hddS₀ : Ω → ℝ) (hddS : ℝ≥0 → Ω → ℝ) :
    IsEulerHigherOrderSensitivitySDE hW
        Finset.univ (secondOrderForcingTerms a'' da' dda a''' dda' ddda)
        Finset.univ (secondOrderForcingTerms b'' db' ddb b''' ddb' dddb)
        a' b' θ h Shat (fun _ ↦ hdS) hddS₀ hddS ↔
      IsEulerSecondOrderSensitivitySDE hW a' a'' da' dda b' b'' db' ddb θ h
        Shat hdS hddS₀ hddS := by
  rw [isEulerHigherOrderSensitivitySDE_iff, isEulerSecondOrderSensitivitySDE_iff]
  have h1 : (fun t ω ↦ higherOrderSensitivityForcing Finset.univ
      (secondOrderForcingTerms a'' da' dda a''' dda' ddda) θ (Shat (floorStep h t) ω)
        (fun _ ↦ hdS (floorStep h t) ω) +
    a' θ (Shat (floorStep h t) ω) * hddS (floorStep h t) ω) =
      fun t ω ↦ secondOrderSensitivityDrift a' a'' da' dda θ
        (Shat (floorStep h t) ω) (hdS (floorStep h t) ω) (hddS (floorStep h t) ω) := by
    ext t ω
    exact higherOrderSensitivityForcing_two_add_eq_secondOrderDrift _ _ _ _ _ _ _ _ _ _ _
  have h2 : (fun t ω ↦ higherOrderSensitivityForcing Finset.univ
      (secondOrderForcingTerms b'' db' ddb b''' ddb' dddb) θ (Shat (floorStep h t) ω)
        (fun _ ↦ hdS (floorStep h t) ω) +
    b' θ (Shat (floorStep h t) ω) * hddS (floorStep h t) ω) =
      fun t ω ↦ secondOrderSensitivityDiff b' b'' db' ddb θ
        (Shat (floorStep h t) ω) (hdS (floorStep h t) ω) (hddS (floorStep h t) ω) := by
    ext t ω
    exact higherOrderSensitivityForcing_two_add_eq_secondOrderDiff _ _ _ _ _ _ _ _ _ _ _
  rw [h1, h2]

end HigherOrderSDEs

/-! ### Section 4.2: Inductive $L^p$ forcing-difference bounds (`SDE_analysis.tex:526-540`) -/

section InductiveForcingBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Uniform derivative and Lipschitz-in-state bounds on a $k$-th order forcing term
(`SDE_analysis.tex:527-528`): $|\partial_\theta^i \partial_S^j f(\theta, S)| \le L$ and
$|\partial_\theta^i \partial_S^{j+1} f(\theta, S)| \le L$. -/
structure HigherOrderForcingTerm.BoundedCoeff {k : ℕ} (m : HigherOrderForcingTerm k) (L : ℝ) :
    Prop where
  /-- Nonnegativity of the derivative bound $L$. -/
  L_nonneg : 0 ≤ L
  /-- Uniform bound on $\partial_\theta^i \partial_S^j f(\theta, S)$. -/
  abs_delf_le : ∀ θ S, |m.delf θ S| ≤ L
  /-- Differentiability in the state variable $S$. -/
  hasDerivAt_delf : ∀ θ S, HasDerivAt (m.delf θ) (m.delf' θ S) S
  /-- Uniform bound on $\partial_\theta^i \partial_S^{j+1} f(\theta, S)$. -/
  abs_delf'_le : ∀ θ S, |m.delf' θ S| ≤ L

theorem HigherOrderForcingTerm.BoundedCoeff.abs_delf_sub_le {k : ℕ}
    {m : HigherOrderForcingTerm k} {L : ℝ} (hm : m.BoundedCoeff L) (θ x y : ℝ) :
    |m.delf θ x - m.delf θ y| ≤ L * |x - y| := by
  have hlip : LipschitzWith ⟨L, hm.L_nonneg⟩ (m.delf θ) :=
    lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (hm.hasDerivAt_delf θ z).differentiableAt) fun z ↦ by
      change ‖deriv (m.delf θ) z‖ ≤ L
      rw [Real.norm_eq_abs, (hm.hasDerivAt_delf θ z).deriv]
      exact hm.abs_delf'_le θ z
  exact (hlip.dist_le_mul x y).trans_eq (by rw [Real.dist_eq]; rfl)

theorem HigherOrderForcingTerm.BoundedCoeff.continuous_delf {k : ℕ}
    {m : HigherOrderForcingTerm k} {L : ℝ} (hm : m.BoundedCoeff L) (θ : ℝ) :
    Continuous (m.delf θ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hm.hasDerivAt_delf θ x).continuousAt

/-- Inductive $L^q$ moment, short-time increment, and Euler–Maruyama strong-error bounds up to
exponent $q_{\max}$ for the state ($j = 0$) and lower-order sensitivities ($1 \le j < k$) on
$[0, T]$ at step size $h$ (`SDE_analysis.tex:529-534`). -/
structure HigherOrderInductiveBounds (P : Measure Ω) (k : ℕ) (T h : ℝ≥0) (q_max : ℝ)
    (S Shat : ℝ≥0 → Ω → ℝ) (Sderiv hSderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ)
    (c₁ c₂ c₃ : ℝ → ℝ) : Prop where
  /-- Nonnegativity of the inductive constants $c_q^{(1)}, c_q^{(2)}, c_q^{(3)}$. -/
  c₁_nonneg : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → 0 ≤ c₁ q
  c₂_nonneg : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → 0 ≤ c₂ q
  c₃_nonneg : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → 0 ≤ c₃ q
  /-- Measurability of exact and Euler state and lower-order sensitivity marginals. -/
  meas_S : ∀ t ≤ T, AEStronglyMeasurable (S t) P
  meas_Shat : ∀ t ≤ T, AEStronglyMeasurable (Shat t) P
  meas_Sderiv : ∀ (l : Fin (k - 1)) {t : ℝ≥0}, t ≤ T → AEStronglyMeasurable (Sderiv l t) P
  meas_hSderiv : ∀ (l : Fin (k - 1)) {t : ℝ≥0}, t ≤ T → AEStronglyMeasurable (hSderiv l t) P
  /-- $L^q$ integrability and uniform bound $\mathbb{E}[|S_t|^q] \le c_q^{(1)}$ for $t \le T$. -/
  int_S : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → ∀ t ≤ T, Integrable (fun ω ↦ |S t ω| ^ q) P
  bound_S : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → ∀ t ≤ T, ∫ ω, |S t ω| ^ q ∂P ≤ c₁ q
  /-- $L^q$ integrability and uniform bound $\mathbb{E}[|\widehat{S}_t|^q] \le c_q^{(1)}$. -/
  int_Shat : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → ∀ t ≤ T, Integrable (fun ω ↦ |Shat t ω| ^ q) P
  bound_Shat : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → ∀ t ≤ T, ∫ ω, |Shat t ω| ^ q ∂P ≤ c₁ q
  /-- Short-time increment bound $\mathbb{E}[|S_s - S_{t_0}|^q] \le c_q^{(2)} (s - t_0)^{q/2}$. -/
  int_S_sub : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → ∀ t₀ s, t₀ ≤ s → s ≤ T →
    Integrable (fun ω ↦ |S s ω - S t₀ ω| ^ q) P
  bound_S_sub : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → ∀ t₀ s, t₀ ≤ s → s ≤ T →
    ∫ ω, |S s ω - S t₀ ω| ^ q ∂P ≤ c₂ q * ((s : ℝ) - (t₀ : ℝ)) ^ (q / 2)
  /-- Euler strong error bound $\mathbb{E}[|S_t - \widehat{S}_t|^q] \le c_q^{(3)} h^{q/2}$. -/
  int_S_sub_Shat : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → ∀ t ≤ T,
    Integrable (fun ω ↦ |S t ω - Shat t ω| ^ q) P
  bound_S_sub_Shat : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → 0 < h → ∀ t ≤ T,
    ∫ ω, |S t ω - Shat t ω| ^ q ∂P ≤ c₃ q * (h : ℝ) ^ (q / 2)
  /-- Inductive bound (1) (`SDE_analysis.tex:531`):
  $\mathbb{E}[|S_t^{(l)}|^q] \le c_q^{(1)}$ and
  $\mathbb{E}[|\widehat{S}_t^{(l)}|^q] \le c_q^{(1)}$. -/
  int_Sderiv : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → ∀ (l : Fin (k - 1)) {t : ℝ≥0}, t ≤ T →
    Integrable (fun ω ↦ |Sderiv l t ω| ^ q) P
  bound_Sderiv : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → ∀ (l : Fin (k - 1)) {t : ℝ≥0}, t ≤ T →
    ∫ ω, |Sderiv l t ω| ^ q ∂P ≤ c₁ q
  int_hSderiv : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → ∀ (l : Fin (k - 1)) {t : ℝ≥0}, t ≤ T →
    Integrable (fun ω ↦ |hSderiv l t ω| ^ q) P
  bound_hSderiv : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → ∀ (l : Fin (k - 1)) {t : ℝ≥0}, t ≤ T →
    ∫ ω, |hSderiv l t ω| ^ q ∂P ≤ c₁ q
  /-- Inductive bound (2) (`SDE_analysis.tex:532`):
  $\mathbb{E}[|S_s^{(l)} - S_{t_0}^{(l)}|^q] \le c_q^{(2)} (s - t_0)^{q/2}$. -/
  int_Sderiv_sub : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → ∀ (l : Fin (k - 1)) {t₀ s : ℝ≥0}, t₀ ≤ s → s ≤ T →
    Integrable (fun ω ↦ |Sderiv l s ω - Sderiv l t₀ ω| ^ q) P
  bound_Sderiv_sub : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → ∀ (l : Fin (k - 1)) {t₀ s : ℝ≥0},
    t₀ ≤ s → s ≤ T →
    ∫ ω, |Sderiv l s ω - Sderiv l t₀ ω| ^ q ∂P ≤ c₂ q * ((s : ℝ) - (t₀ : ℝ)) ^ (q / 2)
  /-- Inductive bound (3) (`SDE_analysis.tex:533`):
  $\mathbb{E}[|S_t^{(l)} - \widehat{S}_t^{(l)}|^q] \le c_q^{(3)} h^{q/2}$. -/
  int_Sderiv_sub_hSderiv : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → ∀ (l : Fin (k - 1)) {t : ℝ≥0}, t ≤ T →
    Integrable (fun ω ↦ |Sderiv l t ω - hSderiv l t ω| ^ q) P
  bound_Sderiv_sub_hSderiv : ∀ q : ℝ, 2 ≤ q → q ≤ q_max → ∀ (l : Fin (k - 1)), 0 < h →
    ∀ {t : ℝ≥0}, t ≤ T →
    ∫ ω, |Sderiv l t ω - hSderiv l t ω| ^ q ∂P ≤ c₃ q * (h : ℝ) ^ (q / 2)

private lemma rpow_sum_finset_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, f i) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, f i ^ p := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow s f hp
  have h1 : ∑ i ∈ s, |f i| = ∑ i ∈ s, f i :=
    Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (hf i hi)
  have h2 : ∑ i ∈ s, |f i| ^ p = ∑ i ∈ s, f i ^ p :=
    Finset.sum_congr rfl fun i hi ↦ by rw [abs_of_nonneg (hf i hi)]
  rwa [h1, h2] at h

private lemma rpow_add_two_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p) := by
  have h := rpow_sum_finset_le (univ : Finset (Fin 2))
    (f := ![a, b]) (fun i _ ↦ by fin_cases i <;> simp [ha, hb]) hp
  simpa [Fin.sum_univ_two] using h

private lemma expand_monomial_eq_finProd {d : ℕ} (q : Fin d → ℕ) (a₀ : ℝ) (x : Fin d → ℝ) :
    a₀ * ∏ l : Fin d, x l ^ q l =
      ∏ α : Fin ((∑ l : Fin d, q l) + 1),
        Fin.cons a₀ (fun β : Fin (∑ l : Fin d, q l) ↦ x (finSigmaFinEquiv.symm β).1) α := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  congr 1
  rw [← Equiv.prod_comp finSigmaFinEquiv
    (fun β : Fin (∑ l : Fin d, q l) ↦ x (finSigmaFinEquiv.symm β).1)]
  simp only [Equiv.symm_apply_apply, Fintype.prod_sigma, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma integrable_abs_finProd_rpow {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p)
    {w : Fin N → Ω → ℝ}
    (hw_meas : ∀ α, AEStronglyMeasurable (w α) P)
    (hw_int : ∀ α, Integrable (fun ω ↦ |w α ω| ^ (p * (N : ℝ))) P) :
    Integrable (fun ω ↦ |∏ α : Fin N, w α ω| ^ p) P := by
  have hint := (integral_prod_le_prod_integral_rpow hN
    (f := fun α ω ↦ |w α ω| ^ p)
    (fun α ↦ (Real.continuous_rpow_const (q := p)).comp_aestronglyMeasurable (hw_meas α).norm)
    (fun _ _ ↦ rpow_nonneg (abs_nonneg _) p)
    (fun α ↦ (hw_int α).congr (.of_forall fun ω ↦ by
      dsimp only
      rw [← rpow_natCast, ← rpow_mul (abs_nonneg _)]))).1
  refine hint.congr (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Finset.abs_prod]
  induction (univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha,
      mul_rpow (abs_nonneg _) (prod_nonneg fun _ _ ↦ abs_nonneg _), ih]

/-- Explicit $O(h^{p/2})$ $L^p$ difference bound and integrability for a single $k$-th order
sensitivity forcing monomial (`SDE_analysis.tex:537-556`), proved directly from
`integral_abs_prod_sub_prod_rpow_le`. -/
theorem integral_abs_forcingTerm_sub_rpow_le [IsProbabilityMeasure P]
    {k : ℕ} (m : HigherOrderForcingTerm k)
    {L : ℝ} (hm : m.BoundedCoeff L) (θ : ℝ)
    {p : ℝ} (hp : 2 ≤ p) {h : ℝ} (hh : 0 ≤ h)
    {U V : Ω → ℝ} {X Y : Fin (k - 1) → Ω → ℝ} {C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hU_meas : AEStronglyMeasurable U P) (hV_meas : AEStronglyMeasurable V P)
    (hX_meas : ∀ l, AEStronglyMeasurable (X l) P)
    (hY_meas : ∀ l, AEStronglyMeasurable (Y l) P)
    (hUV_int : Integrable (fun ω ↦ |U ω - V ω| ^ (p * (1 + (m.j : ℝ)))) P)
    (hUV_le : ∫ ω, |U ω - V ω| ^ (p * (1 + (m.j : ℝ))) ∂P ≤
      D * h ^ (p * (1 + (m.j : ℝ)) / 2))
    (hX_int : ∀ l, Integrable (fun ω ↦ |X l ω| ^ (p * (1 + (m.j : ℝ)))) P)
    (hY_int : ∀ l, Integrable (fun ω ↦ |Y l ω| ^ (p * (1 + (m.j : ℝ)))) P)
    (hXY_int : ∀ l, Integrable (fun ω ↦ |X l ω - Y l ω| ^ (p * (1 + (m.j : ℝ)))) P)
    (hX_le : ∀ l, ∫ ω, |X l ω| ^ (p * (1 + (m.j : ℝ))) ∂P ≤ C)
    (hY_le : ∀ l, ∫ ω, |Y l ω| ^ (p * (1 + (m.j : ℝ))) ∂P ≤ C)
    (hXY_le : ∀ l, ∫ ω, |X l ω - Y l ω| ^ (p * (1 + (m.j : ℝ))) ∂P ≤
      D * h ^ (p * (1 + (m.j : ℝ)) / 2)) :
    Integrable
      (fun ω ↦ |m.eval θ (U ω) (fun l ↦ X l ω) - m.eval θ (V ω) (fun l ↦ Y l ω)| ^ p) P ∧
    ∫ ω, |m.eval θ (U ω) (fun l ↦ X l ω) - m.eval θ (V ω) (fun l ↦ Y l ω)| ^ p ∂P ≤
      |m.coeff| ^ p * ((1 + (m.j : ℝ)) ^ p *
        max (L ^ (p * (1 + (m.j : ℝ)))) C ^ (1 - (1 : ℝ) / (1 + (m.j : ℝ))) *
        max (L ^ (p * (1 + (m.j : ℝ))) * D) D ^ ((1 : ℝ) / (1 + (m.j : ℝ)))) *
        h ^ (p / 2) := by
  let N : ℕ := m.j + 1
  have hN_pos : 1 ≤ N := Nat.le_add_left 1 m.j
  have hN_real : (N : ℝ) = 1 + (m.j : ℝ) := by simp [N, add_comm]
  have hN_gt : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hpN_nonneg : 0 ≤ p * (N : ℝ) := by positivity
  let e := finSigmaFinEquiv (n := m.q)
  let u : Fin ((∑ l : Fin (k - 1), m.q l) + 1) → Ω → ℝ := fun α ω ↦
    Fin.cons (α := fun _ ↦ ℝ) (m.delf θ (U ω))
      (fun β : Fin (∑ l : Fin (k - 1), m.q l) ↦ X (e.symm β).1 ω) α
  let v : Fin ((∑ l : Fin (k - 1), m.q l) + 1) → Ω → ℝ := fun α ω ↦
    Fin.cons (α := fun _ ↦ ℝ) (m.delf θ (V ω))
      (fun β : Fin (∑ l : Fin (k - 1), m.q l) ↦ Y (e.symm β).1 ω) α
  have hq_sum : ∑ l : Fin (k - 1), m.q l = m.j := m.hsum_q
  have hN_eq : (∑ l : Fin (k - 1), m.q l) + 1 = N := by simp [N, hq_sum]
  let u' : Fin N → Ω → ℝ := fun α ω ↦ u (α.cast hN_eq.symm) ω
  let v' : Fin N → Ω → ℝ := fun α ω ↦ v (α.cast hN_eq.symm) ω
  have hprod_u (ω : Ω) :
      m.delf θ (U ω) * ∏ l : Fin (k - 1), X l ω ^ m.q l = ∏ α : Fin N, u' α ω := by
    rw [expand_monomial_eq_finProd m.q (m.delf θ (U ω)) (fun l ↦ X l ω)]
    exact (Fin.prod_congr' (fun α ↦ u α ω) hN_eq.symm).symm
  have hprod_v (ω : Ω) :
      m.delf θ (V ω) * ∏ l : Fin (k - 1), Y l ω ^ m.q l = ∏ α : Fin N, v' α ω := by
    rw [expand_monomial_eq_finProd m.q (m.delf θ (V ω)) (fun l ↦ Y l ω)]
    exact (Fin.prod_congr' (fun α ↦ v α ω) hN_eq.symm).symm
  let C_pk : ℝ := max (L ^ (p * (N : ℝ))) C
  let D_base : ℝ := max (L ^ (p * (N : ℝ)) * D) D
  let D_pk : ℝ := D_base * h ^ (p * (N : ℝ) / 2)
  have hC_pk_nn : 0 ≤ C_pk := le_max_of_le_right hC
  have hD_base_nn : 0 ≤ D_base := le_max_of_le_right hD
  have hu'_meas : ∀ α : Fin N, AEStronglyMeasurable (u' α) P := fun α ↦ by
    cases α using Fin.cases with
    | zero =>
      simpa [u', u] using (hm.continuous_delf θ).comp_aestronglyMeasurable hU_meas
    | succ β =>
      simpa [u', u] using hX_meas (e.symm (β.cast hq_sum.symm)).1
  have hv'_meas : ∀ α : Fin N, AEStronglyMeasurable (v' α) P := fun α ↦ by
    cases α using Fin.cases with
    | zero =>
      simpa [v', v] using (hm.continuous_delf θ).comp_aestronglyMeasurable hV_meas
    | succ β =>
      simpa [v', v] using hY_meas (e.symm (β.cast hq_sum.symm)).1
  have hu'_int : ∀ α : Fin N, Integrable (fun ω ↦ |u' α ω| ^ (p * (N : ℝ))) P := fun α ↦ by
    cases α using Fin.cases with
    | zero =>
      refine (integrable_const (L ^ (p * (N : ℝ)))).mono'
        ((Real.continuous_rpow_const (q := p * (N : ℝ))).comp_aestronglyMeasurable
          (hu'_meas 0).norm) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
      simpa [u', u] using rpow_le_rpow (abs_nonneg _) (hm.abs_delf_le θ (U ω)) hpN_nonneg
    | succ β =>
      simpa [u', u, hN_real] using hX_int (e.symm (β.cast hq_sum.symm)).1
  have hv'_int : ∀ α : Fin N, Integrable (fun ω ↦ |v' α ω| ^ (p * (N : ℝ))) P := fun α ↦ by
    cases α using Fin.cases with
    | zero =>
      refine (integrable_const (L ^ (p * (N : ℝ)))).mono'
        ((Real.continuous_rpow_const (q := p * (N : ℝ))).comp_aestronglyMeasurable
          (hv'_meas 0).norm) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
      simpa [v', v] using rpow_le_rpow (abs_nonneg _) (hm.abs_delf_le θ (V ω)) hpN_nonneg
    | succ β =>
      simpa [v', v, hN_real] using hY_int (e.symm (β.cast hq_sum.symm)).1
  have huv'_int : ∀ α : Fin N, Integrable (fun ω ↦ |u' α ω - v' α ω| ^ (p * (N : ℝ))) P :=
    fun α ↦ by
      cases α using Fin.cases with
      | zero =>
        have hUV_int' : Integrable (fun ω ↦ L ^ (p * (N : ℝ)) * |U ω - V ω| ^ (p * (N : ℝ))) P := by
          simpa [hN_real] using hUV_int.const_mul (L ^ (p * (N : ℝ)))
        refine hUV_int'.mono'
          ((Real.continuous_rpow_const (q := p * (N : ℝ))).comp_aestronglyMeasurable
            ((hu'_meas 0).sub (hv'_meas 0)).norm) (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
        have hlip : |u' 0 ω - v' 0 ω| ≤ L * |U ω - V ω| := by
          simpa [u', u, v', v] using hm.abs_delf_sub_le θ (U ω) (V ω)
        exact (rpow_le_rpow (abs_nonneg _) hlip hpN_nonneg).trans_eq
          (mul_rpow hm.L_nonneg (abs_nonneg _))
      | succ β =>
        simpa [u', u, v', v, hN_real] using hXY_int (e.symm (β.cast hq_sum.symm)).1
  have hu'_le : ∀ α : Fin N, ∫ ω, |u' α ω| ^ (p * (N : ℝ)) ∂P ≤ C_pk := fun α ↦ by
    cases α using Fin.cases with
    | zero =>
      have hconst : (∫ _ : Ω, L ^ (p * (N : ℝ)) ∂P) ≤ L ^ (p * (N : ℝ)) := by
        rw [integral_const, smul_eq_mul, Measure.real, measure_univ]
        simp
      refine (integral_mono (hu'_int 0) (integrable_const _) fun ω ↦ ?_).trans
        (hconst.trans (le_max_left _ _))
      simpa [u', u] using rpow_le_rpow (abs_nonneg _) (hm.abs_delf_le θ (U ω)) hpN_nonneg
    | succ β =>
      refine le_trans ?_ (le_max_right _ _)
      simpa [u', u, hN_real] using hX_le (e.symm (β.cast hq_sum.symm)).1
  have hv'_le : ∀ α : Fin N, ∫ ω, |v' α ω| ^ (p * (N : ℝ)) ∂P ≤ C_pk := fun α ↦ by
    cases α using Fin.cases with
    | zero =>
      have hconst : (∫ _ : Ω, L ^ (p * (N : ℝ)) ∂P) ≤ L ^ (p * (N : ℝ)) := by
        rw [integral_const, smul_eq_mul, Measure.real, measure_univ]
        simp
      refine (integral_mono (hv'_int 0) (integrable_const _) fun ω ↦ ?_).trans
        (hconst.trans (le_max_left _ _))
      simpa [v', v] using rpow_le_rpow (abs_nonneg _) (hm.abs_delf_le θ (V ω)) hpN_nonneg
    | succ β =>
      refine le_trans ?_ (le_max_right _ _)
      simpa [v', v, hN_real] using hY_le (e.symm (β.cast hq_sum.symm)).1
  have huv'_le : ∀ α : Fin N, ∫ ω, |u' α ω - v' α ω| ^ (p * (N : ℝ)) ∂P ≤ D_pk := fun α ↦ by
    cases α using Fin.cases with
    | zero =>
      have hUV_int' : Integrable (fun ω ↦ L ^ (p * (N : ℝ)) * |U ω - V ω| ^ (p * (N : ℝ))) P := by
        simpa [hN_real] using hUV_int.const_mul (L ^ (p * (N : ℝ)))
      have hmono := integral_mono (huv'_int 0) hUV_int' fun ω ↦ by
        have hlip : |u' 0 ω - v' 0 ω| ≤ L * |U ω - V ω| := by
          simpa [u', u, v', v] using hm.abs_delf_sub_le θ (U ω) (V ω)
        exact (rpow_le_rpow (abs_nonneg _) hlip hpN_nonneg).trans_eq
          (mul_rpow hm.L_nonneg (abs_nonneg _))
      rw [integral_const_mul] at hmono
      have hUV_le' : ∫ ω, |U ω - V ω| ^ (p * (N : ℝ)) ∂P ≤ D * h ^ (p * (N : ℝ) / 2) := by
        simpa [hN_real] using hUV_le
      refine hmono.trans ((mul_le_mul_of_nonneg_left hUV_le' (rpow_nonneg hm.L_nonneg _)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg hh _)
    | succ β =>
      have hXY_le' : ∫ ω, |u' β.succ ω - v' β.succ ω| ^ (p * (N : ℝ)) ∂P ≤
          D * h ^ (p * (N : ℝ) / 2) := by
        simpa [u', u, v', v, hN_real] using hXY_le (e.symm (β.cast hq_sum.symm)).1
      exact hXY_le'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hh _))
  have hprod_int : Integrable (fun ω ↦ |(∏ α : Fin N, u' α ω) - (∏ α : Fin N, v' α ω)| ^ p) P := by
    have hpu := integrable_abs_finProd_rpow hN_pos hp1 hu'_meas hu'_int
    have hpv := integrable_abs_finProd_rpow hN_pos hp1 hv'_meas hv'_int
    have hmeas_diff : AEStronglyMeasurable
        (fun ω ↦ |(∏ α : Fin N, u' α ω) - (∏ α : Fin N, v' α ω)| ^ p) P := by
      refine (Real.continuous_rpow_const (q := p)).comp_aestronglyMeasurable ?_
      exact ((Finset.aestronglyMeasurable_fun_prod univ fun α _ ↦ hu'_meas α).sub
        (Finset.aestronglyMeasurable_fun_prod univ fun α _ ↦ hv'_meas α)).norm
    refine ((hpu.add hpv).const_mul ((2 : ℝ) ^ (p - 1))).mono' hmeas_diff (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) p)]
    exact (rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hp0.le).trans
      (rpow_add_two_le (abs_nonneg _) (abs_nonneg _) hp1)
  have hprod_bound := integral_abs_prod_sub_prod_rpow_le hN_pos hp1 hu'_meas hv'_meas
    hu'_int hv'_int huv'_int hu'_le hv'_le huv'_le
  have heval_eq (ω : Ω) :
      |m.eval θ (U ω) (fun l ↦ X l ω) - m.eval θ (V ω) (fun l ↦ Y l ω)| ^ p =
        |m.coeff| ^ p * |(∏ α : Fin N, u' α ω) - (∏ α : Fin N, v' α ω)| ^ p := by
    simp only [HigherOrderForcingTerm.eval_apply, hprod_u, hprod_v, ← mul_sub, abs_mul,
      mul_rpow (abs_nonneg _) (abs_nonneg _)]
  simp_rw [heval_eq]
  refine ⟨hprod_int.const_mul (|m.coeff| ^ p), ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hprod_bound (rpow_nonneg (abs_nonneg _) p)).trans_eq ?_
  have hD_pk_rpow : D_pk ^ ((1 : ℝ) / (N : ℝ)) = D_base ^ ((1 : ℝ) / (N : ℝ)) * h ^ (p / 2) := by
    dsimp [D_pk]
    rw [mul_rpow hD_base_nn (rpow_nonneg hh _), ← rpow_mul hh]
    congr 2
    field_simp [hN_gt.ne']
  rw [hD_pk_rpow]
  simp only [C_pk, D_base, hN_real]
  ring

private lemma integral_abs_finset_sum_sub_le {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) {p : ℝ} (hp : 2 ≤ p)
    {F G : ι → Ω → ℝ} {B : ι → ℝ}
    (hF_meas : ∀ m ∈ s, AEStronglyMeasurable (F m) P)
    (hG_meas : ∀ m ∈ s, AEStronglyMeasurable (G m) P)
    (hterm : ∀ m ∈ s, Integrable (fun ω ↦ |F m ω - G m ω| ^ p) P ∧
      ∫ ω, |F m ω - G m ω| ^ p ∂P ≤ B m) :
    ∫ ω, |(∑ m ∈ s, F m ω) - (∑ m ∈ s, G m ω)| ^ p ∂P ≤
      (s.card : ℝ) ^ (p - 1) * ∑ m ∈ s, B m := by
  classical
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hint_sum : Integrable (fun ω ↦ ∑ m ∈ s, |F m ω - G m ω| ^ p) P := by
    induction s using Finset.induction_on with
    | empty => exact absurd hs not_nonempty_empty
    | insert a s' ha ih =>
      have hsplit : (fun ω ↦ ∑ m ∈ insert a s', |F m ω - G m ω| ^ p) =
          fun ω ↦ |F a ω - G a ω| ^ p + ∑ m ∈ s', |F m ω - G m ω| ^ p := by
        ext ω; exact sum_insert ha
      rw [hsplit]
      by_cases hs' : s'.Nonempty
      · exact (hterm a (mem_insert_self a s')).1.add
          (ih hs' (fun m hm ↦ hF_meas m (mem_insert_of_mem hm))
            (fun m hm ↦ hG_meas m (mem_insert_of_mem hm))
            (fun m hm ↦ hterm m (mem_insert_of_mem hm)))
      · rw [Finset.not_nonempty_iff_eq_empty] at hs'
        subst hs'
        simpa using (hterm a (mem_insert_self a ∅)).1
  have hsum_eq : ∫ ω, ∑ m ∈ s, |F m ω - G m ω| ^ p ∂P =
      ∑ m ∈ s, ∫ ω, |F m ω - G m ω| ^ p ∂P := by
    induction s using Finset.induction_on with
    | empty => exact absurd hs not_nonempty_empty
    | insert a s' ha ih =>
      have hsplit : (fun ω ↦ ∑ m ∈ insert a s', |F m ω - G m ω| ^ p) =
          fun ω ↦ |F a ω - G a ω| ^ p + ∑ m ∈ s', |F m ω - G m ω| ^ p := by
        ext ω; exact sum_insert ha
      rw [hsplit]
      by_cases hs' : s'.Nonempty
      · have ih_int : Integrable (fun ω ↦ ∑ m ∈ s', |F m ω - G m ω| ^ p) P := by
          have : Integrable (fun ω ↦ |F a ω - G a ω| ^ p + ∑ m ∈ s', |F m ω - G m ω| ^ p) P := by
            rwa [← hsplit]
          exact (this.sub (hterm a (mem_insert_self a s')).1).congr (.of_forall fun ω ↦ by simp)
        rw [integral_add (hterm a (mem_insert_self a s')).1 ih_int, sum_insert ha,
          ih hs' (fun m hm ↦ hF_meas m (mem_insert_of_mem hm))
            (fun m hm ↦ hG_meas m (mem_insert_of_mem hm))
            (fun m hm ↦ hterm m (mem_insert_of_mem hm)) ih_int]
      · rw [Finset.not_nonempty_iff_eq_empty] at hs'
        subst hs'
        simp
  have hpoint (ω : Ω) :
      |(∑ m ∈ s, F m ω) - (∑ m ∈ s, G m ω)| ^ p ≤
        (s.card : ℝ) ^ (p - 1) * ∑ m ∈ s, |F m ω - G m ω| ^ p := by
    rw [← sum_sub_distrib]
    exact (rpow_le_rpow (abs_nonneg _) (abs_sum_le_sum_abs _ _) hp0.le).trans
      (rpow_sum_finset_le s (fun _ _ ↦ abs_nonneg _) hp1)
  have hint_rhs : Integrable (fun ω ↦ (s.card : ℝ) ^ (p - 1) * ∑ m ∈ s, |F m ω - G m ω| ^ p) P :=
    hint_sum.const_mul _
  have hmeas_lhs : AEStronglyMeasurable (fun ω ↦ |(∑ m ∈ s, F m ω) - (∑ m ∈ s, G m ω)| ^ p) P := by
    refine (Real.continuous_rpow_const (q := p)).comp_aestronglyMeasurable ?_
    exact ((Finset.aestronglyMeasurable_fun_sum s hF_meas).sub
      (Finset.aestronglyMeasurable_fun_sum s hG_meas)).norm
  have hmono := integral_mono
    (hint_rhs.mono' hmeas_lhs (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) p)]; exact hpoint ω))
    hint_rhs hpoint
  refine hmono.trans ?_
  rw [integral_const_mul, hsum_eq]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun m hm ↦ (hterm m hm).2)
    (rpow_nonneg (Nat.cast_nonneg _) _)

private lemma aestronglyMeasurable_forcingTerm_eval {k : ℕ} (m : HigherOrderForcingTerm k)
    {L : ℝ} (hm : m.BoundedCoeff L) (θ : ℝ) {U : Ω → ℝ} {X : Fin (k - 1) → Ω → ℝ}
    (hU : AEStronglyMeasurable U P) (hX : ∀ l, AEStronglyMeasurable (X l) P) :
    AEStronglyMeasurable (fun ω ↦ m.eval θ (U ω) (fun l ↦ X l ω)) P := by
  simp only [HigherOrderForcingTerm.eval_apply]
  refine aestronglyMeasurable_const.mul ?_
  refine ((hm.continuous_delf θ).comp_aestronglyMeasurable hU).mul ?_
  refine Finset.aestronglyMeasurable_fun_prod univ fun l _ ↦ ?_
  exact (continuous_pow (m.q l)).comp_aestronglyMeasurable (hX l)

/-- **Inductive time-discretization forcing-difference $L^p$ bound** (`SDE_analysis.tex:538`):
under the inductive moment and short-time bounds for $j < k$, for any $0 < h$, $0 \le t \le T$,
and $p \ge 2$,
$$\mathbb{E}\bigl[|a_t^{(k)} - a_{\underline{t}}^{(k)}|^p\bigr] \le C \cdot h^{p/2}.$$ -/
theorem integral_abs_higherOrderForcing_sub_floorStep_rpow_le [IsProbabilityMeasure P]
    {k : ℕ} {ι : Type*}
    (s : Finset ι) (terms : ι → HigherOrderForcingTerm k)
    {L : ℝ} (hL : ∀ m ∈ s, (terms m).BoundedCoeff L)
    (θ : ℝ) {T h : ℝ≥0} {q_max : ℝ}
    {S Shat : ℝ≥0 → Ω → ℝ} {Sderiv hSderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    {c₁ c₂ c₃ : ℝ → ℝ}
    (hind : HigherOrderInductiveBounds P k T h q_max S Shat Sderiv hSderiv c₁ c₂ c₃)
    (hh : 0 < h) {t : ℝ≥0} (ht : t ≤ T) {p : ℝ} (hp : 2 ≤ p)
    (hq_max : p * (1 + (k : ℝ)) ≤ q_max) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∫ ω,
        |higherOrderSensitivityForcing s terms θ (S t ω) (fun l ↦ Sderiv l t ω) -
          higherOrderSensitivityForcing s terms θ (S (floorStep h t) ω)
            (fun l ↦ Sderiv l (floorStep h t) ω)| ^ p ∂P ≤
        C * (h : ℝ) ^ (p / 2) := by
  by_cases hs : s.Nonempty
  · have hp0 : 0 ≤ p := by linarith
    have hfl_le : floorStep h t ≤ t := floorStep_le h t
    have hfl_le_T : floorStep h t ≤ T := hfl_le.trans ht
    have hdt_nn : 0 ≤ (t : ℝ) - (floorStep h t : ℝ) :=
      sub_nonneg.mpr (NNReal.coe_le_coe.mpr hfl_le)
    have hdt_le_h : (t : ℝ) - (floorStep h t : ℝ) ≤ (h : ℝ) := sub_floorStep_le hh t
    have hqm (m : ι) : p * (1 + ((terms m).j : ℝ)) ≤ q_max := by
      have hj_le : ((terms m).j : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (terms m).hij_upper)
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hj_le) hp0).trans hq_max
    let C_term (m : ι) : ℝ :=
      |(terms m).coeff| ^ p * ((1 + ((terms m).j : ℝ)) ^ p *
        max (L ^ (p * (1 + ((terms m).j : ℝ)))) (c₁ (p * (1 + ((terms m).j : ℝ)))) ^
          (1 - (1 : ℝ) / (1 + ((terms m).j : ℝ))) *
        max (L ^ (p * (1 + ((terms m).j : ℝ))) * c₂ (p * (1 + ((terms m).j : ℝ))))
          (c₂ (p * (1 + ((terms m).j : ℝ)))) ^ ((1 : ℝ) / (1 + ((terms m).j : ℝ))))
    have hC_term_nn (m : ι) (hm : m ∈ s) : 0 ≤ C_term m := by
      have hq : 2 ≤ p * (1 + ((terms m).j : ℝ)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (terms m).j]
      have hL_nn : 0 ≤ L := (hL m hm).L_nonneg
      have hc1 := hind.c₁_nonneg _ hq (hqm m)
      have hc2 := hind.c₂_nonneg _ hq (hqm m)
      have h1 : 0 ≤ max (L ^ (p * (1 + ((terms m).j : ℝ)))) (c₁ (p * (1 + ((terms m).j : ℝ)))) :=
        le_max_of_le_right hc1
      have h2 : 0 ≤ max (L ^ (p * (1 + ((terms m).j : ℝ))) * c₂ (p * (1 + ((terms m).j : ℝ))))
          (c₂ (p * (1 + ((terms m).j : ℝ)))) := le_max_of_le_right hc2
      dsimp [C_term]
      positivity
    let C : ℝ := (s.card : ℝ) ^ (p - 1) * ∑ m ∈ s, C_term m
    have hC_nn : 0 ≤ C := mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (sum_nonneg hC_term_nn)
    refine ⟨C, hC_nn, ?_⟩
    have hterm (m : ι) (hm : m ∈ s) :
        Integrable
          (fun ω ↦ |(terms m).eval θ (S t ω) (fun l ↦ Sderiv l t ω) -
            (terms m).eval θ (S (floorStep h t) ω) (fun l ↦ Sderiv l (floorStep h t) ω)| ^ p) P ∧
        ∫ ω, |(terms m).eval θ (S t ω) (fun l ↦ Sderiv l t ω) -
          (terms m).eval θ (S (floorStep h t) ω) (fun l ↦ Sderiv l (floorStep h t) ω)| ^ p ∂P ≤
          C_term m * (h : ℝ) ^ (p / 2) := by
      have hq : 2 ≤ p * (1 + ((terms m).j : ℝ)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (terms m).j]
      have hq_pos : 0 < p * (1 + ((terms m).j : ℝ)) / 2 := by positivity
      refine integral_abs_forcingTerm_sub_rpow_le (terms m) (hL m hm) θ hp
        (NNReal.coe_nonneg h) (hind.c₁_nonneg _ hq (hqm m)) (hind.c₂_nonneg _ hq (hqm m))
        (hind.meas_S t ht) (hind.meas_S (floorStep h t) hfl_le_T)
        (fun l ↦ hind.meas_Sderiv l ht) (fun l ↦ hind.meas_Sderiv l hfl_le_T)
        (hind.int_S_sub _ hq (hqm m) (floorStep h t) t hfl_le ht) ?_
        (fun l ↦ hind.int_Sderiv _ hq (hqm m) l ht)
        (fun l ↦ hind.int_Sderiv _ hq (hqm m) l hfl_le_T)
        (fun l ↦ hind.int_Sderiv_sub _ hq (hqm m) l hfl_le ht)
        (fun l ↦ hind.bound_Sderiv _ hq (hqm m) l ht)
        (fun l ↦ hind.bound_Sderiv _ hq (hqm m) l hfl_le_T) ?_
      · exact (hind.bound_S_sub _ hq (hqm m) (floorStep h t) t hfl_le ht).trans
          (mul_le_mul_of_nonneg_left (rpow_le_rpow hdt_nn hdt_le_h hq_pos.le)
            (hind.c₂_nonneg _ hq (hqm m)))
      · intro l
        exact (hind.bound_Sderiv_sub _ hq (hqm m) l hfl_le ht).trans
          (mul_le_mul_of_nonneg_left (rpow_le_rpow hdt_nn hdt_le_h hq_pos.le)
            (hind.c₂_nonneg _ hq (hqm m)))
    simp only [higherOrderSensitivityForcing_apply]
    refine (integral_abs_finset_sum_sub_le s hs hp
      (fun m hm ↦ aestronglyMeasurable_forcingTerm_eval (terms m) (hL m hm) θ
        (hind.meas_S t ht) (fun l ↦ hind.meas_Sderiv l ht))
      (fun m hm ↦ aestronglyMeasurable_forcingTerm_eval (terms m) (hL m hm) θ
        (hind.meas_S (floorStep h t) hfl_le_T) (fun l ↦ hind.meas_Sderiv l hfl_le_T))
      hterm).trans_eq ?_
    rw [← sum_mul]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    refine ⟨0, le_rfl, ?_⟩
    simp [higherOrderSensitivityForcing_apply, Real.zero_rpow (by linarith : p ≠ 0)]

/-- **Inductive Euler–Maruyama forcing-difference $L^p$ bound** (`SDE_analysis.tex:539`):
under the inductive moment and strong-convergence bounds for $j < k$, for any $0 < h$,
$0 \le t \le T$, and $p \ge 2$,
$$\mathbb{E}\bigl[|a_{\underline{t}}^{(k)} - \widehat{a}_{\underline{t}}^{(k)}|^p\bigr]
  \le C \cdot h^{p/2}.$$ -/
theorem integral_abs_higherOrderForcing_sub_euler_rpow_le [IsProbabilityMeasure P]
    {k : ℕ} {ι : Type*}
    (s : Finset ι) (terms : ι → HigherOrderForcingTerm k)
    {L : ℝ} (hL : ∀ m ∈ s, (terms m).BoundedCoeff L)
    (θ : ℝ) {T h : ℝ≥0} {q_max : ℝ}
    {S Shat : ℝ≥0 → Ω → ℝ} {Sderiv hSderiv : Fin (k - 1) → ℝ≥0 → Ω → ℝ}
    {c₁ c₂ c₃ : ℝ → ℝ}
    (hind : HigherOrderInductiveBounds P k T h q_max S Shat Sderiv hSderiv c₁ c₂ c₃)
    (hh : 0 < h) {t : ℝ≥0} (ht : t ≤ T) {p : ℝ} (hp : 2 ≤ p)
    (hq_max : p * (1 + (k : ℝ)) ≤ q_max) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∫ ω,
        |higherOrderSensitivityForcing s terms θ (S (floorStep h t) ω)
            (fun l ↦ Sderiv l (floorStep h t) ω) -
          higherOrderSensitivityForcing s terms θ (Shat (floorStep h t) ω)
            (fun l ↦ hSderiv l (floorStep h t) ω)| ^ p ∂P ≤
        C * (h : ℝ) ^ (p / 2) := by
  by_cases hs : s.Nonempty
  · have hp0 : 0 ≤ p := by linarith
    have hfl_le_T : floorStep h t ≤ T := (floorStep_le h t).trans ht
    have hqm (m : ι) : p * (1 + ((terms m).j : ℝ)) ≤ q_max := by
      have hj_le : ((terms m).j : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (terms m).hij_upper)
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hj_le) hp0).trans hq_max
    let C_term (m : ι) : ℝ :=
      |(terms m).coeff| ^ p * ((1 + ((terms m).j : ℝ)) ^ p *
        max (L ^ (p * (1 + ((terms m).j : ℝ)))) (c₁ (p * (1 + ((terms m).j : ℝ)))) ^
          (1 - (1 : ℝ) / (1 + ((terms m).j : ℝ))) *
        max (L ^ (p * (1 + ((terms m).j : ℝ))) * c₃ (p * (1 + ((terms m).j : ℝ))))
          (c₃ (p * (1 + ((terms m).j : ℝ)))) ^ ((1 : ℝ) / (1 + ((terms m).j : ℝ))))
    have hC_term_nn (m : ι) (hm : m ∈ s) : 0 ≤ C_term m := by
      have hq : 2 ≤ p * (1 + ((terms m).j : ℝ)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (terms m).j]
      have hL_nn : 0 ≤ L := (hL m hm).L_nonneg
      have hc1 := hind.c₁_nonneg _ hq (hqm m)
      have hc3 := hind.c₃_nonneg _ hq (hqm m)
      have h1 : 0 ≤ max (L ^ (p * (1 + ((terms m).j : ℝ)))) (c₁ (p * (1 + ((terms m).j : ℝ)))) :=
        le_max_of_le_right hc1
      have h2 : 0 ≤ max (L ^ (p * (1 + ((terms m).j : ℝ))) * c₃ (p * (1 + ((terms m).j : ℝ))))
          (c₃ (p * (1 + ((terms m).j : ℝ)))) := le_max_of_le_right hc3
      dsimp [C_term]
      positivity
    let C : ℝ := (s.card : ℝ) ^ (p - 1) * ∑ m ∈ s, C_term m
    have hC_nn : 0 ≤ C := mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (sum_nonneg hC_term_nn)
    refine ⟨C, hC_nn, ?_⟩
    have hterm (m : ι) (hm : m ∈ s) :
        Integrable
          (fun ω ↦ |(terms m).eval θ (S (floorStep h t) ω) (fun l ↦ Sderiv l (floorStep h t) ω) -
            (terms m).eval θ (Shat (floorStep h t) ω)
              (fun l ↦ hSderiv l (floorStep h t) ω)| ^ p) P ∧
        ∫ ω, |(terms m).eval θ (S (floorStep h t) ω) (fun l ↦ Sderiv l (floorStep h t) ω) -
          (terms m).eval θ (Shat (floorStep h t) ω)
            (fun l ↦ hSderiv l (floorStep h t) ω)| ^ p ∂P ≤
          C_term m * (h : ℝ) ^ (p / 2) := by
      have hq : 2 ≤ p * (1 + ((terms m).j : ℝ)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (terms m).j]
      exact integral_abs_forcingTerm_sub_rpow_le (terms m) (hL m hm) θ hp
        (NNReal.coe_nonneg h) (hind.c₁_nonneg _ hq (hqm m)) (hind.c₃_nonneg _ hq (hqm m))
        (hind.meas_S (floorStep h t) hfl_le_T) (hind.meas_Shat (floorStep h t) hfl_le_T)
        (fun l ↦ hind.meas_Sderiv l hfl_le_T) (fun l ↦ hind.meas_hSderiv l hfl_le_T)
        (hind.int_S_sub_Shat _ hq (hqm m) (floorStep h t) hfl_le_T)
        (hind.bound_S_sub_Shat _ hq (hqm m) hh (floorStep h t) hfl_le_T)
        (fun l ↦ hind.int_Sderiv _ hq (hqm m) l hfl_le_T)
        (fun l ↦ hind.int_hSderiv _ hq (hqm m) l hfl_le_T)
        (fun l ↦ hind.int_Sderiv_sub_hSderiv _ hq (hqm m) l hfl_le_T)
        (fun l ↦ hind.bound_Sderiv _ hq (hqm m) l hfl_le_T)
        (fun l ↦ hind.bound_hSderiv _ hq (hqm m) l hfl_le_T)
        (fun l ↦ hind.bound_Sderiv_sub_hSderiv _ hq (hqm m) l hh hfl_le_T)
    simp only [higherOrderSensitivityForcing_apply]
    refine (integral_abs_finset_sum_sub_le s hs hp
      (fun m hm ↦ aestronglyMeasurable_forcingTerm_eval (terms m) (hL m hm) θ
        (hind.meas_S (floorStep h t) hfl_le_T) (fun l ↦ hind.meas_Sderiv l hfl_le_T))
      (fun m hm ↦ aestronglyMeasurable_forcingTerm_eval (terms m) (hL m hm) θ
        (hind.meas_Shat (floorStep h t) hfl_le_T) (fun l ↦ hind.meas_hSderiv l hfl_le_T))
      hterm).trans_eq ?_
    rw [← sum_mul]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    refine ⟨0, le_rfl, ?_⟩
    simp [higherOrderSensitivityForcing_apply, Real.zero_rpow (by linarith : p ≠ 0)]

/-- Derivative bounds up to third order for the $k = 2$ forcing terms
$\ddot{f}, \dot{f}', f''$ (`SDE_analysis.tex:504-505, 527-528`). -/
structure SecondOrderForcingBounds (f'' df' ddf f''' ddf' dddf : ℝ → ℝ → ℝ) (L : ℝ) : Prop where
  /-- Nonnegativity of the derivative bound $L$. -/
  L_nonneg : 0 ≤ L
  /-- Uniform bounds on second-order partial derivatives. -/
  abs_ddf_le : ∀ θ S, |ddf θ S| ≤ L
  abs_df'_le : ∀ θ S, |df' θ S| ≤ L
  abs_f''_le : ∀ θ S, |f'' θ S| ≤ L
  /-- State differentiability of second-order partial derivatives. -/
  hasDerivAt_ddf : ∀ θ S, HasDerivAt (ddf θ) (dddf θ S) S
  hasDerivAt_df' : ∀ θ S, HasDerivAt (df' θ) (ddf' θ S) S
  hasDerivAt_f'' : ∀ θ S, HasDerivAt (f'' θ) (f''' θ S) S
  /-- Uniform bounds on third-order partial derivatives. -/
  abs_dddf_le : ∀ θ S, |dddf θ S| ≤ L
  abs_ddf'_le : ∀ θ S, |ddf' θ S| ≤ L
  abs_f'''_le : ∀ θ S, |f''' θ S| ≤ L

/-- Every canonical $k = 2$ forcing summand satisfies `BoundedCoeff` under
`SecondOrderForcingBounds`. -/
theorem secondOrderForcingBounds_boundedCoeff
    {f'' df' ddf f''' ddf' dddf : ℝ → ℝ → ℝ} {L : ℝ}
    (hb : SecondOrderForcingBounds f'' df' ddf f''' ddf' dddf L) (m : Fin 3) :
    (secondOrderForcingTerms f'' df' ddf f''' ddf' dddf m).BoundedCoeff L := by
  fin_cases m
  · exact ⟨hb.L_nonneg, hb.abs_ddf_le, hb.hasDerivAt_ddf, hb.abs_dddf_le⟩
  · exact ⟨hb.L_nonneg, hb.abs_df'_le, hb.hasDerivAt_df', hb.abs_ddf'_le⟩
  · exact ⟨hb.L_nonneg, hb.abs_f''_le, hb.hasDerivAt_f'', hb.abs_f'''_le⟩

/-- Concrete $k = 2$ specialization of the time-discretization forcing-difference $L^p$ bound
(`SDE_analysis.tex:504, 538`): for
$a_t^{(2)} = \ddot{a}_t + 2\dot{a}'_t \dot{S}_t + a''_t \dot{S}_t^2$,
$$\mathbb{E}\bigl[|a_t^{(2)} - a_{\underline{t}}^{(2)}|^p\bigr] \le C \cdot h^{p/2}.$$ -/
theorem integral_abs_secondOrderDrift_sub_floorStep_rpow_le [IsProbabilityMeasure P]
    {a'' da' dda a''' dda' ddda : ℝ → ℝ → ℝ} {L : ℝ}
    (hb : SecondOrderForcingBounds a'' da' dda a''' dda' ddda L)
    (θ : ℝ) {T h : ℝ≥0} {q_max : ℝ}
    {S Shat dS hdS : ℝ≥0 → Ω → ℝ} {c₁ c₂ c₃ : ℝ → ℝ}
    (hind : HigherOrderInductiveBounds P 2 T h q_max S Shat (fun _ ↦ dS) (fun _ ↦ hdS) c₁ c₂ c₃)
    (hh : 0 < h) {t : ℝ≥0} (ht : t ≤ T) {p : ℝ} (hp : 2 ≤ p)
    (hq_max : 3 * p ≤ q_max) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∫ ω,
        |(dda θ (S t ω) + 2 * da' θ (S t ω) * dS t ω + a'' θ (S t ω) * dS t ω ^ 2) -
          (dda θ (S (floorStep h t) ω) + 2 * da' θ (S (floorStep h t) ω) * dS (floorStep h t) ω +
            a'' θ (S (floorStep h t) ω) * dS (floorStep h t) ω ^ 2)| ^ p ∂P ≤
        C * (h : ℝ) ^ (p / 2) := by
  have hq_max' : p * (1 + ((2 : ℕ) : ℝ)) ≤ q_max := by push_cast; linarith
  obtain ⟨C, hC_nn, hbound⟩ := integral_abs_higherOrderForcing_sub_floorStep_rpow_le
    (univ : Finset (Fin 3)) (secondOrderForcingTerms a'' da' dda a''' dda' ddda)
    (fun m _ ↦ secondOrderForcingBounds_boundedCoeff hb m) θ hind hh ht hp hq_max'
  refine ⟨C, hC_nn, ?_⟩
  have heq : (fun ω ↦
      |(dda θ (S t ω) + 2 * da' θ (S t ω) * dS t ω + a'' θ (S t ω) * dS t ω ^ 2) -
        (dda θ (S (floorStep h t) ω) + 2 * da' θ (S (floorStep h t) ω) * dS (floorStep h t) ω +
          a'' θ (S (floorStep h t) ω) * dS (floorStep h t) ω ^ 2)| ^ p) =
      fun ω ↦
        |higherOrderSensitivityForcing (univ : Finset (Fin 3))
            (secondOrderForcingTerms a'' da' dda a''' dda' ddda) θ (S t ω) (fun _ ↦ dS t ω) -
          higherOrderSensitivityForcing (univ : Finset (Fin 3))
            (secondOrderForcingTerms a'' da' dda a''' dda' ddda) θ (S (floorStep h t) ω)
              (fun _ ↦ dS (floorStep h t) ω)| ^ p := by
    ext ω; congr 1; congr 1
    simp only [higherOrderSensitivityForcing_apply, Fin.sum_univ_three,
      HigherOrderForcingTerm.eval_apply, secondOrderForcingTerms, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.reduceSub, pow_one]
    ring
  rwa [heq]

/-- Concrete $k = 2$ specialization of the Euler–Maruyama forcing-difference $L^p$ bound
(`SDE_analysis.tex:504, 539`): for
$a_t^{(2)} = \ddot{a}_t + 2\dot{a}'_t \dot{S}_t + a''_t \dot{S}_t^2$,
$$\mathbb{E}\bigl[|a_{\underline{t}}^{(2)} - \widehat{a}_{\underline{t}}^{(2)}|^p\bigr]
  \le C \cdot h^{p/2}.$$ -/
theorem integral_abs_secondOrderDrift_sub_euler_rpow_le [IsProbabilityMeasure P]
    {a'' da' dda a''' dda' ddda : ℝ → ℝ → ℝ} {L : ℝ}
    (hb : SecondOrderForcingBounds a'' da' dda a''' dda' ddda L)
    (θ : ℝ) {T h : ℝ≥0} {q_max : ℝ}
    {S Shat dS hdS : ℝ≥0 → Ω → ℝ} {c₁ c₂ c₃ : ℝ → ℝ}
    (hind : HigherOrderInductiveBounds P 2 T h q_max S Shat (fun _ ↦ dS) (fun _ ↦ hdS) c₁ c₂ c₃)
    (hh : 0 < h) {t : ℝ≥0} (ht : t ≤ T) {p : ℝ} (hp : 2 ≤ p)
    (hq_max : 3 * p ≤ q_max) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∫ ω,
        |(dda θ (S (floorStep h t) ω) + 2 * da' θ (S (floorStep h t) ω) * dS (floorStep h t) ω +
            a'' θ (S (floorStep h t) ω) * dS (floorStep h t) ω ^ 2) -
          (dda θ (Shat (floorStep h t) ω) +
            2 * da' θ (Shat (floorStep h t) ω) * hdS (floorStep h t) ω +
            a'' θ (Shat (floorStep h t) ω) * hdS (floorStep h t) ω ^ 2)| ^ p ∂P ≤
        C * (h : ℝ) ^ (p / 2) := by
  have hq_max' : p * (1 + ((2 : ℕ) : ℝ)) ≤ q_max := by push_cast; linarith
  obtain ⟨C, hC_nn, hbound⟩ := integral_abs_higherOrderForcing_sub_euler_rpow_le
    (univ : Finset (Fin 3)) (secondOrderForcingTerms a'' da' dda a''' dda' ddda)
    (fun m _ ↦ secondOrderForcingBounds_boundedCoeff hb m) θ hind hh ht hp hq_max'
  refine ⟨C, hC_nn, ?_⟩
  have heq : (fun ω ↦
      |(dda θ (S (floorStep h t) ω) + 2 * da' θ (S (floorStep h t) ω) * dS (floorStep h t) ω +
          a'' θ (S (floorStep h t) ω) * dS (floorStep h t) ω ^ 2) -
        (dda θ (Shat (floorStep h t) ω) +
          2 * da' θ (Shat (floorStep h t) ω) * hdS (floorStep h t) ω +
          a'' θ (Shat (floorStep h t) ω) * hdS (floorStep h t) ω ^ 2)| ^ p) =
      fun ω ↦
        |higherOrderSensitivityForcing (univ : Finset (Fin 3))
            (secondOrderForcingTerms a'' da' dda a''' dda' ddda) θ (S (floorStep h t) ω)
              (fun _ ↦ dS (floorStep h t) ω) -
          higherOrderSensitivityForcing (univ : Finset (Fin 3))
            (secondOrderForcingTerms a'' da' dda a''' dda' ddda) θ (Shat (floorStep h t) ω)
              (fun _ ↦ hdS (floorStep h t) ω)| ^ p := by
    ext ω; congr 1; congr 1
    simp only [higherOrderSensitivityForcing_apply, Fin.sum_univ_three,
      HigherOrderForcingTerm.eval_apply, secondOrderForcingTerms, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.reduceSub, pow_one]
    ring
  rwa [heq]

end InductiveForcingBounds

end Papers.arxiv_2411_15930
