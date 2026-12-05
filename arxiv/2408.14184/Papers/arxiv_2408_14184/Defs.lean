module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. O. Heymans, N. F. Svaiter, B. F.
   Svaiter, A. M. S. Macêdo, "Bounds in partition functions of the continuous random field Ising
   model", arXiv:2408.14184 (v1), https://arxiv.org/abs/2408.14184v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Core Definitions for the Continuous Random Field Ising Model

Core mathematical definitions and evaluation APIs for G. O. Heymans, N. F. Svaiter,
B. F. Svaiter, and A. M. S. Macêdo, *"Bounds in partition functions of the continuous random
field Ising model"* (`arXiv:2408.14184v1`).

## Main declarations

- `rfimHamiltonian`, `rfimPartitionFunction`, `gaussianDisorderMeasure`,
  `quenchedFreeEnergy`: discrete random field Ising model Hamiltonian, partition function,
  centered product Gaussian disorder measure, and quenched free energy.
- `continuumPureAction`, `continuumDisorderedAction`, `continuumEffectiveAction`,
  `continuumFreeEffectiveAction`, `continuumCubicAnisotropicAction`,
  `continuumSymmetricQuarticAction`, `continuumUpperAction`, `continuumLowerAction`,
  `continuumDiagonalizedBoundAction`: continuous Landau–Ginzburg action functionals on
  $\mathbb{R}^d$ and their $\mathbb{Z}_2 \times \mathcal{O}(k-1)$ upper/lower bounding actions.
- `latticePureAction`, `latticeDisorderedAction`, `latticePartitionFunction`,
  `latticeConnectedGenerating`, `distributionalZeta`, `zetaRemainder`,
  `latticeEffectiveAction`, `latticeUpperAction`, `latticeLowerAction`,
  `latticeDiagonalizedBoundAction`, `latticeUpperPartition`, `latticeLowerPartition`:
  lattice-regularized functional integrals, distributional zeta-function, remainder term,
  $k$-field effective actions, and bounding partition functions.
- `allOnesMatrix`, `guerraInterpMatrix`: rank-one disorder coupling matrix and Guerra-type
  interpolation matrix between the diagonal ansatz and the full $k$-field multiplet.

## Source correspondence

- `main.tex` (`arXiv:2408.14184v1`): labels `1`, `9`, `eq:part`,
  `eq:generatingfunctional`, `eq:disorderedgeneratingfunctional`, `eq:disorderedfreeenergy`,
  `pro1`, `eq:zeta`, `aa11`, `eq:Seff1`, `eq:free`, `eq:diag`, `eq:ok`, `eq:acbound`,
  `eq:low`, `eq:up`, and unlabelled equations at lines 265, 290, 349, 363, 394, 418, 446,
  455, 505, 519–520, 524, 538, and 558.

## Formalization Notes

- Two sign discrepancies in `arXiv:2408.14184v1` (lines 349 and 357) are documented and
  repaired in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2408_14184

open MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Matrix

@[expose] public section

/-! ### Discrete Random Field Ising Model -/

/-- Spin value $\pm 1 \in \mathbb{R}$ associated to a boolean Ising spin. -/
def isingSpinVal (b : Bool) : ℝ :=
  if b then 1 else -1

lemma isingSpinVal_def : isingSpinVal = fun b : Bool ↦ if b then 1 else -1 := rfl

@[simp, grind =]
lemma isingSpinVal_true : isingSpinVal true = 1 := rfl

@[simp, grind =]
lemma isingSpinVal_false : isingSpinVal false = -1 := rfl

/-- Hamiltonian $H(\sigma, h) = -J \sum_{(i,j) \in E} S_i S_j - \sum_{i \in V} h_i S_i$ of
the discrete random field Ising model on a finite vertex set `V` with edge list `edges`. -/
def rfimHamiltonian {V : Type*} [Fintype V] (J : ℝ) (edges : Finset (V × V))
    (h : V → ℝ) (σ : V → Bool) : ℝ :=
  -J * ∑ e ∈ edges, isingSpinVal (σ e.1) * isingSpinVal (σ e.2) -
    ∑ i : V, h i * isingSpinVal (σ i)

lemma rfimHamiltonian_def {V : Type*} [Fintype V] :
    rfimHamiltonian (V := V) = fun J edges h σ ↦
      -J * ∑ e ∈ edges, isingSpinVal (σ e.1) * isingSpinVal (σ e.2) -
        ∑ i : V, h i * isingSpinVal (σ i) := rfl

@[simp, grind =]
lemma rfimHamiltonian_apply {V : Type*} [Fintype V] (J : ℝ) (edges : Finset (V × V))
    (h : V → ℝ) (σ : V → Bool) :
    rfimHamiltonian J edges h σ =
      -J * ∑ e ∈ edges, isingSpinVal (σ e.1) * isingSpinVal (σ e.2) -
        ∑ i : V, h i * isingSpinVal (σ i) := rfl

/-- Partition function $Z(\beta, h) = \sum_{\sigma} \exp(-\beta H(\sigma, h))$ of the
discrete random field Ising model at inverse temperature $\beta$. -/
noncomputable def rfimPartitionFunction {V : Type*} [Fintype V] [DecidableEq V] (β J : ℝ)
    (edges : Finset (V × V)) (h : V → ℝ) : ℝ :=
  ∑ σ : V → Bool, Real.exp (-β * rfimHamiltonian J edges h σ)

lemma rfimPartitionFunction_def {V : Type*} [Fintype V] [DecidableEq V] :
    rfimPartitionFunction (V := V) = fun β J edges h ↦
      ∑ σ : V → Bool, Real.exp (-β * rfimHamiltonian J edges h σ) := rfl

@[simp, grind =]
lemma rfimPartitionFunction_apply {V : Type*} [Fintype V] [DecidableEq V] (β J : ℝ)
    (edges : Finset (V × V)) (h : V → ℝ) :
    rfimPartitionFunction β J edges h =
      ∑ σ : V → Bool, Real.exp (-β * rfimHamiltonian J edges h σ) := rfl

/-- Centered i.i.d. product Gaussian disorder measure $P_\sigma$ on `ι → ℝ`
with per-site variance $\sigma^2$. -/
noncomputable def gaussianDisorderMeasure (ι : Type*) [Fintype ι] (σ : ℝ) :
    Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)

lemma gaussianDisorderMeasure_def (ι : Type*) [Fintype ι] (σ : ℝ) :
    gaussianDisorderMeasure ι σ =
      Measure.pi (fun _ : ι ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := rfl

/-- Quenched free energy $F = \mathbb{E}[\ln Z]$ with respect to a disorder measure `P`. -/
noncomputable def quenchedFreeEnergy {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) : ℝ :=
  ∫ ω, Real.log (Z ω) ∂P

lemma quenchedFreeEnergy_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ) :
    quenchedFreeEnergy P Z = ∫ ω, Real.log (Z ω) ∂P := rfl

@[simp, grind =]
lemma quenchedFreeEnergy_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ) :
    quenchedFreeEnergy P Z = ∫ ω, Real.log (Z ω) ∂P := rfl

/-! ### Continuous Landau–Ginzburg Action Functionals on $\mathbb{R}^d$ -/

/-- Pure Landau–Ginzburg action functional on $\mathbb{R}^d$:
$$S(\varphi) = \int_{\mathbb{R}^d} \left[\frac{1}{2}\varphi(x)(-\Delta + m_0^2)\varphi(x)
  + \frac{\lambda_0}{4!}\varphi(x)^4\right]\,dx.$$ -/
noncomputable def continuumPureAction (d : ℕ) (m₀ lam₀ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    ((1 / 2 : ℝ) * φ x * (-Laplacian.laplacian φ x + m₀ ^ 2 * φ x) + (lam₀ / 24) * φ x ^ 4)

lemma continuumPureAction_def (d : ℕ) (m₀ lam₀ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumPureAction d m₀ lam₀ φ =
      ∫ x : EuclideanSpace ℝ (Fin d),
        ((1 / 2 : ℝ) * φ x * (-Laplacian.laplacian φ x + m₀ ^ 2 * φ x) +
          (lam₀ / 24) * φ x ^ 4) := rfl

@[simp, grind =]
lemma continuumPureAction_apply (d : ℕ) (m₀ lam₀ : ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumPureAction d m₀ lam₀ φ =
      ∫ x : EuclideanSpace ℝ (Fin d),
        ((1 / 2 : ℝ) * φ x * (-Laplacian.laplacian φ x + m₀ ^ 2 * φ x) +
          (lam₀ / 24) * φ x ^ 4) := rfl

/-- Disordered Landau–Ginzburg action $S(\varphi, h) = S(\varphi) + \int h(x)\varphi(x)\,dx$
for a quenched random field realization $h : \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def continuumDisorderedAction (d : ℕ) (m₀ lam₀ : ℝ)
    (φ h : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  continuumPureAction d m₀ lam₀ φ + ∫ x : EuclideanSpace ℝ (Fin d), h x * φ x

lemma continuumDisorderedAction_def (d : ℕ) (m₀ lam₀ : ℝ)
    (φ h : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumDisorderedAction d m₀ lam₀ φ h =
      continuumPureAction d m₀ lam₀ φ + ∫ x : EuclideanSpace ℝ (Fin d), h x * φ x := rfl

@[simp, grind =]
lemma continuumDisorderedAction_apply (d : ℕ) (m₀ lam₀ : ℝ)
    (φ h : EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumDisorderedAction d m₀ lam₀ φ h =
      continuumPureAction d m₀ lam₀ φ + ∫ x : EuclideanSpace ℝ (Fin d), h x * φ x := rfl

/-- Disorder-averaged $k$-field effective action $S_{\mathrm{eff}}^{(k)}(\varphi_i, j_i)$
on $\mathbb{R}^d$ with disorder variance $\sigma^2$ and external sources $j_i$. -/
noncomputable def continuumEffectiveAction (d k : ℕ) (m₀ lam₀ σ : ℝ)
    (φ j : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    (∑ i : Fin k, ((1 / 2 : ℝ) * φ i x * (-Laplacian.laplacian (φ i) x + m₀ ^ 2 * φ i x) +
        (lam₀ / 24) * φ i x ^ 4) -
      (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k, φ i x * φ i' x -
      ∑ i : Fin k, φ i x * j i x)

lemma continuumEffectiveAction_def (d k : ℕ) (m₀ lam₀ σ : ℝ)
    (φ j : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumEffectiveAction d k m₀ lam₀ σ φ j =
      ∫ x : EuclideanSpace ℝ (Fin d),
        (∑ i : Fin k, ((1 / 2 : ℝ) * φ i x * (-Laplacian.laplacian (φ i) x + m₀ ^ 2 * φ i x) +
            (lam₀ / 24) * φ i x ^ 4) -
          (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k, φ i x * φ i' x -
          ∑ i : Fin k, φ i x * j i x) := rfl

@[simp, grind =]
lemma continuumEffectiveAction_apply (d k : ℕ) (m₀ lam₀ σ : ℝ)
    (φ j : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumEffectiveAction d k m₀ lam₀ σ φ j =
      ∫ x : EuclideanSpace ℝ (Fin d),
        (∑ i : Fin k, ((1 / 2 : ℝ) * φ i x * (-Laplacian.laplacian (φ i) x + m₀ ^ 2 * φ i x) +
            (lam₀ / 24) * φ i x ^ 4) -
          (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k, φ i x * φ i' x -
          ∑ i : Fin k, φ i x * j i x) := rfl

/-- Free quadratic part of the $k$-field effective action on $\mathbb{R}^d$. -/
noncomputable def continuumFreeEffectiveAction (d k : ℕ) (m₀ σ : ℝ)
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    (∑ i : Fin k, (1 / 2 : ℝ) * φ i x * (-Laplacian.laplacian (φ i) x + m₀ ^ 2 * φ i x) -
      (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k, φ i x * φ i' x)

lemma continuumFreeEffectiveAction_def (d k : ℕ) (m₀ σ : ℝ)
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumFreeEffectiveAction d k m₀ σ φ =
      ∫ x : EuclideanSpace ℝ (Fin d),
        (∑ i : Fin k, (1 / 2 : ℝ) * φ i x * (-Laplacian.laplacian (φ i) x + m₀ ^ 2 * φ i x) -
          (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k, φ i x * φ i' x) := rfl

@[simp, grind =]
lemma continuumFreeEffectiveAction_apply (d k : ℕ) (m₀ σ : ℝ)
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumFreeEffectiveAction d k m₀ σ φ =
      ∫ x : EuclideanSpace ℝ (Fin d),
        (∑ i : Fin k, (1 / 2 : ℝ) * φ i x * (-Laplacian.laplacian (φ i) x + m₀ ^ 2 * φ i x) -
          (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k, φ i x * φ i' x) := rfl

/-- Cubic anisotropic quartic interaction $S_{\mathrm{CA}}^{(k)}(\Phi) =
\frac{\lambda_0}{4!} \int \|\Phi(x)\|_4^4\,dx$ on $\mathbb{R}^d$. -/
noncomputable def continuumCubicAnisotropicAction (d k : ℕ) (lam₀ : ℝ)
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (lam₀ / 24) * ∫ x : EuclideanSpace ℝ (Fin d), ∑ i : Fin k, φ i x ^ 4

lemma continuumCubicAnisotropicAction_def (d k : ℕ) (lam₀ : ℝ)
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumCubicAnisotropicAction d k lam₀ φ =
      (lam₀ / 24) * ∫ x : EuclideanSpace ℝ (Fin d), ∑ i : Fin k, φ i x ^ 4 := rfl

@[simp, grind =]
lemma continuumCubicAnisotropicAction_apply (d k : ℕ) (lam₀ : ℝ)
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumCubicAnisotropicAction d k lam₀ φ =
      (lam₀ / 24) * ∫ x : EuclideanSpace ℝ (Fin d), ∑ i : Fin k, φ i x ^ 4 := rfl

/-- $\mathcal{O}(k)$-symmetric quartic interaction $S_{\mathcal{O}(k)}(\Phi) =
\frac{\lambda_0}{4!} \int \|\Phi(x)\|_2^4\,dx$ on $\mathbb{R}^d$. -/
noncomputable def continuumSymmetricQuarticAction (d k : ℕ) (lam₀ : ℝ)
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (lam₀ / 24) * ∫ x : EuclideanSpace ℝ (Fin d), (∑ i : Fin k, φ i x ^ 2) ^ 2

lemma continuumSymmetricQuarticAction_def (d k : ℕ) (lam₀ : ℝ)
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumSymmetricQuarticAction d k lam₀ φ =
      (lam₀ / 24) * ∫ x : EuclideanSpace ℝ (Fin d), (∑ i : Fin k, φ i x ^ 2) ^ 2 := rfl

@[simp, grind =]
lemma continuumSymmetricQuarticAction_apply (d k : ℕ) (lam₀ : ℝ)
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumSymmetricQuarticAction d k lam₀ φ =
      (lam₀ / 24) * ∫ x : EuclideanSpace ℝ (Fin d), (∑ i : Fin k, φ i x ^ 2) ^ 2 := rfl

/-- Upper bounding action $S_{\mathrm{U}}^{(k)}(\Phi, j)$ on $\mathbb{R}^d$ with coupling
$\lambda_0$ on the $\mathcal{O}(k)$-invariant quartic term. -/
noncomputable def continuumUpperAction (d k : ℕ) (m₀ lam₀ σ : ℝ)
    (φ j : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    (∑ i : Fin k, (1 / 2 : ℝ) * φ i x * (-Laplacian.laplacian (φ i) x + m₀ ^ 2 * φ i x) -
      (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k, φ i x * φ i' x +
      (lam₀ / 24) * (∑ i : Fin k, φ i x ^ 2) ^ 2 -
      ∑ i : Fin k, φ i x * j i x)

lemma continuumUpperAction_def (d k : ℕ) (m₀ lam₀ σ : ℝ)
    (φ j : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumUpperAction d k m₀ lam₀ σ φ j =
      ∫ x : EuclideanSpace ℝ (Fin d),
        (∑ i : Fin k, (1 / 2 : ℝ) * φ i x * (-Laplacian.laplacian (φ i) x + m₀ ^ 2 * φ i x) -
          (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k, φ i x * φ i' x +
          (lam₀ / 24) * (∑ i : Fin k, φ i x ^ 2) ^ 2 -
          ∑ i : Fin k, φ i x * j i x) := rfl

@[simp, grind =]
lemma continuumUpperAction_apply (d k : ℕ) (m₀ lam₀ σ : ℝ)
    (φ j : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumUpperAction d k m₀ lam₀ σ φ j =
      ∫ x : EuclideanSpace ℝ (Fin d),
        (∑ i : Fin k, (1 / 2 : ℝ) * φ i x * (-Laplacian.laplacian (φ i) x + m₀ ^ 2 * φ i x) -
          (σ ^ 2 / 2) * ∑ i : Fin k, ∑ i' : Fin k, φ i x * φ i' x +
          (lam₀ / 24) * (∑ i : Fin k, φ i x ^ 2) ^ 2 -
          ∑ i : Fin k, φ i x * j i x) := rfl

/-- Lower bounding action $S_{\mathrm{L}}^{(k)}(\Phi, j)$ on $\mathbb{R}^d$ with rescaled
coupling $\lambda_0 / k$ on the $\mathcal{O}(k)$-invariant quartic term. -/
noncomputable def continuumLowerAction (d k : ℕ) (m₀ lam₀ σ : ℝ)
    (φ j : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  continuumUpperAction d k m₀ (lam₀ / k) σ φ j

lemma continuumLowerAction_def (d k : ℕ) (m₀ lam₀ σ : ℝ)
    (φ j : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumLowerAction d k m₀ lam₀ σ φ j =
      continuumUpperAction d k m₀ (lam₀ / k) σ φ j := rfl

@[simp, grind =]
lemma continuumLowerAction_apply (d k : ℕ) (m₀ lam₀ σ : ℝ)
    (φ j : Fin k → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumLowerAction d k m₀ lam₀ σ φ j =
      continuumUpperAction d k m₀ (lam₀ / k) σ φ j := rfl

/-- Diagonalized $\mathbb{Z}_2 \times \mathcal{O}(k-1)$-symmetric bounding action
$S_{\#}^{(k)}(\phi, \phi_a)$ on $\mathbb{R}^d$ with coupling parameter $\lambda_{\#}$. -/
noncomputable def continuumDiagonalizedBoundAction (d k : ℕ) (m₀ lamSharp σ : ℝ)
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ϕPerp : Fin (k - 1) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    ((1 / 2 : ℝ) * ϕ x * (-Laplacian.laplacian ϕ x + (m₀ ^ 2 - (k : ℝ) * σ ^ 2) * ϕ x) +
      ∑ a : Fin (k - 1),
        (1 / 2 : ℝ) * ϕPerp a x * (-Laplacian.laplacian (ϕPerp a) x + m₀ ^ 2 * ϕPerp a x) +
      (lamSharp / 24) * (ϕ x ^ 2 + ∑ a : Fin (k - 1), ϕPerp a x ^ 2) ^ 2)

lemma continuumDiagonalizedBoundAction_def (d k : ℕ) (m₀ lamSharp σ : ℝ)
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ϕPerp : Fin (k - 1) → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumDiagonalizedBoundAction d k m₀ lamSharp σ ϕ ϕPerp =
      ∫ x : EuclideanSpace ℝ (Fin d),
        ((1 / 2 : ℝ) * ϕ x * (-Laplacian.laplacian ϕ x + (m₀ ^ 2 - (k : ℝ) * σ ^ 2) * ϕ x) +
          ∑ a : Fin (k - 1),
            (1 / 2 : ℝ) * ϕPerp a x * (-Laplacian.laplacian (ϕPerp a) x + m₀ ^ 2 * ϕPerp a x) +
          (lamSharp / 24) * (ϕ x ^ 2 + ∑ a : Fin (k - 1), ϕPerp a x ^ 2) ^ 2) := rfl

@[simp, grind =]
lemma continuumDiagonalizedBoundAction_apply (d k : ℕ) (m₀ lamSharp σ : ℝ)
    (ϕ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ϕPerp : Fin (k - 1) → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuumDiagonalizedBoundAction d k m₀ lamSharp σ ϕ ϕPerp =
      ∫ x : EuclideanSpace ℝ (Fin d),
        ((1 / 2 : ℝ) * ϕ x * (-Laplacian.laplacian ϕ x + (m₀ ^ 2 - (k : ℝ) * σ ^ 2) * ϕ x) +
          ∑ a : Fin (k - 1),
            (1 / 2 : ℝ) * ϕPerp a x * (-Laplacian.laplacian (ϕPerp a) x + m₀ ^ 2 * ϕPerp a x) +
          (lamSharp / 24) * (ϕ x ^ 2 + ∑ a : Fin (k - 1), ϕPerp a x ^ 2) ^ 2) := rfl

/-! ### Lattice-Regularized Functional Integrals & Distributional Zeta-Function -/

/-- Lattice-regularized pure Landau–Ginzburg action on a finite domain `Λ` with kinetic
quadratic operator `K` and quartic coupling `lam₀`. -/
noncomputable def latticePureAction {Λ : Type*} [Fintype Λ] (K : Matrix Λ Λ ℝ) (lam₀ : ℝ)
    (φ : Λ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, φ x * K x y * φ y + (lam₀ / 24) * ∑ x : Λ, φ x ^ 4

lemma latticePureAction_def {Λ : Type*} [Fintype Λ] (K : Matrix Λ Λ ℝ) (lam₀ : ℝ)
    (φ : Λ → ℝ) :
    latticePureAction K lam₀ φ =
      (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, φ x * K x y * φ y +
        (lam₀ / 24) * ∑ x : Λ, φ x ^ 4 := rfl

@[simp, grind =]
lemma latticePureAction_apply {Λ : Type*} [Fintype Λ] (K : Matrix Λ Λ ℝ) (lam₀ : ℝ)
    (φ : Λ → ℝ) :
    latticePureAction K lam₀ φ =
      (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, φ x * K x y * φ y +
        (lam₀ / 24) * ∑ x : Λ, φ x ^ 4 := rfl

/-- Lattice-regularized disordered Landau–Ginzburg action $S_\Lambda(\varphi, h) =
S_\Lambda(\varphi) + \sum_{x \in \Lambda} h(x)\varphi(x)$. -/
noncomputable def latticeDisorderedAction {Λ : Type*} [Fintype Λ] (K : Matrix Λ Λ ℝ) (lam₀ : ℝ)
    (φ h : Λ → ℝ) : ℝ :=
  latticePureAction K lam₀ φ + ∑ x : Λ, h x * φ x

lemma latticeDisorderedAction_def {Λ : Type*} [Fintype Λ] (K : Matrix Λ Λ ℝ) (lam₀ : ℝ)
    (φ h : Λ → ℝ) :
    latticeDisorderedAction K lam₀ φ h =
      latticePureAction K lam₀ φ + ∑ x : Λ, h x * φ x := rfl

@[simp, grind =]
lemma latticeDisorderedAction_apply {Λ : Type*} [Fintype Λ] (K : Matrix Λ Λ ℝ) (lam₀ : ℝ)
    (φ h : Λ → ℝ) :
    latticeDisorderedAction K lam₀ φ h =
      latticePureAction K lam₀ φ + ∑ x : Λ, h x * φ x := rfl

/-- Lattice-regularized generating functional $Z_\Lambda(j, h) = \int \exp(-S_\Lambda(\varphi, h)
+ \sum_x j(x)\varphi(x))\,d\varphi$ with respect to product Lebesgue measure on `Λ → ℝ`. -/
noncomputable def latticePartitionFunction {Λ : Type*} [Fintype Λ] (K : Matrix Λ Λ ℝ)
    (lam₀ : ℝ) (j h : Λ → ℝ) : ℝ :=
  ∫ φ : Λ → ℝ, Real.exp (-latticeDisorderedAction K lam₀ φ h + ∑ x : Λ, j x * φ x)

lemma latticePartitionFunction_def {Λ : Type*} [Fintype Λ] (K : Matrix Λ Λ ℝ)
    (lam₀ : ℝ) (j h : Λ → ℝ) :
    latticePartitionFunction K lam₀ j h =
      ∫ φ : Λ → ℝ, Real.exp (-latticeDisorderedAction K lam₀ φ h + ∑ x : Λ, j x * φ x) := rfl

@[simp, grind =]
lemma latticePartitionFunction_apply {Λ : Type*} [Fintype Λ] (K : Matrix Λ Λ ℝ)
    (lam₀ : ℝ) (j h : Λ → ℝ) :
    latticePartitionFunction K lam₀ j h =
      ∫ φ : Λ → ℝ, Real.exp (-latticeDisorderedAction K lam₀ φ h + ∑ x : Λ, j x * φ x) := rfl

/-- Connected correlation generating functional $W_\Lambda(j, h) = \ln Z_\Lambda(j, h)$. -/
noncomputable def latticeConnectedGenerating {Λ : Type*} [Fintype Λ] (K : Matrix Λ Λ ℝ)
    (lam₀ : ℝ) (j h : Λ → ℝ) : ℝ :=
  Real.log (latticePartitionFunction K lam₀ j h)

lemma latticeConnectedGenerating_def {Λ : Type*} [Fintype Λ] (K : Matrix Λ Λ ℝ)
    (lam₀ : ℝ) (j h : Λ → ℝ) :
    latticeConnectedGenerating K lam₀ j h =
      Real.log (latticePartitionFunction K lam₀ j h) := rfl

@[simp, grind =]
lemma latticeConnectedGenerating_apply {Λ : Type*} [Fintype Λ] (K : Matrix Λ Λ ℝ)
    (lam₀ : ℝ) (j h : Λ → ℝ) :
    latticeConnectedGenerating K lam₀ j h =
      Real.log (latticePartitionFunction K lam₀ j h) := rfl

/-- Distributional zeta-function $\Psi(s) = \mathbb{E}[Z^{-s}] = \int \exp(-s \ln Z)\,dP$
for a positive partition function $Z$ under disorder probability measure $P$. -/
noncomputable def distributionalZeta {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) (s : ℝ) : ℝ :=
  ∫ ω, Real.exp (-s * Real.log (Z ω)) ∂P

lemma distributionalZeta_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) (s : ℝ) :
    distributionalZeta P Z s = ∫ ω, Real.exp (-s * Real.log (Z ω)) ∂P := rfl

@[simp, grind =]
lemma distributionalZeta_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) (s : ℝ) :
    distributionalZeta P Z s = ∫ ω, Real.exp (-s * Real.log (Z ω)) ∂P := rfl

/-- Remainder functional $R(c) = -\mathbb{E}[E_1(c Z)] = -\int E_1(c Z(\omega))\,dP$
in the distributional zeta-function series expansion for $c > 0$. -/
noncomputable def zetaRemainder {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) (c : ℝ) : ℝ :=
  -∫ ω, Real.expIntegralE1 (c * Z ω) ∂P

lemma zetaRemainder_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) (c : ℝ) :
    zetaRemainder P Z c = -∫ ω, Real.expIntegralE1 (c * Z ω) ∂P := rfl

@[simp, grind =]
lemma zetaRemainder_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) (c : ℝ) :
    zetaRemainder P Z c = -∫ ω, Real.expIntegralE1 (c * Z ω) ∂P := rfl

/-- Lattice-regularized $k$-field effective action $S_{\mathrm{eff},\Lambda}^{(k)}(\Phi, j)$
obtained after integrating out centered Gaussian disorder of variance $\sigma^2$. -/
noncomputable def latticeEffectiveAction {Λ : Type*} [Fintype Λ] (k : ℕ) (K : Matrix Λ Λ ℝ)
    (lam₀ σ : ℝ) (Φ : Fin k → Λ → ℝ) (j : Λ → ℝ) : ℝ :=
  ∑ i : Fin k, latticePureAction K lam₀ (Φ i) -
    (σ ^ 2 / 2) * ∑ x : Λ, (∑ i : Fin k, Φ i x) ^ 2 -
    ∑ i : Fin k, ∑ x : Λ, Φ i x * j x

lemma latticeEffectiveAction_def {Λ : Type*} [Fintype Λ] (k : ℕ) (K : Matrix Λ Λ ℝ)
    (lam₀ σ : ℝ) (Φ : Fin k → Λ → ℝ) (j : Λ → ℝ) :
    latticeEffectiveAction k K lam₀ σ Φ j =
      ∑ i : Fin k, latticePureAction K lam₀ (Φ i) -
        (σ ^ 2 / 2) * ∑ x : Λ, (∑ i : Fin k, Φ i x) ^ 2 -
        ∑ i : Fin k, ∑ x : Λ, Φ i x * j x := rfl

@[simp, grind =]
lemma latticeEffectiveAction_apply {Λ : Type*} [Fintype Λ] (k : ℕ) (K : Matrix Λ Λ ℝ)
    (lam₀ σ : ℝ) (Φ : Fin k → Λ → ℝ) (j : Λ → ℝ) :
    latticeEffectiveAction k K lam₀ σ Φ j =
      ∑ i : Fin k, latticePureAction K lam₀ (Φ i) -
        (σ ^ 2 / 2) * ∑ x : Λ, (∑ i : Fin k, Φ i x) ^ 2 -
        ∑ i : Fin k, ∑ x : Λ, Φ i x * j x := rfl

/-- Lattice-regularized upper bounding action $S_{\mathrm{U},\Lambda}^{(k)}(\Phi, j)$ with
$\mathcal{O}(k)$-invariant quartic term $\frac{\lambda_0}{4!} \sum_x (\sum_i \Phi_i(x)^2)^2$. -/
noncomputable def latticeUpperAction {Λ : Type*} [Fintype Λ] (k : ℕ) (K : Matrix Λ Λ ℝ)
    (lam₀ σ : ℝ) (Φ : Fin k → Λ → ℝ) (j : Λ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin k, ∑ x : Λ, ∑ y : Λ, Φ i x * K x y * Φ i y -
    (σ ^ 2 / 2) * ∑ x : Λ, (∑ i : Fin k, Φ i x) ^ 2 +
    (lam₀ / 24) * ∑ x : Λ, (∑ i : Fin k, Φ i x ^ 2) ^ 2 -
    ∑ i : Fin k, ∑ x : Λ, Φ i x * j x

lemma latticeUpperAction_def {Λ : Type*} [Fintype Λ] (k : ℕ) (K : Matrix Λ Λ ℝ)
    (lam₀ σ : ℝ) (Φ : Fin k → Λ → ℝ) (j : Λ → ℝ) :
    latticeUpperAction k K lam₀ σ Φ j =
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ x : Λ, ∑ y : Λ, Φ i x * K x y * Φ i y -
        (σ ^ 2 / 2) * ∑ x : Λ, (∑ i : Fin k, Φ i x) ^ 2 +
        (lam₀ / 24) * ∑ x : Λ, (∑ i : Fin k, Φ i x ^ 2) ^ 2 -
        ∑ i : Fin k, ∑ x : Λ, Φ i x * j x := rfl

@[simp, grind =]
lemma latticeUpperAction_apply {Λ : Type*} [Fintype Λ] (k : ℕ) (K : Matrix Λ Λ ℝ)
    (lam₀ σ : ℝ) (Φ : Fin k → Λ → ℝ) (j : Λ → ℝ) :
    latticeUpperAction k K lam₀ σ Φ j =
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ x : Λ, ∑ y : Λ, Φ i x * K x y * Φ i y -
        (σ ^ 2 / 2) * ∑ x : Λ, (∑ i : Fin k, Φ i x) ^ 2 +
        (lam₀ / 24) * ∑ x : Λ, (∑ i : Fin k, Φ i x ^ 2) ^ 2 -
        ∑ i : Fin k, ∑ x : Λ, Φ i x * j x := rfl

/-- Lattice-regularized lower bounding action $S_{\mathrm{L},\Lambda}^{(k)}(\Phi, j)$ with
rescaled $\mathcal{O}(k)$-invariant quartic coupling $\lambda_0 / k$. -/
noncomputable def latticeLowerAction {Λ : Type*} [Fintype Λ] (k : ℕ) (K : Matrix Λ Λ ℝ)
    (lam₀ σ : ℝ) (Φ : Fin k → Λ → ℝ) (j : Λ → ℝ) : ℝ :=
  latticeUpperAction k K (lam₀ / k) σ Φ j

lemma latticeLowerAction_def {Λ : Type*} [Fintype Λ] (k : ℕ) (K : Matrix Λ Λ ℝ)
    (lam₀ σ : ℝ) (Φ : Fin k → Λ → ℝ) (j : Λ → ℝ) :
    latticeLowerAction k K lam₀ σ Φ j =
      latticeUpperAction k K (lam₀ / k) σ Φ j := rfl

@[simp, grind =]
lemma latticeLowerAction_apply {Λ : Type*} [Fintype Λ] (k : ℕ) (K : Matrix Λ Λ ℝ)
    (lam₀ σ : ℝ) (Φ : Fin k → Λ → ℝ) (j : Λ → ℝ) :
    latticeLowerAction k K lam₀ σ Φ j =
      latticeUpperAction k K (lam₀ / k) σ Φ j := rfl

/-- Diagonalized $\mathbb{Z}_2 \times \mathcal{O}(k-1)$-symmetric lattice bounding action
$S_{\#,\Lambda}^{(k)}(\phi, \phi_a)$ in the source-free regime. -/
noncomputable def latticeDiagonalizedBoundAction {Λ : Type*} [Fintype Λ] (k : ℕ)
    (K : Matrix Λ Λ ℝ) (lamSharp σ : ℝ) (ϕ : Λ → ℝ) (ϕPerp : Fin (k - 1) → Λ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, ϕ x * K x y * ϕ y -
    ((k : ℝ) * σ ^ 2 / 2) * ∑ x : Λ, ϕ x ^ 2 +
    (1 / 2 : ℝ) * ∑ a : Fin (k - 1), ∑ x : Λ, ∑ y : Λ, ϕPerp a x * K x y * ϕPerp a y +
    (lamSharp / 24) * ∑ x : Λ, (ϕ x ^ 2 + ∑ a : Fin (k - 1), ϕPerp a x ^ 2) ^ 2

lemma latticeDiagonalizedBoundAction_def {Λ : Type*} [Fintype Λ] (k : ℕ)
    (K : Matrix Λ Λ ℝ) (lamSharp σ : ℝ) (ϕ : Λ → ℝ) (ϕPerp : Fin (k - 1) → Λ → ℝ) :
    latticeDiagonalizedBoundAction k K lamSharp σ ϕ ϕPerp =
      (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, ϕ x * K x y * ϕ y -
        ((k : ℝ) * σ ^ 2 / 2) * ∑ x : Λ, ϕ x ^ 2 +
        (1 / 2 : ℝ) * ∑ a : Fin (k - 1), ∑ x : Λ, ∑ y : Λ, ϕPerp a x * K x y * ϕPerp a y +
        (lamSharp / 24) * ∑ x : Λ, (ϕ x ^ 2 + ∑ a : Fin (k - 1), ϕPerp a x ^ 2) ^ 2 := rfl

@[simp, grind =]
lemma latticeDiagonalizedBoundAction_apply {Λ : Type*} [Fintype Λ] (k : ℕ)
    (K : Matrix Λ Λ ℝ) (lamSharp σ : ℝ) (ϕ : Λ → ℝ) (ϕPerp : Fin (k - 1) → Λ → ℝ) :
    latticeDiagonalizedBoundAction k K lamSharp σ ϕ ϕPerp =
      (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, ϕ x * K x y * ϕ y -
        ((k : ℝ) * σ ^ 2 / 2) * ∑ x : Λ, ϕ x ^ 2 +
        (1 / 2 : ℝ) * ∑ a : Fin (k - 1), ∑ x : Λ, ∑ y : Λ, ϕPerp a x * K x y * ϕPerp a y +
        (lamSharp / 24) * ∑ x : Λ, (ϕ x ^ 2 + ∑ a : Fin (k - 1), ϕPerp a x ^ 2) ^ 2 := rfl

/-- Lower bounding partition function $Z_{\mathrm{L}}^{(k)} = \int \exp(-S_{\mathrm{U}}^{(k)})$
associated to the upper bounding action $S_{\mathrm{U}}^{(k)}$. -/
noncomputable def latticeLowerPartition {Λ : Type*} [Fintype Λ] (k : ℕ) (K : Matrix Λ Λ ℝ)
    (lam₀ σ : ℝ) (j : Λ → ℝ) : ℝ :=
  ∫ Φ : Fin k → Λ → ℝ, Real.exp (-latticeUpperAction k K lam₀ σ Φ j)

lemma latticeLowerPartition_def {Λ : Type*} [Fintype Λ] (k : ℕ) (K : Matrix Λ Λ ℝ)
    (lam₀ σ : ℝ) (j : Λ → ℝ) :
    latticeLowerPartition k K lam₀ σ j =
      ∫ Φ : Fin k → Λ → ℝ, Real.exp (-latticeUpperAction k K lam₀ σ Φ j) := rfl

@[simp, grind =]
lemma latticeLowerPartition_apply {Λ : Type*} [Fintype Λ] (k : ℕ) (K : Matrix Λ Λ ℝ)
    (lam₀ σ : ℝ) (j : Λ → ℝ) :
    latticeLowerPartition k K lam₀ σ j =
      ∫ Φ : Fin k → Λ → ℝ, Real.exp (-latticeUpperAction k K lam₀ σ Φ j) := rfl

/-- Upper bounding partition function $Z_{\mathrm{U}}^{(k)} = \int \exp(-S_{\mathrm{L}}^{(k)})$
associated to the lower bounding action $S_{\mathrm{L}}^{(k)}$. -/
noncomputable def latticeUpperPartition {Λ : Type*} [Fintype Λ] (k : ℕ) (K : Matrix Λ Λ ℝ)
    (lam₀ σ : ℝ) (j : Λ → ℝ) : ℝ :=
  ∫ Φ : Fin k → Λ → ℝ, Real.exp (-latticeLowerAction k K lam₀ σ Φ j)

lemma latticeUpperPartition_def {Λ : Type*} [Fintype Λ] (k : ℕ) (K : Matrix Λ Λ ℝ)
    (lam₀ σ : ℝ) (j : Λ → ℝ) :
    latticeUpperPartition k K lam₀ σ j =
      ∫ Φ : Fin k → Λ → ℝ, Real.exp (-latticeLowerAction k K lam₀ σ Φ j) := rfl

@[simp, grind =]
lemma latticeUpperPartition_apply {Λ : Type*} [Fintype Λ] (k : ℕ) (K : Matrix Λ Λ ℝ)
    (lam₀ σ : ℝ) (j : Λ → ℝ) :
    latticeUpperPartition k K lam₀ σ j =
      ∫ Φ : Fin k → Λ → ℝ, Real.exp (-latticeLowerAction k K lam₀ σ Φ j) := rfl

/-! ### Matrices for Free Diagonalization and Guerra Interpolation -/

/-- All-ones matrix $J_k \in \mathbb{R}^{k \times k}$ with entries $(J_k)_{ij} = 1$,
representing the rank-one disorder coupling in replica/moment space. -/
def allOnesMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun _ _ ↦ 1

lemma allOnesMatrix_def (k : ℕ) :
    allOnesMatrix k = Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

@[simp, grind =]
lemma allOnesMatrix_apply (k : ℕ) (i j : Fin k) :
    allOnesMatrix k i j = 1 := rfl

/-- Guerra-type interpolation matrix $A(t) \in \mathbb{R}^{k \times k}$ with $A_{00}(t) = 1$,
$A_{aa}(t) = \sqrt{t}$ for $a \ge 1$, and zero off-diagonal entries, interpolating between
the diagonal ansatz ($t = 0$) and the full $k$-field multiplet ($t = 1$). -/
noncomputable def guerraInterpMatrix (k : ℕ) (t : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i : Fin k ↦ if i.val = 0 then 1 else Real.sqrt t

lemma guerraInterpMatrix_def (k : ℕ) (t : ℝ) :
    guerraInterpMatrix k t =
      Matrix.diagonal fun i : Fin k ↦ if i.val = 0 then 1 else Real.sqrt t := rfl

@[simp, grind =]
lemma guerraInterpMatrix_apply (k : ℕ) (t : ℝ) (i j : Fin k) :
    guerraInterpMatrix k t i j =
      if i = j then (if i.val = 0 then 1 else Real.sqrt t) else 0 := by
  rw [guerraInterpMatrix, Matrix.diagonal_apply]

end

end Papers.arxiv_2408_14184
