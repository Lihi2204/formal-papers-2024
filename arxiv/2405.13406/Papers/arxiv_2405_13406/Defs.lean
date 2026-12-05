module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Rodríguez-Arenas, Jochen
   Wengenroth, "Smirnov-decompositions of vector fields", arXiv:2405.13406,
   https://arxiv.org/abs/2405.13406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Smirnov Decompositions of Vector Fields: Core Definitions

Core definitions for `arXiv:2405.13406` (Alberto Rodríguez-Arenas and Jochen Wengenroth,
*Smirnov-decompositions of vector fields*), formalized on canonical `Mathlib` carriers:
`EuclideanSpace ℝ (Fin n)`, `MeasureTheory.VectorMeasure`, `MeasureTheory.SignedMeasure`,
and `TestFunction`.

## Main declarations

* `Papers.arxiv_2405_13406.Charge`: $n$-dimensional Borel vector measures (`VectorMeasure`)
  taking values in `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2405_13406.totalVar`: total variation $\mathrm{var}(\mu) =
  \lvert\!\lvert\mu\rvert\!\rvert(\mathbb{R}^n)$ of a charge.
* `Papers.arxiv_2405_13406.coordSignedMeasure`: $j$-th scalar signed-measure component of a
  charge.
* `Papers.arxiv_2405_13406.chargePair` / `chargeTestPair`: pairing $\langle \mu, \varphi \rangle$
  of a charge with a vector field and with a smooth compactly supported test field.
* `Papers.arxiv_2405_13406.euclidGradient`: classical gradient $\nabla \psi$ of a scalar test
  function $\psi \in \mathscr{D}(\mathbb{R}^n)$.
* `Papers.arxiv_2405_13406.IsDivFree` / `HasSignedMeasureDiv` / `IsMeasureDiv`: distributional
  divergence conditions $\mathrm{div}(\mu) = 0$ and $\mathrm{div}(\mu) = \sigma$.
* `Papers.arxiv_2405_13406.CurveSpace`: space $K_\ell$ of $1$-Lipschitz curves
  $\gamma : [0, \ell] \to \mathbb{R}^n$ equipped with the uniform metric.
* `Papers.arxiv_2405_13406.curveLength` / `curveCharge`: Euclidean curve length $L(\gamma)$
  and elementary $1$-current charge $[\gamma]$.
* `Papers.arxiv_2405_13406.IsCurveDecomp` / `IsVariationDecomp`: weak Smirnov representation
  $\mu = \int_{K_\ell} [\gamma]\,d\nu(\gamma)$ and total-variation saturation
  $\lvert\!\lvert\mu\rvert\!\rvert =
  \int_{K_\ell} \lvert\!\lvert[\gamma]\rvert\!\rvert\,d\nu(\gamma)$.

## Source correspondence

* Section 2 (`SmirnovDecomposition-arxiv.tex`, lines 202–360): definitions of $n$-dimensional
  charges, variation measure $\lvert\!\lvert\mu\rvert\!\rvert$, total variation, action on test
  fields, distributional divergence, $1$-Lipschitz curve space $K_\ell$, curve charge $[\gamma]$,
  curve length $L(\gamma)$, and weak integral representations.

## Formalization Notes

None.
-/

public section

open scoped Distributions ENNReal Function InnerProductSpace MeasureTheory Topology
open MeasureTheory Set

namespace Papers.arxiv_2405_13406

/-- The ambient Euclidean space $\mathbb{R}^n$ viewed as an open subset of itself, used as the
domain of smooth compactly supported test functions $\mathscr{D}(\mathbb{R}^n)$. -/
abbrev RnOpen (n : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⊤

/-- An $n$-dimensional charge on $\mathbb{R}^n$: a $\sigma$-additive vector measure on the Borel
$\sigma$-algebra of `EuclideanSpace ℝ (Fin n)` taking values in `EuclideanSpace ℝ (Fin n)`. -/
abbrev Charge (n : ℕ) :=
  VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))

/-- The total variation $\mathrm{var}(\mu) = \lvert\!\lvert\mu\rvert\!\rvert(\mathbb{R}^n)$
of an $n$-dimensional charge $\mu$. -/
noncomputable def totalVar {n : ℕ} (μ : Charge n) : ℝ :=
  μ.variation.real univ

theorem totalVar_def {n : ℕ} (μ : Charge n) : totalVar μ = μ.variation.real univ := by
  unfold totalVar
  rfl

@[simp]
theorem totalVar_zero (n : ℕ) : totalVar (0 : Charge n) = 0 := by
  simp [totalVar_def]

theorem totalVar_nonneg {n : ℕ} (μ : Charge n) : 0 ≤ totalVar μ := by
  rw [totalVar_def]
  exact ENNReal.toReal_nonneg

/-- Continuous linear functional extracting the $j$-th Euclidean coordinate of a vector in
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordCLM (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).toContinuousLinearMap

@[simp]
theorem coordCLM_apply (n : ℕ) (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordCLM n j x = x j := by
  unfold coordCLM
  rfl

/-- Continuous linear map embedding a scalar into the $j$-th Euclidean coordinate of
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def singleCLM (n : ℕ) (j : Fin n) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single j (1 : ℝ))

@[simp]
theorem singleCLM_apply (n : ℕ) (j : Fin n) (r : ℝ) :
    singleCLM n j r = r • EuclideanSpace.single j (1 : ℝ) := by
  unfold singleCLM
  rfl

/-- The $j$-th scalar signed-measure component $\mu_j$ of an $n$-dimensional charge $\mu$. -/
noncomputable def coordSignedMeasure {n : ℕ} (μ : Charge n) (j : Fin n) :
    SignedMeasure (EuclideanSpace ℝ (Fin n)) :=
  μ.mapRange (coordCLM n j).toAddMonoidHom (coordCLM n j).continuous

theorem coordSignedMeasure_def {n : ℕ} (μ : Charge n) (j : Fin n) :
    coordSignedMeasure μ j =
      μ.mapRange (coordCLM n j).toAddMonoidHom (coordCLM n j).continuous := by
  unfold coordSignedMeasure
  rfl

@[simp]
theorem coordSignedMeasure_apply {n : ℕ} (μ : Charge n) (j : Fin n)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    coordSignedMeasure μ j A = (μ A) j := by
  unfold coordSignedMeasure
  rfl

@[simp]
theorem coordSignedMeasure_zero (n : ℕ) (j : Fin n) :
    coordSignedMeasure (0 : Charge n) j = 0 := by
  ext A hA
  simp

/-- Integral of a real-valued function $g$ against a finite signed Borel measure $s$ via its
Jordan decomposition $s = s^+ - s^-$. -/
noncomputable def signedIntegral {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (g : α → ℝ) : ℝ :=
  ∫ x, g x ∂s.toJordanDecomposition.posPart - ∫ x, g x ∂s.toJordanDecomposition.negPart

theorem signedIntegral_def {α : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (g : α → ℝ) :
    signedIntegral s g =
      ∫ x, g x ∂s.toJordanDecomposition.posPart - ∫ x, g x ∂s.toJordanDecomposition.negPart := by
  unfold signedIntegral
  rfl

@[simp]
theorem signedIntegral_zero {α : Type*} [MeasurableSpace α] (g : α → ℝ) :
    signedIntegral (0 : SignedMeasure α) g = 0 := by
  simp [signedIntegral_def, SignedMeasure.toJordanDecomposition_zero]

/-- Pairing $\langle \mu, \varphi \rangle = \sum_{j=1}^n \int_{\mathbb{R}^n} \varphi_j\,d\mu_j$
of an $n$-dimensional charge $\mu$ with a vector field $\varphi : \mathbb{R}^n \to \mathbb{R}^n$. -/
noncomputable def chargePair {n : ℕ} (μ : Charge n)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin n, signedIntegral (coordSignedMeasure μ j) (fun x ↦ φ x j)

theorem chargePair_def {n : ℕ} (μ : Charge n)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    chargePair μ φ = ∑ j : Fin n, signedIntegral (coordSignedMeasure μ j) (fun x ↦ φ x j) := by
  unfold chargePair
  rfl

@[simp]
theorem chargePair_zero_left {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    chargePair (0 : Charge n) φ = 0 := by
  simp [chargePair_def]

@[simp]
theorem chargePair_zero_right {n : ℕ} (μ : Charge n) :
    chargePair μ 0 = 0 := by
  simp [chargePair_def, signedIntegral_def]

/-- Pairing $\langle \mu, \varphi \rangle$ of an $n$-dimensional charge $\mu$ with a smooth
compactly supported test vector field $\varphi \in \mathscr{D}(\mathbb{R}^n, \mathbb{R}^n)$. -/
noncomputable def chargeTestPair {n : ℕ} (μ : Charge n)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) : ℝ :=
  chargePair μ φ

theorem chargeTestPair_def {n : ℕ} (μ : Charge n)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) :
    chargeTestPair μ φ = chargePair μ φ := by
  unfold chargeTestPair
  rfl

@[simp]
theorem chargeTestPair_zero_left {n : ℕ}
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) :
    chargeTestPair (0 : Charge n) φ = 0 :=
  chargePair_zero_left φ

@[simp]
theorem chargeTestPair_zero_right {n : ℕ} (μ : Charge n) :
    chargeTestPair μ 0 = 0 :=
  chargePair_zero_right μ

/-- The classical Euclidean gradient $\nabla \psi : \mathbb{R}^n \to \mathbb{R}^n$ of a scalar
function $\psi : \mathbb{R}^n \to \mathbb{R}$, given in the standard orthonormal basis by
$(\nabla \psi(x))_j = \partial_j \psi(x)$. -/
noncomputable def euclidGradient {n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ)))

theorem euclidGradient_def {n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidGradient ψ x =
      WithLp.toLp 2 (fun j : Fin n ↦ fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ))) := by
  unfold euclidGradient
  rfl

@[simp]
theorem euclidGradient_apply {n : ℕ}
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    euclidGradient ψ x j = fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ)) := by
  unfold euclidGradient
  rfl

/-- An $n$-dimensional charge $\mu$ is distributionally divergence-free
($\mathrm{div}(\mu) = 0$) if $\langle \mu, \nabla \psi \rangle = 0$ for every
$\psi \in \mathscr{D}(\mathbb{R}^n)$. -/
def IsDivFree {n : ℕ} (μ : Charge n) : Prop :=
  ∀ ψ : 𝓓(RnOpen n, ℝ), chargePair μ (euclidGradient ψ) = 0

theorem isDivFree_iff {n : ℕ} (μ : Charge n) :
    IsDivFree μ ↔ ∀ ψ : 𝓓(RnOpen n, ℝ), chargePair μ (euclidGradient ψ) = 0 := by
  unfold IsDivFree
  rfl

theorem isDivFree_zero (n : ℕ) : IsDivFree (0 : Charge n) := by
  intro ψ
  simp

/-- A finite real signed Borel measure $\sigma$ is the distributional divergence of $\mu$
($\mathrm{div}(\mu) = \sigma$) if
$\int_{\mathbb{R}^n} \psi\,d\sigma = -\langle \mu, \nabla\psi\rangle$
for every $\psi \in \mathscr{D}(\mathbb{R}^n)$. -/
def HasSignedMeasureDiv {n : ℕ} (μ : Charge n)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ ψ : 𝓓(RnOpen n, ℝ), signedIntegral σ ψ = -chargePair μ (euclidGradient ψ)

theorem hasSignedMeasureDiv_iff {n : ℕ} (μ : Charge n)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin n))) :
    HasSignedMeasureDiv μ σ ↔
      ∀ ψ : 𝓓(RnOpen n, ℝ), signedIntegral σ ψ = -chargePair μ (euclidGradient ψ) := by
  unfold HasSignedMeasureDiv
  rfl

/-- The distributional divergence $\mathrm{div}(\mu)$ of $\mu$ is a real signed Borel
measure on $\mathbb{R}^n$. -/
def IsMeasureDiv {n : ℕ} (μ : Charge n) : Prop :=
  ∃ σ : SignedMeasure (EuclideanSpace ℝ (Fin n)), HasSignedMeasureDiv μ σ

theorem isMeasureDiv_iff {n : ℕ} (μ : Charge n) :
    IsMeasureDiv μ ↔ ∃ σ : SignedMeasure (EuclideanSpace ℝ (Fin n)), HasSignedMeasureDiv μ σ := by
  unfold IsMeasureDiv
  rfl

theorem IsDivFree.isMeasureDiv {n : ℕ} {μ : Charge n} (h : IsDivFree μ) : IsMeasureDiv μ := by
  refine ⟨0, fun ψ ↦ ?_⟩
  rw [signedIntegral_zero, h ψ, neg_zero]

/-- The space $K_\ell$ of $1$-Lipschitz curves $\gamma : [0, \ell] \to \mathbb{R}^n$ equipped with
the uniform metric inherited from $C([0, \ell], \mathbb{R}^n)$. -/
abbrev CurveSpace (n : ℕ) (ℓ : ℝ) :=
  { γ : C(Icc (0 : ℝ) ℓ, EuclideanSpace ℝ (Fin n)) // LipschitzWith 1 γ }

/-- Clamped extension $\bar{\gamma} : \mathbb{R} \to \mathbb{R}^n$ of a curve
$\gamma \in K_\ell$ (for $\ell > 0$), constant on $(-\infty, 0]$ and on $[\ell, \infty)$. -/
noncomputable def curveExt {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  γ.1 ⟨max 0 (min t ℓ), ⟨le_max_left 0 _, max_le (le_of_lt hℓ) (min_le_right t ℓ)⟩⟩

theorem curveExt_def {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) (t : ℝ) :
    curveExt hℓ γ t =
      γ.1 ⟨max 0 (min t ℓ), ⟨le_max_left 0 _, max_le (le_of_lt hℓ) (min_le_right t ℓ)⟩⟩ := by
  unfold curveExt
  rfl

@[simp]
theorem curveExt_of_mem_Icc {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) ℓ) :
    curveExt hℓ γ t = γ.1 ⟨t, ht⟩ := by
  simp only [curveExt_def]
  congr 1
  ext
  simp [min_eq_left ht.2, max_eq_right ht.1]

private lemma abs_clamp_sub_clamp_le (ℓ s t : ℝ) :
    |max 0 (min s ℓ) - max 0 (min t ℓ)| ≤ |s - t| := by
  have h1 : |max 0 (min s ℓ) - max 0 (min t ℓ)| ≤ |min s ℓ - min t ℓ| := by
    rw [max_comm 0 (min s ℓ), max_comm 0 (min t ℓ)]
    exact abs_max_sub_max_le_abs (min s ℓ) (min t ℓ) 0
  have h2 : |min s ℓ - min t ℓ| ≤ |s - t| := by
    rw [abs_le]
    have hst1 : s - t ≤ |s - t| := le_abs_self (s - t)
    have hst2 : -(s - t) ≤ |s - t| := neg_le_abs (s - t)
    rcases le_total s ℓ with hs | hs <;> rcases le_total t ℓ with ht | ht <;>
      simp only [min_eq_left, min_eq_right, hs, ht] <;> constructor <;> linarith
  exact h1.trans h2

theorem curveExt_lipschitzWith {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    LipschitzWith 1 (curveExt hℓ γ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro s t
  simp only [NNReal.coe_one, one_mul, curveExt_def]
  have hlip := lipschitzWith_iff_dist_le_mul.mp γ.2
    ⟨max 0 (min s ℓ), ⟨le_max_left 0 _, max_le (le_of_lt hℓ) (min_le_right s ℓ)⟩⟩
    ⟨max 0 (min t ℓ), ⟨le_max_left 0 _, max_le (le_of_lt hℓ) (min_le_right t ℓ)⟩⟩
  simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] at hlip
  exact hlip.trans (abs_clamp_sub_clamp_le ℓ s t)

/-- The length $L(\gamma) = \int_0^\ell |\dot{\gamma}(t)|\,dt$ of a $1$-Lipschitz curve
$\gamma \in K_\ell$. -/
noncomputable def curveLength {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) : ℝ :=
  ∫ t in (0 : ℝ)..ℓ, ‖deriv (curveExt hℓ γ) t‖

theorem curveLength_def {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    curveLength hℓ γ = ∫ t in (0 : ℝ)..ℓ, ‖deriv (curveExt hℓ γ) t‖ := by
  unfold curveLength
  rfl

theorem curveLength_nonneg {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    0 ≤ curveLength hℓ γ := by
  rw [curveLength_def]
  exact intervalIntegral.integral_nonneg (le_of_lt hℓ) (fun _ _ ↦ norm_nonneg _)

private theorem norm_deriv_curveExt_le_one {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    (t : ℝ) : ‖deriv (curveExt hℓ γ) t‖ ≤ 1 := by
  simpa using norm_deriv_le_of_lipschitz (curveExt_lipschitzWith hℓ γ)

private theorem integrable_deriv_curveExt {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    IntegrableOn (deriv (curveExt hℓ γ)) (Icc (0 : ℝ) ℓ) volume := by
  have hae : AEStronglyMeasurable (deriv (curveExt hℓ γ)) (volume.restrict (Icc (0 : ℝ) ℓ)) :=
    (aestronglyMeasurable_deriv _ _).restrict
  refine Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const (by simp)) hae ?_
  filter_upwards with t
  exact norm_deriv_curveExt_le_one hℓ γ t

private noncomputable def curveSetVal {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    (A : Set (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if MeasurableSet A then
    ∫ t in Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' A, deriv (curveExt hℓ γ) t
  else 0

private theorem curveSetVal_empty {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    curveSetVal hℓ γ ∅ = 0 := by
  simp [curveSetVal]

private theorem curveSetVal_not_measurable {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : ¬MeasurableSet A) :
    curveSetVal hℓ γ A = 0 := by
  simp [curveSetVal, hA]

private theorem curveSetVal_iUnion {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    {f : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hf : ∀ i, MeasurableSet (f i))
    (hd : Pairwise (Disjoint on f)) :
    HasSum (fun i ↦ curveSetVal hℓ γ (f i)) (curveSetVal hℓ γ (⋃ i, f i)) := by
  have hmeas_union : MeasurableSet (⋃ i, f i) := MeasurableSet.iUnion hf
  simp only [curveSetVal, hmeas_union, ↓reduceIte, hf]
  have hcont : Continuous (curveExt hℓ γ) := (curveExt_lipschitzWith hℓ γ).continuous
  have hsub_meas : ∀ i, MeasurableSet (Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' f i) := fun i ↦
    measurableSet_Icc.inter (hcont.measurable (hf i))
  have hsub_disj : Pairwise (Disjoint on fun i ↦ Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' f i) := by
    intro i j hij
    exact Disjoint.mono inf_le_right inf_le_right ((hd hij).preimage _)
  have hint : IntegrableOn (deriv (curveExt hℓ γ))
      (⋃ i, (Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' f i)) volume :=
    (integrable_deriv_curveExt hℓ γ).mono_set (iUnion_subset fun _ ↦ inter_subset_left)
  have hsum := hasSum_integral_iUnion hsub_meas hsub_disj hint
  have hunion_eq : Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' (⋃ i, f i) =
      ⋃ i, (Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' f i) := by
    rw [preimage_iUnion, inter_iUnion]
  rwa [hunion_eq]

/-- The elementary $1$-current charge $[\gamma]$ associated with a $1$-Lipschitz curve
$\gamma \in K_\ell$ (for $\ell > 0$), defined on Borel sets $A \subseteq \mathbb{R}^n$ by
$[\gamma](A) = \int_{\gamma^{-1}(A)} \dot{\gamma}(t)\,dt$. -/
noncomputable def curveCharge {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) : Charge n where
  measureOf' := curveSetVal hℓ γ
  empty' := curveSetVal_empty hℓ γ
  not_measurable' _ hA := curveSetVal_not_measurable hℓ γ hA
  m_iUnion' _ hf hd := curveSetVal_iUnion hℓ γ hf hd

theorem curveCharge_apply {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    curveCharge hℓ γ A = ∫ t in Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' A, deriv (curveExt hℓ γ) t := by
  change curveSetVal hℓ γ A = _
  simp [curveSetVal, hA]

/-- Weak Smirnov decomposition $\mu = \int_{K_\ell} [\gamma]\,d\nu(\gamma)$ of an $n$-dimensional
charge $\mu$ along a finite positive Borel measure $\nu$ on $K_\ell$. -/
def IsCurveDecomp {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (μ : Charge n)
    (ν : Measure (CurveSpace n ℓ)) : Prop :=
  IsFiniteMeasure ν ∧
    ∀ φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n)),
      chargeTestPair μ φ = ∫ γ, chargeTestPair (curveCharge hℓ γ) φ ∂ν

theorem isCurveDecomp_iff {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (μ : Charge n)
    (ν : Measure (CurveSpace n ℓ)) :
    IsCurveDecomp hℓ μ ν ↔
      IsFiniteMeasure ν ∧
        ∀ φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n)),
          chargeTestPair μ φ = ∫ γ, chargeTestPair (curveCharge hℓ γ) φ ∂ν := by
  unfold IsCurveDecomp
  rfl

/-- Total-variation decomposition
$\lvert\!\lvert\mu\rvert\!\rvert(E) =
\int_{K_\ell} \lvert\!\lvert[\gamma]\rvert\!\rvert(E)\,d\nu(\gamma)$
for all Borel sets $E \subseteq \mathbb{R}^n$. -/
def IsVariationDecomp {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (μ : Charge n)
    (ν : Measure (CurveSpace n ℓ)) : Prop :=
  ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E →
    μ.variation E = ∫⁻ γ, (curveCharge hℓ γ).variation E ∂ν

theorem isVariationDecomp_iff {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (μ : Charge n)
    (ν : Measure (CurveSpace n ℓ)) :
    IsVariationDecomp hℓ μ ν ↔
      ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E →
        μ.variation E = ∫⁻ γ, (curveCharge hℓ γ).variation E ∂ν := by
  unfold IsVariationDecomp
  rfl

end Papers.arxiv_2405_13406
