module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Hladký, Daniel Iľkovič, Jared León,
   Xichao Shu, "On Cospectral Graphons", arXiv:2411.13229v2, https://arxiv.org/abs/2411.13229v2,
   DOI: https://doi.org/10.37236/13768. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DenseGraphLimits.Spectrum.Cospectral
public import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.SmallGraphs
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import TauCeti.Combinatorics.DenseGraphLimits.Counting

/-!
# Core Definitions for "On Cospectral Graphons"

Domain-specific definitions and reusable paper-level bridges for the formalization of
*On cospectral graphons* (`arXiv:2411.13229`, submitted 2026-01-09, EJC DOI `10.37236/13768`)
stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- `IsUnitary`: surjective norm-preserving bounded linear operators on real normed spaces, together
  with equivalence to `≃ₗᵢ[ℝ]`.
- `graphonL1Norm`: the $L^1(\mu \otimes \mu)$ norm $\|W\|_1 = \int |W|\,d(\mu \otimes \mu)$ of a
  graphon, its identification with $t(K_2, W)$, and its cut-distance continuity bound.
- `IsZeroOneValued`: $\{0, 1\}$-valued graphons, membership of finite graph graphons, and the
  identity $\|W\|_2^2 = \|W\|_1$ for a.e. $\{0, 1\}$-valued graphons.
- `TendstoGraphSequence`: convergence of a sequence of finite simple graphs $(G_n)_n$ to a graphon
  $W$ ($\delta_\square(W_{G_n}, W) \to 0$ and $v(G_n) \to \infty$).

## Main declarations

- `Papers.«arxiv-2411.13229».IsUnitary`, `Papers.«arxiv-2411.13229».isUnitary_def`,
  `Papers.«arxiv-2411.13229».isUnitary_iff`,
  `Papers.«arxiv-2411.13229».isUnitary_iff_exists_linearIsometryEquiv`.
- `Papers.«arxiv-2411.13229».graphonL1Norm`, `Papers.«arxiv-2411.13229».graphonL1Norm_def`,
  `Papers.«arxiv-2411.13229».graphonL1Norm_eq_integral`,
  `Papers.«arxiv-2411.13229».graphonL1Norm_eq_homDensity_top_fin_two`,
  `Papers.«arxiv-2411.13229».graphonL1Norm_nonneg`,
  `Papers.«arxiv-2411.13229».graphonL1Norm_le_one`,
  `Papers.«arxiv-2411.13229».abs_graphonL1Norm_sub_le_cutDist`.
- `Papers.«arxiv-2411.13229».IsZeroOneValued`, `Papers.«arxiv-2411.13229».isZeroOneValued_def`,
  `Papers.«arxiv-2411.13229».isZeroOneValued_iff`,
  `Papers.«arxiv-2411.13229».isZeroOneValued_finiteGraphGraphon`,
  `Papers.«arxiv-2411.13229».l2sq_eq_graphonL1Norm_of_ae_zero_one`,
  `Papers.«arxiv-2411.13229».IsZeroOneValued.l2sq_eq_graphonL1Norm`.
- `Papers.«arxiv-2411.13229».TendstoGraphSequence`,
  `Papers.«arxiv-2411.13229».tendstoGraphSequence_def`,
  `Papers.«arxiv-2411.13229».tendstoGraphSequence_iff`.

## Source correspondence

- `main.tex` (`arXiv:2411.13229`, 2026-01-09):
  - Section `\label{sec:Preliminaries}` (graphons, $d_\square$, $\delta_\square$, $W_G$,
    graph sequence convergence $G_n \to W$, $t(G, W)$, $T_W$, $Spec(W)$, unitary operators).
  - Section `\label{sec:Intro}` and Section 4 (`\label{prop:dist_norm_not_approx}`):
    $\|W\|_1$ and $\{0, 1\}$-valued graphons.
-/

public section

noncomputable section

open Filter MeasureTheory TauCeti.DenseGraphLimits DenseGraphLimits

open scoped Topology unitInterval

namespace Papers.arxiv_2411_13229

/-! ### Unitary operators on real normed spaces -/

section Unitary

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- A bounded real-linear operator $T \colon E_1 \to E_2$ is **unitary** if it is surjective and
norm-preserving ($\|T f\| = \|f\|$ for all $f \in E_1$). -/
def IsUnitary (T : E₁ →L[ℝ] E₂) : Prop :=
  Function.Surjective T ∧ ∀ f : E₁, ‖T f‖ = ‖f‖

/-- Definitional unfolding of `Papers.«arxiv-2411.13229».IsUnitary`. -/
theorem isUnitary_def (T : E₁ →L[ℝ] E₂) :
    IsUnitary T ↔ Function.Surjective T ∧ ∀ f : E₁, ‖T f‖ = ‖f‖ := by
  rw [IsUnitary]

@[simp]
theorem isUnitary_iff (T : E₁ →L[ℝ] E₂) :
    IsUnitary T ↔ Function.Surjective T ∧ ∀ f : E₁, ‖T f‖ = ‖f‖ :=
  Iff.rfl

/-- Every `LinearIsometryEquiv` defines a unitary continuous linear map. -/
theorem isUnitary_of_linearIsometryEquiv (T : E₁ ≃ₗᵢ[ℝ] E₂) :
    IsUnitary (T : E₁ →L[ℝ] E₂) :=
  ⟨T.surjective, fun f ↦ T.norm_map f⟩

/-- A continuous linear map `T` is unitary if and only if it is the coercion of a linear
isometric equivalence `U : E₁ ≃ₗᵢ[ℝ] E₂`. -/
theorem isUnitary_iff_exists_linearIsometryEquiv (T : E₁ →L[ℝ] E₂) :
    IsUnitary T ↔ ∃ U : E₁ ≃ₗᵢ[ℝ] E₂, (U : E₁ →L[ℝ] E₂) = T := by
  constructor
  · rintro ⟨hsurj, hiso⟩
    let J : E₁ →ₗᵢ[ℝ] E₂ := ⟨T.toLinearMap, hiso⟩
    let U : E₁ ≃ₗᵢ[ℝ] E₂ := LinearIsometryEquiv.ofSurjective J hsurj
    exact ⟨U, ContinuousLinearMap.ext fun _ ↦ rfl⟩
  · rintro ⟨U, rfl⟩
    exact isUnitary_of_linearIsometryEquiv U

end Unitary

/-! ### Graphon $L^1$-norm and $\{0, 1\}$-valued graphons -/

section L1AndZeroOne

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The $L^1$-norm $\|W\|_1 = \int_{\Omega \times \Omega} |W(x, y)|\,d(\mu \otimes \mu)(x, y)$
of a graphon `W`. -/
def graphonL1Norm (W : Graphon Ω μ) : ℝ :=
  ∫ p : Ω × Ω, |W p.1 p.2| ∂(μ.prod μ)

/-- Definitional unfolding of `Papers.«arxiv-2411.13229».graphonL1Norm`. -/
theorem graphonL1Norm_def (W : Graphon Ω μ) :
    graphonL1Norm W = ∫ p : Ω × Ω, |W p.1 p.2| ∂(μ.prod μ) := by
  rw [graphonL1Norm]

/-- Since graphons are nonnegative, $\|W\|_1 = \int_{\Omega \times \Omega} W\,d(\mu \otimes \mu)$.
-/
theorem graphonL1Norm_eq_integral (W : Graphon Ω μ) :
    graphonL1Norm W = ∫ p : Ω × Ω, W p.1 p.2 ∂(μ.prod μ) := by
  rw [graphonL1Norm_def]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  exact abs_of_nonneg (W.nonneg p.1 p.2)

/-- The $L^1$-norm of a graphon equals its edge homomorphism density $t(K_2, W)$. -/
theorem graphonL1Norm_eq_homDensity_top_fin_two (W : Graphon Ω μ) :
    graphonL1Norm W = homDensity (⊤ : SimpleGraph (Fin 2)) W := by
  rw [graphonL1Norm_eq_integral, homDensity_top_fin_two]

/-- Every graphon has nonnegative $L^1$-norm. -/
theorem graphonL1Norm_nonneg (W : Graphon Ω μ) : 0 ≤ graphonL1Norm W := by
  rw [graphonL1Norm_def]
  exact integral_nonneg fun p ↦ abs_nonneg (W p.1 p.2)

/-- Every graphon has $L^1$-norm at most $1$. -/
theorem graphonL1Norm_le_one (W : Graphon Ω μ) : graphonL1Norm W ≤ 1 := by
  rw [graphonL1Norm_eq_integral]
  refine (integral_mono (integrable_edge_integrand W) (integrable_const (1 : ℝ))
    fun p ↦ W.le_one p.1 p.2).trans_eq ?_
  simp

/-- Cross-carrier continuity of graphon $L^1$-norms with respect to the cut distance:
$|\|U\|_1 - \|W\|_1| \le \delta_\square(U, W)$. -/
theorem abs_graphonL1Norm_sub_le_cutDist
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
    |graphonL1Norm U - graphonL1Norm W| ≤ cutDist U W := by
  rw [graphonL1Norm_eq_homDensity_top_fin_two, graphonL1Norm_eq_homDensity_top_fin_two]
  have hcard : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  have h := abs_homDensity_sub_le_cutDist (⊤ : SimpleGraph (Fin 2)) U W
  simpa only [hcard, Nat.cast_one, one_mul] using h

/-- A graphon $W$ is **$\{0, 1\}$-valued** if $W(x, y) \in \{0, 1\}$ for all $x, y$. -/
def IsZeroOneValued (W : Graphon Ω μ) : Prop :=
  ∀ x y : Ω, W x y = 0 ∨ W x y = 1

/-- Definitional unfolding of `Papers.«arxiv-2411.13229».IsZeroOneValued`. -/
theorem isZeroOneValued_def (W : Graphon Ω μ) :
    IsZeroOneValued W ↔ ∀ x y : Ω, W x y = 0 ∨ W x y = 1 := by
  rw [IsZeroOneValued]

@[simp]
theorem isZeroOneValued_iff (W : Graphon Ω μ) :
    IsZeroOneValued W ↔ ∀ x y : Ω, W x y = 0 ∨ W x y = 1 :=
  Iff.rfl

/-- Every finite-graph graphon $W_G$ is $\{0, 1\}$-valued. -/
theorem isZeroOneValued_finiteGraphGraphon {m : ℕ} (G : SimpleGraph (Fin m)) :
    IsZeroOneValued (finiteGraphGraphon G) := by
  intro x y
  rw [finiteGraphGraphon_apply]
  split_ifs <;> simp

/-- Any graphon that takes values in $\{0, 1\}$ almost everywhere satisfies $\|W\|_2^2 = \|W\|_1$.
-/
theorem l2sq_eq_graphonL1Norm_of_ae_zero_one (W : Graphon Ω μ)
    (h01 : ∀ᵐ p : Ω × Ω ∂(μ.prod μ), W p.1 p.2 = 0 ∨ W p.1 p.2 = 1) :
    l2sq μ W.toSymmKernel = graphonL1Norm W := by
  rw [l2sq_def, graphonL1Norm_eq_integral]
  refine integral_congr_ae (h01.mono fun p hp ↦ ?_)
  dsimp only [Graphon.coe_toSymmKernel]
  rcases hp with h0 | h1
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- Every $\{0, 1\}$-valued graphon satisfies $\|W\|_2^2 = \|W\|_1$. -/
theorem IsZeroOneValued.l2sq_eq_graphonL1Norm {W : Graphon Ω μ} (hW : IsZeroOneValued W) :
    l2sq μ W.toSymmKernel = graphonL1Norm W :=
  l2sq_eq_graphonL1Norm_of_ae_zero_one W (ae_of_all _ fun p ↦ hW p.1 p.2)

end L1AndZeroOne

/-! ### Convergence of graph sequences in cut distance -/

section GraphSequenceConvergence

/-- A sequence of finite simple graphs $(G_n)_n$ converges to a graphon $W$ if
$\delta_\square(W_{G_n}, W) \to 0$ and $v(G_n) \to \infty$. -/
def TendstoGraphSequence {v : ℕ → ℕ} (G : ∀ n : ℕ, SimpleGraph (Fin (v n)))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : Graphon Ω μ) : Prop :=
  Tendsto (fun n ↦ cutDist (finiteGraphGraphon (G n)) W) atTop (𝓝 0) ∧
    Tendsto v atTop atTop

/-- Definitional unfolding of `Papers.«arxiv-2411.13229».TendstoGraphSequence`. -/
theorem tendstoGraphSequence_def {v : ℕ → ℕ} (G : ∀ n : ℕ, SimpleGraph (Fin (v n)))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : Graphon Ω μ) :
    TendstoGraphSequence G W ↔
      Tendsto (fun n ↦ cutDist (finiteGraphGraphon (G n)) W) atTop (𝓝 0) ∧
        Tendsto v atTop atTop := by
  rw [TendstoGraphSequence]

@[simp]
theorem tendstoGraphSequence_iff {v : ℕ → ℕ} (G : ∀ n : ℕ, SimpleGraph (Fin (v n)))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : Graphon Ω μ) :
    TendstoGraphSequence G W ↔
      Tendsto (fun n ↦ cutDist (finiteGraphGraphon (G n)) W) atTop (𝓝 0) ∧
        Tendsto v atTop atTop :=
  Iff.rfl

end GraphSequenceConvergence

end Papers.arxiv_2411_13229
