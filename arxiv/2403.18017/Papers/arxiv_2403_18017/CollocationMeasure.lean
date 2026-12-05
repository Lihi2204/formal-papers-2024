module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Cavoretto, F. Dell'Accio, A. De Rossi,
   A. Sommariva, M. Vianello, "Nonsingularity of unsymmetric Kansa matrices: random collocation
   by MultiQuadrics and Inverse MultiQuadrics", arXiv:2403.18017 (v1),
   https://arxiv.org/abs/2403.18017. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.ZeroSet
public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

/-!
# Collocation Probability Measures, Product Disintegration, and 3D Unit-Ball Model

This module formalizes under standard Lean axioms the probability-density, product-measure,
analytic zero-set, and concrete three-dimensional model infrastructure for random interior Kansa
collocation on Euclidean domains $\Omega \subseteq \mathbb{R}^d$:

1. **Probability densities in $L^1_+(\Omega)$ and induced collocation laws**: the predicate
   `IsProbabilityDensityOn Ω σ` requiring integrability on $\Omega$, almost-everywhere
   nonnegativity on $\Omega$, and unit integral $\int_\Omega \sigma = 1$, together with the
   restricted density measure `densityMeasure Ω σ`, its probability-measure instance, absolute
   continuity with respect to Lebesgue volume, almost-sure interior support, positive domain
   measure, positive ambient dimension from boundary collocation nodes, atomlessness in positive
   dimension, and Mityagin's real-analytic zero-set bridge for `densityMeasure Ω σ`.
2. **Product-measure disintegration on finite tuples and i.i.d. prefix pushforwards**:
   measure-preserving equivalences and projections for `Fin.snoc` and `Fin.init` between
   `(Fin n → E) × E`, `Fin (n + 1) → E`, and `Fin n → E`, Tonelli/Fubini almost-everywhere
   induction along `Fin.snoc`, measurability-free almost-everywhere pullback along `Fin.init`, and
   pushforward identification of finite prefixes `ω ↦ (i : Fin n) ↦ P i ω` of an
   `ProbabilityTheory.IsIIDSample` sequence with `Measure.pi (fun _ : Fin n ↦ ν)`.
3. **Concrete three-dimensional open unit-ball collocation model**: simultaneous realization of all
   standing domain, boundary-node, probability-density, and i.i.d. sampling hypotheses on the open
   unit ball $B(0, 1) \subset \mathbb{R}^3$ with uniform interior density, antipodal boundary nodes
   $\pm e_1 \in \partial B(0, 1)$, and infinite-product sample law.

## Main declarations

* `Papers.arxiv_2403_18017.IsProbabilityDensityOn`,
  `Papers.arxiv_2403_18017.isProbabilityDensityOn_def`,
  `Papers.arxiv_2403_18017.isProbabilityDensityOn_iff`
* `Papers.arxiv_2403_18017.densityMeasure`,
  `Papers.arxiv_2403_18017.densityMeasure_def`,
  `Papers.arxiv_2403_18017.isProbabilityMeasure_densityMeasure`,
  `Papers.arxiv_2403_18017.densityMeasure_absolutelyContinuous`,
  `Papers.arxiv_2403_18017.densityMeasure_compl_eq_zero`,
  `Papers.arxiv_2403_18017.ae_mem_of_densityMeasure`,
  `Papers.arxiv_2403_18017.volume_pos_of_isProbabilityDensityOn`,
  `Papers.arxiv_2403_18017.nonempty_of_isProbabilityDensityOn`
* `Papers.arxiv_2403_18017.pos_dim_of_mem_frontier`,
  `Papers.arxiv_2403_18017.pos_dim_of_exists_mem_frontier`,
  `Papers.arxiv_2403_18017.pos_dim_of_frontier_nodes`,
  `Papers.arxiv_2403_18017.volume_singleton_eq_zero_of_pos_dim`,
  `Papers.arxiv_2403_18017.densityMeasure_singleton_eq_zero`,
  `Papers.arxiv_2403_18017.densityMeasure_setOf_eq_zero_of_analyticOnNhd`,
  `Papers.arxiv_2403_18017.ae_ne_zero_of_densityMeasure_of_analyticOnNhd`
* `Papers.arxiv_2403_18017.finSnocMeasurableEquiv`,
  `Papers.arxiv_2403_18017.measurePreserving_finSnoc`,
  `Papers.arxiv_2403_18017.measurePreserving_finInit`,
  `Papers.arxiv_2403_18017.ae_pi_fin_succ_mem_iff_snoc`,
  `Papers.arxiv_2403_18017.ae_pi_fin_succ_of_snoc`,
  `Papers.arxiv_2403_18017.ae_pi_fin_init`,
  `Papers.arxiv_2403_18017.IsIIDSample.map_fin_prefix_eq_pi`,
  `Papers.arxiv_2403_18017.IsIIDSample.ae_fin_prefix`,
  `Papers.arxiv_2403_18017.IsIIDSample.ae_fin_prefix_mem`
* `Papers.arxiv_2403_18017.unitBall3D`,
  `Papers.arxiv_2403_18017.uniformBall3DDensity`,
  `Papers.arxiv_2403_18017.antipodalBall3DBoundary`,
  `Papers.arxiv_2403_18017.uniformBall3DSampleMeasure`,
  `Papers.arxiv_2403_18017.isOpen_unitBall3D`,
  `Papers.arxiv_2403_18017.isConnected_unitBall3D`,
  `Papers.arxiv_2403_18017.isBounded_unitBall3D`,
  `Papers.arxiv_2403_18017.uniformBall3DDensity_pos`,
  `Papers.arxiv_2403_18017.isProbabilityDensityOn_uniformBall3DDensity`,
  `Papers.arxiv_2403_18017.antipodalBall3DBoundary_mem_frontier`,
  `Papers.arxiv_2403_18017.injective_antipodalBall3DBoundary`,
  `Papers.arxiv_2403_18017.isIIDSample_uniformBall3DSampleMeasure`

## Source correspondence

Corresponds to Section 2 of `arXiv:2403.18017v1`:
* Theorem 1 hypotheses and uniform-distribution discussion (lines 189--196): probability densities
  $\sigma \in L^1_+(\Omega)$, i.i.d. random interior collocation sequences in $\Omega$, distinct
  boundary collocation points on $\partial\Omega$, and the concrete uniform-density ball model.
* Proof of Theorem 1 probabilistic and real-analytic steps (lines 246--249, 263--265, 302--315):
  positivity of $\mathrm{meas}(\Omega)$, almost-sure distinctness of $P_n$ from prior interior and
  boundary nodes, nullity of real-analytic zero sets under `densityMeasure Ω σ` via Mityagin's
  theorem, and inductive disintegration along $(P_1, \dots, P_n, P_{n+1})$.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2403_18017

/-! ### 1. Probability Densities in $L^1_+(\Omega)$ and Associated Collocation Measure -/

/-- A function $\sigma : \mathbb{R}^d \to \mathbb{R}$ is a **probability density on**
$\Omega \subseteq \mathbb{R}^d$ (written $\sigma \in L^1_+(\Omega)$ with unit normalization) if
$\sigma$ is Lebesgue integrable on $\Omega$, almost everywhere nonnegative on $\Omega$ with respect
to restricted Lebesgue volume, and satisfies $\int_\Omega \sigma(x)\,\mathrm{d}x = 1$. -/
def IsProbabilityDensityOn {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IntegrableOn σ Ω volume ∧ (0 ≤ᵐ[volume.restrict Ω] σ) ∧ ∫ x in Ω, σ x = 1

/-- Definitional unfolding of `IsProbabilityDensityOn`. -/
theorem isProbabilityDensityOn_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsProbabilityDensityOn Ω σ =
      (IntegrableOn σ Ω volume ∧ (0 ≤ᵐ[volume.restrict Ω] σ) ∧ ∫ x in Ω, σ x = 1) := by
  rfl

/-- Logical equivalence characterizing `IsProbabilityDensityOn`. -/
@[simp, grind =]
theorem isProbabilityDensityOn_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsProbabilityDensityOn Ω σ ↔
      IntegrableOn σ Ω volume ∧ (0 ≤ᵐ[volume.restrict Ω] σ) ∧ ∫ x in Ω, σ x = 1 := by
  rfl

/-- Lebesgue integrability projection from `IsProbabilityDensityOn`. -/
theorem IsProbabilityDensityOn.integrableOn {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ) :
    IntegrableOn σ Ω volume :=
  hσ.1

/-- Restricted almost-everywhere nonnegativity projection from `IsProbabilityDensityOn`. -/
theorem IsProbabilityDensityOn.ae_nonneg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ) :
    0 ≤ᵐ[volume.restrict Ω] σ :=
  hσ.2.1

/-- Unit set-integral normalization $\int_\Omega \sigma = 1$ from `IsProbabilityDensityOn`. -/
theorem IsProbabilityDensityOn.setIntegral_eq_one {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ) :
    ∫ x in Ω, σ x = 1 :=
  hσ.2.2

/-- Measure on $\mathbb{R}^d$ supported on $\Omega$ with density $\sigma$, defined as
`(volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x))`. -/
noncomputable def densityMeasure {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x))

/-- Definitional unfolding of `densityMeasure`. -/
theorem densityMeasure_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityMeasure Ω σ = (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (σ x)) := by
  rfl

/-- Evaluation of `densityMeasure Ω σ` on a measurable set `s`. -/
@[simp, grind =]
theorem densityMeasure_apply {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : MeasurableSet s) :
    densityMeasure Ω σ s = ∫⁻ x in s, ENNReal.ofReal (σ x) ∂volume.restrict Ω := by
  exact withDensity_apply _ hs

/-- If `IsProbabilityDensityOn Ω σ`, then `densityMeasure Ω σ` is a probability measure on
$\mathbb{R}^d$. -/
theorem isProbabilityMeasure_densityMeasure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ) :
    IsProbabilityMeasure (densityMeasure Ω σ) := by
  refine ⟨?_⟩
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hσ.integrableOn hσ.ae_nonneg, hσ.setIntegral_eq_one,
    ENNReal.ofReal_one]

/-- `densityMeasure Ω σ` is absolutely continuous with respect to `volume.restrict Ω`. -/
theorem densityMeasure_absolutelyContinuous_restrict {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityMeasure Ω σ ≪ volume.restrict Ω :=
  withDensity_absolutelyContinuous (volume.restrict Ω) _

/-- `densityMeasure Ω σ` is absolutely continuous with respect to Lebesgue `volume` on
$\mathbb{R}^d$. -/
theorem densityMeasure_absolutelyContinuous {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityMeasure Ω σ ≪ volume :=
  (densityMeasure_absolutelyContinuous_restrict Ω σ).trans
    Measure.restrict_le_self.absolutelyContinuous

/-- For any measurable set $\Omega \subseteq \mathbb{R}^d$, `densityMeasure Ω σ` assigns zero mass
to the complement $\Omega^c$. -/
theorem densityMeasure_compl_eq_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) (hΩ : MeasurableSet Ω) :
    densityMeasure Ω σ Ωᶜ = 0 := by
  apply densityMeasure_absolutelyContinuous_restrict Ω σ
  rw [Measure.restrict_apply hΩ.compl, compl_inter_self, measure_empty]

/-- For any open set $\Omega \subseteq \mathbb{R}^d$, `densityMeasure Ω σ` assigns zero mass to
$\Omega^c$. -/
theorem densityMeasure_compl_eq_zero_of_isOpen {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (σ : EuclideanSpace ℝ (Fin d) → ℝ) (hΩ : IsOpen Ω) :
    densityMeasure Ω σ Ωᶜ = 0 :=
  densityMeasure_compl_eq_zero σ hΩ.measurableSet

/-- Under `MeasurableSet Ω`, almost every point drawn from `densityMeasure Ω σ` belongs to
$\Omega$. -/
theorem ae_mem_of_densityMeasure_of_measurableSet {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : MeasurableSet Ω) :
    ∀ᵐ x ∂densityMeasure Ω σ, x ∈ Ω := by
  rw [ae_iff]
  change densityMeasure Ω σ Ωᶜ = 0
  exact densityMeasure_compl_eq_zero σ hΩ

/-- Under `IsOpen Ω`, almost every point drawn from `densityMeasure Ω σ` belongs to $\Omega$. -/
theorem ae_mem_of_densityMeasure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : IsOpen Ω) :
    ∀ᵐ x ∂densityMeasure Ω σ, x ∈ Ω :=
  ae_mem_of_densityMeasure_of_measurableSet hΩ.measurableSet

/-- Any domain $\Omega \subseteq \mathbb{R}^d$ admitting a probability density
`IsProbabilityDensityOn Ω σ` has strictly positive Lebesgue measure `0 < volume Ω`. -/
theorem volume_pos_of_isProbabilityDensityOn {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ) :
    0 < volume Ω := by
  by_contra! hle
  have hzero : volume Ω = 0 := nonpos_iff_eq_zero.mp hle
  have hrest : volume.restrict Ω = 0 := Measure.restrict_eq_zero.mpr hzero
  have hint := hσ.setIntegral_eq_one
  rw [hrest, integral_zero_measure] at hint
  exact zero_ne_one hint

/-- Any domain $\Omega \subseteq \mathbb{R}^d$ admitting a probability density
`IsProbabilityDensityOn Ω σ` is nonempty. -/
theorem nonempty_of_isProbabilityDensityOn {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hσ : IsProbabilityDensityOn Ω σ) :
    Ω.Nonempty :=
  nonempty_of_measure_ne_zero (volume_pos_of_isProbabilityDensityOn hσ).ne'

/-- If a set $\Omega \subseteq \mathbb{R}^d$ has a boundary point $Q \in \partial\Omega$, then the
ambient dimension satisfies $0 < d$ (since in dimension $d = 0$ the space is a subsingleton and
every subset has empty topological frontier). -/
theorem pos_dim_of_mem_frontier {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d)} (hQ : Q ∈ frontier Ω) :
    0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases Ω.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp at hQ
    · have huniv : Ω = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x ▸ hx
      simp [huniv] at hQ
  · exact hd

/-- Existential form of `pos_dim_of_mem_frontier`: if $\exists Q, Q \in \partial\Omega$, then
$0 < d$. -/
theorem pos_dim_of_exists_mem_frontier {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (h : ∃ Q, Q ∈ frontier Ω) :
    0 < d := by
  obtain ⟨Q, hQ⟩ := h
  exact pos_dim_of_mem_frontier hQ

/-- If $1 \le m$ and $Q : \mathrm{Fin}\,m \to \mathbb{R}^d$ is a family of boundary nodes in
$\partial\Omega$, then $0 < d$. -/
theorem pos_dim_of_frontier_nodes {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Q : Fin m → EuclideanSpace ℝ (Fin d)} (hm : 1 ≤ m)
    (hQ : ∀ h : Fin m, Q h ∈ frontier Ω) :
    0 < d :=
  pos_dim_of_mem_frontier (hQ ⟨0, hm⟩)

/-- In positive dimension $0 < d$, every singleton $\{x\} \subset \mathbb{R}^d$ has Lebesgue
measure zero. -/
theorem volume_singleton_eq_zero_of_pos_dim {d : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {x} = 0 := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hne : (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    intro h0
    have h10 : (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i₀ = 0 := by
      rw [h0]
      rfl
    simp [i₀] at h10
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := ⟨⟨EuclideanSpace.single i₀ 1, 0, hne⟩⟩
  exact measure_singleton x

/-- In positive dimension $0 < d$, `densityMeasure Ω σ` assigns zero mass to every singleton
$\{x\} \subset \mathbb{R}^d$. -/
theorem densityMeasure_singleton_eq_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    densityMeasure Ω σ {x} = 0 :=
  densityMeasure_absolutelyContinuous Ω σ (volume_singleton_eq_zero_of_pos_dim hd x)

/-- In positive dimension $0 < d$, a random point drawn from `densityMeasure Ω σ` is almost surely
distinct from any prescribed point $x \in \mathbb{R}^d$. -/
theorem ae_ne_of_densityMeasure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ y ∂densityMeasure Ω σ, y ≠ x := by
  rw [ae_iff]
  have hset : {y : EuclideanSpace ℝ (Fin d) | ¬ y ≠ x} = {x} := by
    ext y
    simp
  rw [hset]
  exact densityMeasure_singleton_eq_zero hd x

/-- In positive dimension $0 < d$, a random point drawn from `densityMeasure Ω σ` is almost surely
distinct from every node of any finite tuple $A : \mathrm{Fin}\,k \to \mathbb{R}^d$. -/
theorem ae_densityMeasure_ne_fin {d k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hd : 0 < d)
    (A : Fin k → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ y ∂densityMeasure Ω σ, ∀ i : Fin k, y ≠ A i :=
  ae_all_iff.mpr fun i ↦ ae_ne_of_densityMeasure hd (A i)

/-- **Mityagin zero-set theorem for `densityMeasure` (preconnected form)**: if
$\Omega \subseteq \mathbb{R}^d$ is preconnected, $\delta : \mathbb{R}^d \to \mathbb{R}$ is
real-analytic on a neighborhood of every point of $\Omega$, and $\delta$ does not vanish identically
on $\Omega$, then its zero locus $\{x \in \Omega \mid \delta(x) = 0\}$ has
`densityMeasure Ω σ`-measure zero, and almost every point of `densityMeasure Ω σ` that lies in
$\Omega$ satisfies $\delta(x) \ne 0$. -/
theorem densityMeasure_setOf_eq_zero_of_analyticOnNhd_preconnected {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    {δ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ_conn : IsPreconnected Ω)
    (hδ : AnalyticOnNhd ℝ δ Ω) (hne : ∃ x ∈ Ω, δ x ≠ 0) :
    densityMeasure Ω σ {x ∈ Ω | δ x = 0} = 0 ∧
      (∀ᵐ x ∂densityMeasure Ω σ, x ∈ Ω → δ x ≠ 0) := by
  have hvol_zero : (volume : Measure (EuclideanSpace ℝ (Fin d))) {x ∈ Ω | δ x = 0} = 0 :=
    hδ.measure_setOf_eq_zero hΩ_conn hne
  have hdens_zero : densityMeasure Ω σ {x ∈ Ω | δ x = 0} = 0 :=
    densityMeasure_absolutelyContinuous Ω σ hvol_zero
  refine ⟨hdens_zero, ae_iff.mpr ?_⟩
  have hset : {x : EuclideanSpace ℝ (Fin d) | ¬ (x ∈ Ω → δ x ≠ 0)} = {x ∈ Ω | δ x = 0} := by
    ext x
    simp
  rw [hset]
  exact hdens_zero

/-- **Mityagin zero-set theorem for `densityMeasure` on open connected domains**: if
$\Omega \subseteq \mathbb{R}^d$ is open and connected, $\delta : \mathbb{R}^d \to \mathbb{R}$ is
real-analytic on a neighborhood of every point of $\Omega$, and $\delta$ does not vanish identically
on $\Omega$, then `densityMeasure Ω σ {x ∈ Ω | δ x = 0} = 0`, almost every point of
`densityMeasure Ω σ` belongs to $\Omega$ and satisfies $\delta(x) \ne 0$, and in particular
`∀ᵐ x ∂densityMeasure Ω σ, x ∈ Ω → δ x ≠ 0`. -/
theorem densityMeasure_setOf_eq_zero_of_analyticOnNhd {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (σ : EuclideanSpace ℝ (Fin d) → ℝ)
    {δ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hδ : AnalyticOnNhd ℝ δ Ω) (hne : ∃ x ∈ Ω, δ x ≠ 0) :
    densityMeasure Ω σ {x ∈ Ω | δ x = 0} = 0 ∧
      (∀ᵐ x ∂densityMeasure Ω σ, x ∈ Ω → δ x ≠ 0) ∧
      (∀ᵐ x ∂densityMeasure Ω σ, δ x ≠ 0) := by
  have hm := densityMeasure_setOf_eq_zero_of_analyticOnNhd_preconnected σ
    hΩ_conn.isPreconnected hδ hne
  refine ⟨hm.1, hm.2, ?_⟩
  filter_upwards [ae_mem_of_densityMeasure hΩ_open, hm.2] with x hxΩ hδx
  exact hδx hxΩ

/-- On an open connected domain $\Omega \subseteq \mathbb{R}^d$, any real-analytic function
$\delta : \mathbb{R}^d \to \mathbb{R}$ on $\Omega$ that does not vanish identically on $\Omega$ is
almost everywhere nonzero with respect to `densityMeasure Ω σ`. -/
theorem ae_ne_zero_of_densityMeasure_of_analyticOnNhd {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {σ : EuclideanSpace ℝ (Fin d) → ℝ}
    {δ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hδ : AnalyticOnNhd ℝ δ Ω) (hne : ∃ x ∈ Ω, δ x ≠ 0) :
    ∀ᵐ x ∂densityMeasure Ω σ, δ x ≠ 0 :=
  (densityMeasure_setOf_eq_zero_of_analyticOnNhd σ hΩ_open hΩ_conn hδ hne).2.2

/-! ### 2. Product-Measure Disintegration and `IsIIDSample` Prefix Pushforwards -/

/-- Measurable equivalence `(Fin n → E) × E ≃ᵐ (Fin (n + 1) → E)` appending a final coordinate via
`Fin.snoc`, with inverse splitting off the initial $n$-tuple `Fin.init` and final coordinate
`f (Fin.last n)`. -/
def finSnocMeasurableEquiv (n : ℕ) (E : Type*) [MeasurableSpace E] :
    ((Fin n → E) × E) ≃ᵐ (Fin (n + 1) → E) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := by simp
  right_inv f := by simp
  measurable_toFun := by
    change Measurable fun p : (Fin n → E) × E ↦ Fin.snoc (α := fun _ ↦ E) p.1 p.2
    refine measurable_pi_iff.mpr fun i ↦ ?_
    refine Fin.lastCases ?_ ?_ i
    · simpa only [Fin.snoc_last] using measurable_snd
    · intro j
      simpa only [Fin.snoc_castSucc, Function.comp_def] using
        (measurable_pi_apply j).comp measurable_fst
  measurable_invFun := by
    change Measurable fun f : Fin (n + 1) → E ↦ (Fin.init f, f (Fin.last n))
    exact (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc).prodMk
      (measurable_pi_apply (Fin.last n))

/-- Forward evaluation of `finSnocMeasurableEquiv`. -/
@[simp, grind =]
theorem finSnocMeasurableEquiv_apply {n : ℕ} {E : Type*} [MeasurableSpace E]
    (p : (Fin n → E) × E) :
    finSnocMeasurableEquiv n E p = Fin.snoc p.1 p.2 := by
  rfl

/-- Inverse evaluation of `finSnocMeasurableEquiv`. -/
@[simp, grind =]
theorem finSnocMeasurableEquiv_symm_apply {n : ℕ} {E : Type*} [MeasurableSpace E]
    (f : Fin (n + 1) → E) :
    (finSnocMeasurableEquiv n E).symm f = (Fin.init f, f (Fin.last n)) := by
  rfl

/-- Splitting `f : Fin (n + 1) → E` into `(Fin.init f, f (Fin.last n))` preserves product measures
from `Measure.pi (fun _ : Fin (n + 1) ↦ ν)` to `(Measure.pi (fun _ : Fin n ↦ ν)).prod ν`. -/
theorem measurePreserving_finSnoc_symm {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [SigmaFinite ν] (n : ℕ) :
    MeasurePreserving (finSnocMeasurableEquiv n E).symm
      (Measure.pi fun _ : Fin (n + 1) ↦ ν)
      ((Measure.pi fun _ : Fin n ↦ ν).prod ν) := by
  have hpi := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) (Fin.last n)
  have hcomp := Measure.measurePreserving_swap.comp hpi
  have heq : ⇑(finSnocMeasurableEquiv n E).symm =
      Prod.swap ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) (Fin.last n)) := by
    ext f : 1
    refine Prod.ext ?_ rfl
    ext j
    simp [Fin.init_def]
  rw [heq]
  exact hcomp

/-- Appending a final coordinate `(p, x) ↦ Fin.snoc p x` via `finSnocMeasurableEquiv` is
measure-preserving from `(Measure.pi (fun _ : Fin n ↦ ν)).prod ν` to
`Measure.pi (fun _ : Fin (n + 1) ↦ ν)`. -/
theorem measurePreserving_finSnoc {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [SigmaFinite ν] (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → E) × E ↦ Fin.snoc p.1 p.2)
      ((Measure.pi fun _ : Fin n ↦ ν).prod ν)
      (Measure.pi fun _ : Fin (n + 1) ↦ ν) := by
  have hmp := (measurePreserving_finSnoc_symm ν n).symm (finSnocMeasurableEquiv n E).symm
  have heq : ⇑(finSnocMeasurableEquiv n E) =
      fun p : (Fin n → E) × E ↦ Fin.snoc p.1 p.2 :=
    funext finSnocMeasurableEquiv_apply
  simpa only [MeasurableEquiv.symm_symm, heq] using hmp

/-- Forgetting the final coordinate via `Fin.init : (Fin (n + 1) → E) → (Fin n → E)` is
measure-preserving between product probability measures `Measure.pi (fun _ : Fin (n + 1) ↦ ν)` and
`Measure.pi (fun _ : Fin n ↦ ν)`. -/
theorem measurePreserving_finInit {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (Fin.init : (Fin (n + 1) → E) → (Fin n → E))
      (Measure.pi fun _ : Fin (n + 1) ↦ ν)
      (Measure.pi fun _ : Fin n ↦ ν) := by
  have hcomp := (measurePreserving_fst (μ := Measure.pi fun _ : Fin n ↦ ν) (ν := ν)).comp
    (measurePreserving_finSnoc_symm ν n)
  simpa only [Function.comp_def, finSnocMeasurableEquiv_symm_apply] using hcomp

/-- Fubini/Tonelli almost-everywhere characterization on `Measure.pi (fun _ : Fin (n + 1) ↦ ν)`
along `Fin.snoc` for any measurable set `S : Set (Fin (n + 1) → E)`. -/
theorem ae_pi_fin_succ_mem_iff_snoc {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [SigmaFinite ν] {n : ℕ} {S : Set (Fin (n + 1) → E)} (hS : MeasurableSet S) :
    (∀ᵐ P ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν), P ∈ S) ↔
      ∀ᵐ P_int ∂Measure.pi (fun _ : Fin n ↦ ν), ∀ᵐ x ∂ν, Fin.snoc P_int x ∈ S := by
  let e := finSnocMeasurableEquiv n E
  have hmp := measurePreserving_finSnoc ν n
  have hpre_meas : MeasurableSet (e ⁻¹' S) := hS.preimage e.measurable
  have hae_eq :
      (∀ᵐ P ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν), P ∈ S) ↔
        ∀ᵐ p ∂(Measure.pi (fun _ : Fin n ↦ ν)).prod ν, p ∈ e ⁻¹' S := by
    rw [ae_iff, ae_iff]
    have hcompl : {p : (Fin n → E) × E | p ∉ e ⁻¹' S} = e ⁻¹' {P : Fin (n + 1) → E | P ∉ S} :=
      rfl
    have hmeas_compl : NullMeasurableSet {P : Fin (n + 1) → E | P ∉ S}
        (Measure.pi fun _ : Fin (n + 1) ↦ ν) :=
      hS.compl.nullMeasurableSet
    have heq : ⇑e = fun p : (Fin n → E) × E ↦ Fin.snoc p.1 p.2 :=
      funext finSnocMeasurableEquiv_apply
    rw [hcompl, heq, hmp.measure_preimage hmeas_compl]
  rw [hae_eq, Measure.ae_prod_mem_iff_ae_ae_mem hpre_meas]
  simp only [Set.mem_preimage, e, finSnocMeasurableEquiv_apply]

/-- Inductive Fubini step for `Measure.pi (fun _ : Fin (n + 1) ↦ ν)`: if `S` is measurable and for
almost every initial $n$-tuple `P_int`, `Fin.snoc P_int x ∈ S` holds for `ν`-almost every `x`, then
`P ∈ S` holds for almost every `(n + 1)`-tuple `P`. -/
theorem ae_pi_fin_succ_of_snoc {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [SigmaFinite ν] {n : ℕ} {S : Set (Fin (n + 1) → E)} (hS : MeasurableSet S)
    (h : ∀ᵐ P_int ∂Measure.pi (fun _ : Fin n ↦ ν), ∀ᵐ x ∂ν, Fin.snoc P_int x ∈ S) :
    ∀ᵐ P ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν), P ∈ S :=
  (ae_pi_fin_succ_mem_iff_snoc ν hS).mpr h

/-- Predicate form of `ae_pi_fin_succ_of_snoc` when `{P | p P}` is measurable. -/
theorem ae_pi_fin_succ_of_snoc_pred {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [SigmaFinite ν] {n : ℕ} {p : (Fin (n + 1) → E) → Prop} (hp : MeasurableSet {P | p P})
    (h : ∀ᵐ P_int ∂Measure.pi (fun _ : Fin n ↦ ν), ∀ᵐ x ∂ν, p (Fin.snoc P_int x)) :
    ∀ᵐ P ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν), p P :=
  ae_pi_fin_succ_of_snoc ν hp h

/-- Measurability-free almost-everywhere pullback along `Fin.init`: if `q` holds almost everywhere
under `Measure.pi (fun _ : Fin n ↦ ν)` for a probability measure `ν`, then `q (Fin.init P)` holds
almost everywhere under `Measure.pi (fun _ : Fin (n + 1) ↦ ν)`. -/
theorem ae_pi_fin_init {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] {n : ℕ} {q : (Fin n → E) → Prop}
    (hq : ∀ᵐ P ∂Measure.pi (fun _ : Fin n ↦ ν), q P) :
    ∀ᵐ P ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν), q (Fin.init P) :=
  (measurePreserving_finInit ν n).quasiMeasurePreserving.ae hq

/-- Under `Measure.pi (fun _ : Fin (n + 1) ↦ densityMeasure Ω σ)` in positive dimension $0 < d$ on
an open domain $\Omega$ with probability density $\sigma$, almost every $(n + 1)$-tuple $P$ has
$P(\mathrm{last}\,n) \in \Omega$, $P(\mathrm{last}\,n) \ne P(j.\mathrm{castSucc})$ for all
$j : \mathrm{Fin}\,n$, and $P(\mathrm{last}\,n) \ne Q(h)$ for any boundary tuple
$Q : \mathrm{Fin}\,m \to \mathbb{R}^d$. -/
theorem ae_pi_last_mem_and_ne_nodes {d n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : IsOpen Ω) (hσ : IsProbabilityDensityOn Ω σ)
    (hd : 0 < d) (Q : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ P ∂Measure.pi (fun _ : Fin (n + 1) ↦ densityMeasure Ω σ),
      P (Fin.last n) ∈ Ω ∧
        (∀ j : Fin n, P (Fin.last n) ≠ P j.castSucc) ∧
        (∀ h : Fin m, P (Fin.last n) ≠ Q h) := by
  have : IsProbabilityMeasure (densityMeasure Ω σ) := isProbabilityMeasure_densityMeasure hσ
  let E := EuclideanSpace ℝ (Fin d)
  have hproj : ∀ i : Fin (n + 1), Continuous (fun P : Fin (n + 1) → E ↦ P i) := continuous_apply
  have hopen : IsOpen {P : Fin (n + 1) → E | P (Fin.last n) ∈ Ω ∧
      (∀ j : Fin n, P (Fin.last n) ≠ P j.castSucc) ∧
      (∀ h : Fin m, P (Fin.last n) ≠ Q h)} := by
    have h1 : IsOpen {P : Fin (n + 1) → E | P (Fin.last n) ∈ Ω} :=
      hΩ.preimage (hproj (Fin.last n))
    have h2 : IsOpen {P : Fin (n + 1) → E | ∀ j : Fin n, P (Fin.last n) ≠ P j.castSucc} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j ↦
        isOpen_ne_fun (hproj (Fin.last n)) (hproj j.castSucc)
    have h3 : IsOpen {P : Fin (n + 1) → E | ∀ h : Fin m, P (Fin.last n) ≠ Q h} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun h ↦
        isOpen_ne_fun (hproj (Fin.last n)) continuous_const
    exact h1.inter (h2.inter h3)
  refine ae_pi_fin_succ_of_snoc_pred (densityMeasure Ω σ) hopen.measurableSet ?_
  refine ae_of_all _ fun P_int ↦ ?_
  filter_upwards [ae_mem_of_densityMeasure hΩ, ae_densityMeasure_ne_fin hd P_int,
    ae_densityMeasure_ne_fin hd Q] with x hxΩ hxP hxQ
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨hxΩ, hxP, hxQ⟩

/-- Pushforward law of the length-`n` prefix `ω ↦ (i : Fin n) ↦ P i ω` of an
`ProbabilityTheory.IsIIDSample` sequence `P : ℕ → Θ → E` equals the product measure
`Measure.pi (fun _ : Fin n ↦ ν)`. -/
theorem IsIIDSample.map_fin_prefix_eq_pi {Θ E : Type*} [MeasurableSpace Θ] [MeasurableSpace E]
    {P : ℕ → Θ → E} {ν : Measure E} {ℙ : Measure Θ}
    (hP : ProbabilityTheory.IsIIDSample P ν ℙ) (n : ℕ) :
    Measure.map (fun ω (i : Fin n) ↦ P i ω) ℙ = Measure.pi (fun _ : Fin n ↦ ν) := by
  have hind : ProbabilityTheory.iIndepFun (fun i : Fin n ↦ P i) ℙ :=
    hP.iIndepFun.precomp Fin.val_injective
  have hmap := hind.map_fun_eq_pi_map fun i : Fin n ↦ (hP.measurable i).aemeasurable
  simp only [hP.map_eq] at hmap
  exact hmap

/-- The length-`n` prefix map `ω ↦ (i : Fin n) ↦ P i ω` of an `ProbabilityTheory.IsIIDSample`
sequence is `MeasurePreserving` from `ℙ` to `Measure.pi (fun _ : Fin n ↦ ν)`. -/
theorem IsIIDSample.measurePreserving_fin_prefix {Θ E : Type*} [MeasurableSpace Θ]
    [MeasurableSpace E] {P : ℕ → Θ → E} {ν : Measure E} {ℙ : Measure Θ}
    (hP : ProbabilityTheory.IsIIDSample P ν ℙ) (n : ℕ) :
    MeasurePreserving (fun ω (i : Fin n) ↦ P i ω) ℙ (Measure.pi fun _ : Fin n ↦ ν) where
  measurable := measurable_pi_iff.mpr fun i ↦ hP.measurable i
  map_eq := IsIIDSample.map_fin_prefix_eq_pi hP n

/-- Almost-everywhere transfer from `Measure.pi (fun _ : Fin n ↦ ν)` to the length-`n` prefix of an
`ProbabilityTheory.IsIIDSample` sequence `P : ℕ → Θ → E`, requiring no measurability assumption on
the predicate `q`. -/
theorem IsIIDSample.ae_fin_prefix {Θ E : Type*} [MeasurableSpace Θ] [MeasurableSpace E]
    {P : ℕ → Θ → E} {ν : Measure E} {ℙ : Measure Θ}
    (hP : ProbabilityTheory.IsIIDSample P ν ℙ) {n : ℕ} {q : (Fin n → E) → Prop}
    (hq : ∀ᵐ tup ∂Measure.pi (fun _ : Fin n ↦ ν), q tup) :
    ∀ᵐ ω ∂ℙ, q (fun i : Fin n ↦ P i ω) :=
  (IsIIDSample.measurePreserving_fin_prefix hP n).quasiMeasurePreserving.ae hq

/-- Set-membership form of `IsIIDSample.ae_fin_prefix`: any almost-sure set `S` under
`Measure.pi (fun _ : Fin n ↦ ν)` contains `(fun i : Fin n ↦ P i ω)` for `ℙ`-almost every `ω`. -/
theorem IsIIDSample.ae_fin_prefix_mem {Θ E : Type*} [MeasurableSpace Θ] [MeasurableSpace E]
    {P : ℕ → Θ → E} {ν : Measure E} {ℙ : Measure Θ}
    (hP : ProbabilityTheory.IsIIDSample P ν ℙ) {n : ℕ} {S : Set (Fin n → E)}
    (hS : ∀ᵐ tup ∂Measure.pi (fun _ : Fin n ↦ ν), tup ∈ S) :
    ∀ᵐ ω ∂ℙ, (fun i : Fin n ↦ P i ω) ∈ S :=
  IsIIDSample.ae_fin_prefix hP hS

/-! ### 3. Concrete Non-Degenerate 3D Open Unit-Ball Collocation Model -/

/-- Open unit ball $B(0, 1) \subset \mathbb{R}^3$. -/
noncomputable def unitBall3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.ball 0 1

/-- Definitional unfolding of `unitBall3D`. -/
theorem unitBall3D_def : unitBall3D = Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rfl

/-- Norm characterization of membership in `unitBall3D`. -/
@[simp, grind =]
theorem mem_unitBall3D_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ unitBall3D ↔ ‖x‖ < 1 := by
  simp [unitBall3D]

/-- Constant uniform probability density $\sigma(x) = \mathrm{vol}(B(0, 1))^{-1}$ on
`unitBall3D`. -/
noncomputable def uniformBall3DDensity : EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun _ ↦ (volume.real unitBall3D)⁻¹

/-- Definitional unfolding of `uniformBall3DDensity`. -/
theorem uniformBall3DDensity_def :
    uniformBall3DDensity = fun _ : EuclideanSpace ℝ (Fin 3) ↦ (volume.real unitBall3D)⁻¹ := by
  rfl

/-- Pointwise evaluation of `uniformBall3DDensity`. -/
@[simp, grind =]
theorem uniformBall3DDensity_apply (x : EuclideanSpace ℝ (Fin 3)) :
    uniformBall3DDensity x = (volume.real unitBall3D)⁻¹ := by
  rfl

/-- Two antipodal boundary collocation nodes $\pm e_1$ on the unit sphere
$\partial B(0, 1) \subset \mathbb{R}^3$. -/
noncomputable def antipodalBall3DBoundary : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  ![EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1]

/-- Definitional unfolding of `antipodalBall3DBoundary`. -/
theorem antipodalBall3DBoundary_def :
    antipodalBall3DBoundary =
      ![(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)), -EuclideanSpace.single 0 1] := by
  rfl

/-- First antipodal boundary node $e_1 = (1, 0, 0)$. -/
@[simp, grind =]
theorem antipodalBall3DBoundary_zero :
    antipodalBall3DBoundary 0 = EuclideanSpace.single 0 1 := by
  rfl

/-- Second antipodal boundary node $-e_1 = (-1, 0, 0)$. -/
@[simp, grind =]
theorem antipodalBall3DBoundary_one :
    antipodalBall3DBoundary 1 = -EuclideanSpace.single 0 1 := by
  rfl

/-- Infinite-product sample probability measure on $\mathbb{N} \to \mathbb{R}^3$ whose marginal law
is the uniform probability measure on `unitBall3D`. -/
noncomputable def uniformBall3DSampleMeasure : Measure (ℕ → EuclideanSpace ℝ (Fin 3)) :=
  Measure.infinitePi (fun _ : ℕ ↦ densityMeasure unitBall3D uniformBall3DDensity)

/-- Definitional unfolding of `uniformBall3DSampleMeasure`. -/
theorem uniformBall3DSampleMeasure_def :
    uniformBall3DSampleMeasure =
      Measure.infinitePi (fun _ : ℕ ↦ densityMeasure unitBall3D uniformBall3DDensity) := by
  rfl

/-- `unitBall3D` is an open subset of $\mathbb{R}^3$. -/
theorem isOpen_unitBall3D : IsOpen unitBall3D :=
  Metric.isOpen_ball

/-- `unitBall3D` is a connected subset of $\mathbb{R}^3$. -/
theorem isConnected_unitBall3D : IsConnected unitBall3D :=
  Metric.isConnected_ball zero_lt_one

/-- `unitBall3D` is a bounded subset of $\mathbb{R}^3$. -/
theorem isBounded_unitBall3D : Bornology.IsBounded unitBall3D :=
  Metric.isBounded_ball

/-- `unitBall3D` has strictly positive real Lebesgue volume. -/
theorem volume_real_unitBall3D_pos : 0 < volume.real unitBall3D :=
  TauCeti.volume_real_unitBall_pos 3

/-- `uniformBall3DDensity` is strictly positive everywhere on $\mathbb{R}^3$ (and in particular at
every point of `unitBall3D`). -/
theorem uniformBall3DDensity_pos (x : EuclideanSpace ℝ (Fin 3)) :
    0 < uniformBall3DDensity x :=
  inv_pos.mpr volume_real_unitBall3D_pos

/-- `uniformBall3DDensity` is a genuine probability density on `unitBall3D`. -/
theorem isProbabilityDensityOn_uniformBall3DDensity :
    IsProbabilityDensityOn unitBall3D uniformBall3DDensity := by
  refine ⟨integrableOn_const measure_ball_ne_top,
    ae_of_all _ fun _ ↦ (inv_pos.mpr volume_real_unitBall3D_pos).le, ?_⟩
  rw [uniformBall3DDensity_def, setIntegral_const, smul_eq_mul,
    mul_inv_cancel₀ volume_real_unitBall3D_pos.ne']

/-- The induced collocation law `densityMeasure unitBall3D uniformBall3DDensity` is a probability
measure on $\mathbb{R}^3$. -/
theorem isProbabilityMeasure_densityMeasure_unitBall3D :
    IsProbabilityMeasure (densityMeasure unitBall3D uniformBall3DDensity) :=
  isProbabilityMeasure_densityMeasure isProbabilityDensityOn_uniformBall3DDensity

/-- Both antipodal nodes $\pm e_1$ lie on the topological frontier $\partial B(0, 1)$ of
`unitBall3D`. -/
theorem antipodalBall3DBoundary_mem_frontier :
    ∀ h : Fin 2, antipodalBall3DBoundary h ∈ frontier unitBall3D := by
  have hfront : frontier unitBall3D = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    frontier_ball 0 one_ne_zero
  have hnorm_e1 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    EuclideanSpace.orthonormal_single.1 0
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [hfront, mem_sphere_zero_iff_norm, antipodalBall3DBoundary_zero]
    exact hnorm_e1
  · rw [hfront, mem_sphere_zero_iff_norm, antipodalBall3DBoundary_one, norm_neg]
    exact hnorm_e1

/-- The antipodal boundary node map `antipodalBall3DBoundary` is injective. -/
theorem injective_antipodalBall3DBoundary : Function.Injective antipodalBall3DBoundary := by
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun h01 ↦ ?_⟩,
    Fin.forall_fin_two.mpr ⟨fun h10 ↦ ?_, fun _ ↦ rfl⟩⟩
  · exfalso
    have h0 : antipodalBall3DBoundary 0 0 = antipodalBall3DBoundary 1 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h01
    simp only [antipodalBall3DBoundary_zero, antipodalBall3DBoundary_one, PiLp.neg_apply,
      PiLp.single_apply, ↓reduceIte] at h0
    norm_num at h0
  · exfalso
    have h0 : antipodalBall3DBoundary 1 0 = antipodalBall3DBoundary 0 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h10
    simp only [antipodalBall3DBoundary_zero, antipodalBall3DBoundary_one, PiLp.neg_apply,
      PiLp.single_apply, ↓reduceIte] at h0
    norm_num at h0

/-- Coordinate evaluations `(i : ℕ) ↦ (ω ↦ ω i)` on $(\mathbb{R}^3)^{\mathbb{N}}$ form an i.i.d.
random collocation sequence under `uniformBall3DSampleMeasure` with marginal law
`densityMeasure unitBall3D uniformBall3DDensity`. -/
theorem isIIDSample_uniformBall3DSampleMeasure :
    ProbabilityTheory.IsIIDSample (fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 3)) ↦ ω i)
      (densityMeasure unitBall3D uniformBall3DDensity) uniformBall3DSampleMeasure := by
  have : IsProbabilityMeasure (densityMeasure unitBall3D uniformBall3DDensity) :=
    isProbabilityMeasure_densityMeasure_unitBall3D
  exact ProbabilityTheory.isIIDSample_eval_infinitePi
    (densityMeasure unitBall3D uniformBall3DDensity)

/-- Concrete three-dimensional Mityagin zero-set witness on `unitBall3D`: the equatorial plane
$\{x \in B(0, 1) \mid x_0 = 0\}$ is nonempty ($0 \in B(0, 1)$) yet has measure zero under
`densityMeasure unitBall3D uniformBall3DDensity`. -/
theorem densityMeasure_unitBall3D_coord_zero_eq_zero :
    {x ∈ unitBall3D | x 0 = 0}.Nonempty ∧
      densityMeasure unitBall3D uniformBall3DDensity {x ∈ unitBall3D | x 0 = 0} = 0 := by
  refine ⟨⟨0, by simp [unitBall3D]⟩, ?_⟩
  let l₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  have hl₀_an : AnalyticOnNhd ℝ l₀ unitBall3D := fun x _ ↦ l₀.analyticAt x
  have hl₀_ne : ∃ x ∈ unitBall3D, l₀ x ≠ 0 := by
    refine ⟨(1 / 2 : ℝ) • EuclideanSpace.single 0 1, ?_, ?_⟩
    · rw [mem_unitBall3D_iff, norm_smul, EuclideanSpace.orthonormal_single.1 0, Real.norm_eq_abs]
      norm_num
    · simp [l₀]
  exact (densityMeasure_setOf_eq_zero_of_analyticOnNhd uniformBall3DDensity
    isOpen_unitBall3D isConnected_unitBall3D hl₀_an hl₀_ne).1

/-- Joint intended-domain consistency witness in dimension $d = 3$: `unitBall3D`,
`uniformBall3DDensity`, `antipodalBall3DBoundary`, and `uniformBall3DSampleMeasure` simultaneously
satisfy openness, connectedness, boundedness, pointwise positive probability density, distinct
frontier nodes, and i.i.d. interior sampling. -/
theorem unitBall3D_collocation_model_consistent :
    IsOpen unitBall3D ∧
      IsConnected unitBall3D ∧
      Bornology.IsBounded unitBall3D ∧
      (∀ x ∈ unitBall3D, 0 < uniformBall3DDensity x) ∧
      IsProbabilityDensityOn unitBall3D uniformBall3DDensity ∧
      (∀ h : Fin 2, antipodalBall3DBoundary h ∈ frontier unitBall3D) ∧
      Function.Injective antipodalBall3DBoundary ∧
      ProbabilityTheory.IsIIDSample (fun (i : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin 3)) ↦ ω i)
        (densityMeasure unitBall3D uniformBall3DDensity) uniformBall3DSampleMeasure :=
  ⟨isOpen_unitBall3D, isConnected_unitBall3D, isBounded_unitBall3D,
    fun x _ ↦ uniformBall3DDensity_pos x, isProbabilityDensityOn_uniformBall3DDensity,
    antipodalBall3DBoundary_mem_frontier, injective_antipodalBall3DBoundary,
    isIIDSample_uniformBall3DSampleMeasure⟩

end Papers.arxiv_2403_18017
