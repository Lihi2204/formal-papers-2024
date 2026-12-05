module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedram Emami, Brendan Pass, "On the
   existence of Monge solutions to multi-marginal optimal transport with quadratic cost and
   uniform discrete marginals", arXiv:2401.12417, https://arxiv.org/abs/2401.12417. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.UniformOn
public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.MeasureTheory.OptimalTransport.BirkhoffMatching
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Barycenter
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Moments
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FrechetMean

/-!
# Multi-Marginal Optimal Transport, Empirical Measures, and Wasserstein Barycenters

This module develops, under standard Lean axioms, the core definitions and structural equivalences
for multi-marginal optimal transport with uniform discrete marginals and quadratic cost on
`EuclideanSpace ℝ (Fin d)`:

1. **$m$-empirical measures**: the normalized Dirac average `empiricalMeasure x`, the literal set
   `empiricalMeasures m d` of $m$-point averages, and the subset `strictEmpiricalMeasures m d` of
   uniform probability measures on $m$ distinct points (with characterization via
   `ProbabilityTheory.uniformOn`).
2. **Multi-marginal Monge plans and permutation plans**: deterministic pushforward couplings
   `mongePlan`, the Monge coupling predicate `IsMongeMultiCoupling` (with `AEMeasurable` and
   graph-concentration equivalences), permutation plans `permMultiPlan`, and the exact bijection
   between Monge couplings of $m$-empirical marginals (when the first marginal has $m$ distinct
   support points) and tuples of permutations of `Fin m`.
3. **Multi-marginal optimality and quadratic cost normalizations**: optimal multi-couplings
   `IsOptimalMultiCoupling`, Monge solutions `IsMongeSolution` and `HasMongeSolution`, automatic
   integrability on empirical marginals, equivalence of the pairwise squared distance cost
   `quadraticMultiCost`, its halved form `halfQuadraticMultiCost`, the negative squared sum cost
   `negSumSqMultiCost`, and the barycentric `lintegral` functional, together with coordinatewise
   translation invariance.
4. **Wasserstein barycenters and Agueh–Carlier bridges**: equal-weight `2`-Wasserstein barycenters
   `IsWassersteinBarycenter`, barycentric convexity `IsBarycentricallyConvex`, equivalence with
   `TauCeti.IsFrechetBarycenter 2` on `TauCeti.WassersteinSpace 2`, pushforward of optimal
   multi-couplings to Wasserstein barycenters, and existence of a Monge solution from any
   $m$-empirical Wasserstein barycenter.

## Main declarations

- `Papers.arxiv_2401_12417.empiricalMeasure`, `Papers.arxiv_2401_12417.empiricalMeasures`,
  `Papers.arxiv_2401_12417.strictEmpiricalMeasures`,
  `Papers.arxiv_2401_12417.mem_strictEmpiricalMeasures_iff_uniformOn`.
- `Papers.arxiv_2401_12417.mongePlan`, `Papers.arxiv_2401_12417.IsMongeMultiCoupling`,
  `Papers.arxiv_2401_12417.isMongeMultiCoupling_iff_aemeasurable`,
  `Papers.arxiv_2401_12417.isMongeMultiCoupling_iff_concentrated_on_graph`,
  `Papers.arxiv_2401_12417.permMultiPlan`,
  `Papers.arxiv_2401_12417.isMongeMultiCoupling_empiricalMeasure_iff_exists_perm`.
- `Papers.arxiv_2401_12417.IsOptimalMultiCoupling`, `Papers.arxiv_2401_12417.IsMongeSolution`,
  `Papers.arxiv_2401_12417.HasMongeSolution`, `Papers.arxiv_2401_12417.quadraticMultiCost`,
  `Papers.arxiv_2401_12417.halfQuadraticMultiCost`,
  `Papers.arxiv_2401_12417.negSumSqMultiCost`,
  `Papers.arxiv_2401_12417.isOptimalMultiCoupling_negSumSqMultiCost_iff`,
  `isOptimalMultiCoupling_quadraticMultiCost_iff_isMinOn_barycentricLintegral`,
  `Papers.arxiv_2401_12417.isMongeSolution_quadraticMultiCost_map_sub_iff`.
- `Papers.arxiv_2401_12417.IsWassersteinBarycenter`,
  `Papers.arxiv_2401_12417.IsBarycentricallyConvex`,
  `Papers.arxiv_2401_12417.isWassersteinBarycenter_iff_isFrechetBarycenter`,
  `Papers.arxiv_2401_12417.isWassersteinBarycenter_map_mean_of_isOptimalMultiCoupling`,
  `Papers.arxiv_2401_12417.hasMongeSolution_of_empirical_isWassersteinBarycenter`.

## Source correspondence

- Abstract and Section 1 (`Wasserstein_Barycenter.tex`, lines
  97–197): Eq. (1) (`IsOptimalMultiCoupling`), Monge solutions (`IsMongeMultiCoupling`,
  `IsMongeSolution`, `HasMongeSolution`), Eq. (2) and equivalent negative squared sum cost
  (`quadraticMultiCost`, `negSumSqMultiCost`, `isOptimalMultiCoupling_negSumSqMultiCost_iff`),
  Eq. (3) (`IsWassersteinBarycenter`), $m$-empirical measures (`empiricalMeasure`,
  `empiricalMeasures`, `strictEmpiricalMeasures`), and barycentric convexity
  (`IsBarycentricallyConvex`).
- Section 2 (lines 198–235): definition of $E_m$ (`empiricalMeasures`), permutation characterization
  of Monge couplings on empirical marginals (`permMultiPlan`,
  `isMongeMultiCoupling_empiricalMeasure_iff_exists_perm`), and Agueh–Carlier deduction of a Monge
  solution from an $m$-empirical Wasserstein barycenter
  (`hasMongeSolution_of_empirical_isWassersteinBarycenter`).
- Section 3 (lines 236–279): centering invariance of quadratic multi-marginal optimal transport
  (`isOptimalMultiCoupling_quadraticMultiCost_map_sub_iff`,
  `isMongeSolution_quadraticMultiCost_map_sub_iff`) and pushforward of optimal multi-couplings to
  Wasserstein barycenters (`isWassersteinBarycenter_map_mean_of_isOptimalMultiCoupling`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2401_12417

/-! ### 1. $m$-Empirical Measures on `EuclideanSpace ℝ (Fin d)` -/

/-- The $m$-empirical measure $\frac{1}{m}\sum_{k=1}^m \delta_{x_k}$ on
`EuclideanSpace ℝ (Fin d)` associated to an $m$-tuple `x : Fin m → EuclideanSpace ℝ (Fin d)`,
counting repeated points with multiplicity (and equal to `0` when `m = 0`). -/
def empiricalMeasure {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `empiricalMeasure` in terms of
`TauCeti.Probability.empiricalFiniteMeasure`. -/
theorem empiricalMeasure_def {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    empiricalMeasure x =
      (TauCeti.Probability.empiricalFiniteMeasure x : Measure (EuclideanSpace ℝ (Fin d))) := by rfl

/-- `empiricalMeasure x` is the normalized sum of Dirac masses `(m : ℝ≥0∞)⁻¹ • Measure.dirac (x k)`.
-/
theorem empiricalMeasure_eq_sum_dirac {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    empiricalMeasure x = ∑ k : Fin m, ((m : ℝ≥0∞)⁻¹) • Measure.dirac (x k) := by
  simp [empiricalMeasure]

/-- For `m ≠ 0`, `empiricalMeasure x` agrees with the underlying measure of
`TauCeti.Probability.empiricalMeasureOfFintype x`. -/
theorem empiricalMeasure_eq_empiricalMeasureOfFintype {m d : ℕ} [NeZero m]
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    empiricalMeasure x =
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin d))) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  rw [empiricalMeasure_eq_sum_dirac, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    Fintype.card_fin]

/-- For `m ≠ 0`, `empiricalMeasure x` is a probability measure. -/
instance isProbabilityMeasure_empiricalMeasure {m d : ℕ} [NeZero m]
    (x : Fin m → EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (empiricalMeasure x) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  dsimp [empiricalMeasure]; infer_instance

/-- Every `empiricalMeasure x` is a finite measure (for all `m : ℕ`, including `m = 0`). -/
instance isFiniteMeasure_empiricalMeasure {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsFiniteMeasure (empiricalMeasure x) := by
  dsimp [empiricalMeasure]; infer_instance

/-- Every `empiricalMeasure x` has finite second moment (`TauCeti.HasFiniteMoment 2`). -/
theorem hasFiniteMoment_two_empiricalMeasure {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasFiniteMoment 2 (empiricalMeasure x) := by
  classical
  refine TauCeti.hasFiniteMoment_of_ae_mem_finset (s := Finset.univ.image x) 0 ?_
  rw [empiricalMeasure_eq_sum_dirac, ae_finsetSum_measure_iff]
  exact fun k _ ↦ Measure.ae_smul_measure (by simp) _

/-- The identity map on `EuclideanSpace ℝ (Fin d)` belongs to $L^2(\mu)$ for every
`μ = empiricalMeasure x`. -/
theorem memLp_id_two_empiricalMeasure {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    MemLp id 2 (empiricalMeasure x) :=
  (hasFiniteMoment_two_empiricalMeasure x).memLp_id

/-- Bochner integration against `empiricalMeasure x` averages `f` over the $m$-tuple `x`, requiring
no measurability hypothesis on `f` because singletons in `EuclideanSpace ℝ (Fin d)` are measurable.
-/
theorem integral_empiricalMeasure {m d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (x : Fin m → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ y, f y ∂empiricalMeasure x = (m : ℝ)⁻¹ • ∑ k : Fin m, f (x k) := by
  simpa [empiricalMeasure] using
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass (x := x) f

/-- Lower Lebesgue integration against `empiricalMeasure x` averages `f` over the $m$-tuple `x`,
requiring no measurability hypothesis on `f`. -/
theorem lintegral_empiricalMeasure {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ y, f y ∂empiricalMeasure x = (m : ℝ≥0∞)⁻¹ * ∑ k : Fin m, f (x k) := by
  rw [empiricalMeasure_eq_sum_dirac, lintegral_finsetSum_measure]
  simp [lintegral_smul_measure, Finset.mul_sum]

/-- Pushing `empiricalMeasure x` forward along a measurable map `f` gives
`empiricalMeasure (f ∘ x)`. -/
theorem map_empiricalMeasure {m d d' : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d')}
    (hf : Measurable f) (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    (empiricalMeasure x).map f = empiricalMeasure (f ∘ x) := by
  rw [empiricalMeasure_def, empiricalMeasure_def, ← FiniteMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalFiniteMeasure hf]

/-- Reindexing an $m$-tuple `x` by a permutation of `Fin m` leaves `empiricalMeasure` unchanged. -/
@[simp]
theorem empiricalMeasure_comp_equiv {m d : ℕ} (e : Equiv.Perm (Fin m))
    (x : Fin m → EuclideanSpace ℝ (Fin d)) : empiricalMeasure (x ∘ e) = empiricalMeasure x := by
  simp [empiricalMeasure_def]

/-- The set $E_m = \{\frac{1}{m}\sum_{k=1}^m \delta_{x_k} : x_1,\dots,x_m \in \mathbb{R}^d\}$ of
$m$-empirical measures on `EuclideanSpace ℝ (Fin d)`. -/
def empiricalMeasures (m d : ℕ) : Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  Set.range (empiricalMeasure (m := m) (d := d))

/-- Definitional unfolding of `empiricalMeasures`. -/
theorem empiricalMeasures_def (m d : ℕ) :
    empiricalMeasures m d = Set.range (empiricalMeasure (m := m) (d := d)) := by rfl

/-- Membership characterization for `empiricalMeasures m d`. -/
@[simp, grind =]
theorem mem_empiricalMeasures_iff {m d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    μ ∈ empiricalMeasures m d ↔ ∃ x : Fin m → EuclideanSpace ℝ (Fin d), empiricalMeasure x = μ :=
  Iff.rfl

/-- Every `empiricalMeasure x` belongs to `empiricalMeasures m d`. -/
theorem empiricalMeasure_mem_empiricalMeasures {m d : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    empiricalMeasure x ∈ empiricalMeasures m d := ⟨x, rfl⟩

/-- The set of strict $m$-empirical measures on `EuclideanSpace ℝ (Fin d)`: uniform probability
measures supported on $m$ pairwise distinct points. -/
def strictEmpiricalMeasures (m d : ℕ) : Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {μ | ∃ x : Fin m → EuclideanSpace ℝ (Fin d), Function.Injective x ∧ μ = empiricalMeasure x}

/-- Definitional unfolding of `strictEmpiricalMeasures`. -/
theorem strictEmpiricalMeasures_def (m d : ℕ) :
    strictEmpiricalMeasures m d =
      {μ | ∃ x : Fin m → EuclideanSpace ℝ (Fin d),
        Function.Injective x ∧ μ = empiricalMeasure x} := by rfl

/-- Membership characterization for `strictEmpiricalMeasures m d`. -/
@[simp, grind =]
theorem mem_strictEmpiricalMeasures_iff {m d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    μ ∈ strictEmpiricalMeasures m d ↔
      ∃ x : Fin m → EuclideanSpace ℝ (Fin d), Function.Injective x ∧ μ = empiricalMeasure x :=
  Iff.rfl

/-- Every strict $m$-empirical measure is an $m$-empirical measure. -/
theorem strictEmpiricalMeasures_subset_empiricalMeasures (m d : ℕ) :
    strictEmpiricalMeasures m d ⊆ empiricalMeasures m d := by
  rintro μ ⟨x, -, rfl⟩; exact empiricalMeasure_mem_empiricalMeasures x

/-- A measure belongs to `strictEmpiricalMeasures m d` if and only if it is the uniform
probability measure `ProbabilityTheory.uniformOn S` on an $m$-element `Finset` in
`EuclideanSpace ℝ (Fin d)`. -/
theorem mem_strictEmpiricalMeasures_iff_uniformOn {m d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} :
    μ ∈ strictEmpiricalMeasures m d ↔
      ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
        S.card = m ∧ μ = ProbabilityTheory.uniformOn (S : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  have hunif : ∀ (x : Fin m → EuclideanSpace ℝ (Fin d)) (hx : Function.Injective x),
      ProbabilityTheory.uniformOn ((Finset.univ.image x : Finset _) :
        Set (EuclideanSpace ℝ (Fin d))) = empiricalMeasure x := fun x hx ↦ by
    let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image x
    have hcard : S.card = m := by rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
    ext t ht
    have hSt : ((S : Set (EuclideanSpace ℝ (Fin d))) ∩ t) =
        ((S.filter (· ∈ t) : Finset (EuclideanSpace ℝ (Fin d))) : Set _) := by ext a; simp
    have hmem : S.filter (· ∈ t) = (Finset.univ.filter (fun k ↦ x k ∈ t)).image x := by
      ext a; simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]; aesop
    rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply S.measurableSet,
      Measure.count_apply_finset, hcard, hSt, Measure.count_apply_finset, empiricalMeasure_def,
      TauCeti.Probability.empiricalFiniteMeasure_apply ht, Fintype.card_fin, hmem,
      Finset.card_image_of_injective _ hx]
    simp [Set.indicator_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Finset.univ.image x,
      by rw [Finset.card_image_of_injective _ hx, Finset.card_fin], (hunif x hx).symm⟩
  · rintro ⟨S, hcard, rfl⟩
    let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    let x : Fin m → EuclideanSpace ℝ (Fin d) := fun k ↦ (e k : EuclideanSpace ℝ (Fin d))
    have hx : Function.Injective x := Subtype.val_injective.comp e.injective
    have hS : Finset.univ.image x = S := by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, x]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).2, fun ha ↦ ⟨e.symm ⟨a, ha⟩, by simp⟩⟩
    exact ⟨x, hx, by rw [← hunif x hx, hS]⟩

/-! ### 2. Multi-Marginal Monge Plans and Permutation Characterization -/

/-- The multi-marginal pushforward plan `(z ↦ (T 0 z, …, T (N - 1) z))_# μ₀` induced by a tuple of
transport maps `T : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` and a source
measure `μ₀`. -/
def mongePlan {N d : ℕ} (T : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  μ₀.map (fun z i ↦ T i z)

/-- Definitional unfolding of `mongePlan`. -/
theorem mongePlan_def {N d : ℕ} (T : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) :
    mongePlan T μ₀ = μ₀.map (fun z i ↦ T i z) := by rfl

/-- Bochner integration against `mongePlan T μ₀`. -/
theorem integral_mongePlan {N d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} (hT : ∀ i, AEMeasurable (T i) μ₀)
    {f : (Fin N → EuclideanSpace ℝ (Fin d)) → E}
    (hf : AEStronglyMeasurable f (mongePlan T μ₀)) :
    ∫ x, f x ∂mongePlan T μ₀ = ∫ z, f (fun i ↦ T i z) ∂μ₀ :=
  integral_map (AEMeasurable.of_eval hT) hf

/-- Lower Lebesgue integration against `mongePlan T μ₀`. -/
theorem lintegral_mongePlan {N d : ℕ}
    {T : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} (hT : ∀ i, AEMeasurable (T i) μ₀)
    {f : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hf : AEMeasurable f (mongePlan T μ₀)) :
    ∫⁻ x, f x ∂mongePlan T μ₀ = ∫⁻ z, f (fun i ↦ T i z) ∂μ₀ :=
  lintegral_map' hf (AEMeasurable.of_eval hT)

/-- A measure `γ` on `Fin N → EuclideanSpace ℝ (Fin d)` (`N ≥ 1`) is a **Monge multi-coupling** of
marginals `μ` if `γ ∈ Π(μ)` and `γ = (id, T₁, …, T_{N-1})_# (μ 0)` for Borel-measurable transport
maps `T i` with `T 0 = id`. -/
def IsMongeMultiCoupling {N d : ℕ} [NeZero N] (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))) : Prop :=
  TauCeti.Measure.IsMultiCoupling γ μ ∧
    ∃ T : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (∀ i, Measurable (T i)) ∧ T 0 = id ∧ γ = mongePlan T (μ 0)

/-- Definitional unfolding of `IsMongeMultiCoupling`. -/
theorem isMongeMultiCoupling_def {N d : ℕ} [NeZero N]
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))) :
    IsMongeMultiCoupling μ γ =
      (TauCeti.Measure.IsMultiCoupling γ μ ∧
        ∃ T : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          (∀ i, Measurable (T i)) ∧ T 0 = id ∧ γ = mongePlan T (μ 0)) := by rfl

/-- Logical characterization of `IsMongeMultiCoupling`. -/
@[simp, grind =]
theorem isMongeMultiCoupling_iff {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} :
    IsMongeMultiCoupling μ γ ↔
      TauCeti.Measure.IsMultiCoupling γ μ ∧
        ∃ T : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          (∀ i, Measurable (T i)) ∧ T 0 = id ∧ γ = mongePlan T (μ 0) :=
  Iff.rfl

/-- Every `IsMongeMultiCoupling` is a `TauCeti.Measure.IsMultiCoupling`. -/
theorem IsMongeMultiCoupling.isMultiCoupling {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} (h : IsMongeMultiCoupling μ γ) :
    TauCeti.Measure.IsMultiCoupling γ μ := h.1

/-- `IsMongeMultiCoupling` is unchanged if Borel measurability of the transport maps `T i` is
relaxed to `AEMeasurable (T i) (μ 0)`. -/
theorem isMongeMultiCoupling_iff_aemeasurable {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} :
    IsMongeMultiCoupling μ γ ↔
      TauCeti.Measure.IsMultiCoupling γ μ ∧
        ∃ T : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          (∀ i, AEMeasurable (T i) (μ 0)) ∧ T 0 = id ∧ γ = (μ 0).map (fun z i ↦ T i z) := by
  refine ⟨fun ⟨hγ, T, hT, hT0, hmap⟩ ↦ ⟨hγ, T, fun i ↦ (hT i).aemeasurable, hT0, hmap⟩, ?_⟩
  rintro ⟨hγ, T, hT, hT0, hmap⟩
  let T' : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ if i = 0 then id else (hT i).mk (T i)
  have hT'_meas : ∀ i, Measurable (T' i) := fun i ↦ by
    dsimp [T']; split_ifs; · exact measurable_id
    · exact (hT i).measurable_mk
  have hT'_ae : ∀ i, ∀ᵐ z ∂μ 0, T i z = T' i z := fun i ↦ by
    dsimp [T']; split_ifs with hi; · subst hi; simp [hT0]
    · exact (hT i).ae_eq_mk
  have hpi_ae : (fun z i ↦ T i z) =ᵐ[μ 0] (fun z i ↦ T' i z) := by
    filter_upwards [ae_all_iff.mpr hT'_ae] with z hz; funext i; exact hz i
  exact ⟨hγ, T', hT'_meas, by simp [T'], by rw [hmap, mongePlan_def, Measure.map_congr hpi_ae]⟩

/-- `IsMongeMultiCoupling` is equivalent to `γ ∈ Π(μ)` concentrating on the graph of a measurable
map `F : EuclideanSpace ℝ (Fin d) → (Fin N → EuclideanSpace ℝ (Fin d))` over the first variable. -/
theorem isMongeMultiCoupling_iff_concentrated_on_graph {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} :
    IsMongeMultiCoupling μ γ ↔
      TauCeti.Measure.IsMultiCoupling γ μ ∧
        ∃ F : EuclideanSpace ℝ (Fin d) → (Fin N → EuclideanSpace ℝ (Fin d)),
          Measurable F ∧ (∀ z, F z 0 = z) ∧ γ {x | x ≠ F (x 0)} = 0 := by
  constructor
  · rintro ⟨hγ, T, hT, hT0, rfl⟩
    let F : EuclideanSpace ℝ (Fin d) → (Fin N → EuclideanSpace ℝ (Fin d)) := fun z i ↦ T i z
    have hF : Measurable F := Measurable.of_eval hT
    have hF0 : ∀ z, F z 0 = z := fun z ↦ by simp [F, hT0]
    have hset : MeasurableSet {x : Fin N → EuclideanSpace ℝ (Fin d) | x ≠ F (x 0)} :=
      (measurableSet_eq_fun measurable_id (hF.comp (measurable_pi_apply 0))).compl
    refine ⟨hγ, F, hF, hF0, ?_⟩
    rw [mongePlan_def, Measure.map_apply hF hset]
    have hpre : F ⁻¹' {x | x ≠ F (x 0)} = ∅ := by ext z; simp [hF0 z]
    rw [hpre, measure_empty]
  · rintro ⟨hγ, F, hF, hF0, hnull⟩
    let T : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun i z ↦ F z i
    have hT : ∀ i, Measurable (T i) := fun i ↦ (measurable_pi_apply i).comp hF
    refine ⟨hγ, T, hT, funext hF0, ?_⟩
    rw [mongePlan_def, ← hγ.marginal_eq 0, Measure.map_map (Measurable.of_eval hT)
      (measurable_pi_apply 0)]
    have hae : (id : (Fin N → EuclideanSpace ℝ (Fin d)) → _) =ᵐ[γ]
        ((fun z i ↦ T i z) ∘ Function.eval 0) := by
      rw [Filter.EventuallyEq, ae_iff]; simpa [T, Function.comp_def] using hnull
    simpa using Measure.map_congr hae

/-- The discrete multi-marginal coupling $\frac{1}{m}\sum_{k=1}^m \delta_{(x_1(\sigma_1(k)),\dots,
x_N(\sigma_N(k)))}$ associated to point configurations `x i : Fin m → EuclideanSpace ℝ (Fin d)` and
permutations `σ i : Equiv.Perm (Fin m)`. -/
def permMultiPlan {N m d : ℕ} (x : Fin N → Fin m → EuclideanSpace ℝ (Fin d))
    (σ : Fin N → Equiv.Perm (Fin m)) : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  ∑ k : Fin m, ((m : ℝ≥0∞)⁻¹) • Measure.dirac (fun i ↦ x i (σ i k))

/-- Definitional unfolding of `permMultiPlan`. -/
theorem permMultiPlan_def {N m d : ℕ} (x : Fin N → Fin m → EuclideanSpace ℝ (Fin d))
    (σ : Fin N → Equiv.Perm (Fin m)) :
    permMultiPlan x σ = ∑ k : Fin m, ((m : ℝ≥0∞)⁻¹) • Measure.dirac (fun i ↦ x i (σ i k)) := by
  rfl

private theorem permMultiPlan_eq_empiricalFiniteMeasure {N m d : ℕ}
    (x : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) (σ : Fin N → Equiv.Perm (Fin m)) :
    permMultiPlan x σ =
      (TauCeti.Probability.empiricalFiniteMeasure (fun k : Fin m ↦ fun i : Fin N ↦ x i (σ i k)) :
        Measure (Fin N → EuclideanSpace ℝ (Fin d))) := by
  simp [permMultiPlan_def]

/-- `permMultiPlan x σ` is a multi-marginal coupling of the empirical marginals
`fun i ↦ empiricalMeasure (x i)`. -/
theorem isMultiCoupling_permMultiPlan {N m d : ℕ}
    (x : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) (σ : Fin N → Equiv.Perm (Fin m)) :
    TauCeti.Measure.IsMultiCoupling (permMultiPlan x σ) (fun i ↦ empiricalMeasure (x i)) := by
  refine ⟨fun i ↦ ?_⟩
  rw [permMultiPlan_eq_empiricalFiniteMeasure, ← FiniteMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalFiniteMeasure (measurable_pi_apply i)]
  exact empiricalMeasure_comp_equiv (σ i) (x i)

/-- Bochner integration against `permMultiPlan x σ` averages `f` over the $m$ permuted tuples. -/
theorem integral_permMultiPlan {N m d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (x : Fin N → Fin m → EuclideanSpace ℝ (Fin d))
    (σ : Fin N → Equiv.Perm (Fin m)) (f : (Fin N → EuclideanSpace ℝ (Fin d)) → E) :
    ∫ z, f z ∂permMultiPlan x σ = (m : ℝ)⁻¹ • ∑ k : Fin m, f (fun i ↦ x i (σ i k)) := by
  rw [permMultiPlan_def, integral_finsetSum_measure]
  · simp_rw [integral_smul_measure, integral_dirac]
    rw [← Finset.smul_sum, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · intro k _
    have hm : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (fun h ↦ Fin.elim0 (h ▸ k))
    exact (integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr hm)

/-- Lower Lebesgue integration against `permMultiPlan x σ` averages `f` over the $m$ permuted
tuples. -/
theorem lintegral_permMultiPlan {N m d : ℕ} (x : Fin N → Fin m → EuclideanSpace ℝ (Fin d))
    (σ : Fin N → Equiv.Perm (Fin m)) (f : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) :
    ∫⁻ z, f z ∂permMultiPlan x σ = (m : ℝ≥0∞)⁻¹ * ∑ k : Fin m, f (fun i ↦ x i (σ i k)) := by
  rw [permMultiPlan_def, lintegral_finsetSum_measure]
  simp [lintegral_smul_measure, Finset.mul_sum]

/-- When `x 0` is injective (so the first marginal has $m$ distinct support points) and `σ 0 = 1`,
`permMultiPlan x σ` is a Monge multi-coupling of `fun i ↦ empiricalMeasure (x i)`. -/
theorem isMongeMultiCoupling_permMultiPlan {N m d : ℕ} [NeZero N]
    {x : Fin N → Fin m → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective (x 0))
    {σ : Fin N → Equiv.Perm (Fin m)} (hσ₀ : σ 0 = 1) :
    IsMongeMultiCoupling (fun i ↦ empiricalMeasure (x i)) (permMultiPlan x σ) := by
  classical
  let interp : Fin N → List (Fin m) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun i l z ↦ l.foldr (fun k acc ↦ if z = x 0 k then x i (σ i k) else acc) z
  have hinterp_meas : ∀ i l, Measurable (interp i l) := fun i l ↦ by
    induction l with
    | nil => exact measurable_id
    | cons a t ih =>
        exact Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
          measurable_const ih
  have hinterp_apply : ∀ (i : Fin N) (l : List (Fin m)) (k₀ : Fin m),
      k₀ ∈ l → interp i l (x 0 k₀) = x i (σ i k₀) := fun i l k₀ hk₀ ↦ by
    induction l with
    | nil => simp at hk₀
    | cons a t ih =>
        dsimp [interp]; split_ifs with h
        · rw [hx₀ h]
        · rcases List.mem_cons.mp hk₀ with rfl | ht
          · exact (h rfl).elim
          · exact ih ht
  let T : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun i z ↦ if i = 0 then z else interp i Finset.univ.toList z
  have hT_meas : ∀ i, Measurable (T i) := fun i ↦ by
    dsimp [T]; split_ifs; · exact measurable_id
    · exact hinterp_meas i _
  refine ⟨isMultiCoupling_permMultiPlan x σ, T, hT_meas, by funext z; simp [T], ?_⟩
  dsimp only
  rw [mongePlan_def, empiricalMeasure_def, ← FiniteMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalFiniteMeasure (Measurable.of_eval hT_meas),
    permMultiPlan_eq_empiricalFiniteMeasure]
  congr 2; funext k i
  by_cases hi : i = 0
  · subst hi; simp [hσ₀]
  · simp [hi, hinterp_apply i _ k (Finset.mem_toList.mpr (Finset.mem_univ k))]

/-- When `x 0` is injective (`m ≥ 1`), the Monge multi-couplings of the empirical marginals
`fun i ↦ empiricalMeasure (x i)` are in exact correspondence with tuples of permutations
`σ : Fin N → Equiv.Perm (Fin m)` normalized by `σ 0 = 1`. -/
theorem isMongeMultiCoupling_empiricalMeasure_iff_exists_perm {N m d : ℕ} [NeZero N] [NeZero m]
    {x : Fin N → Fin m → EuclideanSpace ℝ (Fin d)} (hx₀ : Function.Injective (x 0))
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} :
    IsMongeMultiCoupling (fun i ↦ empiricalMeasure (x i)) γ ↔
      ∃ σ : Fin N → Equiv.Perm (Fin m), σ 0 = 1 ∧ γ = permMultiPlan x σ := by
  refine ⟨?_, fun ⟨σ, hσ₀, hγ⟩ ↦ hγ ▸ isMongeMultiCoupling_permMultiPlan hx₀ hσ₀⟩
  rintro ⟨hγ, T, hT, hT0, rfl⟩
  classical
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmtop : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
  have hcard_eq : ∀ (i : Fin N) (z : EuclideanSpace ℝ (Fin d)),
      Fintype.card {k : Fin m // T i (x 0 k) = z} = Fintype.card {k : Fin m // x i k = z} := by
    intro i z
    have hmarg : empiricalMeasure (T i ∘ x 0) = empiricalMeasure (x i) := by
      rw [← map_empiricalMeasure (hT i) (x 0), ← hγ.marginal_eq i, mongePlan_def,
        Measure.map_map (measurable_pi_apply i) (Measurable.of_eval hT)]; rfl
    have hz := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦
      (m : ℝ≥0∞) * ν ({z} : Set (EuclideanSpace ℝ (Fin d)))) hmarg
    simp only [empiricalMeasure_def,
      TauCeti.Probability.empiricalFiniteMeasure_apply (measurableSet_singleton z),
      Fintype.card_fin, ← mul_assoc, ENNReal.mul_inv_cancel hm0 hmtop, one_mul,
      Function.comp_apply] at hz
    have hsum : ∀ f : Fin m → EuclideanSpace ℝ (Fin d),
        (∑ k : Fin m, ({z} : Set (EuclideanSpace ℝ (Fin d))).indicator
          (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (f k)) =
          (Fintype.card {k : Fin m // f k = z} : ℝ≥0∞) := fun f ↦ by
      rw [Fintype.card_subtype]; simp [Set.indicator_apply]
    rwa [hsum, hsum, Nat.cast_inj] at hz
  choose σ' hσ' using fun i ↦
    let e := fun z ↦ Fintype.equivOfCardEq (hcard_eq i z)
    (⟨Equiv.ofFiberEquiv e, fun k ↦ (Equiv.ofFiberEquiv_map e k).symm⟩ :
      ∃ σi : Equiv.Perm (Fin m), ∀ k, T i (x 0 k) = x i (σi k))
  let σ : Fin N → Equiv.Perm (Fin m) := fun i ↦ if i = 0 then 1 else σ' i
  refine ⟨σ, by simp [σ], ?_⟩
  dsimp only
  rw [mongePlan_def, empiricalMeasure_def, ← FiniteMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalFiniteMeasure (Measurable.of_eval hT),
    permMultiPlan_eq_empiricalFiniteMeasure]
  congr 2; funext k i; dsimp [σ, Function.comp_apply]
  split_ifs with hi; · subst hi; simp [hT0]
  · exact hσ' i k

/-! ### 3. Multi-Marginal OT Optimality and Quadratic Cost Normalizations -/

/-- A measure `γ` is an **optimal multi-marginal coupling** of marginals `μ` for cost `c` if
`γ ∈ Π(μ)`, `c` is `γ`-integrable, and `∫ x, c x ∂γ ≤ ∫ x, c x ∂γ'` for every `γ' ∈ Π(μ)` for which
`c` is `γ'`-integrable. Including feasibility and integrability explicitly avoids spurious `0`
values of Bochner integrals on infeasible or non-integrable plans. -/
def IsOptimalMultiCoupling {N d : ℕ} (c : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))) : Prop :=
  TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧
    ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable c γ' →
      ∫ x, c x ∂γ ≤ ∫ x, c x ∂γ'

/-- Definitional unfolding of `IsOptimalMultiCoupling`. -/
theorem isOptimalMultiCoupling_def {N d : ℕ} (c : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))) :
    IsOptimalMultiCoupling c μ γ =
      (TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧
        ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable c γ' →
          ∫ x, c x ∂γ ≤ ∫ x, c x ∂γ') := by rfl

/-- Logical characterization of `IsOptimalMultiCoupling`. -/
@[simp, grind =]
theorem isOptimalMultiCoupling_iff {N d : ℕ} {c : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} :
    IsOptimalMultiCoupling c μ γ ↔
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable c γ ∧
        ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable c γ' →
          ∫ x, c x ∂γ ≤ ∫ x, c x ∂γ' := Iff.rfl

/-- Every `IsOptimalMultiCoupling` is a `TauCeti.Measure.IsMultiCoupling`. -/
theorem IsOptimalMultiCoupling.isMultiCoupling {N d : ℕ}
    {c : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} (h : IsOptimalMultiCoupling c μ γ) :
    TauCeti.Measure.IsMultiCoupling γ μ := h.1

/-- The cost `c` is integrable with respect to any `IsOptimalMultiCoupling c μ γ`. -/
theorem IsOptimalMultiCoupling.integrable {N d : ℕ}
    {c : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} (h : IsOptimalMultiCoupling c μ γ) :
    Integrable c γ := h.2.1

/-- An `IsOptimalMultiCoupling` minimizes the transport integral over all feasible integrable
couplings. -/
theorem IsOptimalMultiCoupling.integral_le {N d : ℕ}
    {c : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    {γ γ' : Measure (Fin N → EuclideanSpace ℝ (Fin d))}
    (h : IsOptimalMultiCoupling c μ γ) (hγ' : TauCeti.Measure.IsMultiCoupling γ' μ)
    (hc : Integrable c γ') : ∫ x, c x ∂γ ≤ ∫ x, c x ∂γ' := h.2.2 γ' hγ' hc

/-- Every multi-coupling `γ` of empirical marginals `fun i ↦ empiricalMeasure (x i)` (`N ≥ 1`) is a
finite linear combination of Dirac masses over the Cartesian product of the empirical supports. -/
private theorem eq_sum_dirac_of_isMultiCoupling_empiricalMeasure {N m d : ℕ} [NeZero N]
    {x : Fin N → Fin m → EuclideanSpace ℝ (Fin d)}
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.Measure.IsMultiCoupling γ (fun i ↦ empiricalMeasure (x i))) :
    ∃ S : Finset (Fin N → EuclideanSpace ℝ (Fin d)),
      (∀ z ∈ S, ∀ i, z i ∈ Set.range (x i)) ∧
      γ = ∑ z ∈ S, γ {z} • Measure.dirac z := by
  classical
  let S : Finset (Fin N → EuclideanSpace ℝ (Fin d)) :=
    Fintype.piFinset fun i ↦ Finset.univ.image (x i)
  have hS_mem : ∀ z, z ∈ S ↔ ∀ i, z i ∈ Set.range (x i) := fun z ↦ by simp [S, Fintype.mem_piFinset]
  have hcompl_null : γ (S : Set (Fin N → EuclideanSpace ℝ (Fin d)))ᶜ = 0 := by
    have hsub : (S : Set (Fin N → EuclideanSpace ℝ (Fin d)))ᶜ ⊆
        ⋃ i : Fin N, Function.eval i ⁻¹' (Set.range (x i))ᶜ := by
      intro z hz; rw [Set.mem_compl_iff, Finset.mem_coe, hS_mem, not_forall] at hz
      obtain ⟨i, hi⟩ := hz; exact Set.mem_iUnion.mpr ⟨i, hi⟩
    refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun i ↦ ?_)
    have hmeas : MeasurableSet (Set.range (x i))ᶜ :=
      (Set.finite_range (x i)).isClosed.measurableSet.compl
    rw [← Measure.map_apply (measurable_pi_apply i) hmeas, hγ.marginal_eq i, empiricalMeasure_def,
      TauCeti.Probability.empiricalFiniteMeasure_apply hmeas]
    simp [Set.indicator_of_notMem]
  refine ⟨S, fun z hz ↦ (hS_mem z).mp hz, ?_⟩
  have hfin : IsFiniteMeasure γ := by
    refine ⟨?_⟩
    have huniv : γ Set.univ = (γ.map (Function.eval 0)) Set.univ := by
      rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ, Set.preimage_univ]
    rw [huniv, hγ.marginal_eq 0]; exact measure_lt_top _ _
  ext t ht
  have ht_split : γ t = γ (t ∩ S) := by
    have hdiff : γ (t \ S) = 0 := measure_mono_null (Set.sdiff_subset_compl t S) hcompl_null
    rw [← measure_inter_add_sdiff t S.measurableSet, hdiff, add_zero]
  have hinter : t ∩ (S : Set (Fin N → EuclideanSpace ℝ (Fin d))) =
      ⋃ z ∈ S, if z ∈ t then ({z} : Set (Fin N → EuclideanSpace ℝ (Fin d))) else ∅ := by
    ext z; by_cases hzt : z ∈ t <;> by_cases hzS : z ∈ S <;> simp [hzt, hzS]
  rw [ht_split, hinter, measure_biUnion_finset]
  · simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ ht, Set.indicator_apply, Pi.one_apply]
    exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
  · intro z₁ _ z₂ _ hne; dsimp [Function.onFun]; split_ifs <;> simp [hne]
  · intro z _; split_ifs; · exact measurableSet_singleton z
    · exact MeasurableSet.empty

/-- Any real-valued cost function `c` (without measurability assumptions) is integrable with respect
to every multi-coupling `γ` of empirical marginals `fun i ↦ empiricalMeasure (x i)` (`N ≥ 1`). -/
theorem integrable_of_isMultiCoupling_empiricalMeasure {N m d : ℕ} [NeZero N]
    {x : Fin N → Fin m → EuclideanSpace ℝ (Fin d)}
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.Measure.IsMultiCoupling γ (fun i ↦ empiricalMeasure (x i)))
    (c : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) :
    Integrable c γ := by
  have hfin : IsFiniteMeasure γ := by
    refine ⟨?_⟩
    rw [show γ Set.univ = (γ.map (Function.eval 0)) Set.univ by
      rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ, Set.preimage_univ],
      hγ.marginal_eq 0]
    exact measure_lt_top _ _
  obtain ⟨S, -, hγS⟩ := eq_sum_dirac_of_isMultiCoupling_empiricalMeasure hγ
  rw [hγS]
  exact integrable_finsetSum_measure.mpr fun z _ ↦
    (integrable_dirac (by simp)).smul_measure (measure_ne_top γ {z})

/-- For empirical marginals `fun i ↦ empiricalMeasure (x i)` (`N ≥ 1`), optimality of `γ` for any
cost `c` reduces to `γ ∈ Π(μ)` and `∫ z, c z ∂γ ≤ ∫ z, c z ∂γ'` over all `γ' ∈ Π(μ)`. -/
theorem isOptimalMultiCoupling_empiricalMeasure_iff {N m d : ℕ} [NeZero N]
    {x : Fin N → Fin m → EuclideanSpace ℝ (Fin d)}
    {c : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} :
    IsOptimalMultiCoupling c (fun i ↦ empiricalMeasure (x i)) γ ↔
      TauCeti.Measure.IsMultiCoupling γ (fun i ↦ empiricalMeasure (x i)) ∧
        ∀ γ', TauCeti.Measure.IsMultiCoupling γ' (fun i ↦ empiricalMeasure (x i)) →
          ∫ z, c z ∂γ ≤ ∫ z, c z ∂γ' := by
  constructor
  · rintro ⟨hγ, -, hmin⟩
    exact ⟨hγ, fun γ' hγ' ↦ hmin γ' hγ' (integrable_of_isMultiCoupling_empiricalMeasure hγ' c)⟩
  · rintro ⟨hγ, hmin⟩
    exact ⟨hγ, integrable_of_isMultiCoupling_empiricalMeasure hγ c,
      fun γ' hγ' _ ↦ hmin γ' hγ'⟩

/-- A measure `γ` is a **Monge solution** to the multi-marginal optimal transport problem for cost
`c` and marginals `μ` if it is both a Monge multi-coupling and an optimal multi-coupling. -/
def IsMongeSolution {N d : ℕ} [NeZero N] (c : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))) : Prop :=
  IsMongeMultiCoupling μ γ ∧ IsOptimalMultiCoupling c μ γ

/-- Definitional unfolding of `IsMongeSolution`. -/
theorem isMongeSolution_def {N d : ℕ} [NeZero N] (c : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))) :
    IsMongeSolution c μ γ = (IsMongeMultiCoupling μ γ ∧ IsOptimalMultiCoupling c μ γ) := by rfl

/-- Logical characterization of `IsMongeSolution`. -/
@[simp, grind =]
theorem isMongeSolution_iff {N d : ℕ} [NeZero N] {c : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} :
    IsMongeSolution c μ γ ↔ IsMongeMultiCoupling μ γ ∧ IsOptimalMultiCoupling c μ γ := Iff.rfl

/-- The multi-marginal optimal transport problem for cost `c` and marginals `μ` **admits a Monge
solution** if there exists a measure `γ` satisfying `IsMongeSolution c μ γ`. -/
def HasMongeSolution {N d : ℕ} [NeZero N] (c : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ γ, IsMongeSolution c μ γ

/-- Definitional unfolding of `HasMongeSolution`. -/
theorem hasMongeSolution_def {N d : ℕ} [NeZero N] (c : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))) :
    HasMongeSolution c μ = ∃ γ, IsMongeSolution c μ γ := by rfl

/-- Logical characterization of `HasMongeSolution`. -/
@[simp, grind =]
theorem hasMongeSolution_iff {N d : ℕ} [NeZero N] {c : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} :
    HasMongeSolution c μ ↔ ∃ γ, IsMongeSolution c μ γ := Iff.rfl

/-- The multi-marginal quadratic cost $c(x_1,\dots,x_N) = \sum_{i,j=1}^N \|x_i - x_j\|^2$. -/
def quadraticMultiCost {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, ‖x i - x j‖ ^ 2

/-- Definitional unfolding of `quadraticMultiCost`. -/
theorem quadraticMultiCost_def {N d : ℕ} :
    quadraticMultiCost (N := N) (d := d) =
      fun x ↦ ∑ i : Fin N, ∑ j : Fin N, ‖x i - x j‖ ^ 2 := by rfl

/-- Pointwise evaluation of `quadraticMultiCost`. -/
@[simp, grind =]
theorem quadraticMultiCost_apply {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    quadraticMultiCost x = ∑ i : Fin N, ∑ j : Fin N, ‖x i - x j‖ ^ 2 := by rfl

/-- The halved multi-marginal quadratic cost $\frac{1}{2}\sum_{i,j=1}^N \|x_i - x_j\|^2 =
\sum_{i < j} \|x_i - x_j\|^2$. -/
def halfQuadraticMultiCost {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 : ℝ)⁻¹ * quadraticMultiCost x

/-- Definitional unfolding of `halfQuadraticMultiCost`. -/
theorem halfQuadraticMultiCost_def {N d : ℕ} :
    halfQuadraticMultiCost (N := N) (d := d) =
      fun x ↦ (2 : ℝ)⁻¹ * quadraticMultiCost x := by rfl

/-- Pointwise evaluation of `halfQuadraticMultiCost`. -/
@[simp, grind =]
theorem halfQuadraticMultiCost_apply {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    halfQuadraticMultiCost x = (2 : ℝ)⁻¹ * quadraticMultiCost x := by rfl

/-- The negative squared norm of the sum cost
$c(x_1,\dots,x_N) = -\left\|\sum_{i=1}^N x_i\right\|^2$ (Gangbo–Święch equivalent quadratic
objective). -/
def negSumSqMultiCost {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  -‖∑ i : Fin N, x i‖ ^ 2

/-- Definitional unfolding of `negSumSqMultiCost`. -/
theorem negSumSqMultiCost_def {N d : ℕ} :
    negSumSqMultiCost (N := N) (d := d) = fun x ↦ -‖∑ i : Fin N, x i‖ ^ 2 := by rfl

/-- Pointwise evaluation of `negSumSqMultiCost`. -/
@[simp, grind =]
theorem negSumSqMultiCost_apply {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    negSumSqMultiCost x = -‖∑ i : Fin N, x i‖ ^ 2 := by rfl

/-- `halfQuadraticMultiCost x` equals the sum of squared pairwise distances over strictly ordered
index pairs `i < j`. -/
theorem halfQuadraticMultiCost_eq_sum_lt {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    halfQuadraticMultiCost x =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), ‖x i - x j‖ ^ 2 := by
  have hsplit : ∀ i : Fin N, ∑ j : Fin N, ‖x i - x j‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (i < ·), ‖x i - x j‖ ^ 2 +
        ∑ j ∈ Finset.univ.filter (· ≤ i), ‖x i - x j‖ ^ 2 := fun i ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·)]; congr 2; ext j; simp
  have hle : ∀ i : Fin N, ∑ j ∈ Finset.univ.filter (· ≤ i), ‖x i - x j‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (· < i), ‖x i - x j‖ ^ 2 := fun i ↦ by
    have hflt : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
      ext j; simp [le_iff_eq_or_lt, eq_comm]
    rw [hflt, Finset.sum_insert (by simp)]; simp
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), ‖x i - x j‖ ^ 2) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), ‖x i - x j‖ ^ 2 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
  rw [halfQuadraticMultiCost_apply, quadraticMultiCost_apply]
  simp_rw [hsplit, hle]; rw [Finset.sum_add_distrib, hswap]; ring

/-- Expansion of `quadraticMultiCost x` into marginal squared norms minus twice the squared norm of
the sum:
$\sum_{i,j=1}^N \|x_i - x_j\|^2 = 2N\sum_{i=1}^N \|x_i\|^2 - 2\left\|\sum_{i=1}^N x_i\right\|^2$.
-/
theorem quadraticMultiCost_eq_sub_norm_sum_sq {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    quadraticMultiCost x =
      2 * (N : ℝ) * (∑ i : Fin N, ‖x i‖ ^ 2) - 2 * ‖∑ i : Fin N, x i‖ ^ 2 := by
  rw [quadraticMultiCost_apply]
  simp_rw [norm_sub_sq_real, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h1 : (∑ i : Fin N, ∑ _j : Fin N, ‖x i‖ ^ 2) = (N : ℝ) * ∑ i : Fin N, ‖x i‖ ^ 2 := by
    simp [Finset.mul_sum]
  have h2 : (∑ _i : Fin N, ∑ j : Fin N, ‖x j‖ ^ 2) = (N : ℝ) * ∑ i : Fin N, ‖x i‖ ^ 2 := by simp
  have hsum_sq : ‖∑ i : Fin N, x i‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ⟪x i, x j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  have hinner : (∑ i : Fin N, ∑ j : Fin N, 2 * ⟪x i, x j⟫) =
      2 * ∑ i : Fin N, ∑ j : Fin N, ⟪x i, x j⟫ := by simp_rw [← Finset.mul_sum]
  rw [h1, h2, hinner, ← hsum_sq]; ring

/-- For `N ≥ 1`, `quadraticMultiCost x` equals $2N$ times the sum of squared deviations from the
configuration barycenter $\bar{x} = \frac{1}{N}\sum_{j=1}^N x_j$. -/
theorem quadraticMultiCost_eq_sum_norm_sub_mean_sq {N d : ℕ} [NeZero N]
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    quadraticMultiCost x =
      2 * (N : ℝ) * ∑ i : Fin N, ‖(N : ℝ)⁻¹ • (∑ j : Fin N, x j) - x i‖ ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let w : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
  have hw : ∑ i : Fin N, w i = 1 := by simp [w, hN]
  have hvar := Finset.univ.sum_mul_norm_sub_sq_eq hw (0 : EuclideanSpace ℝ (Fin d)) x
  simp only [w, zero_sub, norm_neg, ← Finset.mul_sum, ← Finset.smul_sum] at hvar
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), mul_pow] at hvar
  have hvarN := congrArg (fun t : ℝ ↦ 2 * (N : ℝ) ^ 2 * t) hvar
  rw [quadraticMultiCost_eq_sub_norm_sum_sq]
  have h1 : 2 * (N : ℝ) ^ 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i‖ ^ 2) =
      2 * (N : ℝ) * ∑ i : Fin N, ‖x i‖ ^ 2 := by field_simp [hN]
  have h2 : 2 * (N : ℝ) ^ 2 *
      (((N : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin N, x i‖ ^ 2 +
        (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(N : ℝ)⁻¹ • (∑ j : Fin N, x j) - x i‖ ^ 2) =
      2 * ‖∑ i : Fin N, x i‖ ^ 2 +
        2 * (N : ℝ) * ∑ i : Fin N, ‖(N : ℝ)⁻¹ • (∑ j : Fin N, x j) - x i‖ ^ 2 := by
    field_simp [hN]
  linarith

/-- Under finite second moments on the marginals `μ i`, `quadraticMultiCost` is integrable against
every multi-coupling `γ ∈ Π(μ)`. -/
theorem integrable_quadraticMultiCost_of_isMultiCoupling {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, MemLp id 2 (μ i)) {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    Integrable quadraticMultiCost γ := by
  refine (hγ.integrable_sum_mul_norm_sum_smul_sub_sq hμ (fun _ ↦ 2 * (N : ℝ))
    (fun _ ↦ (N : ℝ)⁻¹)).congr (.of_forall fun x ↦ ?_)
  simp only [quadraticMultiCost_eq_sum_norm_sub_mean_sq, Finset.mul_sum, Finset.smul_sum]

/-- Under finite second moments on the marginals `μ i`, `negSumSqMultiCost` is integrable against
every multi-coupling `γ ∈ Π(μ)`. -/
theorem integrable_negSumSqMultiCost_of_isMultiCoupling {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 2 (μ i)) {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    Integrable negSumSqMultiCost γ := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
  have hsum : MemLp (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin N, x i) 2 γ := by
    simpa using hγ.memLp_sum_smul_sub hμ (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0)
  exact ((memLp_two_iff_integrable_sq_norm hsum.aestronglyMeasurable).mp hsum).neg

/-- Under finite second moments on the marginals `μ i`, the integral of `quadraticMultiCost` against
any `γ ∈ Π(μ)` equals a marginal-only second-moment constant plus twice the integral of
`negSumSqMultiCost`. -/
theorem integral_quadraticMultiCost_eq_sub {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 2 (μ i)) {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    ∫ x, quadraticMultiCost x ∂γ =
      2 * (N : ℝ) * (∑ i : Fin N, ∫ y, ‖y‖ ^ 2 ∂μ i) + 2 * ∫ x, negSumSqMultiCost x ∂γ := by
  have hsq_i : ∀ i : Fin N,
      Integrable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ ‖x i‖ ^ 2) γ := fun i ↦
    (memLp_two_iff_integrable_sq_norm (hγ.memLp_comp_eval i (hμ i)).aestronglyMeasurable).mp
      (hγ.memLp_comp_eval i (hμ i))
  have hsum_i := integrable_finsetSum Finset.univ fun i _ ↦ hsq_i i
  have hneg := integrable_negSumSqMultiCost_of_isMultiCoupling hμ hγ
  have hcongr : quadraticMultiCost =
      fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
        2 * (N : ℝ) * (∑ i : Fin N, ‖x i‖ ^ 2) + 2 * negSumSqMultiCost x := by
    funext x; rw [quadraticMultiCost_eq_sub_norm_sum_sq, negSumSqMultiCost_apply]; ring
  rw [hcongr, integral_add (hsum_i.const_mul _) (hneg.const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ ↦ hsq_i i]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦
    hγ.integral_comp_eval i (f := fun y ↦ ‖y‖ ^ 2) (by fun_prop)

/-- Optimality for `halfQuadraticMultiCost` is equivalent to optimality for `quadraticMultiCost`. -/
theorem isOptimalMultiCoupling_halfQuadraticMultiCost_iff {N d : ℕ}
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} :
    IsOptimalMultiCoupling halfQuadraticMultiCost μ γ ↔
      IsOptimalMultiCoupling quadraticMultiCost μ γ := by
  have hint : ∀ ρ : Measure (Fin N → EuclideanSpace ℝ (Fin d)),
      Integrable halfQuadraticMultiCost ρ ↔ Integrable quadraticMultiCost ρ := fun ρ ↦
    ⟨fun h ↦ (h.const_mul (2 : ℝ)).congr (.of_forall fun x ↦ by
        dsimp only; rw [halfQuadraticMultiCost_apply]; ring),
     fun h ↦ by rw [halfQuadraticMultiCost_def]; exact h.const_mul (2 : ℝ)⁻¹⟩
  have hint_eq : ∀ ρ : Measure (Fin N → EuclideanSpace ℝ (Fin d)),
      ∫ x, halfQuadraticMultiCost x ∂ρ = (2 : ℝ)⁻¹ * ∫ x, quadraticMultiCost x ∂ρ := fun ρ ↦ by
    simp_rw [halfQuadraticMultiCost_apply]; exact integral_const_mul _ _
  refine ⟨fun ⟨hγ, hI, hmin⟩ ↦ ⟨hγ, (hint γ).mp hI, fun γ' hγ' hI' ↦ ?_⟩,
    fun ⟨hγ, hI, hmin⟩ ↦ ⟨hγ, (hint γ).mpr hI, fun γ' hγ' hI' ↦ ?_⟩⟩
  · have hle := hmin γ' hγ' ((hint γ').mpr hI'); rw [hint_eq γ, hint_eq γ'] at hle; linarith
  · have hle := hmin γ' hγ' ((hint γ').mp hI'); rw [hint_eq γ, hint_eq γ']; linarith

/-- Under finite second moments on `μ`, optimality for `negSumSqMultiCost` ($-\|\sum_i x_i\|^2$) is
equivalent to optimality for `quadraticMultiCost` ($\sum_{i,j} \|x_i - x_j\|^2$). -/
theorem isOptimalMultiCoupling_negSumSqMultiCost_iff {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 2 (μ i)) {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} :
    IsOptimalMultiCoupling negSumSqMultiCost μ γ ↔
      IsOptimalMultiCoupling quadraticMultiCost μ γ := by
  constructor
  · rintro ⟨hγ, -, hmin⟩
    refine ⟨hγ, integrable_quadraticMultiCost_of_isMultiCoupling hμ hγ, fun γ' hγ' _ ↦ ?_⟩
    have hle := hmin γ' hγ' (integrable_negSumSqMultiCost_of_isMultiCoupling hμ hγ')
    rw [integral_quadraticMultiCost_eq_sub hμ hγ, integral_quadraticMultiCost_eq_sub hμ hγ']
    linarith
  · rintro ⟨hγ, -, hmin⟩
    refine ⟨hγ, integrable_negSumSqMultiCost_of_isMultiCoupling hμ hγ, fun γ' hγ' _ ↦ ?_⟩
    have hle := hmin γ' hγ' (integrable_quadraticMultiCost_of_isMultiCoupling hμ hγ')
    rw [integral_quadraticMultiCost_eq_sub hμ hγ, integral_quadraticMultiCost_eq_sub hμ hγ'] at hle
    linarith

/-- Pointwise conversion between the equal-weight `ℝ≥0∞` barycentric integrand and
`quadraticMultiCost`. -/
private theorem barycentricLintegral_eq_ofReal_integral_quadraticMultiCost {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, MemLp id 2 (μ i)) {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))}
    (hγ : TauCeti.Measure.IsMultiCoupling γ μ) :
    ∫⁻ x, ∑ i : Fin N,
        ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
          edist (∑ j : Fin N, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) • x j) (x i) ^ 2) ∂γ =
      ENNReal.ofReal ((2 * (N : ℝ) ^ 2)⁻¹ * ∫ x, quadraticMultiCost x ∂γ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hint : Integrable (fun x ↦ (2 * (N : ℝ) ^ 2)⁻¹ * quadraticMultiCost x) γ :=
    (integrable_quadraticMultiCost_of_isMultiCoupling hμ hγ).const_mul _
  rw [← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
  refine lintegral_congr fun x ↦ ?_
  rw [quadraticMultiCost_eq_sum_norm_sub_mean_sq]
  have hscale : (2 * (N : ℝ) ^ 2)⁻¹ *
      (2 * (N : ℝ) * ∑ i : Fin N, ‖(N : ℝ)⁻¹ • (∑ j : Fin N, x j) - x i‖ ^ 2) =
      ∑ i : Fin N, (N : ℝ)⁻¹ * ‖(N : ℝ)⁻¹ • (∑ j : Fin N, x j) - x i‖ ^ 2 := by
    rw [← Finset.mul_sum]; field_simp [hNpos.ne']
  rw [hscale, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_mul (by positivity), edist_dist, dist_eq_norm,
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
  congr 1; · simp
  · congr 2; simp [Finset.smul_sum]

/-- Under finite second moments on `μ`, `IsOptimalMultiCoupling quadraticMultiCost μ γ` is
equivalent to minimizing the equal-weight `ℝ≥0∞` barycentric `lintegral` functional over `Π(μ)`. -/
theorem isOptimalMultiCoupling_quadraticMultiCost_iff_isMinOn_barycentricLintegral {N d : ℕ}
    [NeZero N] {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, MemLp id 2 (μ i)) {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} :
    IsOptimalMultiCoupling quadraticMultiCost μ γ ↔
      TauCeti.Measure.IsMultiCoupling γ μ ∧
        IsMinOn
          (fun γ' ↦ ∫⁻ x, ∑ i : Fin N,
            ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
              edist (∑ j : Fin N, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) • x j) (x i) ^ 2) ∂γ')
          {γ' | TauCeti.Measure.IsMultiCoupling γ' μ} γ := by
  have hNpos : (0 : ℝ) < 2 * (N : ℝ) ^ 2 := by
    have : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N); positivity
  have hnonneg : ∀ γ' : Measure (Fin N → EuclideanSpace ℝ (Fin d)),
      0 ≤ (2 * (N : ℝ) ^ 2)⁻¹ * ∫ x, quadraticMultiCost x ∂γ' := fun _ ↦
    mul_nonneg (inv_nonneg.mpr hNpos.le) (integral_nonneg fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  constructor
  · rintro ⟨hγ, -, hmin⟩
    refine ⟨hγ, isMinOn_iff.mpr fun γ' (hγ' : TauCeti.Measure.IsMultiCoupling γ' μ) ↦ ?_⟩
    rw [barycentricLintegral_eq_ofReal_integral_quadraticMultiCost hμ hγ,
      barycentricLintegral_eq_ofReal_integral_quadraticMultiCost hμ hγ']
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (hmin γ' hγ' (integrable_quadraticMultiCost_of_isMultiCoupling hμ hγ'))
      (inv_nonneg.mpr hNpos.le))
  · rintro ⟨hγ, hmin⟩
    refine ⟨hγ, integrable_quadraticMultiCost_of_isMultiCoupling hμ hγ, fun γ' hγ' _ ↦ ?_⟩
    have hle := isMinOn_iff.mp hmin γ' hγ'
    rw [barycentricLintegral_eq_ofReal_integral_quadraticMultiCost hμ hγ,
      barycentricLintegral_eq_ofReal_integral_quadraticMultiCost hμ hγ',
      ENNReal.ofReal_le_ofReal_iff (hnonneg γ')] at hle
    exact (mul_le_mul_iff_right₀ (inv_pos.mpr hNpos)).mp hle

/-- Coordinatewise translation `x i ↦ x i - c i` preserves `IsMongeMultiCoupling`. -/
theorem isMongeMultiCoupling_map_sub_iff {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    (c : Fin N → EuclideanSpace ℝ (Fin d))
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} :
    IsMongeMultiCoupling (fun i ↦ (μ i).map (fun z ↦ z - c i)) (γ.map (fun x i ↦ x i - c i)) ↔
      IsMongeMultiCoupling μ γ := by
  let subMap : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun x i ↦ x i - c i
  let addMap : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun x i ↦ x i + c i
  have hsub_meas : Measurable subMap :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i).sub measurable_const
  have hadd_meas : Measurable addMap :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i).add measurable_const
  have hadd_sub : addMap ∘ subMap = id := by funext x i; simp [addMap, subMap]
  have haux : ∀ {ν : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
      {η : Measure (Fin N → EuclideanSpace ℝ (Fin d))}
      (a : Fin N → EuclideanSpace ℝ (Fin d)),
      IsMongeMultiCoupling ν η →
        IsMongeMultiCoupling (fun i ↦ (ν i).map (fun z ↦ z + a i))
          (η.map (fun x i ↦ x i + a i)) := by
    intro ν η a ⟨hη, T, hT, hT0, hmap⟩
    let T' : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun i z ↦ if i = 0 then z else T i (z - a 0) + a i
    have hT'_meas : ∀ i, Measurable (T' i) := fun i ↦ by
      dsimp [T']; split_ifs; · exact measurable_id
      · exact ((hT i).comp (measurable_id.sub measurable_const)).add measurable_const
    refine ⟨hη.map (fun i z ↦ z + a i) (fun _ ↦ measurable_id.add measurable_const),
      T', hT'_meas, by funext z; simp [T'], ?_⟩
    dsimp only
    rw [hmap, mongePlan_def, mongePlan_def,
      Measure.map_map (f := fun z i ↦ T i z) (g := fun x i ↦ x i + a i)
        (Measurable.of_eval fun i ↦ (measurable_pi_apply i).add measurable_const)
        (Measurable.of_eval hT),
      Measure.map_map (f := fun z ↦ z + a 0) (g := fun z i ↦ T' i z)
        (Measurable.of_eval hT'_meas) (measurable_id.add measurable_const)]
    congr 1; funext z i; dsimp [T', Function.comp_apply]
    split_ifs with hi; · subst hi; simp [hT0]
    · simp
  constructor
  · intro h
    have h' := haux c h
    have hμ_eq : (fun i ↦ ((μ i).map (fun z ↦ z - c i)).map (fun z ↦ z + c i)) = μ := by
      funext i
      rw [Measure.map_map (f := fun z ↦ z - c i) (g := fun z ↦ z + c i)
        (measurable_id.add measurable_const) (measurable_id.sub measurable_const)]
      have hid : ((fun z ↦ z + c i) ∘ (fun z ↦ z - c i) : EuclideanSpace ℝ (Fin d) → _) = id := by
        funext z; simp
      rw [hid, Measure.map_id]
    have hγ_eq : (γ.map subMap).map addMap = γ := by
      rw [Measure.map_map hadd_meas hsub_meas, hadd_sub, Measure.map_id]
    simpa [subMap, addMap, hμ_eq, hγ_eq] using h'
  · intro h
    simpa [subMap, sub_eq_add_neg] using haux (-c) h

/-- Shifting each coordinate by a deterministic vector `c i` shifts the integral of
`quadraticMultiCost` against any `γ ∈ Π(μ)` by an additive constant depending only on the marginals
`μ` and `c`, hence preserves `IsOptimalMultiCoupling quadraticMultiCost`. -/
theorem isOptimalMultiCoupling_quadraticMultiCost_map_sub_iff {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 2 (μ i)) (c : Fin N → EuclideanSpace ℝ (Fin d))
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} :
    IsOptimalMultiCoupling quadraticMultiCost (fun i ↦ (μ i).map (fun z ↦ z - c i))
        (γ.map (fun x i ↦ x i - c i)) ↔
      IsOptimalMultiCoupling quadraticMultiCost μ γ := by
  have haux : ∀ {ν : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
      [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, MemLp id 2 (ν i))
      (a : Fin N → EuclideanSpace ℝ (Fin d))
      {η : Measure (Fin N → EuclideanSpace ℝ (Fin d))},
      IsOptimalMultiCoupling quadraticMultiCost ν η →
        IsOptimalMultiCoupling quadraticMultiCost (fun i ↦ (ν i).map (fun z ↦ z + a i))
          (η.map (fun x i ↦ x i + a i)) := by
    rintro ν _ hν a η ⟨hη, -, hmin⟩
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    let w : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
    have hw : ∑ i : Fin N, w i = 1 := by simp [w, hN]
    have ha_meas : ∀ i : Fin N, Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z + a i) :=
      fun _ ↦ measurable_id.add measurable_const
    let addA : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
      fun x i ↦ x i + a i
    let subA : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
      fun x i ↦ x i - a i
    have haddA : Measurable addA :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i).add measurable_const
    have hsubA : Measurable subA :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i).sub measurable_const
    have hνa_prob : ∀ i, IsProbabilityMeasure ((ν i).map (fun z ↦ z + a i)) := fun i ↦
      (Measure.isProbabilityMeasure_map_iff (ha_meas i).aemeasurable).mpr inferInstance
    have hνa_mem : ∀ i, MemLp id 2 ((ν i).map (fun z ↦ z + a i)) := fun i ↦
      (memLp_map_measure_iff aestronglyMeasurable_id (ha_meas i).aemeasurable).mpr
        ((hν i).add (memLp_const (a i)))
    have hcost_scale : ∀ ρ : Measure (Fin N → EuclideanSpace ℝ (Fin d)),
        ∫ x, quadraticMultiCost x ∂ρ =
          2 * (N : ℝ) ^ 2 * ∫ x, ∑ i : Fin N, w i * ‖∑ j : Fin N, w j • x j - x i‖ ^ 2 ∂ρ := by
      intro ρ; rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [w]; rw [quadraticMultiCost_eq_sum_norm_sub_mean_sq, ← Finset.mul_sum,
        Finset.smul_sum]; field_simp [hN]
    have hW_eq : ∀ {ρ : Measure (Fin N → EuclideanSpace ℝ (Fin d))}
        (hρ : TauCeti.Measure.IsMultiCoupling ρ ν),
        ∫ y, ‖∑ j : Fin N, w j • (y j - ∫ z, z ∂(ν j).map (fun u ↦ u + a j))‖ ^ 2 ∂(ρ.map addA) =
          ∫ x, ‖∑ j : Fin N, w j • (x j - ∫ z, z ∂ν j)‖ ^ 2 ∂ρ := fun hρ ↦ by
      have : IsProbabilityMeasure _ := hρ.isProbabilityMeasure 0
      have hmean_a : ∀ j : Fin N, ∫ z, z ∂(ν j).map (fun u ↦ u + a j) = (∫ z, z ∂ν j) + a j := by
        intro j
        have h1 : ∫ z, z ∂(ν j).map (fun u ↦ u + a j) = ∫ u, (u + a j) ∂ν j :=
          integral_map (ha_meas j).aemeasurable aestronglyMeasurable_id
        have hi_id : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ u) (ν j) :=
          (hν j).integrable one_le_two
        rw [h1, integral_add hi_id (integrable_const _), integral_const, probReal_univ, one_smul]
      have hcont : Continuous (fun y : Fin N → EuclideanSpace ℝ (Fin d) ↦
          ‖∑ j : Fin N, w j • (y j - ∫ z, z ∂(ν j).map (fun u ↦ u + a j))‖ ^ 2) := by fun_prop
      rw [integral_map haddA.aemeasurable hcont.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun x ↦ by simp_rw [addA, hmean_a,
        add_sub_add_right_eq_sub])
    have hηa : TauCeti.Measure.IsMultiCoupling (η.map addA) (fun i ↦ (ν i).map (fun z ↦ z + a i)) :=
      hη.map _ ha_meas
    refine ⟨hηa, integrable_quadraticMultiCost_of_isMultiCoupling hνa_mem hηa, fun γ' hγ' _ ↦ ?_⟩
    have hγ'_sub : TauCeti.Measure.IsMultiCoupling (γ'.map subA) ν := by
      have htmp := hγ'.map (fun i z ↦ z - a i) (fun _ ↦ measurable_id.sub measurable_const)
      have hν_eq : (fun i ↦ ((ν i).map (fun z ↦ z + a i)).map (fun z ↦ z - a i)) = ν := by
        funext i
        rw [Measure.map_map (f := fun z ↦ z + a i) (g := fun z ↦ z - a i)
          (measurable_id.sub measurable_const) (ha_meas i)]
        have hid : ((fun z ↦ z - a i) ∘ (fun z ↦ z + a i) : EuclideanSpace ℝ (Fin d) → _) = id := by
          funext z; simp
        rw [hid, Measure.map_id]
      rwa [hν_eq] at htmp
    have hγ'_back : (γ'.map subA).map addA = γ' := by
      rw [Measure.map_map haddA hsubA]
      have hid : addA ∘ subA = id := by funext x i; simp [addA, subA]
      rw [hid, Measure.map_id]
    have hle := hmin (γ'.map subA) hγ'_sub
      (integrable_quadraticMultiCost_of_isMultiCoupling hν hγ'_sub)
    have hN2pos : (0 : ℝ) < 2 * (N : ℝ) ^ 2 := by
      have : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N); positivity
    rw [hcost_scale η, hcost_scale (γ'.map subA), mul_le_mul_iff_right₀ hN2pos,
      hη.integral_sum_mul_norm_sum_smul_sub_sq hν hw,
      hγ'_sub.integral_sum_mul_norm_sum_smul_sub_sq hν hw] at hle
    rw [hcost_scale (η.map addA), hcost_scale γ', mul_le_mul_iff_right₀ hN2pos,
      hηa.integral_sum_mul_norm_sum_smul_sub_sq hνa_mem hw,
      hγ'.integral_sum_mul_norm_sum_smul_sub_sq hνa_mem hw,
      ← hγ'_back, hW_eq hη, hW_eq hγ'_sub]
    linarith
  have hμ_sub_prob : ∀ i, IsProbabilityMeasure ((μ i).map (fun z ↦ z - c i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_id.sub measurable_const).aemeasurable).mpr
      inferInstance
  have hμ_sub_mem : ∀ i, MemLp id 2 ((μ i).map (fun z ↦ z - c i)) := fun i ↦
    (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_id.sub measurable_const).aemeasurable).mpr ((hμ i).sub (memLp_const (c i)))
  constructor
  · intro h
    have h' := haux hμ_sub_mem c h
    have hμ_eq : (fun i ↦ ((μ i).map (fun z ↦ z - c i)).map (fun z ↦ z + c i)) = μ := by
      funext i
      rw [Measure.map_map (f := fun z ↦ z - c i) (g := fun z ↦ z + c i)
        (measurable_id.add measurable_const) (measurable_id.sub measurable_const)]
      have hid : ((fun z ↦ z + c i) ∘ (fun z ↦ z - c i) : EuclideanSpace ℝ (Fin d) → _) = id := by
        funext z; simp
      rw [hid, Measure.map_id]
    let subC : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
      fun x i ↦ x i - c i
    let addC : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
      fun x i ↦ x i + c i
    have hsubC : Measurable subC :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i).sub measurable_const
    have haddC : Measurable addC :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i).add measurable_const
    have hγ_eq : (γ.map subC).map addC = γ := by
      rw [Measure.map_map haddC hsubC]
      have hid : addC ∘ subC = id := by funext x i; simp [addC, subC]
      rw [hid, Measure.map_id]
    change IsOptimalMultiCoupling quadraticMultiCost _ ((γ.map subC).map addC) at h'
    rwa [hμ_eq, hγ_eq] at h'
  · intro h
    simpa [sub_eq_add_neg] using haux hμ (-c) h

/-- Coordinatewise translation `x i ↦ x i - c i` preserves `IsMongeSolution quadraticMultiCost`. -/
theorem isMongeSolution_quadraticMultiCost_map_sub_iff {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 2 (μ i)) (c : Fin N → EuclideanSpace ℝ (Fin d))
    {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))} :
    IsMongeSolution quadraticMultiCost (fun i ↦ (μ i).map (fun z ↦ z - c i))
        (γ.map (fun x i ↦ x i - c i)) ↔
      IsMongeSolution quadraticMultiCost μ γ := by
  rw [isMongeSolution_iff, isMongeSolution_iff, isMongeMultiCoupling_map_sub_iff,
    isOptimalMultiCoupling_quadraticMultiCost_map_sub_iff hμ]

/-! ### 4. Wasserstein Barycenters and Agueh–Carlier Bridges -/

/-- A measure `ν` on `EuclideanSpace ℝ (Fin d)` is an equal-weight **`2`-Wasserstein barycenter**
of marginals `μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))` if `ν` is a probability measure with
finite second moment, the weighted squared Wasserstein objective is finite, and `ν` minimizes
`∑ i : Fin N, (N : ℝ≥0∞)⁻¹ * wassersteinEDist 2 ν' (μ i) ^ 2` over all probability measures `ν'`.
-/
def IsWassersteinBarycenter {N d : ℕ} (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure ν ∧ TauCeti.HasFiniteMoment 2 ν ∧
    (∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) * TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ)) ≠ ∞ ∧
    ∀ ν' : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν' →
      ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) * TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ) ≤
        ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) * TauCeti.wassersteinEDist 2 ν' (μ i) ^ (2 : ℝ)

/-- Definitional unfolding of `IsWassersteinBarycenter`. -/
theorem isWassersteinBarycenter_def {N d : ℕ} (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    IsWassersteinBarycenter μ ν =
      (IsProbabilityMeasure ν ∧ TauCeti.HasFiniteMoment 2 ν ∧
        (∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) * TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ)) ≠ ∞ ∧
        ∀ ν' : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν' →
          ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) * TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ) ≤
            ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) * TauCeti.wassersteinEDist 2 ν' (μ i) ^ (2 : ℝ)) := by rfl

/-- Logical characterization of `IsWassersteinBarycenter`. -/
@[simp, grind =]
theorem isWassersteinBarycenter_iff {N d : ℕ} {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} :
    IsWassersteinBarycenter μ ν ↔
      IsProbabilityMeasure ν ∧ TauCeti.HasFiniteMoment 2 ν ∧
        (∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) * TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ)) ≠ ∞ ∧
        ∀ ν' : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν' →
          ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) * TauCeti.wassersteinEDist 2 ν (μ i) ^ (2 : ℝ) ≤
            ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) * TauCeti.wassersteinEDist 2 ν' (μ i) ^ (2 : ℝ) :=
  Iff.rfl

/-- A set `A` of measures on `EuclideanSpace ℝ (Fin d)` is **barycentrically convex** (with
equal-weight `2`-Wasserstein barycenters) if for every `N ≥ 1` and every `N`-tuple `μ` of marginals
in `A`, every `2`-Wasserstein barycenter `ν` of `μ` belongs to `A`. -/
def IsBarycentricallyConvex {d : ℕ} (A : Set (Measure (EuclideanSpace ℝ (Fin d)))) : Prop :=
  ∀ (N : ℕ) [NeZero N] (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))),
    (∀ i, μ i ∈ A) → ∀ ν, IsWassersteinBarycenter μ ν → ν ∈ A

/-- Definitional unfolding of `IsBarycentricallyConvex`. -/
theorem isBarycentricallyConvex_def {d : ℕ} (A : Set (Measure (EuclideanSpace ℝ (Fin d)))) :
    IsBarycentricallyConvex A =
      ∀ (N : ℕ) [NeZero N] (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))),
        (∀ i, μ i ∈ A) → ∀ ν, IsWassersteinBarycenter μ ν → ν ∈ A := by rfl

/-- Logical characterization of `IsBarycentricallyConvex`. -/
@[simp, grind =]
theorem isBarycentricallyConvex_iff {d : ℕ} {A : Set (Measure (EuclideanSpace ℝ (Fin d)))} :
    IsBarycentricallyConvex A ↔
      ∀ (N : ℕ) [NeZero N] (μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))),
        (∀ i, μ i ∈ A) → ∀ ν, IsWassersteinBarycenter μ ν → ν ∈ A :=
  Iff.rfl

/-- Equivalence between `IsWassersteinBarycenter` and `TauCeti.IsFrechetBarycenter 2` on
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))` for finite-second-moment probability
marginals (`N ≥ 1`). -/
theorem isWassersteinBarycenter_iff_isFrechetBarycenter {N d : ℕ} [NeZero N]
    {μ : Fin N → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    IsWassersteinBarycenter
        (fun i ↦ ((μ i : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))))
        ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) ↔
      TauCeti.IsFrechetBarycenter 2
        (∑ i : Fin N, ((N : ℝ≥0)⁻¹) • Measure.dirac (μ i)) ν := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let w : Fin N → ℝ≥0 := fun _ ↦ (N : ℝ≥0)⁻¹
  have hw_coe : ∀ i : Fin N, (w i : ℝ≥0∞) = (N : ℝ≥0∞)⁻¹ := fun _ ↦ by simp [w]
  have hval_ne_top : ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) *
      TauCeti.wassersteinEDist 2
        ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d)))
        ((μ i : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) ^ (2 : ℝ) ≠ ∞ := by
    simpa [hw_coe] using
      (TauCeti.WassersteinSpace.sum_mul_wassersteinEDist_rpow_ne_top
        (X := EuclideanSpace ℝ (Fin d)) (p := 2) (w := w) μ ν)
  constructor
  · rintro ⟨-, -, -, hmin⟩
    rw [TauCeti.WassersteinSpace.isFrechetBarycenter_sum_smul_dirac_iff_isMinOn
      (X := EuclideanSpace ℝ (Fin d)) (p := 2) (w := w) ENNReal.ofNat_ne_top μ ν,
      isMinOn_univ_iff]
    intro z
    simpa [hw_coe] using hmin
      ((z : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))) inferInstance
  · intro hbar
    have hmin :=
      TauCeti.WassersteinSpace.isMinOn_sum_mul_wassersteinEDist_rpow_of_isFrechetBarycenter
        (X := EuclideanSpace ℝ (Fin d)) (p := 2) (w := w) ENNReal.ofNat_ne_top hbar
    refine ⟨inferInstance, ν.hasFiniteMoment, hval_ne_top, fun ν' hν' ↦ ?_⟩
    simpa [hw_coe] using isMinOn_iff.mp hmin ν' hν'

/-- **Agueh–Carlier forward bridge**: for probability marginals `μ` with finite second moments
(`N ≥ 1`), pushing any optimal multi-coupling `γ` for `quadraticMultiCost` forward along the
coordinate average `x ↦ (N : ℝ)⁻¹ • ∑ i, x i` produces an equal-weight `2`-Wasserstein barycenter of
`μ`. -/
theorem isWassersteinBarycenter_map_mean_of_isOptimalMultiCoupling {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 2 (μ i)) {γ : Measure (Fin N → EuclideanSpace ℝ (Fin d))}
    (hγ : IsOptimalMultiCoupling quadraticMultiCost μ γ) :
    IsWassersteinBarycenter μ
      (γ.map (fun x ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, x i)) := by
  have hN0 : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let w : Fin N → ℝ≥0 := fun _ ↦ (N : ℝ≥0)⁻¹
  have hw : ∑ i : Fin N, w i = 1 := by simp [w, hN0]
  have hμ_mom : ∀ i, TauCeti.HasFiniteMoment 2 (μ i) := fun i ↦
    TauCeti.hasFiniteMoment_def.mpr
      ⟨0, (memLp_congr_eNorm aestronglyMeasurable_id measurable_edist_right.aestronglyMeasurable
        (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])).mp (hμ i)⟩
  obtain ⟨hγ_coup, hmin_bary⟩ :=
    (isOptimalMultiCoupling_quadraticMultiCost_iff_isMinOn_barycentricLintegral hμ).mp hγ
  have : IsProbabilityMeasure γ := hγ_coup.isProbabilityMeasure 0
  have hmean_meas : Measurable (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin N, (w j : ℝ) • x j) := by fun_prop
  have hmean_eq : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, x i) =
      (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin N, (w j : ℝ) • x j) := by
    funext x; simp [w, Finset.smul_sum]
  rw [hmean_eq]
  have hprob_bar : IsProbabilityMeasure (γ.map (fun x ↦ ∑ j : Fin N, (w j : ℝ) • x j)) :=
    (Measure.isProbabilityMeasure_map_iff hmean_meas.aemeasurable).mpr inferInstance
  have hmem_mean : MemLp (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin N, (w j : ℝ) • x j) 2 γ := by
    simpa using hγ_coup.memLp_sum_smul_sub hμ (fun j ↦ (w j : ℝ)) (fun _ ↦ 0)
  have hmem_bar : MemLp id 2 (γ.map (fun x ↦ ∑ j : Fin N, (w j : ℝ) • x j)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmean_meas.aemeasurable).mpr hmem_mean
  have hmom_bar : TauCeti.HasFiniteMoment 2
      (γ.map (fun x ↦ ∑ j : Fin N, (w j : ℝ) • x j)) :=
    TauCeti.hasFiniteMoment_def.mpr
      ⟨0, (memLp_congr_eNorm aestronglyMeasurable_id measurable_edist_right.aestronglyMeasurable
        (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])).mp hmem_bar⟩
  have hmin_bar := TauCeti.isMinOn_sum_mul_wassersteinEDist_sq_map hw hγ_coup hmin_bary
  have hcoe_w : (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) = (N : ℝ≥0∞)⁻¹ := by simp
  have hval_ne_top : ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) *
      TauCeti.wassersteinEDist 2
        (γ.map (fun x ↦ ∑ j : Fin N, (w j : ℝ) • x j)) (μ i) ^ (2 : ℝ) ≠ ∞ := by
    refine ne_of_lt (ENNReal.sum_lt_top.mpr fun i _ ↦ ?_)
    have h1 : ((N : ℝ≥0∞)⁻¹) ≠ ∞ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))
    have h2 : TauCeti.wassersteinEDist 2
        (γ.map (fun x ↦ ∑ j : Fin N, (w j : ℝ) • x j)) (μ i) ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist hmom_bar).mp (hμ_mom i)
    exact ENNReal.mul_lt_top h1.lt_top (ENNReal.rpow_lt_top_of_nonneg zero_le_two h2)
  refine ⟨hprob_bar, hmom_bar, hval_ne_top, fun ν' hν' ↦ ?_⟩
  have h2pow : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ (2 : ℕ) := fun a ↦ by
    rw [← ENNReal.rpow_natCast]; norm_num
  have hle := isMinOn_iff.mp hmin_bar ν' hν'
  dsimp only [w] at hle
  rw [hcoe_w] at hle
  simp_rw [h2pow]
  exact hle

/-- **Agueh–Carlier converse bridge on empirical marginals**: if `μ i ∈ empiricalMeasures m d` for
all `i` (`N ≥ 1`, `m ≥ 1`), `μ 0 ∈ strictEmpiricalMeasures m d` (so the first marginal is uniform on
$m$ distinct points), and `μ` admits a `2`-Wasserstein barycenter `ν ∈ empiricalMeasures m d`, then
the multi-marginal optimal transport problem for `quadraticMultiCost` and `μ` admits a Monge
solution. -/
theorem hasMongeSolution_of_empirical_isWassersteinBarycenter {N m d : ℕ} [NeZero N] [NeZero m]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i ∈ empiricalMeasures m d) (hμ₀ : μ 0 ∈ strictEmpiricalMeasures m d)
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν_bary : IsWassersteinBarycenter μ ν) (hν_emp : ν ∈ empiricalMeasures m d) :
    HasMongeSolution quadraticMultiCost μ := by
  classical
  obtain ⟨x₀, hx₀_inj, hμ₀_eq⟩ := hμ₀
  choose x' hx' using fun i ↦ hμ i
  let x : Fin N → Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ if i = 0 then x₀ else x' i
  have hx_eq : ∀ i, empiricalMeasure (x i) = μ i := fun i ↦ by
    dsimp [x]; split_ifs with hi; · subst hi; exact hμ₀_eq.symm
    · exact hx' i
  obtain ⟨y, rfl⟩ := hν_emp
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ by rw [← hx_eq i]; infer_instance
  have hμ_mem : ∀ i, MemLp id 2 (μ i) := fun i ↦ by
    rw [← hx_eq i]; exact memLp_id_two_empiricalMeasure (x i)
  have h2pow : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ (2 : ℕ) := fun a ↦ by
    rw [← ENNReal.rpow_natCast]; norm_num
  let τ : Fin N → Equiv.Perm (Fin m) := fun i ↦ optimalEmpiricalPerm y (x i)
  have hτ : ∀ i : Fin N,
      TauCeti.wassersteinEDist 2 (empiricalMeasure y) (μ i) ^ (2 : ℝ) =
        ENNReal.ofReal ((m : ℝ)⁻¹ * ∑ k : Fin m, ‖y k - x i (τ i k)‖ ^ 2) := by
    intro i
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
    rw [← hx_eq i, h2pow, empiricalMeasure_eq_empiricalMeasureOfFintype y,
      empiricalMeasure_eq_empiricalMeasureOfFintype (x i),
      wassersteinEDist_two_empiricalMeasureOfFintype_sq, ← optimalEmpiricalPerm_cost_eq]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hm_pos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  let σ : Fin N → Equiv.Perm (Fin m) := fun i ↦ if i = 0 then 1 else τ i * (τ 0)⁻¹
  have hσ₀ : σ 0 = 1 := by simp [σ]
  have hσ_apply : ∀ i k, x i (σ i (τ 0 k)) = x i (τ i k) := fun i k ↦ by
    dsimp [σ]; split_ifs with hi; · subst hi; simp
    · simp [Equiv.Perm.mul_apply]
  let γ := permMultiPlan x σ
  have hmonge : IsMongeMultiCoupling μ γ := by
    have hinj : Function.Injective (x 0) := by dsimp [x]; exact hx₀_inj
    simpa only [hx_eq] using isMongeMultiCoupling_permMultiPlan (x := x) hinj hσ₀
  refine ⟨γ, hmonge, ?_⟩
  rw [isOptimalMultiCoupling_quadraticMultiCost_iff_isMinOn_barycentricLintegral hμ_mem]
  refine ⟨hmonge.isMultiCoupling,
    isMinOn_iff.mpr fun γ' (hγ' : TauCeti.Measure.IsMultiCoupling γ' μ) ↦ ?_⟩
  let w : Fin N → ℝ≥0 := fun _ ↦ (N : ℝ≥0)⁻¹
  have hmean_meas : Measurable (fun z : Fin N → EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin N, (w j : ℝ) • z j) := by fun_prop
  have : IsProbabilityMeasure γ' := hγ'.isProbabilityMeasure 0
  have hprob_γ' : IsProbabilityMeasure (γ'.map (fun z ↦ ∑ j : Fin N, (w j : ℝ) • z j)) :=
    (Measure.isProbabilityMeasure_map_iff hmean_meas.aemeasurable).mpr inferInstance
  have hlower : ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) *
        TauCeti.wassersteinEDist 2 (empiricalMeasure y) (μ i) ^ (2 : ℝ) ≤
      ∫⁻ z, ∑ i : Fin N,
        ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
          edist (∑ j : Fin N, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) • z j) (z i) ^ 2) ∂γ' := by
    have h1 := hν_bary.2.2.2 (γ'.map (fun z ↦ ∑ j : Fin N, (w j : ℝ) • z j)) hprob_γ'
    have h2 := TauCeti.sum_mul_wassersteinEDist_sq_map_le (w := w) hγ'
    have hcoe_w : ((N : ℝ≥0∞)⁻¹) = (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by simp
    refine h1.trans ?_
    dsimp only [w] at h2 ⊢
    simp_rw [hcoe_w, h2pow]
    exact h2
  have hupper : ∫⁻ z, ∑ i : Fin N,
        ((((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
          edist (∑ j : Fin N, (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) • z j) (z i) ^ 2) ∂γ ≤
      ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) *
        TauCeti.wassersteinEDist 2 (empiricalMeasure y) (μ i) ^ (2 : ℝ) := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    rw [barycentricLintegral_eq_ofReal_integral_quadraticMultiCost hμ_mem hmonge.isMultiCoupling]
    have hint_γ : ∫ z, quadraticMultiCost z ∂γ =
        (m : ℝ)⁻¹ * ∑ k : Fin m, quadraticMultiCost (fun i ↦ x i (τ i k)) := by
      rw [integral_permMultiPlan, smul_eq_mul]; congr 1
      refine (Equiv.sum_comp (τ 0)
        (fun k ↦ quadraticMultiCost (fun i ↦ x i (σ i k)))).symm.trans ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; funext i; exact hσ_apply i k
    have hbary_sum : ∑ i : Fin N, ((N : ℝ≥0∞)⁻¹) *
        TauCeti.wassersteinEDist 2 (empiricalMeasure y) (μ i) ^ (2 : ℝ) =
        ENNReal.ofReal ((N : ℝ)⁻¹ * (m : ℝ)⁻¹ *
          ∑ k : Fin m, ∑ i : Fin N, ‖y k - x i (τ i k)‖ ^ 2) := by
      have hterm : ∀ i : Fin N,
          ((N : ℝ≥0∞)⁻¹) * TauCeti.wassersteinEDist 2 (empiricalMeasure y) (μ i) ^ (2 : ℝ) =
            ENNReal.ofReal ((N : ℝ)⁻¹ * ((m : ℝ)⁻¹ * ∑ k : Fin m, ‖y k - x i (τ i k)‖ ^ 2)) := by
        intro i
        rw [hτ i, ENNReal.ofReal_mul (p := (N : ℝ)⁻¹) (by positivity),
          ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      congr 1; rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, mul_assoc]
    rw [hint_γ, hbary_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpt_le : ∀ k : Fin m,
        (2 * (N : ℝ) ^ 2)⁻¹ * quadraticMultiCost (fun i ↦ x i (τ i k)) ≤
          (N : ℝ)⁻¹ * ∑ i : Fin N, ‖y k - x i (τ i k)‖ ^ 2 := fun k ↦ by
      have hw_real : ∑ i : Fin N, (N : ℝ)⁻¹ = 1 := by simp [hN_pos.ne']
      have hmin_pt := Finset.univ.sum_mul_norm_sub_sq_eq hw_real (y k) (fun i ↦ x i (τ i k))
      have hnn : 0 ≤ ‖y k - ∑ j : Fin N, (N : ℝ)⁻¹ • x j (τ j k)‖ ^ 2 := sq_nonneg _
      rw [quadraticMultiCost_eq_sum_norm_sub_mean_sq]
      have hscale : (2 * (N : ℝ) ^ 2)⁻¹ *
          (2 * (N : ℝ) * ∑ i : Fin N,
            ‖(N : ℝ)⁻¹ • (∑ j : Fin N, x j (τ j k)) - x i (τ i k)‖ ^ 2) =
          ∑ i : Fin N, (N : ℝ)⁻¹ *
            ‖(∑ j : Fin N, (N : ℝ)⁻¹ • x j (τ j k)) - x i (τ i k)‖ ^ 2 := by
        simp_rw [← Finset.smul_sum, ← Finset.mul_sum]; field_simp [hN_pos.ne']
      rw [hscale, Finset.mul_sum]; linarith
    calc
      (2 * (N : ℝ) ^ 2)⁻¹ * ((m : ℝ)⁻¹ * ∑ k : Fin m, quadraticMultiCost (fun i ↦ x i (τ i k)))
          = (m : ℝ)⁻¹ * ∑ k : Fin m,
              (2 * (N : ℝ) ^ 2)⁻¹ * quadraticMultiCost (fun i ↦ x i (τ i k)) := by
            rw [← Finset.mul_sum]; ring
      _ ≤ (m : ℝ)⁻¹ * ∑ k : Fin m, (N : ℝ)⁻¹ * ∑ i : Fin N, ‖y k - x i (τ i k)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpt_le k) (by positivity)
      _ = (N : ℝ)⁻¹ * (m : ℝ)⁻¹ * ∑ k : Fin m, ∑ i : Fin N, ‖y k - x i (τ i k)‖ ^ 2 := by
            rw [← Finset.mul_sum]; ring
  exact hupper.trans hlower

end Papers.arxiv_2401_12417
