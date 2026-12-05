module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, M. Paul Laiu, Martin
   Frank, Cory D. Hauck, "Structure-preserving neural networks for the regularized entropy-based
   closure of the Boltzmann moment system", arXiv:2404.14312 (v1),
   https://arxiv.org/abs/2404.14312v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2404_14312.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial

/-!
# Unregularized Moment Entropy Divergence on the 1D Slab

This module formalizes the unregularized Maxwell–Boltzmann moment entropy functional, the
explicit Dirac-sequence weak convergence and entropy divergence construction on the
one-dimensional slab `[-1, 1]`, and the boundary divergence of the unregularized moment entropy
as reduced normalized moments approach the boundary of the reduced realizable set. All results
are proved unconditionally under standard Lean axioms.

## Main declarations

- `unregEntropy`: infimal Maxwell–Boltzmann kinetic entropy over admissible densities realizing a
  given moment vector.
- `slabDiracSupport`, `slabDiracSeq`, `slabMultiDiracSeq`: explicit shrinking-interval Dirac
  sequences and finite positive linear combinations thereof on `[-1, 1]`.
- `tendsto_integral_mul_slabDiracSeq`, `integral_mbEntropy_slabDiracSeq`,
  `tendsto_mbEntropy_slabDiracSeq`, `tendsto_mbEntropy_slabMultiDiracSeq`: weak convergence to
  point masses and divergence of the Maxwell–Boltzmann entropy to `+∞`.
- `polyMomentBasis`: polynomial moment basis `v ↦ [p₀(v), …, pₙ(v)]ᵀ` on the 1D slab.
- `reducedRealizableSet_polyMomentBasis_nonempty`, `reducedRealizableSet_convex`,
  `reducedRealizableSet_polyMomentBasis_isBounded`,
  `reducedRealizableSet_polyMomentBasis_interior_nonempty`: geometric properties of the reduced
  realizable set.
- `tendsto_unregEntropy_frontier_slab`: divergence of `unregEntropy` to `+∞` as reduced moments
  approach any frontier point of the reduced realizable set.

## Source correspondence

Corresponds to Section 2.3 (Theorem `theo_diverging_entropy`, lines 349–351) and Appendix A
(lines 1494–1544) of `arXiv:2404.14312v1`.
-/

@[expose] public section

namespace Papers.arxiv_2404_14312

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

private lemma slabMeasure_eq : slabMeasure = (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1) :=
  rfl

private lemma momentVec_eq {V : Type*} [MeasurableSpace V] {n : ℕ} (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (g : V → ℝ) :
    momentVec μ m g = ∫ v, g v • m v ∂μ :=
  rfl

/-! ### Unregularized Maxwell–Boltzmann moment entropy -/

section UnregEntropy

variable {V : Type*} [MeasurableSpace V] {n : ℕ}

/-- Unregularized Maxwell–Boltzmann moment entropy
`h(u) = inf {∫ η(g) dμ : g admissible, ⟨m g⟩ = u}`. -/
noncomputable def unregEntropy (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  sInf {r : ℝ | ∃ g, IsAdmissibleDensity μ m g ∧ momentVec μ m g = u ∧
    r = ∫ v, mbEntropy (g v) ∂μ}

theorem unregEntropy_def (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    unregEntropy μ m u =
      sInf {r : ℝ | ∃ g, IsAdmissibleDensity μ m g ∧ momentVec μ m g = u ∧
        r = ∫ v, mbEntropy (g v) ∂μ} :=
  rfl

/-- Continuity of the Maxwell–Boltzmann entropy density `x ↦ x log x - x` on `ℝ`. -/
theorem continuous_mbEntropy : Continuous mbEntropy :=
  Real.continuous_mul_log.sub continuous_id

/-- Convexity inequality for `mbEntropy` on `[0, ∞)`. -/
theorem mbEntropy_convex_comb_le {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    mbEntropy (a * x + b * y) ≤ a * mbEntropy x + b * mbEntropy y := by
  have hxy : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  rcases hxy.eq_or_lt with h0 | hpos
  · rw [← h0, mbEntropy_zero]
    have hax : a * x = 0 := by nlinarith [mul_nonneg ha hx, mul_nonneg hb hy]
    have hby : b * y = 0 := by nlinarith [mul_nonneg ha hx, mul_nonneg hb hy]
    have ha_term : a * mbEntropy x = 0 := by
      rcases mul_eq_zero.mp hax with rfl | rfl <;> simp
    have hb_term : b * mbEntropy y = 0 := by
      rcases mul_eq_zero.mp hby with rfl | rfl <;> simp
    linarith
  · set z := Real.log (a * x + b * y)
    have h1 := mbEntropy_add_mbDual_ge hx z
    have h2 := mbEntropy_add_mbDual_ge hy z
    have hexp : mbDual z = a * x + b * y := by
      rw [mbDual_def, Real.exp_log hpos]
    rw [hexp] at h1 h2
    have h1' := mul_le_mul_of_nonneg_left h1 ha
    have h2' := mul_le_mul_of_nonneg_left h2 hb
    have hsum : (a * x + b * y) * z ≤
        a * mbEntropy x + b * mbEntropy y + (a + b) * (a * x + b * y) := by
      linarith
    rw [hab, one_mul] at hsum
    rw [mbEntropy_def]
    linarith

/-- On a finite measure space, the entropy values of admissible densities realizing `u` are
bounded below by `-μ(V)`. -/
theorem unregEntropy_bddBelow {μ : Measure V} [IsFiniteMeasure μ]
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    BddBelow {r : ℝ | ∃ g, IsAdmissibleDensity μ m g ∧ momentVec μ m g = u ∧
      r = ∫ v, mbEntropy (g v) ∂μ} := by
  refine ⟨-μ.real Set.univ, ?_⟩
  rintro r ⟨g, hg, -, rfl⟩
  have hle : ∫ _ : V, (-1 : ℝ) ∂μ ≤ ∫ v, mbEntropy (g v) ∂μ :=
    integral_mono (integrable_const (-1 : ℝ)) hg.2.2 (fun v ↦ mbEntropy_ge_neg_one (hg.1 v))
  simpa using hle

/-- If every admissible density realizing `u ∈ realizableSet μ m` has entropy at least `R`, then
`R ≤ unregEntropy μ m u`. -/
theorem unregEntropy_ge_of_forall {μ : Measure V}
    {m : V → EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hu : u ∈ realizableSet μ m)
    (hR : ∀ g, IsAdmissibleDensity μ m g → momentVec μ m g = u →
      R ≤ ∫ v, mbEntropy (g v) ∂μ) :
    R ≤ unregEntropy μ m u := by
  rcases hu with ⟨g₀, hg₀, hmg₀⟩
  refine le_csInf ⟨∫ v, mbEntropy (g₀ v) ∂μ, g₀, hg₀, hmg₀, rfl⟩ ?_
  rintro r ⟨g, hg, hmg, rfl⟩
  exact hR g hg hmg

/-- Upper bound `unregEntropy μ m u ≤ ∫ η(g) dμ` for any admissible density `g` realizing `u` on a
finite measure space. -/
theorem unregEntropy_le_integral {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))} {u : EuclideanSpace ℝ (Fin (n + 1))} {g : V → ℝ}
    (hg : IsAdmissibleDensity μ m g) (hmg : momentVec μ m g = u) :
    unregEntropy μ m u ≤ ∫ v, mbEntropy (g v) ∂μ :=
  csInf_le (unregEntropy_bddBelow m u) ⟨g, hg, hmg, rfl⟩

end UnregEntropy

/-! ### Dirac sequences on the 1D slab and entropy divergence -/

section SlabDirac

/-- Shrinking subinterval `B_k^{v₀} ⊆ [-1, 1]` of length `1 / (k + 1)` containing `v₀`. -/
noncomputable def slabDiracSupport (v₀ : ℝ) (k : ℕ) : Set ℝ :=
  if v₀ + ((k : ℝ) + 1)⁻¹ ≤ 1 then
    Set.Icc v₀ (v₀ + ((k : ℝ) + 1)⁻¹)
  else
    Set.Icc (1 - ((k : ℝ) + 1)⁻¹) 1

/-- Explicit slab Dirac sequence `f_k(v) = (k + 1) · 1_{B_k^{v₀}}(v)` approximating `δ_{v₀}` on
`[-1, 1]`. -/
noncomputable def slabDiracSeq (v₀ : ℝ) (k : ℕ) : ℝ → ℝ :=
  (slabDiracSupport v₀ k).indicator (fun _ ↦ (k : ℝ) + 1)

private lemma inv_natCast_add_one_pos (k : ℕ) : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by
  positivity

private lemma inv_natCast_add_one_le_one (k : ℕ) : ((k : ℝ) + 1)⁻¹ ≤ 1 := by
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])

theorem slabDiracSupport_subset_Icc {v₀ : ℝ} (hv₀ : v₀ ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    slabDiracSupport v₀ k ⊆ Set.Icc (-1 : ℝ) 1 := by
  unfold slabDiracSupport
  split_ifs with h
  · exact Set.Icc_subset_Icc hv₀.1 h
  · have hle : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_natCast_add_one_le_one k
    exact Set.Icc_subset_Icc (by linarith) le_rfl

theorem mem_slabDiracSupport {v₀ : ℝ} (hv₀ : v₀ ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    v₀ ∈ slabDiracSupport v₀ k := by
  unfold slabDiracSupport
  split_ifs with h
  · exact ⟨le_rfl, by linarith [inv_natCast_add_one_pos k]⟩
  · exact ⟨by linarith, hv₀.2⟩

theorem slabDiracSupport_measurableSet (v₀ : ℝ) (k : ℕ) :
    MeasurableSet (slabDiracSupport v₀ k) := by
  unfold slabDiracSupport
  split_ifs <;> exact measurableSet_Icc

theorem slabMeasure_slabDiracSupport {v₀ : ℝ} (hv₀ : v₀ ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    slabMeasure (slabDiracSupport v₀ k) = ENNReal.ofReal ((k : ℝ) + 1)⁻¹ := by
  rw [slabMeasure_eq, Measure.restrict_apply (slabDiracSupport_measurableSet v₀ k),
    Set.inter_eq_left.mpr (slabDiracSupport_subset_Icc hv₀ k)]
  unfold slabDiracSupport
  split_ifs with h
  · rw [Real.volume_Icc]
    ring_nf
  · rw [Real.volume_Icc]
    ring_nf

theorem slabMeasure_real_slabDiracSupport {v₀ : ℝ} (hv₀ : v₀ ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    slabMeasure.real (slabDiracSupport v₀ k) = ((k : ℝ) + 1)⁻¹ := by
  rw [Measure.real_def, slabMeasure_slabDiracSupport hv₀ k,
    ENNReal.toReal_ofReal (inv_natCast_add_one_pos k).le]

theorem abs_sub_le_of_mem_slabDiracSupport {v₀ v : ℝ} (hv₀ : v₀ ∈ Set.Icc (-1 : ℝ) 1)
    {k : ℕ} (hv : v ∈ slabDiracSupport v₀ k) :
    |v - v₀| ≤ ((k : ℝ) + 1)⁻¹ := by
  unfold slabDiracSupport at hv
  split_ifs at hv with h
  · rw [abs_sub_le_iff]
    exact ⟨by linarith [hv.2], by linarith [hv.1, inv_natCast_add_one_pos k]⟩
  · rw [abs_sub_le_iff]
    exact ⟨by linarith [hv.2, hv₀.1, h], by linarith [hv.1, hv₀.2]⟩

theorem slabDiracSeq_nonneg (v₀ : ℝ) (k : ℕ) (v : ℝ) : 0 ≤ slabDiracSeq v₀ k v := by
  unfold slabDiracSeq
  exact Set.indicator_nonneg (fun _ _ ↦ by positivity) v

theorem slabDiracSeq_integrable (v₀ : ℝ) (k : ℕ) :
    Integrable (slabDiracSeq v₀ k) slabMeasure := by
  have : IsFiniteMeasure slabMeasure := isFiniteMeasure_slabMeasure
  exact (integrable_const ((k : ℝ) + 1)).indicator (slabDiracSupport_measurableSet v₀ k)

theorem integral_slabDiracSeq {v₀ : ℝ} (hv₀ : v₀ ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    ∫ v, slabDiracSeq v₀ k v ∂slabMeasure = 1 := by
  rw [slabDiracSeq, integral_indicator (slabDiracSupport_measurableSet v₀ k),
    setIntegral_const, smul_eq_mul, slabMeasure_real_slabDiracSupport hv₀ k]
  exact inv_mul_cancel₀ (by positivity)

private lemma integrable_mul_slabDiracSeq {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-1 : ℝ) 1)) (v₀ : ℝ) (k : ℕ) :
    Integrable (fun v ↦ φ v * slabDiracSeq v₀ k v) slabMeasure := by
  have : IsFiniteMeasure slabMeasure := isFiniteMeasure_slabMeasure
  have hφ_int : Integrable φ slabMeasure := by
    rw [slabMeasure_eq]
    exact hφ.integrableOn_Icc
  have hmeas : AEStronglyMeasurable (fun v ↦ φ v * slabDiracSeq v₀ k v) slabMeasure :=
    hφ_int.aestronglyMeasurable.mul (slabDiracSeq_integrable v₀ k).aestronglyMeasurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine Integrable.of_bound hmeas (max C 0 * ((k : ℝ) + 1)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  have hφv : ‖φ v‖ ≤ max C 0 := (hC v hv).trans (le_max_left C 0)
  have hdv : ‖slabDiracSeq v₀ k v‖ ≤ (k : ℝ) + 1 := by
    rw [Real.norm_of_nonneg (slabDiracSeq_nonneg v₀ k v)]
    unfold slabDiracSeq
    by_cases hmem : v ∈ slabDiracSupport v₀ k
    · simp [hmem]
    · simp only [Set.indicator_of_notMem hmem]
      positivity
  rw [norm_mul]
  exact mul_le_mul hφv hdv (norm_nonneg _) (le_max_right C 0)

/-- Weak convergence of the slab Dirac sequence `slabDiracSeq v₀ k` to the Dirac measure at `v₀`
tested against any function continuous on `[-1, 1]`. -/
theorem tendsto_integral_mul_slabDiracSeq {v₀ : ℝ} (hv₀ : v₀ ∈ Set.Icc (-1 : ℝ) 1)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc (-1 : ℝ) 1)) :
    Tendsto (fun k ↦ ∫ v, φ v * slabDiracSeq v₀ k v ∂slabMeasure) atTop (𝓝 (φ v₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.mp hφ v₀ hv₀ (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : ∫ v, φ v₀ * slabDiracSeq v₀ k v ∂slabMeasure = φ v₀ := by
    rw [integral_const_mul, integral_slabDiracSeq hv₀ k, mul_one]
  have hint1 : Integrable (fun v ↦ φ v * slabDiracSeq v₀ k v) slabMeasure :=
    integrable_mul_slabDiracSeq hφ v₀ k
  have hint2 : Integrable (fun v ↦ φ v₀ * slabDiracSeq v₀ k v) slabMeasure :=
    (slabDiracSeq_integrable v₀ k).const_mul (φ v₀)
  have hdiff : (∫ v, φ v * slabDiracSeq v₀ k v ∂slabMeasure) - φ v₀ =
      ∫ v, (φ v - φ v₀) * slabDiracSeq v₀ k v ∂slabMeasure := by
    conv_lhs => rw [← h1]
    rw [← integral_sub hint1 hint2]
    congr 1; ext v; ring
  rw [hdiff]
  have hle1 : |∫ v, (φ v - φ v₀) * slabDiracSeq v₀ k v ∂slabMeasure| ≤
      ∫ v, |(φ v - φ v₀) * slabDiracSeq v₀ k v| ∂slabMeasure := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun v ↦ (φ v - φ v₀) * slabDiracSeq v₀ k v)
  have hint_abs : Integrable (fun v ↦ |(φ v - φ v₀) * slabDiracSeq v₀ k v|) slabMeasure := by
    have hsub : Integrable (fun v ↦ (φ v - φ v₀) * slabDiracSeq v₀ k v) slabMeasure := by
      have heq : (fun v ↦ (φ v - φ v₀) * slabDiracSeq v₀ k v) =
          fun v ↦ φ v * slabDiracSeq v₀ k v - φ v₀ * slabDiracSeq v₀ k v := by
        ext v; ring
      rw [heq]
      exact hint1.sub hint2
    exact hsub.abs
  have hle2 : ∫ v, |(φ v - φ v₀) * slabDiracSeq v₀ k v| ∂slabMeasure ≤
      ∫ v, (ε / 2) * slabDiracSeq v₀ k v ∂slabMeasure := by
    refine integral_mono hint_abs ((slabDiracSeq_integrable v₀ k).const_mul (ε / 2)) (fun v ↦ ?_)
    rw [abs_mul, abs_of_nonneg (slabDiracSeq_nonneg v₀ k v)]
    by_cases hmem : v ∈ slabDiracSupport v₀ k
    · have hv_icc : v ∈ Set.Icc (-1 : ℝ) 1 := slabDiracSupport_subset_Icc hv₀ k hmem
      have hdist : dist v v₀ < δ := by
        rw [Real.dist_eq]
        have hkN : ((k : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by
          gcongr
        have h1div : ((N : ℝ) + 1)⁻¹ < δ := by
          simpa [one_div] using hN
        exact (abs_sub_le_of_mem_slabDiracSupport hv₀ hmem).trans_lt (hkN.trans_lt h1div)
      have hφ_lt : |φ v - φ v₀| < ε / 2 := by
        simpa [Real.dist_eq] using hcont v hv_icc hdist
      exact mul_le_mul_of_nonneg_right hφ_lt.le (slabDiracSeq_nonneg v₀ k v)
    · simp [slabDiracSeq, hmem]
  have hval : ∫ v, (ε / 2) * slabDiracSeq v₀ k v ∂slabMeasure = ε / 2 := by
    rw [integral_const_mul, integral_slabDiracSeq hv₀ k, mul_one]
  linarith

private lemma mbEntropy_mul_slabDiracSeq_eq (c v₀ : ℝ) (k : ℕ) :
    (fun v ↦ mbEntropy (c * slabDiracSeq v₀ k v)) =
      (slabDiracSupport v₀ k).indicator (fun _ ↦ mbEntropy (c * ((k : ℝ) + 1))) := by
  ext v
  unfold slabDiracSeq
  by_cases hmem : v ∈ slabDiracSupport v₀ k <;> simp [hmem]

private lemma integral_mbEntropy_mul_slabDiracSeq {v₀ : ℝ} (hv₀ : v₀ ∈ Set.Icc (-1 : ℝ) 1)
    (c : ℝ) (k : ℕ) :
    ∫ v, mbEntropy (c * slabDiracSeq v₀ k v) ∂slabMeasure =
      c * (Real.log (c * ((k : ℝ) + 1)) - 1) := by
  rw [mbEntropy_mul_slabDiracSeq_eq, integral_indicator (slabDiracSupport_measurableSet v₀ k),
    setIntegral_const, smul_eq_mul, slabMeasure_real_slabDiracSupport hv₀ k, mbEntropy_def]
  have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hpos]

/-- Exact Maxwell–Boltzmann entropy of the slab Dirac sequence `slabDiracSeq v₀ k`. -/
theorem integral_mbEntropy_slabDiracSeq {v₀ : ℝ} (hv₀ : v₀ ∈ Set.Icc (-1 : ℝ) 1) (k : ℕ) :
    ∫ v, mbEntropy (slabDiracSeq v₀ k v) ∂slabMeasure = Real.log ((k : ℝ) + 1) - 1 := by
  have h := integral_mbEntropy_mul_slabDiracSeq hv₀ 1 k
  simpa using h

/-- Divergence to `+∞` of the Maxwell–Boltzmann entropy along `slabDiracSeq v₀ k`. -/
theorem tendsto_mbEntropy_slabDiracSeq {v₀ : ℝ} (hv₀ : v₀ ∈ Set.Icc (-1 : ℝ) 1) :
    Tendsto (fun k ↦ ∫ v, mbEntropy (slabDiracSeq v₀ k v) ∂slabMeasure) atTop atTop := by
  simp_rw [integral_mbEntropy_slabDiracSeq hv₀]
  have hnat : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (Real.tendsto_log_atTop.comp hnat).atTop_add tendsto_const_nhds

/-- Finite linear combination `∑ i, c i · slabDiracSeq (pts i) k` approximating a finite sum of
Dirac point masses on `[-1, 1]`. -/
noncomputable def slabMultiDiracSeq {l : ℕ} (c pts : Fin l → ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  ∑ i : Fin l, c i * slabDiracSeq (pts i) k v

theorem slabMultiDiracSeq_nonneg {l : ℕ} {c pts : Fin l → ℝ} (hc : ∀ i, 0 ≤ c i)
    (k : ℕ) (v : ℝ) :
    0 ≤ slabMultiDiracSeq c pts k v :=
  Finset.sum_nonneg (fun i _ ↦ mul_nonneg (hc i) (slabDiracSeq_nonneg (pts i) k v))

/-- Weak convergence of `slabMultiDiracSeq` to `∑ i, c i δ_{pts i}` on `[-1, 1]`. -/
theorem tendsto_integral_mul_slabMultiDiracSeq {l : ℕ} {c pts : Fin l → ℝ}
    (hpts : ∀ i, pts i ∈ Set.Icc (-1 : ℝ) 1)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc (-1 : ℝ) 1)) :
    Tendsto (fun k ↦ ∫ v, φ v * slabMultiDiracSeq c pts k v ∂slabMeasure)
      atTop (𝓝 (∑ i : Fin l, c i * φ (pts i))) := by
  have heq : (fun k ↦ ∫ v, φ v * slabMultiDiracSeq c pts k v ∂slabMeasure) =
      fun k ↦ ∑ i : Fin l, c i * ∫ v, φ v * slabDiracSeq (pts i) k v ∂slabMeasure := by
    ext k
    have hmul : (fun v ↦ φ v * slabMultiDiracSeq c pts k v) =
        fun v ↦ ∑ i : Fin l, c i * (φ v * slabDiracSeq (pts i) k v) := by
      ext v
      simp only [slabMultiDiracSeq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ by ring)
    rw [hmul, integral_finsetSum]
    · refine Finset.sum_congr rfl (fun i _ ↦ integral_const_mul (c i) _)
    · intro i _
      exact (integrable_mul_slabDiracSeq hφ (pts i) k).const_mul (c i)
  rw [heq]
  exact tendsto_finsetSum Finset.univ (fun i _ ↦
    (tendsto_integral_mul_slabDiracSeq (hpts i) hφ).const_mul (c i))

/-- For finitely many distinct points in `[-1, 1]`, the supports `slabDiracSupport (pts i) k`
become pairwise disjoint for all sufficiently large `k`. -/
theorem eventually_pairwise_disjoint_slabDiracSupport {l : ℕ} {pts : Fin l → ℝ}
    (hpts : ∀ i, pts i ∈ Set.Icc (-1 : ℝ) 1) (hinj : Function.Injective pts) :
    ∀ᶠ k in atTop, Pairwise (fun i j ↦
      Disjoint (slabDiracSupport (pts i) k) (slabDiracSupport (pts j) k)) := by
  have hpair : ∀ p : Fin l × Fin l, ∀ᶠ k in atTop, p.1 ≠ p.2 →
      Disjoint (slabDiracSupport (pts p.1) k) (slabDiracSupport (pts p.2) k) := by
    intro ⟨i, j⟩
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ h ↦ (h hij).elim)
    · have hdist : 0 < |pts i - pts j| := abs_pos.mpr (sub_ne_zero.mpr (fun h ↦ hij (hinj h)))
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hdist)
      refine eventually_atTop.mpr ⟨N, fun k hk _ ↦ Set.disjoint_left.mpr (fun v hvi hvj ↦ ?_)⟩
      have hi := abs_sub_le_of_mem_slabDiracSupport (hpts i) hvi
      have hj := abs_sub_le_of_mem_slabDiracSupport (hpts j) hvj
      have htri : |pts i - pts j| ≤ |v - pts i| + |v - pts j| := by
        have hsub : pts i - pts j = (v - pts j) - (v - pts i) := by ring
        calc
          |pts i - pts j| = |(v - pts j) - (v - pts i)| := by rw [hsub]
          _ ≤ |v - pts j| + |v - pts i| := abs_sub _ _
          _ = |v - pts i| + |v - pts j| := add_comm _ _
      have hkN : ((k : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by gcongr
      have h1div : ((N : ℝ) + 1)⁻¹ < |pts i - pts j| / 2 := by
        simpa [one_div] using hN
      linarith
  have hall := eventually_all.mpr hpair
  filter_upwards [hall] with k hk i j hij
  exact hk (i, j) hij

/-- Exact eventual formula for the Maxwell–Boltzmann entropy of a finite positive linear
combination of distinct slab Dirac sequences. -/
theorem eventually_integral_mbEntropy_slabMultiDiracSeq {l : ℕ} {c pts : Fin l → ℝ}
    (hpts : ∀ i, pts i ∈ Set.Icc (-1 : ℝ) 1) (hinj : Function.Injective pts) :
    ∀ᶠ k in atTop, ∫ v, mbEntropy (slabMultiDiracSeq c pts k v) ∂slabMeasure =
      ∑ i : Fin l, c i * (Real.log (c i * ((k : ℝ) + 1)) - 1) := by
  have : IsFiniteMeasure slabMeasure := isFiniteMeasure_slabMeasure
  filter_upwards [eventually_pairwise_disjoint_slabDiracSupport hpts hinj] with k hdisj
  have hpoint : (fun v ↦ mbEntropy (slabMultiDiracSeq c pts k v)) =
      fun v ↦ ∑ i : Fin l, mbEntropy (c i * slabDiracSeq (pts i) k v) := by
    ext v
    by_cases hex : ∃ i : Fin l, v ∈ slabDiracSupport (pts i) k
    · rcases hex with ⟨i₀, hi₀⟩
      have hzero : ∀ j : Fin l, j ≠ i₀ → slabDiracSeq (pts j) k v = 0 := by
        intro j hji
        have hnot : v ∉ slabDiracSupport (pts j) k :=
          Set.disjoint_left.mp (hdisj hji.symm) hi₀
        simp [slabDiracSeq, hnot]
      have hsum1 : slabMultiDiracSeq c pts k v = c i₀ * slabDiracSeq (pts i₀) k v := by
        unfold slabMultiDiracSeq
        exact Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [hzero j hji]) (by simp)
      have hsum2 : (∑ i : Fin l, mbEntropy (c i * slabDiracSeq (pts i) k v)) =
          mbEntropy (c i₀ * slabDiracSeq (pts i₀) k v) :=
        Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [hzero j hji]) (by simp)
      rw [hsum1, hsum2]
    · push Not at hex
      have hzero : ∀ i : Fin l, slabDiracSeq (pts i) k v = 0 := fun i ↦ by
        simp [slabDiracSeq, hex i]
      simp [slabMultiDiracSeq, hzero]
  rw [hpoint, integral_finsetSum]
  · refine Finset.sum_congr rfl (fun i _ ↦ integral_mbEntropy_mul_slabDiracSeq (hpts i) (c i) k)
  · intro i _
    rw [mbEntropy_mul_slabDiracSeq_eq]
    exact (integrable_const _).indicator (slabDiracSupport_measurableSet (pts i) k)

/-- Divergence to `+∞` of the Maxwell–Boltzmann entropy for any nonempty positive linear
combination of distinct slab Dirac sequences. -/
theorem tendsto_mbEntropy_slabMultiDiracSeq {l : ℕ} [Nonempty (Fin l)] {c pts : Fin l → ℝ}
    (hc : ∀ i, 0 < c i) (hpts : ∀ i, pts i ∈ Set.Icc (-1 : ℝ) 1)
    (hinj : Function.Injective pts) :
    Tendsto (fun k ↦ ∫ v, mbEntropy (slabMultiDiracSeq c pts k v) ∂slabMeasure) atTop atTop := by
  refine Tendsto.congr'
    ((eventually_integral_mbEntropy_slabMultiDiracSeq (c := c) hpts hinj).mono
      (fun _ h ↦ h.symm)) ?_
  have hterm : ∀ i : Fin l,
      Tendsto (fun k : ℕ ↦ c i * (Real.log (c i * ((k : ℝ) + 1)) - 1)) atTop atTop := by
    intro i
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ ↦ c i * ((k : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (hc i) h1
    have h3 : Tendsto (fun k : ℕ ↦ Real.log (c i * ((k : ℝ) + 1)) - 1) atTop atTop :=
      (Real.tendsto_log_atTop.comp h2).atTop_add tendsto_const_nhds
    exact Tendsto.const_mul_atTop (hc i) h3
  rw [tendsto_atTop]
  intro R
  have hi₀ : Fin l := Classical.arbitrary (Fin l)
  have hsum_ev : ∀ i : Fin l, ∀ᶠ (k : ℕ) in atTop,
      (if i = hi₀ then R else 0) ≤ c i * (Real.log (c i * ((k : ℝ) + 1)) - 1) := fun i ↦
    (tendsto_atTop.mp (hterm i)) (if i = hi₀ then R else 0)
  filter_upwards [eventually_all.mpr hsum_ev] with k hk
  have hsum : (∑ i : Fin l, if i = hi₀ then R else (0 : ℝ)) ≤
      ∑ i : Fin l, c i * (Real.log (c i * ((k : ℝ) + 1)) - 1) :=
    Finset.sum_le_sum (fun i _ ↦ hk i)
  simpa using hsum

end SlabDirac

/-! ### Polynomial slab moment basis and boundary entropy divergence -/

section SlabBoundaryDivergence

/-- Polynomial slab moment basis `m(v) = [p₀(v), p₁(v), …, pₙ(v)]ᵀ ∈ ℝ^{n+1}`. -/
noncomputable def polyMomentBasis {n : ℕ} (p : Fin (n + 1) → Polynomial ℝ) (v : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun i ↦ (p i).eval v)

@[simp]
theorem polyMomentBasis_apply {n : ℕ} (p : Fin (n + 1) → Polynomial ℝ) (v : ℝ)
    (i : Fin (n + 1)) :
    polyMomentBasis p v i = (p i).eval v :=
  rfl

theorem continuous_polyMomentBasis {n : ℕ} (p : Fin (n + 1) → Polynomial ℝ) :
    Continuous (polyMomentBasis p) := by
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)).comp
    (continuous_pi fun i ↦ (p i).continuous)

/-- Any nonnegative bounded measurable density on `[-1, 1]` is admissible for any polynomial slab
moment basis. -/
theorem isAdmissibleDensity_polyMomentBasis_of_bounded {n : ℕ}
    (p : Fin (n + 1) → Polynomial ℝ) {g : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable g slabMeasure) (hnn : ∀ v, 0 ≤ g v)
    {C : ℝ} (hbdd : ∀ v ∈ Set.Icc (-1 : ℝ) 1, g v ≤ C) :
    IsAdmissibleDensity slabMeasure (polyMomentBasis p) g := by
  have : IsFiniteMeasure slabMeasure := isFiniteMeasure_slabMeasure
  have hm_cont : Continuous (polyMomentBasis p) := continuous_polyMomentBasis p
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont.continuousOn
  refine ⟨hnn, ?_, ?_⟩
  · refine Integrable.of_bound (hmeas.smul hm_cont.aestronglyMeasurable)
      (max C 0 * max M 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    rw [norm_smul, Real.norm_of_nonneg (hnn v)]
    exact mul_le_mul ((hbdd v hv).trans (le_max_left C 0))
      ((hM v hv).trans (le_max_left M 0)) (norm_nonneg _) (le_max_right C 0)
  · obtain ⟨E, hE⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_mbEntropy.continuousOn (s := Set.Icc (0 : ℝ) (max C 0)))
    refine Integrable.of_bound (continuous_mbEntropy.comp_aestronglyMeasurable hmeas) E ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact hE (g v) ⟨hnn v, (hbdd v hv).trans (le_max_left C 0)⟩

private lemma integrable_of_isAdmissibleDensity {V : Type*} [MeasurableSpace V] {n : ℕ}
    {μ : Measure V} {m : V → EuclideanSpace ℝ (Fin (n + 1))} {g : V → ℝ}
    (hg : IsAdmissibleDensity μ m g) {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀) :
    Integrable g μ := by
  have h0 : Integrable (fun v ↦ g v * m v 0) μ := by
    simpa [headCoordCLM_apply] using (headCoordCLM (n := n)).integrable_comp hg.2.1
  have heq : (fun v ↦ m₀⁻¹ * (g v * m v 0)) = g := by
    ext v; rw [hm₀_eq v]; field_simp [hm₀.ne']
  rw [← heq]
  exact h0.const_mul m₀⁻¹

/-- Convexity of the reduced normalized realizable set on any finite measure space when `m₀ > 0`
is constant. -/
theorem reducedRealizableSet_convex {V : Type*} [MeasurableSpace V] {n : ℕ}
    {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))} {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hm₀_eq : ∀ v, m v 0 = m₀) :
    Convex ℝ (reducedRealizableSet μ m) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rcases hw₁ with ⟨⟨g₁, hg₁, hmg₁⟩, _⟩
  rcases hw₂ with ⟨⟨g₂, hg₂, hmg₂⟩, _⟩
  refine ⟨⟨fun v ↦ a * g₁ v + b * g₂ v, ?_, ?_⟩, consVec_zero 1 _⟩
  · have hg₁_int : Integrable g₁ μ := integrable_of_isAdmissibleDensity hg₁ hm₀ hm₀_eq
    have hg₂_int : Integrable g₂ μ := integrable_of_isAdmissibleDensity hg₂ hm₀ hm₀_eq
    refine ⟨fun v ↦ add_nonneg (mul_nonneg ha (hg₁.1 v)) (mul_nonneg hb (hg₂.1 v)), ?_, ?_⟩
    · have heq : (fun v ↦ (a * g₁ v + b * g₂ v) • m v) =
          fun v ↦ a • (g₁ v • m v) + b • (g₂ v • m v) := by
        ext v; simp [add_smul, mul_smul]
      rw [heq]
      exact (hg₁.2.1.smul a).add (hg₂.2.1.smul b)
    · have hmeas : AEStronglyMeasurable (fun v ↦ mbEntropy (a * g₁ v + b * g₂ v)) μ :=
        continuous_mbEntropy.comp_aestronglyMeasurable
          ((hg₁_int.const_mul a).add (hg₂_int.const_mul b)).aestronglyMeasurable
      have hdom :
          Integrable (fun v ↦ (1 : ℝ) + |a * mbEntropy (g₁ v) + b * mbEntropy (g₂ v)|) μ :=
        (integrable_const (1 : ℝ)).add ((hg₁.2.2.const_mul a).add (hg₂.2.2.const_mul b)).abs
      refine hdom.mono' hmeas (Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hlo : -1 ≤ mbEntropy (a * g₁ v + b * g₂ v) :=
        mbEntropy_ge_neg_one (add_nonneg (mul_nonneg ha (hg₁.1 v)) (mul_nonneg hb (hg₂.1 v)))
      have hhi : mbEntropy (a * g₁ v + b * g₂ v) ≤ a * mbEntropy (g₁ v) + b * mbEntropy (g₂ v) :=
        mbEntropy_convex_comb_le (hg₁.1 v) (hg₂.1 v) ha hb hab
      have habs : a * mbEntropy (g₁ v) + b * mbEntropy (g₂ v) ≤
          |a * mbEntropy (g₁ v) + b * mbEntropy (g₂ v)| := le_abs_self _
      exact ⟨by linarith [abs_nonneg (a * mbEntropy (g₁ v) + b * mbEntropy (g₂ v))],
        by linarith⟩
  · have h1 : Integrable (fun v ↦ a • (g₁ v • m v)) μ := hg₁.2.1.smul a
    have h2 : Integrable (fun v ↦ b • (g₂ v • m v)) μ := hg₂.2.1.smul b
    have heq : (fun v ↦ (a * g₁ v + b * g₂ v) • m v) =
        fun v ↦ a • (g₁ v • m v) + b • (g₂ v • m v) := by
      ext v; simp [add_smul, mul_smul]
    rw [momentVec_eq, heq, integral_add h1 h2, integral_smul, integral_smul]
    change a • momentVec μ m g₁ + b • momentVec μ m g₂ = consVec 1 (a • w₁ + b • w₂)
    rw [hmg₁, hmg₂, ← consVec_smul, ← consVec_smul, ← consVec_add]
    simp [hab]

/-- Nonemptiness of the reduced realizable set for a polynomial slab moment basis. -/
theorem reducedRealizableSet_polyMomentBasis_nonempty {n : ℕ}
    {p : Fin (n + 1) → Polynomial ℝ} {m₀ : ℝ} (hm₀ : 0 < m₀) (hp₀ : p 0 = Polynomial.C m₀) :
    (reducedRealizableSet slabMeasure (polyMomentBasis p)).Nonempty := by
  let g : ℝ → ℝ := fun _ ↦ (2 * m₀)⁻¹
  have hg : IsAdmissibleDensity slabMeasure (polyMomentBasis p) g :=
    isAdmissibleDensity_polyMomentBasis_of_bounded p
      aestronglyMeasurable_const (fun _ ↦ by positivity) (fun _ _ ↦ le_rfl)
  have h0 : momentVec slabMeasure (polyMomentBasis p) g 0 = 1 := by
    rw [momentVec_apply hg.2.1]
    simp only [polyMomentBasis_apply, hp₀, Polynomial.eval_C, g, integral_const, smul_eq_mul,
      slabMeasure_real_univ]
    field_simp [hm₀.ne']
  refine ⟨frunc (momentVec slabMeasure (polyMomentBasis p) g), ?_⟩
  change consVec 1 (frunc (momentVec slabMeasure (polyMomentBasis p) g)) ∈
    normRealizableSet slabMeasure (polyMomentBasis p)
  rw [← h0, consVec_head_frunc]
  exact ⟨⟨g, hg, rfl⟩, h0⟩

/-- Boundedness of the reduced realizable set for a polynomial slab moment basis. -/
theorem reducedRealizableSet_polyMomentBasis_isBounded {n : ℕ}
    {p : Fin (n + 1) → Polynomial ℝ} {m₀ : ℝ} (hm₀ : 0 < m₀) (hp₀ : p 0 = Polynomial.C m₀) :
    Bornology.IsBounded (reducedRealizableSet slabMeasure (polyMomentBasis p)) := by
  have hm₀_eq : ∀ v, polyMomentBasis p v 0 = m₀ := fun v ↦ by simp [hp₀]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_polyMomentBasis p).continuousOn
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨m₀⁻¹ * max M 0, ?_⟩
  intro w hw
  rcases hw with ⟨⟨g, hg, hmg⟩, _⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hg_int : Integrable g slabMeasure := integrable_of_isAdmissibleDensity hg hm₀ hm₀_eq
  have hint_g : ∫ v, g v ∂slabMeasure = m₀⁻¹ := by
    have h0 : momentVec slabMeasure (polyMomentBasis p) g 0 = 1 := by rw [hmg]; rfl
    rw [momentVec_apply hg.2.1] at h0
    simp_rw [hm₀_eq] at h0
    rw [integral_mul_const] at h0
    field_simp [hm₀.ne']
    linarith
  have hnorm_le : ‖consVec 1 w‖ ≤ m₀⁻¹ * max M 0 := by
    rw [← hmg, momentVec_eq]
    calc
      ‖∫ v, g v • polyMomentBasis p v ∂slabMeasure‖
          ≤ ∫ v, ‖g v • polyMomentBasis p v‖ ∂slabMeasure :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ v, g v * max M 0 ∂slabMeasure := by
        refine integral_mono_ae hg.2.1.norm (hg_int.mul_const (max M 0)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
        rw [norm_smul, Real.norm_of_nonneg (hg.1 v)]
        exact mul_le_mul_of_nonneg_left ((hM v hv).trans (le_max_left M 0)) (hg.1 v)
      _ = (∫ v, g v ∂slabMeasure) * max M 0 := integral_mul_const _ _
      _ = m₀⁻¹ * max M 0 := by rw [hint_g]
  calc
    ‖w‖ = ‖frunc (consVec 1 w)‖ := by rw [frunc_consVec]
    _ ≤ ‖consVec 1 w‖ := norm_frunc_le _
    _ ≤ m₀⁻¹ * max M 0 := hnorm_le

/-- Every point mass `m₀⁻¹ • m_#(v₀)` for `v₀ ∈ [-1, 1]` lies in the closure of the reduced
realizable set, witnessed by the scaled slab Dirac sequence. -/
theorem inv_smul_frunc_mem_closure_reducedRealizableSet {n : ℕ}
    {p : Fin (n + 1) → Polynomial ℝ} {m₀ : ℝ} (hm₀ : 0 < m₀) (hp₀ : p 0 = Polynomial.C m₀)
    {v₀ : ℝ} (hv₀ : v₀ ∈ Set.Icc (-1 : ℝ) 1) :
    m₀⁻¹ • frunc (polyMomentBasis p v₀) ∈
      closure (reducedRealizableSet slabMeasure (polyMomentBasis p)) := by
  let g : ℕ → ℝ → ℝ := fun k v ↦ m₀⁻¹ * slabDiracSeq v₀ k v
  have hg_adm : ∀ k, IsAdmissibleDensity slabMeasure (polyMomentBasis p) (g k) := by
    intro k
    refine isAdmissibleDensity_polyMomentBasis_of_bounded p
      ((slabDiracSeq_integrable v₀ k).const_mul m₀⁻¹).aestronglyMeasurable
      (fun v ↦ mul_nonneg (inv_nonneg.mpr hm₀.le) (slabDiracSeq_nonneg v₀ k v))
      (C := m₀⁻¹ * ((k : ℝ) + 1)) (fun v _ ↦ ?_)
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm₀.le)
    unfold slabDiracSeq
    by_cases hmem : v ∈ slabDiracSupport v₀ k
    · simp [hmem]
    · simp only [Set.indicator_of_notMem hmem]; positivity
  let w : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ frunc (momentVec slabMeasure (polyMomentBasis p) (g k))
  have hw_mem : ∀ k, w k ∈ reducedRealizableSet slabMeasure (polyMomentBasis p) := by
    intro k
    have h0 : momentVec slabMeasure (polyMomentBasis p) (g k) 0 = 1 := by
      rw [momentVec_apply (hg_adm k).2.1]
      have heq : (fun v ↦ g k v * polyMomentBasis p v 0) = slabDiracSeq v₀ k := by
        ext v
        simp only [g, polyMomentBasis_apply, hp₀, Polynomial.eval_C]
        field_simp [hm₀.ne']
      rw [heq, integral_slabDiracSeq hv₀ k]
    change consVec 1 (w k) ∈ normRealizableSet slabMeasure (polyMomentBasis p)
    dsimp only [w]
    rw [← h0, consVec_head_frunc]
    exact ⟨⟨g k, hg_adm k, rfl⟩, h0⟩
  have htend : Tendsto w atTop (𝓝 (m₀⁻¹ • frunc (polyMomentBasis p v₀))) := by
    have hcoord : ∀ i : Fin n,
        Tendsto (fun k ↦ w k i) atTop (𝓝 ((m₀⁻¹ • frunc (polyMomentBasis p v₀)) i)) := by
      intro i
      have hwi : (fun k ↦ w k i) =
          fun k ↦ ∫ v, (m₀⁻¹ * (p i.succ).eval v) * slabDiracSeq v₀ k v ∂slabMeasure := by
        ext k
        dsimp only [w]
        rw [frunc_apply, momentVec_apply (hg_adm k).2.1]
        congr 1; ext v
        simp only [g, polyMomentBasis_apply]
        ring
      rw [hwi]
      have hcont : ContinuousOn (fun v ↦ m₀⁻¹ * (p i.succ).eval v) (Set.Icc (-1 : ℝ) 1) :=
        ((p i.succ).continuous.const_mul m₀⁻¹).continuousOn
      simpa [smul_eq_mul] using tendsto_integral_mul_slabDiracSeq hv₀ hcont
    have hpi : Tendsto (fun k ↦ WithLp.toLp 2 (fun i : Fin n ↦ w k i))
        atTop (𝓝 (WithLp.toLp 2 (fun i : Fin n ↦ (m₀⁻¹ • frunc (polyMomentBasis p v₀)) i))) :=
      ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).tendsto _).comp (tendsto_pi_nhds.mpr hcoord)
    exact hpi
  exact mem_closure_of_tendsto htend (Eventually.of_forall hw_mem)

private lemma linearComb_poly_ne_zero {n : ℕ} {p : Fin (n + 1) → Polynomial ℝ}
    (hp : LinearIndependent ℝ p) (c₀ : ℝ) {c : EuclideanSpace ℝ (Fin n)} (hc : c ≠ 0) :
    c₀ • p 0 + ∑ i : Fin n, c i • p i.succ ≠ 0 := by
  intro hzero
  let d : Fin (n + 1) → ℝ := Fin.cases c₀ (fun i ↦ c i)
  have hsum : ∑ j : Fin (n + 1), d j • p j = 0 := by
    rw [Fin.sum_univ_succ]
    simpa [d] using hzero
  have hd : ∀ j : Fin (n + 1), d j = 0 := Fintype.linearIndependent_iff.mp hp d hsum
  apply hc
  ext i
  exact hd i.succ

private lemma eval_linearComb_poly {n : ℕ} {p : Fin (n + 1) → Polynomial ℝ}
    {m₀ : ℝ} (hp₀ : p 0 = Polynomial.C m₀) (c₀ : ℝ) (c : EuclideanSpace ℝ (Fin n)) (v : ℝ) :
    (c₀ • p 0 + ∑ i : Fin n, c i • p i.succ).eval v =
      ⟪consVec c₀ c, polyMomentBasis p v⟫ := by
  rw [Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_finsetSum, hp₀,
    Polynomial.eval_C, smul_eq_mul, inner_eq_head_add_frunc, consVec_zero, frunc_consVec,
    polyMomentBasis_apply, hp₀, Polynomial.eval_C, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Polynomial.eval_smul, smul_eq_mul, frunc_apply, polyMomentBasis_apply, RCLike.inner_apply]
  simp [mul_comm]

/-- The reduced realizable set for a linearly independent polynomial slab moment basis has
nonempty interior in `ℝ^n`. -/
theorem reducedRealizableSet_polyMomentBasis_interior_nonempty {n : ℕ}
    {p : Fin (n + 1) → Polynomial ℝ} (hp : LinearIndependent ℝ p)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hp₀ : p 0 = Polynomial.C m₀) :
    (interior (reducedRealizableSet slabMeasure (polyMomentBasis p))).Nonempty := by
  have : IsFiniteMeasure slabMeasure := isFiniteMeasure_slabMeasure
  have hm₀_eq : ∀ v, polyMomentBasis p v 0 = m₀ := fun v ↦ by simp [hp₀]
  set S := reducedRealizableSet slabMeasure (polyMomentBasis p)
  have hconv : Convex ℝ S := reducedRealizableSet_convex hm₀ hm₀_eq
  rw [hconv.interior_nonempty_iff_affineSpan_eq_top]
  by_contra hne
  obtain ⟨wstar, hwstar⟩ := reducedRealizableSet_polyMomentBasis_nonempty hm₀ hp₀
  have hdir_ne : (affineSpan ℝ S).direction ≠ ⊤ := by
    intro htop
    apply hne
    rw [eq_top_iff]
    intro x _
    have hmem : x -ᵥ wstar ∈ (affineSpan ℝ S).direction := htop ▸ Submodule.mem_top
    have hx := AffineSubspace.vadd_mem_of_mem_direction hmem (subset_affineSpan ℝ S hwstar)
    simpa [vsub_vadd] using hx
  have horth_ne : ((affineSpan ℝ S).direction)ᗮ ≠ ⊥ := by
    intro hbot
    exact hdir_ne ((Submodule.orthogonal_eq_bot_iff).mp hbot)
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  set c₀ : ℝ := -⟪c, wstar⟫
  set P : Polynomial ℝ := c₀ • p 0 + ∑ i : Fin n, c i • p i.succ
  have hP_ne : P ≠ 0 := linearComb_poly_ne_zero hp c₀ hc_ne
  have hconst_S : ∀ w ∈ S, ⟪c, w⟫ = ⟪c, wstar⟫ := by
    intro w hw
    have hsub : w - wstar ∈ (affineSpan ℝ S).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hw) (subset_affineSpan ℝ S hwstar)
    have h0 : ⟪c, w - wstar⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hsub hc_mem
    rw [inner_sub_right] at h0
    linarith
  have hconst_cl : ∀ w ∈ closure S, ⟪c, w⟫ = ⟪c, wstar⟫ := by
    have hclosed : IsClosed {w : EuclideanSpace ℝ (Fin n) | ⟪c, w⟫ = ⟪c, wstar⟫} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    exact closure_minimal (fun w hw ↦ hconst_S w hw) hclosed
  have hroots : Set.Icc (-1 : ℝ) 1 ⊆ (P.roots.toFinset : Set ℝ) := by
    intro v hv
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    have hmem_cl := inv_smul_frunc_mem_closure_reducedRealizableSet hm₀ hp₀ hv
    have heq := hconst_cl _ hmem_cl
    rw [inner_smul_right] at heq
    rw [eval_linearComb_poly hp₀, inner_eq_head_add_frunc, consVec_zero, frunc_consVec,
      polyMomentBasis_apply, hp₀, Polynomial.eval_C]
    have hmul : ⟪c, frunc (polyMomentBasis p v)⟫ = m₀ * ⟪c, wstar⟫ := by
      field_simp [hm₀.ne'] at heq
      linarith
    simp only [c₀]
    linarith
  exact (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1))
    (P.roots.toFinset.finite_toSet.subset hroots)

/-- At any frontier point `w₀` of the reduced realizable set, there exists a nonzero supporting
direction `c` and a nonzero polynomial `P` nonnegative on `[-1, 1]` whose pairing against any
admissible density realizing `consVec 1 w` equals `⟪c, w - w₀⟫`. -/
theorem exists_supporting_poly_of_mem_frontier {n : ℕ}
    {p : Fin (n + 1) → Polynomial ℝ} (hp : LinearIndependent ℝ p)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hp₀ : p 0 = Polynomial.C m₀)
    {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : w₀ ∈ frontier (reducedRealizableSet slabMeasure (polyMomentBasis p))) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (P : Polynomial ℝ),
      c ≠ 0 ∧ P ≠ 0 ∧
      (∀ v ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ P.eval v) ∧
      (∀ w g, IsAdmissibleDensity slabMeasure (polyMomentBasis p) g →
        momentVec slabMeasure (polyMomentBasis p) g = consVec 1 w →
        Integrable (fun v ↦ P.eval v * g v) slabMeasure ∧
          ∫ v, P.eval v * g v ∂slabMeasure = ⟪c, w - w₀⟫) := by
  have : IsFiniteMeasure slabMeasure := isFiniteMeasure_slabMeasure
  have hm₀_eq : ∀ v, polyMomentBasis p v 0 = m₀ := fun v ↦ by simp [hp₀]
  set S := reducedRealizableSet slabMeasure (polyMomentBasis p)
  have hconv : Convex ℝ S := reducedRealizableSet_convex hm₀ hm₀_eq
  have hint : (interior S).Nonempty :=
    reducedRealizableSet_polyMomentBasis_interior_nonempty hp hm₀ hp₀
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hconv.interior isOpen_interior hw₀.2
  set c : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm f
  have hfc : ∀ w, ⟪c, w⟫ = f w := fun w ↦ InnerProductSpace.toDual_symm_apply
  have hc_ne : c ≠ 0 := by
    intro h0
    obtain ⟨w₁, hw₁⟩ := hint
    have hlt := hf w₁ hw₁
    rw [← hfc w₀, ← hfc w₁, h0, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  have hcl_ge : ∀ w ∈ closure S, ⟪c, w₀⟫ ≤ ⟪c, w⟫ := by
    rw [← hconv.closure_interior_eq_closure_of_nonempty_interior hint]
    have hclosed : IsClosed {w : EuclideanSpace ℝ (Fin n) | ⟪c, w₀⟫ ≤ ⟪c, w⟫} :=
      isClosed_le continuous_const (continuous_const.inner continuous_id)
    exact closure_minimal
      (fun w hw ↦ by change ⟪c, w₀⟫ ≤ ⟪c, w⟫; rw [hfc, hfc]; exact (hf w hw).le) hclosed
  set c₀ : ℝ := -⟪c, w₀⟫
  set P : Polynomial ℝ := c₀ • p 0 + ∑ i : Fin n, c i • p i.succ
  refine ⟨c, P, hc_ne, linearComb_poly_ne_zero hp c₀ hc_ne, ?_, ?_⟩
  · intro v hv
    have hge := hcl_ge _ (inv_smul_frunc_mem_closure_reducedRealizableSet hm₀ hp₀ hv)
    rw [inner_smul_right] at hge
    rw [eval_linearComb_poly hp₀, inner_eq_head_add_frunc, consVec_zero, frunc_consVec,
      polyMomentBasis_apply, hp₀, Polynomial.eval_C]
    have hmul : m₀ * ⟪c, w₀⟫ ≤ ⟪c, frunc (polyMomentBasis p v)⟫ := by
      have := mul_le_mul_of_nonneg_left hge hm₀.le
      rwa [← mul_assoc, mul_inv_cancel₀ hm₀.ne', one_mul] at this
    simp only [c₀]
    linarith
  · intro w g hg hmg
    have hfun : (fun v ↦ P.eval v * g v) =
        fun v ↦ (innerSL ℝ (consVec c₀ c)) (g v • polyMomentBasis p v) := by
      ext v
      dsimp only [P]
      rw [innerSL_apply_apply, inner_smul_right, eval_linearComb_poly hp₀, mul_comm]
    rw [hfun]
    refine ⟨(innerSL ℝ (consVec c₀ c)).integrable_comp hg.2.1, ?_⟩
    rw [ContinuousLinearMap.integral_comp_comm _ hg.2.1]
    change ⟪consVec c₀ c, momentVec slabMeasure (polyMomentBasis p) g⟫ = ⟪c, w - w₀⟫
    rw [hmg, inner_consVec, inner_sub_right]
    simp only [c₀]
    ring

private lemma slabMeasure_real_biUnion_Ioo_le (Z : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) :
    slabMeasure.real (⋃ r ∈ Z, Set.Ioo (r - δ) (r + δ)) ≤ 2 * (Z.card : ℝ) * δ := by
  have hle1 : slabMeasure (⋃ r ∈ Z, Set.Ioo (r - δ) (r + δ)) ≤
      ∑ r ∈ Z, volume (Set.Ioo (r - δ) (r + δ)) :=
    (Measure.restrict_le_self _).trans (measure_biUnion_finset_le Z _)
  have hterm : ∀ r ∈ Z, volume (Set.Ioo (r - δ) (r + δ)) = ENNReal.ofReal (2 * δ) := by
    intro r _
    rw [Real.volume_Ioo]
    congr 1; ring
  have hsum : (∑ r ∈ Z, volume (Set.Ioo (r - δ) (r + δ))) =
      ENNReal.ofReal (2 * (Z.card : ℝ) * δ) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg Z.card)]
    congr 1; ring
  rw [Measure.real_def]
  calc
    (slabMeasure (⋃ r ∈ Z, Set.Ioo (r - δ) (r + δ))).toReal
        ≤ (ENNReal.ofReal (2 * (Z.card : ℝ) * δ)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsum ▸ hle1)
    _ = 2 * (Z.card : ℝ) * δ := ENNReal.toReal_ofReal (by positivity)

private lemma integral_mbEntropy_ge_of_concentrated_mass {m₀ R A : ℝ} (hm₀ : 0 < m₀)
    (hA_nn : 0 ≤ A) (hA_ge : 2 * m₀ * (R + m₀⁻¹ + 2) ≤ A)
    {U : Set ℝ} (hU_meas : MeasurableSet U) (hU_le : slabMeasure.real U ≤ (2 * m₀ * Real.exp A)⁻¹)
    {g : ℝ → ℝ} (hnn : ∀ v, 0 ≤ g v) (hg_int : Integrable g slabMeasure)
    (hent_int : Integrable (fun v ↦ mbEntropy (g v)) slabMeasure)
    (hint_g : ∫ v, g v ∂slabMeasure = m₀⁻¹)
    (hcompl_lt : ∫ v in Uᶜ, g v ∂slabMeasure < (2 * m₀)⁻¹) :
    R ≤ ∫ v, mbEntropy (g v) ∂slabMeasure := by
  have : IsFiniteMeasure slabMeasure := isFiniteMeasure_slabMeasure
  set M : ℝ := ∫ v in U, g v ∂slabMeasure
  have hsplit_g : M + ∫ v in Uᶜ, g v ∂slabMeasure = m₀⁻¹ := by
    rw [← hint_g]
    exact integral_add_compl hU_meas hg_int
  have hM_ge : (2 * m₀)⁻¹ ≤ M := by
    have hhalf : m₀⁻¹ - (2 * m₀)⁻¹ = (2 * m₀)⁻¹ := by field_simp [hm₀.ne']; ring
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge
  have hM_le : M ≤ m₀⁻¹ := by
    rw [← hint_g]
    exact setIntegral_le_integral hg_int (Eventually.of_forall hnn)
  set L : ℝ := slabMeasure.real U
  have hL_pos : 0 < L := by
    refine lt_of_le_of_ne measureReal_nonneg (fun h0 ↦ ?_)
    have hmeas0 : slabMeasure U = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp h0.symm |>.resolve_right (measure_ne_top slabMeasure U)
    have hM0 : M = 0 := by simp [M, Measure.restrict_eq_zero.mpr hmeas0]
    linarith
  have hsplit_ent : ∫ v, mbEntropy (g v) ∂slabMeasure =
      (∫ v in U, mbEntropy (g v) ∂slabMeasure) + (∫ v in Uᶜ, mbEntropy (g v) ∂slabMeasure) :=
    (integral_add_compl hU_meas hent_int).symm
  have hent_compl : -2 ≤ ∫ v in Uᶜ, mbEntropy (g v) ∂slabMeasure := by
    have h1 : ∫ _ in Uᶜ, (-1 : ℝ) ∂slabMeasure ≤ ∫ v in Uᶜ, mbEntropy (g v) ∂slabMeasure :=
      setIntegral_mono_on (integrable_const (-1 : ℝ)).integrableOn hent_int.integrableOn
        hU_meas.compl (fun v _ ↦ mbEntropy_ge_neg_one (hnn v))
    have h2 : ∫ _ in Uᶜ, (-1 : ℝ) ∂slabMeasure = -slabMeasure.real Uᶜ := by
      simp [smul_eq_mul]
    have h3 : slabMeasure.real Uᶜ ≤ 2 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq slabMeasure_real_univ
    linarith
  set a : ℝ := M / L
  have ha_pos : 0 < a := div_pos hM_pos hL_pos
  have hent_U : M * Real.log a - M ≤ ∫ v in U, mbEntropy (g v) ∂slabMeasure := by
    have hpt : ∀ v, g v * Real.log a - a ≤ mbEntropy (g v) := fun v ↦ by
      have hfy := mbEntropy_add_mbDual_ge (hnn v) (Real.log a)
      rw [mbDual_def, Real.exp_log ha_pos] at hfy
      linarith
    have hint_lin : IntegrableOn (fun v ↦ g v * Real.log a - a) U slabMeasure :=
      (hg_int.integrableOn.mul_const (Real.log a)).sub (integrable_const a).integrableOn
    have h1 := setIntegral_mono_on hint_lin hent_int.integrableOn hU_meas (fun v _ ↦ hpt v)
    have h2 : ∫ v in U, (g v * Real.log a - a) ∂slabMeasure = M * Real.log a - M := by
      rw [integral_sub (hg_int.integrableOn.mul_const (Real.log a))
        (integrable_const a).integrableOn, integral_mul_const, setIntegral_const, smul_eq_mul]
      change M * Real.log a - L * (M / L) = M * Real.log a - M
      rw [mul_div_cancel₀ _ hL_pos.ne']
    linarith
  have ha_ge_exp : Real.exp A ≤ a := by
    rw [le_div_iff₀ hL_pos]
    calc
      Real.exp A * L ≤ Real.exp A * (2 * m₀ * Real.exp A)⁻¹ :=
        mul_le_mul_of_nonneg_left hU_le (Real.exp_pos A).le
      _ = (2 * m₀)⁻¹ := by
        have h2 : Real.exp A ≠ 0 := (Real.exp_pos A).ne'
        field_simp [hm₀.ne', h2]
      _ ≤ M := hM_ge
  have hlog_ge : A ≤ Real.log a := by
    rw [← Real.log_exp A]
    exact Real.log_le_log (Real.exp_pos A) ha_ge_exp
  have hMlog_ge : R + m₀⁻¹ + 2 ≤ M * Real.log a := by
    have h1 : (2 * m₀)⁻¹ * A ≤ M * Real.log a :=
      (mul_le_mul_of_nonneg_right hM_ge hA_nn).trans
        (mul_le_mul_of_nonneg_left hlog_ge hM_pos.le)
    have h2 : R + m₀⁻¹ + 2 ≤ (2 * m₀)⁻¹ * A := by
      have := mul_le_mul_of_nonneg_left hA_ge (by positivity : 0 ≤ (2 * m₀)⁻¹)
      rwa [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at this
    exact h2.trans h1
  linarith

/-- Divergence of the unregularized Maxwell–Boltzmann moment entropy to `+∞` as reduced normalized
moments approach any frontier point of the reduced realizable set in 1D slab geometry. -/
theorem tendsto_unregEntropy_frontier_slab {n : ℕ}
    {p : Fin (n + 1) → Polynomial ℝ} (hp : LinearIndependent ℝ p)
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hp₀ : p 0 = Polynomial.C m₀)
    {w₀ : EuclideanSpace ℝ (Fin n)}
    (hw₀ : w₀ ∈ frontier (reducedRealizableSet slabMeasure (polyMomentBasis p))) :
    Filter.Tendsto
      (fun w ↦ unregEntropy slabMeasure (polyMomentBasis p) (consVec 1 w))
      (nhdsWithin w₀ (reducedRealizableSet slabMeasure (polyMomentBasis p)))
      Filter.atTop := by
  classical
  have : IsFiniteMeasure slabMeasure := isFiniteMeasure_slabMeasure
  have hm₀_eq : ∀ v, polyMomentBasis p v 0 = m₀ := fun v ↦ by simp [hp₀]
  set S := reducedRealizableSet slabMeasure (polyMomentBasis p)
  obtain ⟨c, P, _, hP_ne, hP_nn, hP_int⟩ :=
    exists_supporting_poly_of_mem_frontier hp hm₀ hp₀ hw₀
  obtain ⟨Z, hZ_eq⟩ : ∃ Z : Finset ℝ, Z = P.roots.toFinset := ⟨P.roots.toFinset, rfl⟩
  rw [Filter.tendsto_atTop]
  intro R
  set A : ℝ := max 0 (2 * m₀ * (R + m₀⁻¹ + 2))
  have hA_nn : 0 ≤ A := le_max_left _ _
  have hA_ge : 2 * m₀ * (R + m₀⁻¹ + 2) ≤ A := le_max_right _ _
  obtain ⟨N, hN_eq⟩ : ∃ N : ℝ, N = (Z.card : ℝ) + 1 := ⟨(Z.card : ℝ) + 1, rfl⟩
  have hN_pos : 0 < N := by rw [hN_eq]; exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  have hZcard_le : (Z.card : ℝ) ≤ N := by rw [hN_eq]; linarith
  set δ : ℝ := min ((2 * N)⁻¹) ((4 * m₀ * N * Real.exp A)⁻¹)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  set U : Set ℝ := ⋃ r ∈ Z, Set.Ioo (r - δ) (r + δ)
  have hU_open : IsOpen U := isOpen_biUnion (fun _ _ ↦ isOpen_Ioo)
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hU_vol : slabMeasure.real U ≤ 2 * N * δ := by
    have h := slabMeasure_real_biUnion_Ioo_le Z hδ_pos
    nlinarith
  have hU_lt_two : slabMeasure.real U < 2 := by
    have hδ1 : δ ≤ (2 * N)⁻¹ := min_le_left _ _
    have hmul : 2 * N * δ ≤ 1 := by
      calc
        2 * N * δ ≤ 2 * N * (2 * N)⁻¹ := mul_le_mul_of_nonneg_left hδ1 (by positivity)
        _ = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero hN_pos.ne')
    linarith
  have hU_le : slabMeasure.real U ≤ (2 * m₀ * Real.exp A)⁻¹ := by
    have hδ2 : δ ≤ (4 * m₀ * N * Real.exp A)⁻¹ := min_le_right _ _
    calc
      slabMeasure.real U ≤ 2 * N * δ := hU_vol
      _ ≤ 2 * N * (4 * m₀ * N * Real.exp A)⁻¹ := mul_le_mul_of_nonneg_left hδ2 (by positivity)
      _ = (2 * m₀ * Real.exp A)⁻¹ := by
        have h2 : Real.exp A ≠ 0 := (Real.exp_pos A).ne'
        field_simp [hm₀.ne', hN_pos.ne', h2]
        ring
  set K : Set ℝ := Set.Icc (-1 : ℝ) 1 \ U
  have hK_compact : IsCompact K := isCompact_Icc.diff hU_open
  have hK_nonempty : K.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle : slabMeasure.real (Set.Icc (-1 : ℝ) 1) ≤ slabMeasure.real U :=
      measureReal_mono hemp (measure_ne_top slabMeasure U)
    have htwo : slabMeasure.real (Set.Icc (-1 : ℝ) 1) = 2 := by
      rw [Measure.real_def, slabMeasure_eq, Measure.restrict_apply measurableSet_Icc,
        Set.inter_self, Real.volume_Icc]
      norm_num
    linarith
  obtain ⟨vmin, hvmin_mem, hvmin_min⟩ :=
    hK_compact.exists_isMinOn hK_nonempty P.continuous.continuousOn
  set η : ℝ := P.eval vmin
  have hη_pos : 0 < η := by
    have hnn := hP_nn vmin hvmin_mem.1
    have hne : P.eval vmin ≠ 0 := by
      intro h0
      have hroot : vmin ∈ Z := by
        rw [hZ_eq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        exact h0
      exact hvmin_mem.2 (Set.mem_biUnion hroot ⟨by linarith, by linarith⟩)
    exact lt_of_le_of_ne hnn hne.symm
  have hV_open : IsOpen {w : EuclideanSpace ℝ (Fin n) | ⟪c, w - w₀⟫ < η / (2 * m₀)} :=
    isOpen_lt (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const
  have hV_mem : w₀ ∈ {w : EuclideanSpace ℝ (Fin n) | ⟪c, w - w₀⟫ < η / (2 * m₀)} := by
    simp only [Set.mem_ofPred_eq, sub_self, inner_zero_right]
    positivity
  filter_upwards [inter_mem_nhdsWithin S (hV_open.mem_nhds hV_mem)] with w hw
  rcases hw with ⟨hw_S, hw_lt⟩
  refine unregEntropy_ge_of_forall hw_S.1 (fun g hg hmg ↦ ?_)
  have hg_int : Integrable g slabMeasure := integrable_of_isAdmissibleDensity hg hm₀ hm₀_eq
  have hint_g : ∫ v, g v ∂slabMeasure = m₀⁻¹ := by
    have h0 : momentVec slabMeasure (polyMomentBasis p) g 0 = 1 := by rw [hmg]; rfl
    rw [momentVec_apply hg.2.1] at h0
    simp_rw [hm₀_eq] at h0
    rw [integral_mul_const] at h0
    field_simp [hm₀.ne']
    linarith
  obtain ⟨hPg_int, hPg_eq⟩ := hP_int w g hg hmg
  have hcompl_lt : ∫ v in Uᶜ, g v ∂slabMeasure < (2 * m₀)⁻¹ := by
    have h1 : η * ∫ v in Uᶜ, g v ∂slabMeasure ≤ ∫ v in Uᶜ, P.eval v * g v ∂slabMeasure := by
      rw [← integral_const_mul]
      refine setIntegral_mono_ae_restrict (hg_int.integrableOn.const_mul η)
        hPg_int.integrableOn ?_
      have hae_icc : ∀ᵐ v ∂(slabMeasure.restrict Uᶜ), v ∈ Set.Icc (-1 : ℝ) 1 :=
        ae_restrict_of_ae (ae_restrict_mem measurableSet_Icc)
      have hae_compl : ∀ᵐ v ∂(slabMeasure.restrict Uᶜ), v ∈ Uᶜ :=
        ae_restrict_mem hU_meas.compl
      filter_upwards [hae_icc, hae_compl] with v hv_icc hv_compl
      exact mul_le_mul_of_nonneg_right (hvmin_min ⟨hv_icc, hv_compl⟩) (hg.1 v)
    have h2 : ∫ v in Uᶜ, P.eval v * g v ∂slabMeasure ≤ ∫ v, P.eval v * g v ∂slabMeasure := by
      refine setIntegral_le_integral hPg_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      exact mul_nonneg (hP_nn v hv) (hg.1 v)
    have h3 : η * ∫ v in Uᶜ, g v ∂slabMeasure < η * (2 * m₀)⁻¹ := by
      calc
        η * ∫ v in Uᶜ, g v ∂slabMeasure ≤ ∫ v, P.eval v * g v ∂slabMeasure := h1.trans h2
        _ = ⟪c, w - w₀⟫ := hPg_eq
        _ < η / (2 * m₀) := hw_lt
        _ = η * (2 * m₀)⁻¹ := div_eq_mul_inv _ _
    exact lt_of_mul_lt_mul_left h3 hη_pos.le
  exact integral_mbEntropy_ge_of_concentrated_mass hm₀ hA_nn hA_ge hU_meas hU_le
    hg.1 hg_int hg.2.2 hint_g hcompl_lt

end SlabBoundaryDivergence

end Papers.arxiv_2404_14312
