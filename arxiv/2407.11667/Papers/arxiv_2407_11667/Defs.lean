module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import PaperLib.Combinatorics.TrianglePacking.Basic
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Interval.Finset.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Probability.Independence.Basic

/-!
# Ensemble, Profiles, Kernels, Observables, and Asymptotic Regimes

This module defines the core mathematical objects for Erdős–Rényi random graphs on finite integer
intervals with large interaction radius (`arXiv:2407.11667`) under standard Lean axioms:

1. **Discrete vertex lattice**: `Vertex n` (`Set.Icc (-n : ℤ) n`) of cardinality `N = 2n + 1`.
2. **Interaction profiles, moments, and edge kernels**: `IsInteractionProfile`,
   `HasAllProfileMoments`, `profileIntegral`, `profileMoment`, `profileMomentAlpha`, `edgeKernel`,
   their positivity, uniform boundedness, $L^p$ integrability for $1 \le p \le \infty$, and the
   concrete witness `benchmarkProfile x = √(x^2 + 1)`.
3. **Random graph ensemble and edge independence**: `unitClamp`, `edgeProb`,
   `erdosRenyiRadiusMeasure` (built on `SimpleGraph.inhomogeneousRandomMeasure`), joint
   independence of edge indicators (`iIndepFun_edgeBool_erdosRenyiRadiusMeasure`), and the
   independent-edge product expectation formula (`integral_prod_edgeWeight_pow`).
4. **Weighted adjacency matrix and walk/subgraph observables**: `weightedAdjMatrix` (built on
   `SimpleGraph.edgeWeightedAdjMatrix`), `closedWalkCount`, `openWalkCount`,
   `weightedTriangleCount` (bridging at $\alpha = 0$ to `SimpleGraph.triangleCount`),
   `avgVertexDegree`, `quadrangleCount`, and the walk-product expansions.

## Main declarations

- `Papers.«arxiv-2407.11667».Vertex`, `Papers.«arxiv-2407.11667».vertexCard`.
- `Papers.«arxiv-2407.11667».IsInteractionProfile`,
  `Papers.«arxiv-2407.11667».HasAllProfileMoments`,
  `Papers.«arxiv-2407.11667».profileIntegral`, `Papers.«arxiv-2407.11667».profileMoment`,
  `Papers.«arxiv-2407.11667».profileMomentAlpha`, `Papers.«arxiv-2407.11667».edgeKernel`,
  `Papers.«arxiv-2407.11667».benchmarkProfile`.
- `Papers.«arxiv-2407.11667».unitClamp`, `Papers.«arxiv-2407.11667».edgeProb`,
  `Papers.«arxiv-2407.11667».erdosRenyiRadiusMeasure`,
  `Papers.«arxiv-2407.11667».edgeBool`,
  `Papers.«arxiv-2407.11667».iIndepFun_edgeBool_erdosRenyiRadiusMeasure`,
  `Papers.«arxiv-2407.11667».integral_prod_edgeWeight_pow`.
- `Papers.«arxiv-2407.11667».weightedAdjMatrix`, `Papers.«arxiv-2407.11667».closedWalkCount`,
  `Papers.«arxiv-2407.11667».openWalkCount`, `Papers.«arxiv-2407.11667».weightedTriangleCount`,
  `Papers.«arxiv-2407.11667».weightedTriangleCount_zero_eq_triangleCount`,
  `Papers.«arxiv-2407.11667».avgVertexDegree`, `Papers.«arxiv-2407.11667».quadrangleCount`.

## Source correspondence

`LTWT-06-26.tex`:
- Section 2, `(2.1)–(2.5), (2.7), (2.14)`: `Vertex`, `edgeProb`, `erdosRenyiRadiusMeasure`,
  `weightedAdjMatrix`, `closedWalkCount`, `openWalkCount`,
  `IsInteractionProfile`, `HasAllProfileMoments`, `profileIntegral`, `profileMoment`.
- Section 3, `(3.1), (3.7), (3.10)`: `openWalkCount_eq_sum_walks`,
  `iIndepFun_edgeBool_erdosRenyiRadiusMeasure`, `integral_prod_edgeWeight_pow`.
- Section 5, `(5.1)`: `closedWalkCount_three_eq_sum_triples`.
- Section 6, `(6.11), (6.16), (6.25)`: `weightedTriangleCount`, `avgVertexDegree`,
  `quadrangleCount`.
-/

@[expose] public section

namespace Papers.arxiv_2407_11667

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal BigOperators Matrix

/-! ### 1. Discrete vertex lattice `L_N = {-n, ..., n}` -/

/-- The discrete integer vertex lattice `{-n, ..., n}` of cardinality `2 * n + 1`. -/
abbrev Vertex (n : ℕ) : Type := Set.Icc (-(n : ℤ)) (n : ℤ)

/-- The origin `0` as the canonical basepoint of `Vertex n`. -/
def zeroVertex (n : ℕ) : Vertex n := ⟨0, by simp⟩

/-- Definitional unfolding of `zeroVertex`. -/
@[simp, grind =]
theorem coe_zeroVertex (n : ℕ) : ((zeroVertex n : Vertex n) : ℤ) = 0 := rfl

/-- `Vertex n` is inhabited by `zeroVertex n`. -/
instance instInhabitedVertex (n : ℕ) : Inhabited (Vertex n) := ⟨zeroVertex n⟩

/-- Every vertex in `Vertex n` has integer coordinate bounded below by `-n`. -/
theorem neg_natCast_le_coe_vertex {n : ℕ} (u : Vertex n) : -(n : ℤ) ≤ (u : ℤ) := u.2.1

/-- Every vertex in `Vertex n` has integer coordinate bounded above by `n`. -/
theorem coe_vertex_le_natCast {n : ℕ} (u : Vertex n) : (u : ℤ) ≤ (n : ℤ) := u.2.2

/-- The cardinality of `Vertex n` is `2 * n + 1`. -/
theorem vertexCard (n : ℕ) : Fintype.card (Vertex n) = 2 * n + 1 := by
  rw [Fintype.card_ofFinset (Finset.Icc (-(n : ℤ)) (n : ℤ)) (fun _ ↦ by simp), Int.card_Icc]
  omega

/-- Real-cast version of the cardinality of `Vertex n`. -/
theorem vertexCard_real (n : ℕ) : (Fintype.card (Vertex n) : ℝ) = 2 * (n : ℝ) + 1 := by
  rw [vertexCard]; push_cast; ring

/-- Strict positivity of `(Fintype.card (Vertex n) : ℝ)`. -/
theorem vertexCard_pos (n : ℕ) : (0 : ℝ) < (Fintype.card (Vertex n) : ℝ) := by
  rw [vertexCard_real]; positivity

/-- Non-vanishing of `(Fintype.card (Vertex n) : ℝ)`. -/
theorem vertexCard_ne_zero (n : ℕ) : (Fintype.card (Vertex n) : ℝ) ≠ 0 :=
  (vertexCard_pos n).ne'

/-! ### 2. Interaction profiles, moments, edge kernels, and benchmark witness -/

/-- An interaction profile `ψ : ℝ → ℝ` is an even, continuous, strictly positive function that is
monotone nondecreasing on `[0, ∞)` and satisfies `∫ t, exp (-(ψ t)^2) < ∞`. -/
structure IsInteractionProfile (ψ : ℝ → ℝ) : Prop where
  even : Function.Even ψ
  continuous : Continuous ψ
  pos : ∀ x : ℝ, 0 < ψ x
  monotoneOn : MonotoneOn ψ (Set.Ici 0)
  integrable_exp_neg_sq : Integrable (fun t : ℝ ↦ Real.exp (-(ψ t) ^ 2))

/-- Logical characterization of `IsInteractionProfile`. -/
theorem isInteractionProfile_iff {ψ : ℝ → ℝ} :
    IsInteractionProfile ψ ↔
      Function.Even ψ ∧ Continuous ψ ∧ (∀ x : ℝ, 0 < ψ x) ∧ MonotoneOn ψ (Set.Ici 0) ∧
        Integrable (fun t : ℝ ↦ Real.exp (-(ψ t) ^ 2)) :=
  ⟨fun h ↦ ⟨h.even, h.continuous, h.pos, h.monotoneOn, h.integrable_exp_neg_sq⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Every interaction profile is nonnegative everywhere. -/
theorem IsInteractionProfile.nonneg {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (x : ℝ) :
    0 ≤ ψ x := (hψ.pos x).le

/-- An interaction profile satisfies `ψ (-x) = ψ x`. -/
theorem IsInteractionProfile.apply_neg {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (x : ℝ) :
    ψ (-x) = ψ x := hψ.even x

/-- An interaction profile satisfies `ψ |x| = ψ x`. -/
theorem IsInteractionProfile.apply_abs {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (x : ℝ) :
    ψ |x| = ψ x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, hψ.apply_neg]

/-- The square `x ↦ (ψ x)^2` of an interaction profile is monotone on `[0, ∞)`. -/
theorem IsInteractionProfile.monotoneOn_sq {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) :
    MonotoneOn (fun x : ℝ ↦ (ψ x) ^ 2) (Set.Ici 0) :=
  fun x hx _ _ hxy ↦ pow_le_pow_left₀ (hψ.nonneg x) (hψ.monotoneOn hx (hx.trans hxy) hxy) 2

/-- For an interaction profile `ψ`, `(ψ x)^2 → ∞` as `x → ∞`. -/
theorem IsInteractionProfile.tendsto_sq_atTop {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) :
    Tendsto (fun x : ℝ ↦ (ψ x) ^ 2) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M; by_contra hnot; push Not at hnot
  have hle : ∀ x : ℝ, 0 ≤ x → (ψ x) ^ 2 ≤ max M 0 := fun x hx ↦ by
    obtain ⟨y, hyx, hyM⟩ := hnot x
    exact (hψ.monotoneOn_sq hx (hx.trans hyx) hyx).trans (hyM.le.trans (le_max_left M 0))
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ Real.exp (-max M 0)) (Set.Ici 0) volume := by
    refine hψ.integrable_exp_neg_sq.integrableOn.mono' measurable_const.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (neg_le_neg (hle x hx))
  have hfin : volume (Set.Ici (0 : ℝ)) < ∞ := by
    have _ := (integrable_const_iff_isFiniteMeasure (Real.exp_pos (-max M 0)).ne').mp hconst_int
    exact (measure_lt_top (volume.restrict (Set.Ici (0 : ℝ))) Set.univ).trans_eq' (by simp)
  simp at hfin

/-- Moment integrability condition requiring `(1 + (ψ s)^2)^m * exp (-(ψ s)^2)` to be integrable
for all `m : ℕ`. -/
def HasAllProfileMoments (ψ : ℝ → ℝ) : Prop :=
  ∀ m : ℕ, Integrable (fun s : ℝ ↦ (1 + (ψ s) ^ 2) ^ m * Real.exp (-(ψ s) ^ 2))

/-- Definitional unfolding of `HasAllProfileMoments`. -/
theorem hasAllProfileMoments_def (ψ : ℝ → ℝ) :
    HasAllProfileMoments ψ =
      ∀ m : ℕ, Integrable (fun s : ℝ ↦ (1 + (ψ s) ^ 2) ^ m * Real.exp (-(ψ s) ^ 2)) := rfl

/-- Equivalence characterization of `HasAllProfileMoments`. -/
@[simp, grind =]
theorem hasAllProfileMoments_iff {ψ : ℝ → ℝ} :
    HasAllProfileMoments ψ ↔
      ∀ m : ℕ, Integrable (fun s : ℝ ↦ (1 + (ψ s) ^ 2) ^ m * Real.exp (-(ψ s) ^ 2)) := Iff.rfl

/-- Base profile integral `V_0 = ∫ t, exp (-(ψ t)^2)`. -/
noncomputable def profileIntegral (ψ : ℝ → ℝ) : ℝ := ∫ t : ℝ, Real.exp (-(ψ t) ^ 2)

/-- Definitional unfolding of `profileIntegral`. -/
theorem profileIntegral_def (ψ : ℝ → ℝ) :
    profileIntegral ψ = ∫ t : ℝ, Real.exp (-(ψ t) ^ 2) := rfl

/-- Higher profile moment `V_m = ∫ s, (1 + (ψ s)^2)^m * exp (-(ψ s)^2)`. -/
noncomputable def profileMoment (ψ : ℝ → ℝ) (m : ℕ) : ℝ :=
  ∫ s : ℝ, (1 + (ψ s) ^ 2) ^ m * Real.exp (-(ψ s) ^ 2)

/-- Definitional unfolding of `profileMoment`. -/
theorem profileMoment_def (ψ : ℝ → ℝ) (m : ℕ) :
    profileMoment ψ m = ∫ s : ℝ, (1 + (ψ s) ^ 2) ^ m * Real.exp (-(ψ s) ^ 2) := rfl

/-- At `m = 0`, `profileMoment ψ 0` coincides with `profileIntegral ψ`. -/
@[simp, grind =]
theorem profileMoment_zero (ψ : ℝ → ℝ) : profileMoment ψ 0 = profileIntegral ψ := by
  simp [profileMoment_def, profileIntegral_def]

/-- `profileIntegral ψ` is strictly positive whenever `ψ` is continuous and `exp (-(ψ t)^2)` is
integrable. -/
theorem profileIntegral_pos {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hint : Integrable (fun t : ℝ ↦ Real.exp (-(ψ t) ^ 2))) : 0 < profileIntegral ψ :=
  integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) (by fun_prop) hint
    (fun _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).ne'

/-- `profileMoment ψ m` is strictly positive whenever `ψ` is continuous and satisfies
`HasAllProfileMoments ψ`. -/
theorem profileMoment_pos {ψ : ℝ → ℝ} (hcont : Continuous ψ) (hmom : HasAllProfileMoments ψ)
    (m : ℕ) : 0 < profileMoment ψ m :=
  integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) (by fun_prop) (hmom m)
    (fun _ ↦ by positivity) (by positivity)

/-- The weighted edge kernel `h_m^{(α)}(x) = (1 + α * (ψ x)^2)^m * exp (-(ψ x)^2)`. -/
noncomputable def edgeKernel (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (1 + α * (ψ x) ^ 2) ^ m * Real.exp (-(ψ x) ^ 2)

/-- Definitional unfolding of `edgeKernel`. -/
theorem edgeKernel_def (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    edgeKernel α ψ m x = (1 + α * (ψ x) ^ 2) ^ m * Real.exp (-(ψ x) ^ 2) := rfl

/-- At `α = 0`, `edgeKernel 0 ψ m x` reduces to `exp (-(ψ x)^2)`. -/
@[simp, grind =]
theorem edgeKernel_zero_left (ψ : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    edgeKernel 0 ψ m x = Real.exp (-(ψ x) ^ 2) := by simp [edgeKernel_def]

/-- At `m = 0`, `edgeKernel α ψ 0 x` reduces to `exp (-(ψ x)^2)`. -/
@[simp, grind =]
theorem edgeKernel_zero_right (α : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    edgeKernel α ψ 0 x = Real.exp (-(ψ x) ^ 2) := by simp [edgeKernel_def]

/-- If `ψ` is even, then `edgeKernel α ψ m` is even. -/
theorem edgeKernel_even {ψ : ℝ → ℝ} (hψ : Function.Even ψ) (α : ℝ) (m : ℕ) :
    Function.Even (edgeKernel α ψ m) := fun x ↦ by simp [edgeKernel_def, hψ x]

/-- Symmetry `edgeKernel α ψ m (-x) = edgeKernel α ψ m x` for even `ψ`. -/
theorem edgeKernel_neg {ψ : ℝ → ℝ} (hψ : Function.Even ψ) (α : ℝ) (m : ℕ) (x : ℝ) :
    edgeKernel α ψ m (-x) = edgeKernel α ψ m x := edgeKernel_even hψ α m x

/-- Evaluation at `|x|` equals evaluation at `x` when `ψ` is even. -/
theorem edgeKernel_abs {ψ : ℝ → ℝ} (hψ : Function.Even ψ) (α : ℝ) (m : ℕ) (x : ℝ) :
    edgeKernel α ψ m |x| = edgeKernel α ψ m x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, edgeKernel_neg hψ]

/-- Continuity of `edgeKernel α ψ m` when `ψ` is continuous. -/
@[fun_prop]
theorem continuous_edgeKernel {ψ : ℝ → ℝ} (hψ : Continuous ψ) (α : ℝ) (m : ℕ) :
    Continuous (edgeKernel α ψ m) := by unfold edgeKernel; fun_prop

/-- Nonnegativity of `edgeKernel α ψ m x` when `0 ≤ α`. -/
theorem edgeKernel_nonneg {α : ℝ} (hα : 0 ≤ α) (ψ : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    0 ≤ edgeKernel α ψ m x := by rw [edgeKernel_def]; positivity

/-- Strict positivity of `edgeKernel α ψ m x` when `0 ≤ α`. -/
theorem edgeKernel_pos {α : ℝ} (hα : 0 ≤ α) (ψ : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    0 < edgeKernel α ψ m x := by rw [edgeKernel_def]; positivity

/-- Parametric profile moment `∫ s, edgeKernel α ψ m s`. -/
noncomputable def profileMomentAlpha (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ) : ℝ :=
  ∫ s : ℝ, edgeKernel α ψ m s

/-- Definitional unfolding of `profileMomentAlpha`. -/
theorem profileMomentAlpha_def (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ) :
    profileMomentAlpha α ψ m = ∫ s : ℝ, edgeKernel α ψ m s := rfl

/-- At `α = 0`, `profileMomentAlpha 0 ψ m` equals `profileIntegral ψ`. -/
@[simp, grind =]
theorem profileMomentAlpha_zero_left (ψ : ℝ → ℝ) (m : ℕ) :
    profileMomentAlpha 0 ψ m = profileIntegral ψ := by
  simp [profileMomentAlpha_def, profileIntegral_def]

/-- At `α = 1`, `profileMomentAlpha 1 ψ m` equals `profileMoment ψ m`. -/
@[simp, grind =]
theorem profileMomentAlpha_one_left (ψ : ℝ → ℝ) (m : ℕ) :
    profileMomentAlpha 1 ψ m = profileMoment ψ m := by
  simp [profileMomentAlpha_def, edgeKernel_def, profileMoment_def]

/-- At `m = 0`, `profileMomentAlpha α ψ 0` equals `profileIntegral ψ`. -/
@[simp, grind =]
theorem profileMomentAlpha_zero_right (α : ℝ) (ψ : ℝ → ℝ) :
    profileMomentAlpha α ψ 0 = profileIntegral ψ := by
  simp [profileMomentAlpha_def, profileIntegral_def]

/-- The integral of `edgeKernel 0 ψ m` equals `profileIntegral ψ`. -/
theorem integral_edgeKernel_zero (ψ : ℝ → ℝ) (m : ℕ) :
    (∫ x : ℝ, edgeKernel 0 ψ m x) = profileIntegral ψ := by simp [profileIntegral_def]

/-- The integral of `edgeKernel 1 ψ m` equals `profileMoment ψ m`. -/
@[simp]
theorem integral_edgeKernel_one (ψ : ℝ → ℝ) (m : ℕ) :
    (∫ x : ℝ, edgeKernel 1 ψ m x) = profileMoment ψ m := by
  simp [edgeKernel_def, profileMoment_def]

private lemma pow_one_add_mul_le_exp (c : ℝ) (hc : 1 ≤ c) (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1 + c * u) ^ m ≤ max 1 (((m : ℝ) * c) ^ m) * Real.exp u := by
  rcases eq_zero_or_pos m with rfl | hm
  · simp [Real.one_le_exp hu]
  · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hmc : 1 ≤ (m : ℝ) * c := by nlinarith
    have hpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hexp : u / m + 1 ≤ Real.exp (u / m) := Real.add_one_le_exp (u / m)
    have hmul : ((m : ℝ) * c) * (u / m + 1) = c * u + (m : ℝ) * c := by field_simp
    have hstep : 1 + c * u ≤ ((m : ℝ) * c) * Real.exp (u / m) := by
      linarith [mul_le_mul_of_nonneg_left hexp (zero_le_one.trans hmc)]
    calc (1 + c * u) ^ m ≤ (((m : ℝ) * c) * Real.exp (u / m)) ^ m :=
          pow_le_pow_left₀ (by positivity) hstep m
      _ = ((m : ℝ) * c) ^ m * Real.exp u := by
          rw [mul_pow, ← Real.exp_nat_mul, show (m : ℝ) * (u / m) = u by field_simp]
      _ ≤ max 1 (((m : ℝ) * c) ^ m) * Real.exp u :=
          mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.exp_pos _).le

/-- Uniform boundedness of `edgeKernel α ψ m` over all `x : ℝ` for any profile function `ψ`. -/
theorem exists_abs_edgeKernel_le (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ) :
    ∃ M > 0, ∀ x : ℝ, |edgeKernel α ψ m x| ≤ M := by
  let c : ℝ := max 1 |α|
  refine ⟨max 1 (((m : ℝ) * c) ^ m), lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun x ↦ ?_⟩
  rw [edgeKernel_def, abs_mul, abs_pow, Real.abs_exp]
  have hu : 0 ≤ (ψ x) ^ 2 := sq_nonneg (ψ x)
  have h1 : |1 + α * (ψ x) ^ 2| ≤ 1 + c * (ψ x) ^ 2 := by
    have ha := abs_add_le (1 : ℝ) (α * (ψ x) ^ 2)
    rw [abs_one, abs_mul, abs_of_nonneg hu] at ha
    exact ha.trans (by gcongr; exact le_max_right 1 |α|)
  have hpow := pow_one_add_mul_le_exp c (le_max_left 1 |α|) m hu
  calc |1 + α * (ψ x) ^ 2| ^ m * Real.exp (-(ψ x) ^ 2)
      ≤ (max 1 (((m : ℝ) * c) ^ m) * Real.exp ((ψ x) ^ 2)) * Real.exp (-(ψ x) ^ 2) :=
        mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) h1 m).trans hpow)
          (Real.exp_pos _).le
    _ = max 1 (((m : ℝ) * c) ^ m) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- `edgeKernel 0 ψ m` is integrable on `ℝ` for every interaction profile `ψ`. -/
theorem integrable_edgeKernel_zero {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (m : ℕ) :
    Integrable (edgeKernel 0 ψ m) := by
  convert hψ.integrable_exp_neg_sq using 1; ext t; simp

/-- `edgeKernel α ψ m` is integrable on `ℝ` whenever `ψ` is continuous and satisfies
`HasAllProfileMoments ψ`. -/
theorem integrable_edgeKernel {ψ : ℝ → ℝ} (hcont : Continuous ψ) (hmom : HasAllProfileMoments ψ)
    (α : ℝ) (m : ℕ) : Integrable (edgeKernel α ψ m) := by
  let c : ℝ := max 1 |α|
  refine ((hmom m).const_mul (c ^ m)).mono' (continuous_edgeKernel hcont α m).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, edgeKernel_def, abs_mul, abs_pow, Real.abs_exp]
  have hbase : |1 + α * (ψ x) ^ 2| ≤ c * (1 + (ψ x) ^ 2) := by
    have ha := abs_add_le (1 : ℝ) (α * (ψ x) ^ 2)
    rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg (ψ x))] at ha
    have h1 : 1 + |α| * (ψ x) ^ 2 ≤ c + c * (ψ x) ^ 2 := by
      gcongr; exacts [le_max_left 1 |α|, le_max_right 1 |α|]
    linarith [ha, h1]
  calc |1 + α * (ψ x) ^ 2| ^ m * Real.exp (-(ψ x) ^ 2)
      ≤ (c * (1 + (ψ x) ^ 2)) ^ m * Real.exp (-(ψ x) ^ 2) := by gcongr
    _ = c ^ m * ((1 + (ψ x) ^ 2) ^ m * Real.exp (-(ψ x) ^ 2)) := by rw [mul_pow, mul_assoc]

/-- Unified integrability criterion for `edgeKernel α ψ m`: holds whenever `IsInteractionProfile ψ`
and either `α = 0`, `m = 0`, or `HasAllProfileMoments ψ`. -/
theorem integrable_edgeKernel_of_cases {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) {α : ℝ} {m : ℕ}
    (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ) : Integrable (edgeKernel α ψ m) := by
  rcases hmom with rfl | rfl | hmom
  · exact integrable_edgeKernel_zero hψ m
  · convert hψ.integrable_exp_neg_sq using 1; ext t; simp
  · exact integrable_edgeKernel hψ.continuous hmom α m

/-- Strict positivity of `profileMomentAlpha α ψ m` for `0 ≤ α` under the unified integrability
cases. -/
theorem profileMomentAlpha_pos {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) {α : ℝ} (hα : 0 ≤ α)
    {m : ℕ} (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ) :
    0 < profileMomentAlpha α ψ m :=
  integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ))
    (continuous_edgeKernel hψ.continuous α m) (integrable_edgeKernel_of_cases hψ hmom)
    (fun s ↦ edgeKernel_nonneg hα ψ m s) (edgeKernel_pos hα ψ m 0).ne'

private lemma memLp_of_integrable_of_bounded {f : ℝ → ℝ} (hf : Integrable f)
    {M : ℝ} (hM : ∀ x : ℝ, |f x| ≤ M) {p : ℝ≥0∞} (hp : 1 ≤ p) : MemLp f p volume := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact memLp_top_of_bound hf.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    refine memLp_iff.2 ?_
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hptop hf.aestronglyMeasurable]
    have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
    let C : ℝ≥0∞ := ENNReal.ofReal M ^ (p.toReal - 1)
    have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp1) ENNReal.ofReal_ne_top
    have hle : ∀ x : ℝ, ‖f x‖ₑ ^ p.toReal ≤ C * ‖f x‖ₑ := fun x ↦ by
      by_cases hfx : f x = 0
      · simp [hfx, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp1)]
      · have hbound : ‖f x‖ₑ ≤ ENNReal.ofReal M := by
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hM x)
        calc ‖f x‖ₑ ^ p.toReal = ‖f x‖ₑ ^ ((p.toReal - 1) + 1) := by ring_nf
          _ = ‖f x‖ₑ ^ (p.toReal - 1) * ‖f x‖ₑ ^ (1 : ℝ) :=
              ENNReal.rpow_add (p.toReal - 1) 1 (eNorm_pos.mpr hfx).ne' eNorm_ne_top
          _ = ‖f x‖ₑ ^ (p.toReal - 1) * ‖f x‖ₑ := by rw [ENNReal.rpow_one]
          _ ≤ C * ‖f x‖ₑ :=
              mul_le_mul_of_nonneg_right
                (ENNReal.rpow_le_rpow hbound (sub_nonneg.mpr hp1)) (by simp)
    calc ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂volume ≤ ∫⁻ x, C * ‖f x‖ₑ ∂volume := lintegral_mono hle
      _ = C * ∫⁻ x, ‖f x‖ₑ ∂volume := lintegral_const_mul' C _ hC
      _ < ∞ := ENNReal.mul_lt_top hC.lt_top hf.hasFiniteIntegral

/-- Unified `MemLp` membership for `edgeKernel α ψ m` across `1 ≤ p ≤ ∞`. -/
theorem memLp_edgeKernel_of_cases {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) {α : ℝ} {m : ℕ}
    (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp (edgeKernel α ψ m) p volume :=
  let ⟨_, _, hM⟩ := exists_abs_edgeKernel_le α ψ m
  memLp_of_integrable_of_bounded (integrable_edgeKernel_of_cases hψ hmom) hM hp

/-- `edgeKernel 0 ψ m` belongs to `L^p(ℝ)` for all `1 ≤ p ≤ ∞` when `IsInteractionProfile ψ`. -/
theorem memLp_edgeKernel_zero {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) (m : ℕ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : MemLp (edgeKernel 0 ψ m) p volume :=
  memLp_edgeKernel_of_cases hψ (Or.inl rfl) hp

/-- `edgeKernel α ψ m` belongs to `L^p(ℝ)` for all `1 ≤ p ≤ ∞` when `ψ` is continuous and satisfies
`HasAllProfileMoments ψ`. -/
theorem memLp_edgeKernel {ψ : ℝ → ℝ} (hcont : Continuous ψ) (hmom : HasAllProfileMoments ψ)
    (α : ℝ) (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) : MemLp (edgeKernel α ψ m) p volume :=
  let ⟨_, _, hM⟩ := exists_abs_edgeKernel_le α ψ m
  memLp_of_integrable_of_bounded (integrable_edgeKernel hcont hmom α m) hM hp

/-- Canonical benchmark interaction profile `ψ(x) = √(x^2 + 1)`. -/
noncomputable def benchmarkProfile (x : ℝ) : ℝ := Real.sqrt (x ^ 2 + 1)

/-- Definitional unfolding of `benchmarkProfile`. -/
theorem benchmarkProfile_def (x : ℝ) : benchmarkProfile x = Real.sqrt (x ^ 2 + 1) := rfl

/-- Exact square of `benchmarkProfile`: `(benchmarkProfile x)^2 = x^2 + 1`. -/
@[simp, grind =]
theorem sq_benchmarkProfile (x : ℝ) : (benchmarkProfile x) ^ 2 = x ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

/-- `benchmarkProfile` is a valid interaction profile. -/
theorem isInteractionProfile_benchmarkProfile : IsInteractionProfile benchmarkProfile where
  even x := by simp [benchmarkProfile_def]
  continuous := by unfold benchmarkProfile; fun_prop
  pos x := Real.sqrt_pos.mpr (by positivity)
  monotoneOn _ _ _ _ hxy := by rw [benchmarkProfile_def, benchmarkProfile_def]; gcongr
  integrable_exp_neg_sq := by
    have hEq : (fun t : ℝ ↦ Real.exp (-(benchmarkProfile t) ^ 2)) =
        fun t : ℝ ↦ Real.exp (-1) * Real.exp (-1 * t ^ 2) := by
      ext t; rw [sq_benchmarkProfile, ← Real.exp_add]; congr 1; ring
    rw [hEq]; exact (integrable_exp_neg_mul_sq zero_lt_one).const_mul (Real.exp (-1))

/-- `benchmarkProfile` is strictly monotone on `[0, ∞)`. -/
theorem strictMonoOn_benchmarkProfile : StrictMonoOn benchmarkProfile (Set.Ici 0) := by
  intro x hx y _ hxy; rw [benchmarkProfile_def, benchmarkProfile_def]
  refine Real.sqrt_lt_sqrt (by positivity) ?_; have hx0 : 0 ≤ x := hx; nlinarith

/-- `benchmarkProfile` has finite profile moments of all orders `m : ℕ`. -/
theorem hasAllProfileMoments_benchmarkProfile : HasAllProfileMoments benchmarkProfile := by
  intro m
  have hcont : Continuous (fun s : ℝ ↦ (1 + (benchmarkProfile s) ^ 2) ^ m *
      Real.exp (-(benchmarkProfile s) ^ 2)) := by simp_rw [sq_benchmarkProfile]; fun_prop
  let C : ℝ := 2 ^ m * max 1 (((m : ℝ) * 1) ^ m)
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), sq_benchmarkProfile]
  have hpow : (1 + (s ^ 2 + 1)) ^ m ≤ C * Real.exp (s ^ 2 / 2) := by
    calc (1 + (s ^ 2 + 1)) ^ m = (2 * (1 + 1 * (s ^ 2 / 2))) ^ m := by ring_nf
      _ = 2 ^ m * (1 + 1 * (s ^ 2 / 2)) ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (max 1 (((m : ℝ) * 1) ^ m) * Real.exp (s ^ 2 / 2)) := by
          gcongr; exact pow_one_add_mul_le_exp 1 le_rfl m (by positivity)
      _ = C * Real.exp (s ^ 2 / 2) := by ring
  calc (1 + (s ^ 2 + 1)) ^ m * Real.exp (-(s ^ 2 + 1))
      ≤ C * Real.exp (s ^ 2 / 2) * Real.exp (-(s ^ 2 + 1)) := by gcongr
    _ = C * Real.exp (s ^ 2 / 2 + -(s ^ 2 + 1)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ C * Real.exp (-(1 / 2) * s ^ 2) := by gcongr; linarith

/-- Exact Gaussian evaluation of `profileIntegral benchmarkProfile = e^{-1} √π`. -/
theorem profileIntegral_benchmarkProfile :
    profileIntegral benchmarkProfile = Real.exp (-1) * Real.sqrt Real.pi := by
  have hEq : (fun t : ℝ ↦ Real.exp (-(benchmarkProfile t) ^ 2)) =
      fun t : ℝ ↦ Real.exp (-1) * Real.exp (-1 * t ^ 2) := by
    ext t; rw [sq_benchmarkProfile, ← Real.exp_add]; congr 1; ring
  rw [profileIntegral_def, hEq, integral_const_mul, integral_gaussian 1, div_one]

/-- Strict monotonicity of `profileMoment benchmarkProfile` in the order `m`. -/
theorem profileMoment_lt_succ_benchmarkProfile (m : ℕ) :
    profileMoment benchmarkProfile m < profileMoment benchmarkProfile (m + 1) := by
  rw [profileMoment_def, profileMoment_def, ← sub_pos,
    ← integral_sub (hasAllProfileMoments_benchmarkProfile (m + 1))
      (hasAllProfileMoments_benchmarkProfile m)]
  have hrew : (fun s : ℝ ↦
      (1 + (benchmarkProfile s) ^ 2) ^ (m + 1) * Real.exp (-(benchmarkProfile s) ^ 2) -
        (1 + (benchmarkProfile s) ^ 2) ^ m * Real.exp (-(benchmarkProfile s) ^ 2)) =
      fun s : ℝ ↦ (benchmarkProfile s) ^ 2 *
        ((1 + (benchmarkProfile s) ^ 2) ^ m * Real.exp (-(benchmarkProfile s) ^ 2)) := by
    ext s; ring
  rw [hrew]
  have hint : Integrable (fun s : ℝ ↦ (benchmarkProfile s) ^ 2 *
      ((1 + (benchmarkProfile s) ^ 2) ^ m * Real.exp (-(benchmarkProfile s) ^ 2))) :=
    ((hasAllProfileMoments_benchmarkProfile (m + 1)).sub
      (hasAllProfileMoments_benchmarkProfile m)).congr (Eventually.of_forall fun s ↦ by dsimp; ring)
  exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ))
    (by simp_rw [sq_benchmarkProfile]; fun_prop) hint
    (fun _ ↦ by positivity) (by simp [sq_benchmarkProfile])

/-! ### 3. Inhomogeneous Erdős–Rényi random graph ensemble `(2.1)` -/

/-- Clamp a real number into `unitInterval = Set.Icc (0 : ℝ) 1`. -/
def unitClamp (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩

/-- Definitional unfolding of `unitClamp`. -/
@[simp, grind =]
theorem coe_unitClamp (x : ℝ) : (unitClamp x : ℝ) = max 0 (min 1 x) := rfl

/-- When `x ∈ Set.Icc (0 : ℝ) 1`, `unitClamp x` coerces to `x`. -/
theorem coe_unitClamp_eq_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : (unitClamp x : ℝ) = x := by
  rw [coe_unitClamp, min_eq_right hx1, max_eq_right hx0]

/-- Edge connection probability `p_{N,c,R}(i, j) = (c / N) * exp(-ψ^2(|i - j| / R))` clamped
into `unitInterval`, lifted cleanly to unordered vertex pairs `Sym2 (Vertex n)`. -/
noncomputable def edgeProb (n : ℕ) (c R : ℝ) (ψ : ℝ → ℝ) (e : Sym2 (Vertex n)) : unitInterval :=
  Sym2.lift ⟨fun (u v : Vertex n) ↦ unitClamp ((c / (Fintype.card (Vertex n) : ℝ)) *
      Real.exp (-(ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2)),
    fun u v ↦ by simp only [abs_sub_comm]⟩ e

/-- Evaluation of `edgeProb` on an ordered pair `s(u, v)`. -/
@[simp, grind =]
theorem edgeProb_mk (n : ℕ) (c R : ℝ) (ψ : ℝ → ℝ) (u v : Vertex n) :
    (edgeProb n c R ψ s(u, v) : ℝ) = (unitClamp ((c / (Fintype.card (Vertex n) : ℝ)) *
      Real.exp (-(ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2)) : ℝ) := rfl

/-- Unclamped formula for `edgeProb` when `0 ≤ c ≤ 2 * n + 1` and `ψ` is even. -/
theorem edgeProb_coe_eq_of_even {n : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hcN : c ≤ 2 * (n : ℝ) + 1)
    (R : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ) (u v : Vertex n) :
    (edgeProb n c R ψ s(u, v) : ℝ) = (c / (2 * (n : ℝ) + 1)) *
      Real.exp (-(ψ (((u : ℝ) - (v : ℝ)) / R)) ^ 2) := by
  have hN : (Fintype.card (Vertex n) : ℝ) = 2 * (n : ℝ) + 1 := vertexCard_real n
  have hNpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hexp_le : Real.exp (-(ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hle1 : (c / (2 * (n : ℝ) + 1)) * Real.exp (-(ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2) ≤ 1 :=
    calc (c / (2 * (n : ℝ) + 1)) * Real.exp (-(ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2)
        ≤ 1 * 1 := mul_le_mul ((div_le_one hNpos).mpr hcN) hexp_le (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  have hnn : 0 ≤ (c / (2 * (n : ℝ) + 1)) *
      Real.exp (-(ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2) := by positivity
  rw [edgeProb_mk, hN, coe_unitClamp_eq_self hnn hle1]
  rcases le_total 0 ((u : ℝ) - (v : ℝ)) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_div, hψ _]

/-- Strict upper bound `(edgeProb n c R ψ e : ℝ) < 1` whenever `c < 2 * n + 1`. -/
theorem edgeProb_coe_lt_one {n : ℕ} {c : ℝ} (hcN : c < 2 * (n : ℝ) + 1) (R : ℝ)
    (ψ : ℝ → ℝ) (e : Sym2 (Vertex n)) : (edgeProb n c R ψ e : ℝ) < 1 := by
  rcases e with ⟨u, v⟩
  rw [edgeProb_mk, coe_unitClamp, max_lt_iff]
  refine ⟨zero_lt_one, min_lt_iff.mpr (Or.inr ?_)⟩
  rw [vertexCard_real]
  have hNpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hexp : Real.exp (-(ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  calc (c / (2 * (n : ℝ) + 1)) * Real.exp (-(ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2)
      ≤ max (c / (2 * (n : ℝ) + 1)) 0 * 1 :=
        mul_le_mul (le_max_left _ _) hexp (Real.exp_pos _).le (le_max_right _ _)
    _ = max (c / (2 * (n : ℝ) + 1)) 0 := mul_one _
    _ < 1 := max_lt ((div_lt_one hNpos).mpr hcN) zero_lt_one

/-- Probability measure on `SimpleGraph (Vertex n)` generated by the inhomogeneous Erdős–Rényi
edge probabilities `edgeProb n c R ψ` (`SimpleGraph.inhomogeneousRandomMeasure`). -/
noncomputable def erdosRenyiRadiusMeasure (n : ℕ) (c R : ℝ) (ψ : ℝ → ℝ) :
    Measure (SimpleGraph (Vertex n)) :=
  SimpleGraph.inhomogeneousRandomMeasure (Vertex n) (edgeProb n c R ψ)

/-- Definitional unfolding of `erdosRenyiRadiusMeasure`. -/
theorem erdosRenyiRadiusMeasure_def (n : ℕ) (c R : ℝ) (ψ : ℝ → ℝ) :
    erdosRenyiRadiusMeasure n c R ψ =
      SimpleGraph.inhomogeneousRandomMeasure (Vertex n) (edgeProb n c R ψ) := rfl

/-- `erdosRenyiRadiusMeasure n c R ψ` is always a probability measure. -/
instance instIsProbabilityMeasureErdosRenyiRadiusMeasure (n : ℕ) (c R : ℝ) (ψ : ℝ → ℝ) :
    IsProbabilityMeasure (erdosRenyiRadiusMeasure n c R ψ) :=
  SimpleGraph.instIsProbabilityMeasureInhomogeneousRandomMeasure (Vertex n) (edgeProb n c R ψ)

/-- For `0 < c < 2 * n + 1`, every graph in `SimpleGraph (Vertex n)` has strictly positive
weight under `erdosRenyiRadiusMeasure n c R ψ`. -/
theorem inhomogeneousWeight_edgeProb_pos {n : ℕ} {c : ℝ} (hc0 : 0 < c)
    (hcN : c < 2 * (n : ℝ) + 1) (R : ℝ) (ψ : ℝ → ℝ) (G : SimpleGraph (Vertex n)) :
    0 < SimpleGraph.inhomogeneousWeight (edgeProb n c R ψ) G := by
  rw [SimpleGraph.inhomogeneousWeight_pos_iff]
  refine ⟨fun e _ ↦ ?_, fun e _ _ ↦ edgeProb_coe_lt_one hcN R ψ e⟩
  rcases e with ⟨u, v⟩
  have hc_le : c ≤ 2 * (n : ℝ) + 1 := hcN.le
  rw [edgeProb_mk, coe_unitClamp, vertexCard_real]
  have hpos : 0 < (c / (2 * (n : ℝ) + 1)) * Real.exp (-(ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2) := by
    positivity
  have hle : (c / (2 * (n : ℝ) + 1)) * Real.exp (-(ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2) ≤ 1 := by
    have hexp : Real.exp (-(ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    have hdiv : c / (2 * (n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr hc_le
    calc _ ≤ 1 * 1 := mul_le_mul hdiv hexp (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  rw [min_eq_right hle, max_eq_right hpos.le]
  exact hpos

/-- Boolean edge indicator `e ∈ G.edgeSet` on `SimpleGraph V`. -/
noncomputable def edgeBool {V : Type*} (e : Sym2 V) (G : SimpleGraph V) : Bool := by
  classical exact decide (e ∈ G.edgeSet)

/-- `edgeBool e G = true` iff `e ∈ G.edgeSet`. -/
@[simp]
theorem edgeBool_eq_true_iff {V : Type*} (e : Sym2 V) (G : SimpleGraph V) :
    edgeBool e G = true ↔ e ∈ G.edgeSet := by
  classical simp [edgeBool]

private noncomputable def graphEquivEdgeBool (V : Type*) [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ (SimpleGraph.nonDiagSym2Finset V → Bool) where
  toFun G e := edgeBool e.1 G
  invFun b :=
    { Adj := fun u v ↦ ∃ h : u ≠ v,
        b ⟨s(u, v), SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
          (by simpa [Sym2.mk_isDiag_iff] using h)⟩ = true
      symm := ⟨fun u v ⟨hne, hb⟩ ↦ ⟨hne.symm, by simpa [Sym2.eq_swap] using hb⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  left_inv G := by
    ext u v
    classical
    simp only [edgeBool, decide_eq_true_eq, SimpleGraph.mem_edgeSet]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun huv ↦ ⟨G.ne_of_adj huv, huv⟩⟩
  right_inv b := by
    funext ⟨e, he⟩
    classical
    rcases e with ⟨u, v⟩
    have huv : u ≠ v := by
      simpa [SimpleGraph.mem_nonDiagSym2Finset_iff, Sym2.mk_isDiag_iff] using he
    simp [edgeBool, huv]

/-- **Product-measure expectation identity** for `SimpleGraph.inhomogeneousRandomMeasure`:
the expectation of any edge-factored observable splits into the product of edgewise expectations. -/
theorem integral_prod_edgeBool_inhomogeneousRandomMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) (g : Sym2 V → Bool → ℝ) :
    ∫ G, (∏ e ∈ SimpleGraph.nonDiagSym2Finset V, g e (edgeBool e G))
      ∂(SimpleGraph.inhomogeneousRandomMeasure V p) =
      ∏ e ∈ SimpleGraph.nonDiagSym2Finset V,
        ((p e : ℝ) * g e true + (1 - (p e : ℝ)) * g e false) := by
  classical
  rw [SimpleGraph.integral_inhomogeneousRandomMeasure]
  have hwt : ∀ G : SimpleGraph V,
      SimpleGraph.inhomogeneousWeight p G *
        ∏ e ∈ SimpleGraph.nonDiagSym2Finset V, g e (edgeBool e G) =
      ∏ e : SimpleGraph.nonDiagSym2Finset V,
        ((if edgeBool e.1 G then (p e.1 : ℝ) else 1 - (p e.1 : ℝ)) * g e.1 (edgeBool e.1 G)) := by
    intro G
    rw [SimpleGraph.inhomogeneousWeight_def,
      ← Finset.prod_coe_sort (SimpleGraph.nonDiagSym2Finset V),
      ← Finset.prod_coe_sort (SimpleGraph.nonDiagSym2Finset V) (fun e ↦ g e (edgeBool e G)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    simp [edgeBool]
  simp_rw [hwt]
  let h : SimpleGraph.nonDiagSym2Finset V → Bool → ℝ :=
    fun e b ↦ (if b then (p e.1 : ℝ) else 1 - (p e.1 : ℝ)) * g e.1 b
  rw [Fintype.sum_equiv (graphEquivEdgeBool V)
    (fun G ↦ ∏ e : SimpleGraph.nonDiagSym2Finset V, h e (edgeBool e.1 G))
    (fun b ↦ ∏ e : SimpleGraph.nonDiagSym2Finset V, h e (b e)) (fun _ ↦ rfl)]
  have hps : (∑ b : SimpleGraph.nonDiagSym2Finset V → Bool,
      ∏ e : SimpleGraph.nonDiagSym2Finset V, h e (b e)) =
      ∏ e : SimpleGraph.nonDiagSym2Finset V, ∑ b : Bool, h e b :=
    (Fintype.prod_sum h).symm
  rw [hps, ← Finset.prod_coe_sort (SimpleGraph.nonDiagSym2Finset V)
    (fun e ↦ ((p e : ℝ) * g e true + (1 - (p e : ℝ)) * g e false))]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp [h]

/-- **Joint independence of edge indicators** under `SimpleGraph.inhomogeneousRandomMeasure`:
the Boolean edge indicators indexed by non-diagonal pairs `e : {e : Sym2 V // ¬ e.IsDiag}` are
jointly independent (`ProbabilityTheory.iIndepFun`). -/
theorem iIndepFun_edgeBool_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) :
    ProbabilityTheory.iIndepFun
      (fun (e : {e : Sym2 V // ¬ e.IsDiag}) (G : SimpleGraph V) ↦ edgeBool e.1 G)
      (SimpleGraph.inhomogeneousRandomMeasure V p) := by
  classical
  have : IsProbabilityMeasure (SimpleGraph.inhomogeneousRandomMeasure V p) :=
    SimpleGraph.instIsProbabilityMeasureInhomogeneousRandomMeasure V p
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s _
  by_cases hemp : ∃ e ∈ S, s e = ∅
  · obtain ⟨e, heS, he0⟩ := hemp
    have hinter : (⋂ i ∈ S, (fun G ↦ edgeBool i.1 G) ⁻¹' s i) = ∅ := by
      ext G; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro h; have hx := h e heS; rw [he0] at hx; exact hx
    rw [hinter, measure_empty]
    symm
    exact Finset.prod_eq_zero heS (by rw [he0, Set.preimage_empty, measure_empty])
  · push Not at hemp
    let A0 : Finset {e : Sym2 V // ¬ e.IsDiag} := S.filter (fun e ↦ s e = {true})
    let B0 : Finset {e : Sym2 V // ¬ e.IsDiag} := S.filter (fun e ↦ s e = {false})
    let A : Finset (Sym2 V) := A0.map ⟨Subtype.val, Subtype.val_injective⟩
    let B : Finset (Sym2 V) := B0.map ⟨Subtype.val, Subtype.val_injective⟩
    have hcases : ∀ e ∈ S, s e = {true} ∨ s e = {false} ∨ s e = Set.univ := fun e heS ↦ by
      have hne : (s e).Nonempty := hemp e heS
      by_cases hu : s e = Set.univ
      · exact Or.inr (Or.inr hu)
      · obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem (s e)).mp hu
        cases x
        · have ht : true ∈ s e := hne.elim fun y hy ↦ by cases y <;> simp_all
          exact Or.inl (by ext y; cases y <;> simp [ht, hx])
        · have hf : false ∈ s e := hne.elim fun y hy ↦ by cases y <;> simp_all
          exact Or.inr (Or.inl (by ext y; cases y <;> simp [hf, hx]))
    have hA : ∀ e ∈ A, ¬ e.IsDiag := fun e he ↦ by
      rw [Finset.mem_map] at he; rcases he with ⟨e', _, rfl⟩; exact e'.2
    have hB : ∀ e ∈ B, ¬ e.IsDiag := fun e he ↦ by
      rw [Finset.mem_map] at he; rcases he with ⟨e', _, rfl⟩; exact e'.2
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro e heA heB
      rw [Finset.mem_map] at heA heB
      rcases heA with ⟨e1, h1, rfl⟩; rcases heB with ⟨e2, h2, h12⟩
      have heq : e1 = e2 := Subtype.ext h12.symm
      rw [Finset.mem_filter] at h1 h2
      have : ({true} : Set Bool) = {false} := (h1.2.symm.trans (heq ▸ h2.2))
      have : true ∈ ({false} : Set Bool) := this ▸ Set.mem_singleton true
      simp at this
    have hset : (⋂ i ∈ S, (fun G ↦ edgeBool i.1 G) ⁻¹' s i) =
        {G : SimpleGraph V | (∀ e ∈ A, e ∈ G.edgeSet) ∧ (∀ e ∈ B, e ∉ G.edgeSet)} := by
      ext G
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · intro e heA
          rw [Finset.mem_map] at heA; rcases heA with ⟨e', he', rfl⟩
          rw [Finset.mem_filter] at he'
          have hmem := h e' he'.1; rw [he'.2, Set.mem_singleton_iff] at hmem
          simpa [edgeBool] using hmem
        · intro e heB
          rw [Finset.mem_map] at heB; rcases heB with ⟨e', he', rfl⟩
          rw [Finset.mem_filter] at he'
          have hmem := h e' he'.1; rw [he'.2, Set.mem_singleton_iff] at hmem
          simpa [edgeBool] using hmem
      · rintro ⟨hAG, hBG⟩ i hiS
        rcases hcases i hiS with hs | hs | hs
        · rw [hs, Set.mem_singleton_iff]
          have hiA : i.1 ∈ A := Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, hs⟩, rfl⟩
          simpa [edgeBool] using hAG i.1 hiA
        · rw [hs, Set.mem_singleton_iff]
          have hiB : i.1 ∈ B := Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, hs⟩, rfl⟩
          simpa [edgeBool] using hBG i.1 hiB
        · rw [hs]; exact Set.mem_univ _
    have hcyl := SimpleGraph.inhomogeneousRandomMeasure_cylinder p hA hB hdisj
    rw [hset, hcyl]
    have htf : ({false} : Set Bool) ≠ {true} := by
      intro h; have : (false : Bool) ∈ ({true} : Set Bool) := h ▸ Set.mem_singleton _
      simp at this
    have hterm : ∀ i ∈ S,
        SimpleGraph.inhomogeneousRandomMeasure V p ((fun G ↦ edgeBool i.1 G) ⁻¹' s i) =
          if s i = {true} then ENNReal.ofReal (p i.1 : ℝ)
          else if s i = {false} then ENNReal.ofReal (1 - (p i.1 : ℝ)) else 1 := fun i hiS ↦ by
      have hmem := SimpleGraph.inhomogeneousRandomMeasure_edge_mem p i.2
      rcases hcases i hiS with hs | hs | hs
      · rw [hs]; simp only [↓reduceIte]
        convert hmem using 2; ext G; simp [edgeBool]
      · rw [hs]; simp only [htf, ↓reduceIte]
        have hneg := SimpleGraph.inhomogeneousRandomMeasure_cylinder p (A := ∅) (B := {i.1})
          (fun _ h ↦ (Finset.notMem_empty _ h).elim)
          (fun _ h ↦ (Finset.mem_singleton.mp h) ▸ i.2) (Finset.disjoint_empty_left {i.1})
        have hpre : ((fun G ↦ edgeBool i.1 G) ⁻¹' {false}) =
            {G : SimpleGraph V | (∀ e ∈ (∅ : Finset (Sym2 V)), e ∈ G.edgeSet) ∧
              ∀ e ∈ ({i.1} : Finset (Sym2 V)), e ∉ G.edgeSet} := by
          ext G; simp [edgeBool]
        rw [hpre, hneg, Finset.prod_empty, one_mul, Finset.prod_singleton]
      · have hut : Set.univ ≠ ({true} : Set Bool) := fun h ↦ by
          have : (false : Bool) ∈ ({true} : Set Bool) := h ▸ Set.mem_univ _
          simp at this
        have huf : Set.univ ≠ ({false} : Set Bool) := fun h ↦ by
          have : (true : Bool) ∈ ({false} : Set Bool) := h ▸ Set.mem_univ _
          simp at this
        rw [hs]; simp only [hut, huf, ↓reduceIte, Set.preimage_univ, measure_univ]
    rw [Finset.prod_congr rfl hterm]
    have hsplit : S = A0 ∪ B0 ∪ (S \ (A0 ∪ B0)) := by
      ext i; simp only [Finset.mem_union, Finset.mem_sdiff, A0, B0, Finset.mem_filter]; tauto
    have hd1 : Disjoint (A0 ∪ B0) (S \ (A0 ∪ B0)) := disjoint_sdiff_self_right
    have hd2 : Disjoint A0 B0 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_filter] at h1 h2
      have : ({true} : Set Bool) = {false} := h1.2.symm.trans h2.2
      have : true ∈ ({false} : Set Bool) := this ▸ Set.mem_singleton true
      simp at this
    conv_rhs => rw [hsplit, Finset.prod_union hd1, Finset.prod_union hd2]
    have hU1 : ∏ i ∈ S \ (A0 ∪ B0),
        (if s i = {true} then ENNReal.ofReal (p i.1 : ℝ)
          else if s i = {false} then ENNReal.ofReal (1 - (p i.1 : ℝ)) else 1) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_union, A0, B0, Finset.mem_filter, not_or] at hi
      have hn1 : s i ≠ {true} := fun h ↦ hi.2.1 ⟨hi.1, h⟩
      have hn2 : s i ≠ {false} := fun h ↦ hi.2.2 ⟨hi.1, h⟩
      simp only [hn1, hn2, ↓reduceIte]
    have hA_prod : ∏ i ∈ A0,
        (if s i = {true} then ENNReal.ofReal (p i.1 : ℝ)
          else if s i = {false} then ENNReal.ofReal (1 - (p i.1 : ℝ)) else 1) =
        ENNReal.ofReal (∏ e ∈ A, (p e : ℝ)) := by
      rw [Finset.prod_map, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ unitInterval.nonneg _)]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi; simp [hi.2]
    have hB_prod : ∏ i ∈ B0,
        (if s i = {true} then ENNReal.ofReal (p i.1 : ℝ)
          else if s i = {false} then ENNReal.ofReal (1 - (p i.1 : ℝ)) else 1) =
        ENNReal.ofReal (∏ e ∈ B, (1 - (p e : ℝ))) := by
      rw [Finset.prod_map,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ sub_nonneg.mpr (unitInterval.le_one _))]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi; simp [hi.2, htf]
    rw [hU1, mul_one, hA_prod, hB_prod,
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ unitInterval.nonneg _)]

/-- **Joint independence of edge indicators** under `erdosRenyiRadiusMeasure`. -/
theorem iIndepFun_edgeBool_erdosRenyiRadiusMeasure (n : ℕ) (c R : ℝ) (ψ : ℝ → ℝ) :
    ProbabilityTheory.iIndepFun
      (fun (e : {e : Sym2 (Vertex n) // ¬ e.IsDiag}) (G : SimpleGraph (Vertex n)) ↦
        edgeBool e.1 G)
      (erdosRenyiRadiusMeasure n c R ψ) :=
  iIndepFun_edgeBool_inhomogeneousRandomMeasure (edgeProb n c R ψ)

/-! ### 4. Weighted adjacency matrix `(2.2)` and walk/subgraph observables -/

/-- Weighted adjacency matrix `(A^{(\alpha)}_{N,c,R})_{ij} = (1 + \alpha \psi^2(|i-j|/R)) a_{ij}`
on `SimpleGraph (Vertex n)`, built on `SimpleGraph.edgeWeightedAdjMatrix`. -/
noncomputable def weightedAdjMatrix (n : ℕ) (α R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) : Matrix (Vertex n) (Vertex n) ℝ := by
  classical
  exact G.edgeWeightedAdjMatrix (fun u v ↦ 1 + α * (ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2)

/-- Definitional bridge to `SimpleGraph.edgeWeightedAdjMatrix`. -/
theorem weightedAdjMatrix_eq_edgeWeightedAdjMatrix (n : ℕ) (α R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) [DecidableRel G.Adj] :
    weightedAdjMatrix n α R ψ G =
      G.edgeWeightedAdjMatrix (fun u v ↦ 1 + α * (ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2) := by
  classical ext u v; simp only [weightedAdjMatrix, SimpleGraph.edgeWeightedAdjMatrix_apply]
  split_ifs <;> rfl

/-- Entrywise evaluation of `weightedAdjMatrix`. -/
@[simp, grind =]
theorem weightedAdjMatrix_apply (n : ℕ) (α R : ℝ) (ψ : ℝ → ℝ) (G : SimpleGraph (Vertex n))
    [DecidableRel G.Adj] (u v : Vertex n) :
    weightedAdjMatrix n α R ψ G u v =
      if G.Adj u v then 1 + α * (ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2 else 0 := by
  rw [weightedAdjMatrix_eq_edgeWeightedAdjMatrix, SimpleGraph.edgeWeightedAdjMatrix_apply]

/-- When `ψ` is even, `weightedAdjMatrix` simplifies to `1 + α * (ψ ((u - v) / R)) ^ 2` on
adjacent pairs. -/
theorem weightedAdjMatrix_apply_even (n : ℕ) (α R : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ)
    (G : SimpleGraph (Vertex n)) [DecidableRel G.Adj] (u v : Vertex n) :
    weightedAdjMatrix n α R ψ G u v =
      if G.Adj u v then 1 + α * (ψ (((u : ℝ) - (v : ℝ)) / R)) ^ 2 else 0 := by
  rw [weightedAdjMatrix_apply]
  rcases le_total 0 ((u : ℝ) - (v : ℝ)) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_div, hψ _]

/-- `weightedAdjMatrix` vanishes on the diagonal. -/
@[simp]
theorem weightedAdjMatrix_apply_self (n : ℕ) (α R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) (u : Vertex n) :
    weightedAdjMatrix n α R ψ G u u = 0 := by
  classical simp [weightedAdjMatrix_apply]

/-- `weightedAdjMatrix` is symmetric for every `ψ`. -/
theorem isSymm_weightedAdjMatrix (n : ℕ) (α R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) : (weightedAdjMatrix n α R ψ G).IsSymm := by
  classical
  rw [weightedAdjMatrix_eq_edgeWeightedAdjMatrix]
  exact G.isSymm_edgeWeightedAdjMatrix _ fun u v ↦ by simp only [abs_sub_comm]

/-- At `α = 0`, `weightedAdjMatrix` reduces to the standard adjacency matrix `G.adjMatrix ℝ`. -/
@[simp]
theorem weightedAdjMatrix_zero_eq_adjMatrix (n : ℕ) (R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) [DecidableRel G.Adj] :
    weightedAdjMatrix n 0 R ψ G = G.adjMatrix ℝ := by
  ext u v; simp [weightedAdjMatrix_apply, SimpleGraph.adjMatrix_apply]

/-- Edge weight function on `Sym2 (Vertex n)`: equals `1 + α * ψ^2(|u - v| / R)` if `s(u, v)` is
an edge of `G`, and `0` otherwise. -/
noncomputable def sym2EdgeWeight (n : ℕ) (α R : ℝ) (ψ : ℝ → ℝ) (G : SimpleGraph (Vertex n))
    (e : Sym2 (Vertex n)) : ℝ :=
  by classical
  exact if e ∈ G.edgeSet then
    Sym2.lift ⟨fun (u v : Vertex n) ↦ 1 + α * (ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2,
      fun u v ↦ by simp only [abs_sub_comm]⟩ e
  else 0

/-- Evaluation of `sym2EdgeWeight` on an ordered pair `s(u, v)`. -/
@[simp, grind =]
theorem sym2EdgeWeight_mk (n : ℕ) (α R : ℝ) (ψ : ℝ → ℝ) (G : SimpleGraph (Vertex n))
    (u v : Vertex n) :
    sym2EdgeWeight n α R ψ G s(u, v) = weightedAdjMatrix n α R ψ G u v := by
  classical
  simp only [sym2EdgeWeight, SimpleGraph.mem_edgeSet, weightedAdjMatrix_apply]
  split_ifs <;> rfl

/-- **Independent-edge product expectation formula `(3.7)`**: for any set `S` of non-diagonal
unordered vertex pairs with positive multiplicities `∀ e ∈ S, 1 ≤ mult e`, and `0 ≤ c ≤ 2n+1` with
even `ψ`, the expectation of `∏ e ∈ S, (sym2EdgeWeight n α R ψ G e) ^ (mult e)` under
`erdosRenyiRadiusMeasure` factors into
`∏ e ∈ S, (c / N) * edgeKernel α ψ (mult e) (|u - v| / R)`. -/
theorem integral_prod_edgeWeight_pow {n : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hcN : c ≤ 2 * (n : ℝ) + 1)
    (α R : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ)
    (S : Finset (Sym2 (Vertex n))) (hS : S ⊆ SimpleGraph.nonDiagSym2Finset (Vertex n))
    (mult : Sym2 (Vertex n) → ℕ) (hmult : ∀ e ∈ S, 1 ≤ mult e) :
    ∫ G, (∏ e ∈ S, sym2EdgeWeight n α R ψ G e ^ mult e)
      ∂(erdosRenyiRadiusMeasure n c R ψ) =
      ∏ e ∈ S, (c / (2 * (n : ℝ) + 1)) *
        edgeKernel α ψ (mult e) (|((e.out.1 : ℝ) - (e.out.2 : ℝ))| / R) := by
  classical
  let w : Sym2 (Vertex n) → ℝ := Sym2.lift
    ⟨fun (u v : Vertex n) ↦ 1 + α * (ψ (|((u : ℝ) - (v : ℝ))| / R)) ^ 2,
      fun u v ↦ by simp only [abs_sub_comm]⟩
  have hsym2_eq : ∀ G e, sym2EdgeWeight n α R ψ G e = if e ∈ G.edgeSet then w e else 0 := by
    intro G e; rcases e with ⟨u, v⟩; simp [sym2EdgeWeight, w]
  let g : Sym2 (Vertex n) → Bool → ℝ := fun e b ↦
    if e ∈ S then (if b then w e ^ mult e else 0) else 1
  have hprod_eq : ∀ G : SimpleGraph (Vertex n),
      (∏ e ∈ S, sym2EdgeWeight n α R ψ G e ^ mult e) =
      ∏ e ∈ SimpleGraph.nonDiagSym2Finset (Vertex n), g e (edgeBool e G) := fun G ↦ by
    rw [← Finset.prod_sdiff hS]
    have hrest : ∏ e ∈ SimpleGraph.nonDiagSym2Finset (Vertex n) \ S, g e (edgeBool e G) = 1 :=
      Finset.prod_eq_one fun e he ↦ by simp [g, (Finset.mem_sdiff.mp he).2]
    rw [hrest, one_mul]
    refine Finset.prod_congr rfl fun e heS ↦ ?_
    have hm0 : mult e ≠ 0 := Nat.ne_of_gt (hmult e heS)
    dsimp [g, edgeBool]
    simp only [heS, ↓reduceIte, hsym2_eq]
    by_cases heG : e ∈ G.edgeSet
    · simp [heG]
    · simp [heG, zero_pow hm0]
  simp_rw [hprod_eq, erdosRenyiRadiusMeasure]
  rw [integral_prod_edgeBool_inhomogeneousRandomMeasure, ← Finset.prod_sdiff hS]
  have hrest : ∏ e ∈ SimpleGraph.nonDiagSym2Finset (Vertex n) \ S,
      ((edgeProb n c R ψ e : ℝ) * g e true + (1 - (edgeProb n c R ψ e : ℝ)) * g e false) = 1 :=
    Finset.prod_eq_one fun e he ↦ by
      simp only [g, (Finset.mem_sdiff.mp he).2, ↓reduceIte, mul_one]; ring
  rw [hrest, one_mul]
  refine Finset.prod_congr rfl fun e heS ↦ ?_
  have hfalse : (g e false) = 0 := by simp [g, heS]
  have htrue : g e true = w e ^ mult e := by simp [g, heS]
  rw [hfalse, htrue, mul_zero, add_zero]
  have hmk : e = s(e.out.1, e.out.2) := (Sym2.mk_fst_out_snd_out e).symm
  have hp_eq : (edgeProb n c R ψ e : ℝ) = (c / (2 * (n : ℝ) + 1)) *
      Real.exp (-(ψ (((e.out.1 : ℝ) - (e.out.2 : ℝ)) / R)) ^ 2) := by
    conv_lhs => rw [hmk]
    exact edgeProb_coe_eq_of_even hc0 hcN R hψ e.out.1 e.out.2
  have hw_eq : w e = 1 + α * (ψ (|((e.out.1 : ℝ) - (e.out.2 : ℝ))| / R)) ^ 2 := by
    conv_lhs => rw [hmk]
    rfl
  rw [hp_eq, hw_eq, edgeKernel_def]
  have heven_arg : ψ (((e.out.1 : ℝ) - (e.out.2 : ℝ)) / R) =
      ψ (|((e.out.1 : ℝ) - (e.out.2 : ℝ))| / R) := by
    rcases le_total 0 ((e.out.1 : ℝ) - (e.out.2 : ℝ)) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_div, hψ _]
  rw [heven_arg]; ring

/-- Total number of weighted closed `q`-step walks
`X^{(\alpha, q)}_{N,c,R} = \mathrm{Tr}((A^{(\alpha)})^q)`. -/
noncomputable def closedWalkCount (n q : ℕ) (α R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) : ℝ :=
  (weightedAdjMatrix n α R ψ G ^ q).trace

/-- Definitional unfolding of `closedWalkCount`. -/
theorem closedWalkCount_def (n q : ℕ) (α R : ℝ) (ψ : ℝ → ℝ) (G : SimpleGraph (Vertex n)) :
    closedWalkCount n q α R ψ G = (weightedAdjMatrix n α R ψ G ^ q).trace := rfl

/-- Total number of weighted open `q`-step walks
`Y^{(\alpha, q)}_{N,c,R} = \sum_{i,j} ((A^{(\alpha)})^q)_{ij}`. -/
noncomputable def openWalkCount (n q : ℕ) (α R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) : ℝ :=
  ∑ u : Vertex n, ∑ v : Vertex n, (weightedAdjMatrix n α R ψ G ^ q) u v

/-- Definitional unfolding of `openWalkCount`. -/
theorem openWalkCount_def (n q : ℕ) (α R : ℝ) (ψ : ℝ → ℝ) (G : SimpleGraph (Vertex n)) :
    openWalkCount n q α R ψ G =
      ∑ u : Vertex n, ∑ v : Vertex n, (weightedAdjMatrix n α R ψ G ^ q) u v := rfl

private lemma matrix_pow_apply_eq_sum_walks {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) : ∀ (q : ℕ) (u v : V),
    (M ^ q) u v = ∑ w : {w : Fin (q + 1) → V // w 0 = u ∧ w (Fin.last q) = v},
      ∏ t : Fin q, M (w.1 t.castSucc) (w.1 t.succ)
  | 0, u, v => by
    rw [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      have huniq : Unique {w : Fin 1 → V // w 0 = u ∧ w (Fin.last 0) = u} :=
        ⟨⟨⟨fun _ ↦ u, rfl, rfl⟩⟩, fun w ↦ Subtype.ext (funext fun i ↦ by
          rw [Fin.eq_zero i]; exact w.2.1)⟩
      simp only [↓reduceIte, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty]
    · have hemp : IsEmpty {w : Fin 1 → V // w 0 = u ∧ w (Fin.last 0) = v} :=
        ⟨fun w ↦ huv (w.2.1.symm.trans w.2.2)⟩
      simp only [huv, ↓reduceIte, Fintype.sum_empty]
  | q + 1, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [matrix_pow_apply_eq_sum_walks M q u]
    let T := {p : V × (Fin (q + 1) → V) // p.2 0 = u ∧ p.2 (Fin.last q) = p.1}
    have hT : (∑ x : V, (∑ w : {w : Fin (q + 1) → V // w 0 = u ∧ w (Fin.last q) = x},
          ∏ t : Fin q, M (w.1 t.castSucc) (w.1 t.succ)) * M x v) =
        ∑ p : T, (∏ t : Fin q, M (p.1.2 t.castSucc) (p.1.2 t.succ)) * M p.1.1 v := by
      simp_rw [Finset.sum_mul]
      rw [← Fintype.sum_fiberwise (fun p : T ↦ p.1.1)
        (fun p : T ↦ (∏ t : Fin q, M (p.1.2 t.castSucc) (p.1.2 t.succ)) * M p.1.1 v)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      let ex : {p : T // p.1.1 = x} ≃
          {w : Fin (q + 1) → V // w 0 = u ∧ w (Fin.last q) = x} :=
        { toFun := fun ⟨⟨⟨_, w⟩, hw0, hwx⟩, hp⟩ ↦ ⟨w, hw0, hp ▸ hwx⟩
          invFun := fun ⟨w, hw0, hwx⟩ ↦ ⟨⟨⟨x, w⟩, hw0, hwx⟩, rfl⟩
          left_inv := fun ⟨⟨⟨_, _⟩, _, _⟩, rfl⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      exact (Fintype.sum_equiv ex _ _ fun ⟨⟨⟨_, _⟩, _, _⟩, rfl⟩ ↦ rfl).symm
    rw [hT]
    let e : T ≃ {w : Fin (q + 2) → V // w 0 = u ∧ w (Fin.last (q + 1)) = v} :=
      { toFun := fun p ↦ ⟨Fin.snoc p.1.2 v,
          by simpa [Fin.snoc_apply_zero] using p.2.1, by simp⟩
        invFun := fun w ↦ ⟨(w.1 (Fin.last q).castSucc, Fin.init w.1),
          by simpa [Fin.init_def] using w.2.1, by simp [Fin.init_def]⟩
        left_inv := fun ⟨⟨x, w⟩, hw0, hwx⟩ ↦ Subtype.ext <| Prod.ext
          (by simpa [Fin.snoc_castSucc] using hwx) (by simp)
        right_inv := fun ⟨w, hw0, hwv⟩ ↦ Subtype.ext <| funext fun i ↦ by
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa [Fin.snoc_last] using hwv.symm
          · simp [Fin.snoc_castSucc, Fin.init_def] }
    refine Fintype.sum_equiv e _ _ fun ⟨⟨x, w⟩, hw0, hwx⟩ ↦ ?_
    dsimp [e]
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hts : t.castSucc.succ = t.succ.castSucc := rfl
      rw [Fin.snoc_castSucc, hts, Fin.snoc_castSucc]
    · change w (Fin.last q) = x at hwx
      have hl : (Fin.last q).succ = Fin.last (q + 1) := rfl
      rw [Fin.snoc_castSucc, hwx, hl, Fin.snoc_last]

/-- **Walk-product expansion `(3.1)`** for `openWalkCount`:
`Y^{(\alpha, q)} = \sum_{i_1,\dots,i_{q+1}} \prod_{t=1}^q A^{(\alpha)}_{i_t i_{t+1}}`. -/
theorem openWalkCount_eq_sum_walks (n q : ℕ) (α R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) :
    openWalkCount n q α R ψ G = ∑ w : Fin (q + 1) → Vertex n,
      ∏ t : Fin q, weightedAdjMatrix n α R ψ G (w t.castSucc) (w t.succ) := by
  rw [openWalkCount_def]
  simp_rw [matrix_pow_apply_eq_sum_walks]
  rw [← Fintype.sum_prod_type',
    ← Fintype.sum_fiberwise (fun w : Fin (q + 1) → Vertex n ↦ (w 0, w (Fin.last q)))
      (fun w ↦ ∏ t : Fin q, weightedAdjMatrix n α R ψ G (w t.castSucc) (w t.succ))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let e : {w : Fin (q + 1) → Vertex n // w 0 = p.1 ∧ w (Fin.last q) = p.2} ≃
      {w : Fin (q + 1) → Vertex n // (w 0, w (Fin.last q)) = p} :=
    { toFun := fun ⟨w, h0, hq⟩ ↦ ⟨w, Prod.ext h0 hq⟩
      invFun := fun ⟨w, hp⟩ ↦ ⟨w, congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- **Triple-walk expansion `(5.1)`** for `closedWalkCount` at `q = 3`:
`X^{(\alpha, 3)} = \sum_{i_1, i_2, i_3}
A^{(\alpha)}_{i_1 i_2} A^{(\alpha)}_{i_2 i_3} A^{(\alpha)}_{i_3 i_1}`. -/
theorem closedWalkCount_three_eq_sum_triples (n : ℕ) (α R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) :
    closedWalkCount n 3 α R ψ G = ∑ i₁ : Vertex n, ∑ i₂ : Vertex n, ∑ i₃ : Vertex n,
      weightedAdjMatrix n α R ψ G i₁ i₂ *
        weightedAdjMatrix n α R ψ G i₂ i₃ *
        weightedAdjMatrix n α R ψ G i₃ i₁ := by
  rw [closedWalkCount_def, Matrix.trace, show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]

/-- Normalized weighted triangle count
`T^{(\alpha)}_{N,c,R} = \frac{1}{6} X^{(\alpha, 3)}_{N,c,R}`. -/
noncomputable def weightedTriangleCount (n : ℕ) (α R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) : ℝ :=
  (1 / 6 : ℝ) * closedWalkCount n 3 α R ψ G

/-- Definitional unfolding of `weightedTriangleCount`. -/
theorem weightedTriangleCount_def (n : ℕ) (α R : ℝ) (ψ : ℝ → ℝ) (G : SimpleGraph (Vertex n)) :
    weightedTriangleCount n α R ψ G = (1 / 6 : ℝ) * closedWalkCount n 3 α R ψ G := rfl

/-- At `α = 0`, `weightedTriangleCount` coincides with the canonical `SimpleGraph.triangleCount`
from `PaperLib.Combinatorics.TrianglePacking.Basic`. -/
theorem weightedTriangleCount_zero_eq_triangleCount (n : ℕ) (R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) [DecidableRel G.Adj] :
    weightedTriangleCount n 0 R ψ G = (G.triangleCount : ℝ) := by
  classical
  have hX : closedWalkCount n 3 0 R ψ G = 6 * (G.triangleCount : ℝ) := by
    rw [closedWalkCount_three_eq_sum_triples]
    simp_rw [weightedAdjMatrix_zero_eq_adjMatrix, SimpleGraph.adjMatrix_apply]
    let P : Vertex n × Vertex n × Vertex n → Prop :=
      fun t ↦ G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.2.2 t.1
    have hsum_card : (∑ i₁ : Vertex n, ∑ i₂ : Vertex n, ∑ i₃ : Vertex n,
        (if G.Adj i₁ i₂ then (1 : ℝ) else 0) *
          (if G.Adj i₂ i₃ then (1 : ℝ) else 0) *
          (if G.Adj i₃ i₁ then (1 : ℝ) else 0)) =
        (((Finset.univ : Finset (Vertex n × Vertex n × Vertex n)).filter P).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
        Finset.sum_congr rfl fun i₃ _ ↦ ?_
      split_ifs <;> simp_all
    rw [hsum_card, SimpleGraph.triangleCount_def]
    let f : Vertex n × Vertex n × Vertex n → Finset (Vertex n) := fun t ↦ {t.1, t.2.1, t.2.2}
    have hf_mem : ∀ t ∈ (Finset.univ : Finset (Vertex n × Vertex n × Vertex n)).filter P,
        f t ∈ G.cliqueFinset 3 := fun ⟨a, b, c⟩ ht ↦ by
      rw [Finset.mem_filter] at ht
      obtain ⟨hab, hbc, hca⟩ := ht.2
      have hne1 : a ≠ b := G.ne_of_adj hab
      have hne2 : b ≠ c := G.ne_of_adj hbc
      have hne3 : a ≠ c := (G.ne_of_adj hca).symm
      rw [SimpleGraph.mem_cliqueFinset_iff]
      refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
      · simp only [Finset.mem_coe, f, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hca.symm
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hca
        · exact hbc.symm
        · exact absurd rfl hxy
      · simp only [f]
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne3]),
          Finset.card_insert_of_notMem (by simp [hne2]), Finset.card_singleton]
    have hfib : ((Finset.univ : Finset (Vertex n × Vertex n × Vertex n)).filter P).card =
        ∑ s ∈ G.cliqueFinset 3,
          (((Finset.univ : Finset (Vertex n × Vertex n × Vertex n)).filter P).filter
            (fun t ↦ f t = s)).card :=
      Finset.card_eq_sum_card_fiberwise hf_mem
    rw [hfib]
    have hcard6 : ∀ s ∈ G.cliqueFinset 3,
        (((Finset.univ : Finset (Vertex n × Vertex n × Vertex n)).filter P).filter
          (fun t ↦ f t = s)).card = 6 := fun s hs ↦ by
      rw [SimpleGraph.mem_cliqueFinset_iff] at hs
      let F : Finset (Vertex n × Vertex n × Vertex n) :=
        ((Finset.univ : Finset (Vertex n × Vertex n × Vertex n)).filter P).filter (fun t ↦ f t = s)
      have he : Fintype.card F = Fintype.card (Fin 3 ≃ s) := by
        refine Fintype.card_congr
          { toFun := fun ⟨⟨a, b, c⟩, ht⟩ ↦ by
              have ht' := ht
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, P, f] at ht'
              have hfs : ({a, b, c} : Finset (Vertex n)) = s := ht'.2
              have hne1 : a ≠ b := G.ne_of_adj ht'.1.1
              have hne2 : b ≠ c := G.ne_of_adj ht'.1.2.1
              have hne3 : a ≠ c := (G.ne_of_adj ht'.1.2.2).symm
              refine Equiv.ofBijective
                (fun i : Fin 3 ↦ match i with
                  | 0 => ⟨a, hfs ▸ by simp⟩
                  | 1 => ⟨b, hfs ▸ by simp⟩
                  | 2 => ⟨c, hfs ▸ by simp⟩) ⟨?_, ?_⟩
              · intro i j hij
                fin_cases i <;> fin_cases j <;> simp_all
              · rintro ⟨x, hx⟩
                rw [← hfs] at hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · exact ⟨0, rfl⟩
                · exact ⟨1, rfl⟩
                · exact ⟨2, rfl⟩
            invFun := fun e ↦ ⟨((e 0).1, (e 1).1, (e 2).1), by
              simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, P, f]
              refine ⟨⟨hs.1 (e 0).2 (e 1).2 (fun h ↦ by
                  have := e.injective (Subtype.ext h); simp at this),
                hs.1 (e 1).2 (e 2).2 (fun h ↦ by
                  have := e.injective (Subtype.ext h); simp at this),
                hs.1 (e 2).2 (e 0).2 (fun h ↦ by
                  have := e.injective (Subtype.ext h); simp at this)⟩, ?_⟩
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              refine ⟨?_, fun hx ↦ ?_⟩
              · rintro (rfl | rfl | rfl) <;> exact Subtype.coe_prop _
              · obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
                fin_cases i
                · exact Or.inl (Subtype.ext_iff.mp hi).symm
                · exact Or.inr (Or.inl (Subtype.ext_iff.mp hi).symm)
                · exact Or.inr (Or.inr (Subtype.ext_iff.mp hi).symm)⟩
            left_inv := fun ⟨⟨a, b, c⟩, _⟩ ↦ rfl
            right_inv := fun e ↦ Equiv.ext fun i ↦ by fin_cases i <;> rfl }
      have hs3 : Fintype.card s = 3 := (Fintype.card_coe s).trans hs.2
      rw [← Fintype.card_coe F, he, Fintype.card_equiv (Fintype.equivFinOfCardEq hs3).symm]
      decide
    rw [Finset.sum_congr rfl hcard6, Finset.sum_const, smul_eq_mul, mul_comm]; push_cast; ring
  rw [weightedTriangleCount_def, hX]; ring

/-- Half average vertex degree `\Delta_{N,c,R} = \frac{1}{2 N} Y^{(0, 1)}_{N,c,R}` (`(6.16)`). -/
noncomputable def avgVertexDegree (n : ℕ) (R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) : ℝ :=
  (1 / (2 * (Fintype.card (Vertex n) : ℝ))) * openWalkCount n 1 0 R ψ G

/-- Definitional unfolding of `avgVertexDegree`. -/
theorem avgVertexDegree_def (n : ℕ) (R : ℝ) (ψ : ℝ → ℝ) (G : SimpleGraph (Vertex n)) :
    avgVertexDegree n R ψ G =
      (1 / (2 * (Fintype.card (Vertex n) : ℝ))) * openWalkCount n 1 0 R ψ G := rfl

/-- Evaluation of `avgVertexDegree` in terms of vertex degrees. -/
theorem avgVertexDegree_eq_sum_degree (n : ℕ) (R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) [DecidableRel G.Adj] :
    avgVertexDegree n R ψ G =
      (1 / (2 * (Fintype.card (Vertex n) : ℝ))) * ∑ u : Vertex n, (G.degree u : ℝ) := by
  rw [avgVertexDegree_def, openWalkCount_def, pow_one, weightedAdjMatrix_zero_eq_adjMatrix]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← G.card_neighborFinset_eq_degree]
  simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole]
  congr 2; ext x; simp

/-- Number of quadrangles (4-cycles) `S_{N,c,R}` (`(6.25)` with corrected non-backtracking
condition `i_1 ≠ i_3 ∧ i_2 ≠ i_4`). -/
noncomputable def quadrangleCount (n : ℕ) (R : ℝ) (ψ : ℝ → ℝ)
    (G : SimpleGraph (Vertex n)) : ℝ :=
  (1 / 8 : ℝ) * ∑ i₁ : Vertex n, ∑ i₂ : Vertex n, ∑ i₃ : Vertex n, ∑ i₄ : Vertex n,
    if i₁ ≠ i₃ ∧ i₂ ≠ i₄ then
      weightedAdjMatrix n 0 R ψ G i₁ i₂ * weightedAdjMatrix n 0 R ψ G i₂ i₃ *
        weightedAdjMatrix n 0 R ψ G i₃ i₄ * weightedAdjMatrix n 0 R ψ G i₄ i₁
    else 0

/-- Definitional unfolding of `quadrangleCount`. -/
theorem quadrangleCount_def (n : ℕ) (R : ℝ) (ψ : ℝ → ℝ) (G : SimpleGraph (Vertex n)) :
    quadrangleCount n R ψ G =
      (1 / 8 : ℝ) * ∑ i₁ : Vertex n, ∑ i₂ : Vertex n, ∑ i₃ : Vertex n, ∑ i₄ : Vertex n,
        if i₁ ≠ i₃ ∧ i₂ ≠ i₄ then
          weightedAdjMatrix n 0 R ψ G i₁ i₂ * weightedAdjMatrix n 0 R ψ G i₂ i₃ *
            weightedAdjMatrix n 0 R ψ G i₃ i₄ * weightedAdjMatrix n 0 R ψ G i₄ i₁
        else 0 := rfl

/-- Exact expectation of `quadrangleCount` over injective 4-tuples `Fin 4 ↪ Vertex n`. -/
theorem integral_quadrangleCount_eq_sum_embeddings {n : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hcN : c ≤ 2 * (n : ℝ) + 1) (R : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ) :
    (∫ G, quadrangleCount n R ψ G ∂(erdosRenyiRadiusMeasure n c R ψ)) =
      (1 / 8 : ℝ) * ∑ s : (Fin 4 ↪ Vertex n),
        (c / (2 * (n : ℝ) + 1)) ^ 4 *
          (edgeKernel 0 ψ 0 (|((s 0 : ℝ) - (s 1 : ℝ))| / R) *
            edgeKernel 0 ψ 0 (|((s 1 : ℝ) - (s 2 : ℝ))| / R) *
            edgeKernel 0 ψ 0 (|((s 2 : ℝ) - (s 3 : ℝ))| / R) *
            edgeKernel 0 ψ 0 (|((s 3 : ℝ) - (s 0 : ℝ))| / R)) := by
  classical
  have hrew : ∀ G : SimpleGraph (Vertex n), quadrangleCount n R ψ G =
      (1 / 8 : ℝ) * ∑ s : (Fin 4 ↪ Vertex n),
        weightedAdjMatrix n 0 R ψ G (s 0) (s 1) *
          weightedAdjMatrix n 0 R ψ G (s 1) (s 2) *
          weightedAdjMatrix n 0 R ψ G (s 2) (s 3) *
          weightedAdjMatrix n 0 R ψ G (s 3) (s 0) := fun G ↦ by
    rw [quadrangleCount_def]; congr 1
    let P : Vertex n × Vertex n × Vertex n × Vertex n → Prop := fun t ↦
      t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧
        G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧ G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1
    have hL : (∑ i₁ : Vertex n, ∑ i₂ : Vertex n, ∑ i₃ : Vertex n, ∑ i₄ : Vertex n,
        if i₁ ≠ i₃ ∧ i₂ ≠ i₄ then
          weightedAdjMatrix n 0 R ψ G i₁ i₂ * weightedAdjMatrix n 0 R ψ G i₂ i₃ *
            weightedAdjMatrix n 0 R ψ G i₃ i₄ * weightedAdjMatrix n 0 R ψ G i₄ i₁
        else 0) = (((Finset.univ : Finset (Vertex n × Vertex n × Vertex n × Vertex n)).filter
          P).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
        Finset.sum_congr rfl fun i₃ _ ↦ Finset.sum_congr rfl fun i₄ _ ↦ ?_
      simp only [weightedAdjMatrix_zero_eq_adjMatrix, SimpleGraph.adjMatrix_apply]
      by_cases h13 : i₁ ≠ i₃ <;> by_cases h24 : i₂ ≠ i₄ <;>
        by_cases h12 : G.Adj i₁ i₂ <;> by_cases h23 : G.Adj i₂ i₃ <;>
        by_cases h34 : G.Adj i₃ i₄ <;> by_cases h41 : G.Adj i₄ i₁ <;>
        simp [h13, h24, h12, h23, h34, h41]
    have hR : (∑ s : (Fin 4 ↪ Vertex n),
        weightedAdjMatrix n 0 R ψ G (s 0) (s 1) *
          weightedAdjMatrix n 0 R ψ G (s 1) (s 2) *
          weightedAdjMatrix n 0 R ψ G (s 2) (s 3) *
          weightedAdjMatrix n 0 R ψ G (s 3) (s 0)) =
        (((Finset.univ : Finset (Fin 4 ↪ Vertex n)).filter (fun s ↦ G.Adj (s 0) (s 1) ∧
          G.Adj (s 1) (s 2) ∧ G.Adj (s 2) (s 3) ∧ G.Adj (s 3) (s 0))).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [weightedAdjMatrix_zero_eq_adjMatrix, SimpleGraph.adjMatrix_apply]
      by_cases h01 : G.Adj (s 0) (s 1) <;> by_cases h12 : G.Adj (s 1) (s 2) <;>
        by_cases h23 : G.Adj (s 2) (s 3) <;> by_cases h30 : G.Adj (s 3) (s 0) <;>
        simp [h01, h12, h23, h30]
    rw [hL, hR]; congr 1
    refine Finset.card_bij
      (fun t ht ↦ ⟨fun i ↦ match i with
          | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at ht
        rcases ht with ⟨h13, h24, h12, h23, h34, h41⟩
        have h12' := G.ne_of_adj h12; have h23' := G.ne_of_adj h23
        have h34' := G.ne_of_adj h34; have h41' := G.ne_of_adj h41
        intro i j hij
        fin_cases i <;> fin_cases j <;> dsimp at hij <;>
          first
          | rfl
          | exact False.elim (h12' hij) | exact False.elim (h12'.symm hij)
          | exact False.elim (h13 hij) | exact False.elim (h13.symm hij)
          | exact False.elim (h41' hij) | exact False.elim (h41'.symm hij)
          | exact False.elim (h23' hij) | exact False.elim (h23'.symm hij)
          | exact False.elim (h24 hij) | exact False.elim (h24.symm hij)
          | exact False.elim (h34' hij) | exact False.elim (h34'.symm hij)⟩)
      (fun t ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at ht ⊢
        exact ⟨ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩)
      (fun t₁ _ t₂ _ heq ↦
        Prod.ext (congrArg (fun f : Fin 4 ↪ Vertex n ↦ f 0) heq)
          (Prod.ext (congrArg (fun f : Fin 4 ↪ Vertex n ↦ f 1) heq)
            (Prod.ext (congrArg (fun f : Fin 4 ↪ Vertex n ↦ f 2) heq)
              (congrArg (fun f : Fin 4 ↪ Vertex n ↦ f 3) heq))))
      (fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        refine ⟨(s 0, s 1, s 2, s 3), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
          exact ⟨s.injective.ne (by decide), s.injective.ne (by decide), hs⟩, ?_⟩
        ext i; fin_cases i <;> rfl)
  simp_rw [hrew]; rw [integral_const_mul]
  have hint_sum : ∀ f : (Fin 4 ↪ Vertex n) → SimpleGraph (Vertex n) → ℝ,
      (∫ G, (∑ s : Fin 4 ↪ Vertex n, f s G) ∂(erdosRenyiRadiusMeasure n c R ψ)) =
      ∑ s : Fin 4 ↪ Vertex n, ∫ G, f s G ∂(erdosRenyiRadiusMeasure n c R ψ) := fun f ↦ by
    simp_rw [erdosRenyiRadiusMeasure, SimpleGraph.integral_inhomogeneousRandomMeasure,
      Finset.mul_sum]; exact Finset.sum_comm
  rw [hint_sum]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  let e₀ := s(s 0, s 1); let e₁ := s(s 1, s 2); let e₂ := s(s 2, s 3); let e₃ := s(s 3, s 0)
  let S : Finset (Sym2 (Vertex n)) := {e₀, e₁, e₂, e₃}
  have hS : S ⊆ SimpleGraph.nonDiagSym2Finset (Vertex n) := fun e he ↦ by
    rw [SimpleGraph.mem_nonDiagSym2Finset_iff]
    simp only [S, e₀, e₁, e₂, e₃, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [Sym2.mk_isDiag_iff, s.injective.ne]
  have hne : ∀ {a b c d : Fin 4}, a ≠ c → a ≠ d → s(s a, s b) ≠ s(s c, s d) :=
    fun hac had h ↦ (Sym2.eq_iff.mp h).elim
      (fun h1 ↦ hac (s.injective h1.1)) (fun h1 ↦ had (s.injective h1.1))
  have h01 : e₀ ∉ ({e₁, e₂, e₃} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne (by decide) (by decide), hne (by decide) (by decide),
      (hne (by decide) (by decide)).symm⟩
  have h12 : e₁ ∉ ({e₂, e₃} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne (by decide) (by decide), hne (by decide) (by decide)⟩
  have h23 : e₂ ∉ ({e₃} : Finset _) := by
    simp only [Finset.mem_singleton]
    exact hne (by decide) (by decide)
  have hintegrand : ∀ G : SimpleGraph (Vertex n),
      weightedAdjMatrix n 0 R ψ G (s 0) (s 1) * weightedAdjMatrix n 0 R ψ G (s 1) (s 2) *
        weightedAdjMatrix n 0 R ψ G (s 2) (s 3) * weightedAdjMatrix n 0 R ψ G (s 3) (s 0) =
      ∏ e ∈ S, sym2EdgeWeight n 0 R ψ G e ^ 1 := fun G ↦ by
    simp only [pow_one, S, Finset.prod_insert h01, Finset.prod_insert h12, Finset.prod_insert h23,
      Finset.prod_singleton, e₀, e₁, e₂, e₃, sym2EdgeWeight_mk]; ring
  simp_rw [hintegrand]
  rw [integral_prod_edgeWeight_pow hc0 hcN 0 R hψ S hS (fun _ ↦ 1) (fun _ _ ↦ le_rfl)]
  have hout : ∀ (u v : Vertex n),
      edgeKernel 0 ψ 1 (|((s(u, v).out.1 : ℝ) - (s(u, v).out.2 : ℝ))| / R) =
        edgeKernel 0 ψ 0 (|((u : ℝ) - (v : ℝ))| / R) := fun u v ↦ by
    simp only [edgeKernel_zero_left]
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, abs_sub_comm]
  simp only [S, Finset.prod_insert h01, Finset.prod_insert h12, Finset.prod_insert h23,
    Finset.prod_singleton, e₀, e₁, e₂, e₃, hout]; ring

end Papers.arxiv_2407_11667
