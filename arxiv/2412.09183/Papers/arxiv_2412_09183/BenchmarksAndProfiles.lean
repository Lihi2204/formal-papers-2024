module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Long, Coralia Cartis, Paz Fink Shustin,
   "Dimensionality Reduction Techniques for Global Bayesian Optimisation", arXiv:2412.09183 (v1),
   https://arxiv.org/abs/2412.09183. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Benchmark Test Problems, Low-Rank Embeddings, and Solver Profiles

This module formalizes under standard Lean axioms the high-dimensional benchmark test functions,
4-dimensional Shekel low-rank test functions, orthogonal low-rank test-problem construction, REMBO
linear random-embedding objective, and Moré–Wild performance and data profiles used to evaluate
global Bayesian optimisation algorithms in `arXiv:2412.09183v1`.

## Main declarations

* `Papers.arxiv_2412_09183.hyperbox`: compact, convex coordinate box domains in
  `EuclideanSpace ℝ (Fin D)`.
* `Papers.arxiv_2412_09183.ackleyFunction`, `Papers.arxiv_2412_09183.levyFunction`,
  `Papers.arxiv_2412_09183.rosenbrockFunction`, `Papers.arxiv_2412_09183.rastriginFunction`,
  `Papers.arxiv_2412_09183.styblinskiTangFunction`: standard `D`-dimensional full-rank benchmark
  objectives together with continuity, global lower bounds, exact minimizers, exact box infima,
  critical-point equations, and tight sum-of-squares enclosure for the Styblinski–Tang minimum.
* `Papers.arxiv_2412_09183.shekel5Function`, `Papers.arxiv_2412_09183.shekel7Function`,
  `Papers.arxiv_2412_09183.sInf_shekel5Function_enclosure`,
  `Papers.arxiv_2412_09183.sInf_shekel7Function_enclosure`: standard `4`-dimensional Shekel 5
  and Shekel 7 low-rank benchmark objectives on `[0, 10]^4`, together with continuity, compact-box
  minimizer attainment, and sharp rational enclosures `[-10.1533, -10.1531]` and
  `[-10.4030, -10.4029]` of their global minima.
* `Papers.arxiv_2412_09183.zeroPadFunction`, `Papers.arxiv_2412_09183.rotatedLowRankFunction`,
  `Papers.arxiv_2412_09183.effectiveSubspace`, `Papers.arxiv_2412_09183.constantSubspace`:
  zero-padded low-rank extensions and orthogonal rotations `f(x) = h(Q x)`, proving row
  orthonormality, exact subspace dimensions `d_e` and `D - d_e`, orthogonal-complement duality
  `constantSubspace = (effectiveSubspace)ᗮ`, invariance along the constant subspace, factorization
  through `Submodule.starProjection`, and invariance of the global range and infimum.
* `Papers.arxiv_2412_09183.remboObjective`, `Papers.arxiv_2412_09183.remboBox`: the REMBO
  reduced-subspace objective `g(y) = f(A y)` on `[-δ, δ]^d`, proving general lower bounds,
  unconstrained range/infimum equivalence under surjective effective-coordinate projection, and
  exact box-constrained infimum attainment.
* `Papers.arxiv_2412_09183.meetsAccuracyCriterion`, `Papers.arxiv_2412_09183.evalsToAccuracy`,
  `Papers.arxiv_2412_09183.performanceRatio`, `Papers.arxiv_2412_09183.performanceProfile`,
  `Papers.arxiv_2412_09183.performanceProfile_le_solved_fraction`,
  `Papers.arxiv_2412_09183.dataProfile`: Moré–Wild stopping accuracy criterion, evaluation-count
  functional in `ENat`, performance ratios (assigning `⊤` to failed runs `M p s = ⊤`), cumulative
  performance profiles bounded by the solved-problem fraction, and budget/accuracy monotonicity of
  data profiles.

## Source correspondence

* Box-constrained global optimisation problem (`main.tex`) and Section 4
  REMBO linear embedding formulation (`main.tex`, lines 204–211; Tables
  `\label{test_set1_data_profiles}` and `\label{test_set2_data_profiles}`).
* Appendix A.1 full-rank `D`-dimensional test set (`appendix.tex`, lines 29–50). For
  Styblinski–Tang, the exact one-dimensional minimum is
  `-39.1661657...`, rigorously enclosed in `[-39.16617, -39.16616]` (matching `-156.664` at `D = 4`
  in `\label{Low-rank Test problem}`).
* Appendix A.2 high-dimensional low-rank test set (`appendix.tex`, lines 54–85,
  `\label{Appendix High-dimensional Low-rank Test Set}` and `\label{Low-rank Test problem}`):
  `shekel5Function`, `shekel7Function`, `sInf_shekel5Function_enclosure` (matching `-10.1532`),
  `sInf_shekel7Function_enclosure` (matching `-10.4029`), `zeroPadFunction`,
  `rotatedLowRankFunction`, `effectiveSubspace`, and `constantSubspace`.
* Appendix B.2 solver evaluation methodology (`appendix.tex`, lines 166–184):
  `meetsAccuracyCriterion`,
  `evalsToAccuracy`, `performanceRatio`, `performanceProfile`,
  `performanceProfile_le_solved_fraction`, and `dataProfile`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_09183

open scoped Matrix

noncomputable section

/-! ### Coordinate Hyperboxes -/

/-- Coordinate axis-aligned box `{x ∈ ℝ^D | ∀ i, l i ≤ x i ∧ x i ≤ u i}` in `D`-dimensional
Euclidean space. -/
def hyperbox {D : ℕ} (l u : Fin D → ℝ) : Set (EuclideanSpace ℝ (Fin D)) :=
  {x | ∀ i, l i ≤ x i ∧ x i ≤ u i}

/-- Definitional unfolding of `hyperbox`. -/
theorem hyperbox_def {D : ℕ} (l u : Fin D → ℝ) :
    hyperbox l u = {x | ∀ i, l i ≤ x i ∧ x i ≤ u i} := rfl

/-- Membership characterization for `hyperbox`. -/
@[simp, grind =]
theorem mem_hyperbox {D : ℕ} {l u : Fin D → ℝ} {x : EuclideanSpace ℝ (Fin D)} :
    x ∈ hyperbox l u ↔ ∀ i, l i ≤ x i ∧ x i ≤ u i := Iff.rfl

/-- A coordinate hyperbox is nonempty whenever `l i ≤ u i` holds componentwise. -/
theorem hyperbox_nonempty {D : ℕ} {l u : Fin D → ℝ} (hlu : ∀ i, l i ≤ u i) :
    (hyperbox l u).Nonempty :=
  ⟨WithLp.toLp 2 l, fun i ↦ ⟨le_rfl, hlu i⟩⟩

private theorem continuous_coord {D : ℕ} (i : Fin D) :
    Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦ (x.ofLp i : ℝ)) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin D ↦ ℝ))

private theorem continuous_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (fun x ↦ f i x)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (0 : ℝ))
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact Continuous.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every coordinate hyperbox in `EuclideanSpace ℝ (Fin D)` is compact. -/
theorem isCompact_hyperbox {D : ℕ} (l u : Fin D → ℝ) : IsCompact (hyperbox l u) := by
  have heq : hyperbox l u = (WithLp.toLp 2 : (Fin D → ℝ) → EuclideanSpace ℝ (Fin D)) ''
      (Set.pi Set.univ fun i ↦ Set.Icc (l i) (u i)) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩, fun ⟨y, hy, hx⟩ i ↦ hx ▸ hy i (Set.mem_univ i)⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin D ↦ ℝ))

/-- Every coordinate hyperbox in `EuclideanSpace ℝ (Fin D)` is convex. -/
theorem convex_hyperbox {D : ℕ} (l u : Fin D → ℝ) : Convex ℝ (hyperbox l u) := by
  intro x hx y hy a b ha hb hab i
  change l i ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ u i
  obtain ⟨hlx, hux⟩ := hx i
  obtain ⟨hly, huy⟩ := hy i
  have h1 : l i = a * l i + b * l i := by rw [← add_mul, hab, one_mul]
  have h2 : u i = a * u i + b * u i := by rw [← add_mul, hab, one_mul]
  exact ⟨by nlinarith, by nlinarith⟩

private theorem sInf_image_eq_of_forall_ge {α : Type*} {f : α → ℝ} {S : Set α} {c : ℝ}
    {x₀ : α} (hx₀ : x₀ ∈ S) (hf₀ : f x₀ = c) (hle : ∀ x ∈ S, c ≤ f x) :
    sInf (f '' S) = c :=
  le_antisymm
    (csInf_le ⟨c, by rintro _ ⟨x, hx, rfl⟩; exact hle x hx⟩ ⟨x₀, hx₀, hf₀⟩)
    (le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hle x hx))

/-! ### Full-Rank `D`-Dimensional Benchmark Test Functions -/

/-- Standard `D`-dimensional Ackley benchmark function on `EuclideanSpace ℝ (Fin D)`. -/
def ackleyFunction {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  -20 * Real.exp (-0.2 * Real.sqrt ((1 / (D : ℝ)) * ∑ i : Fin D, (x i) ^ 2)) -
    Real.exp ((1 / (D : ℝ)) * ∑ i : Fin D, Real.cos (2 * Real.pi * x i)) + 20 + Real.exp 1

/-- Definitional unfolding of `ackleyFunction`. -/
theorem ackleyFunction_def {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    ackleyFunction x =
      -20 * Real.exp (-0.2 * Real.sqrt ((1 / (D : ℝ)) * ∑ i : Fin D, (x i) ^ 2)) -
        Real.exp ((1 / (D : ℝ)) * ∑ i : Fin D, Real.cos (2 * Real.pi * x i)) +
        20 + Real.exp 1 := rfl

/-- Standard search box `[-30, 30]^D` for the Ackley benchmark problem. -/
def ackleyDomain (D : ℕ) : Set (EuclideanSpace ℝ (Fin D)) :=
  hyperbox (fun _ ↦ -30) (fun _ ↦ 30)

/-- The `D`-dimensional Ackley function is continuous everywhere on `EuclideanSpace ℝ (Fin D)`. -/
theorem continuous_ackleyFunction {D : ℕ} : Continuous (ackleyFunction (D := D)) := by
  unfold ackleyFunction
  have hsq : Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦ ∑ i : Fin D, (x i) ^ 2) :=
    continuous_finset_sum Finset.univ fun i _ ↦ (continuous_coord i).pow 2
  have hcos : Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦
      ∑ i : Fin D, Real.cos (2 * Real.pi * x i)) :=
    continuous_finset_sum Finset.univ fun i _ ↦
      Real.continuous_cos.comp (continuous_const.mul (continuous_coord i))
  exact (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul hsq))))).sub
    (Real.continuous_exp.comp (continuous_const.mul hcos))).add continuous_const).add
    continuous_const

/-- For `0 < D`, the Ackley function vanishes at the origin. -/
@[simp, grind =]
theorem ackleyFunction_zero {D : ℕ} (hD : 0 < D) :
    ackleyFunction (0 : EuclideanSpace ℝ (Fin D)) = 0 := by
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  unfold ackleyFunction; simp [hD0]; ring

private theorem ackley_exp_bounds {D : ℕ} (hD : 0 < D) (x : EuclideanSpace ℝ (Fin D)) :
    Real.exp (-0.2 * Real.sqrt ((1 / (D : ℝ)) * ∑ i : Fin D, (x i) ^ 2)) ≤ 1 ∧
      Real.exp ((1 / (D : ℝ)) * ∑ i : Fin D, Real.cos (2 * Real.pi * x i)) ≤ Real.exp 1 := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  refine ⟨Real.exp_le_one_iff.mpr
    (by linarith [Real.sqrt_nonneg ((1 / (D : ℝ)) * ∑ i : Fin D, (x i) ^ 2)]),
    Real.exp_le_exp.mpr ?_⟩
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Real.cos_le_one _)
    (by positivity)).trans_eq (by simp [hDpos.ne'])

/-- For `0 < D`, the Ackley function is globally nonnegative. -/
theorem ackleyFunction_nonneg {D : ℕ} (hD : 0 < D) (x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ ackleyFunction x := by
  obtain ⟨h1, h2⟩ := ackley_exp_bounds hD x; unfold ackleyFunction; linarith

/-- For `0 < D`, the origin is the unique global root and minimizer of `ackleyFunction`. -/
theorem ackleyFunction_eq_zero_iff {D : ℕ} (hD : 0 < D) (x : EuclideanSpace ℝ (Fin D)) :
    ackleyFunction x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ ackleyFunction_zero hD⟩
  obtain ⟨h1, h2⟩ := ackley_exp_bounds hD x
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  set S := (1 / (D : ℝ)) * ∑ i : Fin D, (x i) ^ 2
  have hS_nonneg : 0 ≤ S := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hexp_eq : Real.exp (-0.2 * Real.sqrt S) = Real.exp 0 := by
    rw [Real.exp_zero]; unfold ackleyFunction at hx; linarith
  have hS_eq : S = 0 :=
    (Real.sqrt_eq_zero hS_nonneg).mp (by linarith [Real.exp_injective hexp_eq])
  have hsum_sq : ∑ i : Fin D, (x i) ^ 2 = 0 :=
    (mul_eq_zero.mp hS_eq).resolve_left (by positivity)
  ext i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x j)).mp
    hsum_sq i (Finset.mem_univ i))

/-- For `0 < D`, the global minimum of `ackleyFunction` on `[-30, 30]^D` equals `0`. -/
theorem sInf_ackleyFunction_eq_zero {D : ℕ} (hD : 0 < D) :
    sInf (ackleyFunction '' ackleyDomain D) = 0 :=
  sInf_image_eq_of_forall_ge (x₀ := 0) (fun _ ↦ by change (-30 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 30; norm_num)
    (ackleyFunction_zero hD) (fun x _ ↦ ackleyFunction_nonneg hD x)

/-- Coordinate affine transformation `w(t) = 1 + (t - 1) / 4` used in the Levy test function. -/
def levyCoord (t : ℝ) : ℝ := 1 + (t - 1) / 4

/-- `levyCoord` fixes `1`. -/
@[simp, grind =]
theorem levyCoord_one : levyCoord 1 = 1 := by unfold levyCoord; norm_num

/-- Standard `(D + 1)`-dimensional Levy benchmark function on `EuclideanSpace ℝ (Fin (D + 1))`. -/
def levyFunction {D : ℕ} (x : EuclideanSpace ℝ (Fin (D + 1))) : ℝ :=
  Real.sin (Real.pi * levyCoord (x 0)) ^ 2 +
    (∑ i : Fin D, (levyCoord (x i.castSucc) - 1) ^ 2 *
      (1 + 10 * Real.sin (Real.pi * levyCoord (x i.castSucc) + 1) ^ 2)) +
    (levyCoord (x (Fin.last D)) - 1) ^ 2 *
      (1 + Real.sin (2 * Real.pi * levyCoord (x (Fin.last D))) ^ 2)

/-- Definitional unfolding of `levyFunction`. -/
theorem levyFunction_def {D : ℕ} (x : EuclideanSpace ℝ (Fin (D + 1))) :
    levyFunction x =
      Real.sin (Real.pi * levyCoord (x 0)) ^ 2 +
        (∑ i : Fin D, (levyCoord (x i.castSucc) - 1) ^ 2 *
          (1 + 10 * Real.sin (Real.pi * levyCoord (x i.castSucc) + 1) ^ 2)) +
        (levyCoord (x (Fin.last D)) - 1) ^ 2 *
          (1 + Real.sin (2 * Real.pi * levyCoord (x (Fin.last D))) ^ 2) := rfl

/-- Standard search box `[-10, 10]^D` for the Levy benchmark problem. -/
def levyDomain (D : ℕ) : Set (EuclideanSpace ℝ (Fin D)) :=
  hyperbox (fun _ ↦ -10) (fun _ ↦ 10)

/-- The Levy benchmark function is continuous everywhere on `EuclideanSpace ℝ (Fin (D + 1))`. -/
theorem continuous_levyFunction {D : ℕ} : Continuous (levyFunction (D := D)) := by
  have hlc : ∀ j : Fin (D + 1), Continuous (fun x : EuclideanSpace ℝ (Fin (D + 1)) ↦
      levyCoord (x j)) := fun j ↦
    continuous_const.add (((continuous_coord j).sub continuous_const).div_const 4)
  unfold levyFunction
  refine ((Real.continuous_sin.comp (continuous_const.mul (hlc 0))).pow 2 |>.add ?_).add ?_
  · exact continuous_finset_sum Finset.univ fun i _ ↦
      (((hlc i.castSucc).sub continuous_const).pow 2).mul
        (continuous_const.add (continuous_const.mul ((Real.continuous_sin.comp
          ((continuous_const.mul (hlc i.castSucc)).add continuous_const)).pow 2)))
  · exact (((hlc (Fin.last D)).sub continuous_const).pow 2).mul
      (continuous_const.add ((Real.continuous_sin.comp
        (continuous_const.mul (hlc (Fin.last D)))).pow 2))

/-- The Levy benchmark function vanishes at the all-ones vector `(1, …, 1)`. -/
@[simp, grind =]
theorem levyFunction_ones {D : ℕ} :
    levyFunction (WithLp.toLp 2 (fun _ : Fin (D + 1) ↦ (1 : ℝ))) = 0 := by
  unfold levyFunction; simp

/-- The Levy benchmark function is globally nonnegative. -/
theorem levyFunction_nonneg {D : ℕ} (x : EuclideanSpace ℝ (Fin (D + 1))) :
    0 ≤ levyFunction x := by
  unfold levyFunction
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (by positivity :
    0 ≤ (levyCoord (x (Fin.castSucc i)) - 1) ^ 2 *
      (1 + 10 * Real.sin (Real.pi * levyCoord (x (Fin.castSucc i)) + 1) ^ 2))
  positivity

/-- The all-ones vector `(1, …, 1)` is the unique global root and minimizer of `levyFunction`. -/
theorem levyFunction_eq_zero_iff {D : ℕ} (x : EuclideanSpace ℝ (Fin (D + 1))) :
    levyFunction x = 0 ↔ x = WithLp.toLp 2 (fun _ ↦ 1) := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ levyFunction_ones⟩
  unfold levyFunction at hx
  have h1 : 0 ≤ Real.sin (Real.pi * levyCoord (x 0)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin D, (levyCoord (x i.castSucc) - 1) ^ 2 *
      (1 + 10 * Real.sin (Real.pi * levyCoord (x i.castSucc) + 1) ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have h3 : 0 ≤ (levyCoord (x (Fin.last D)) - 1) ^ 2 *
      (1 + Real.sin (2 * Real.pi * levyCoord (x (Fin.last D))) ^ 2) := by positivity
  have hsum_zero : ∑ i : Fin D, (levyCoord (x i.castSucc) - 1) ^ 2 *
      (1 + 10 * Real.sin (Real.pi * levyCoord (x i.castSucc) + 1) ^ 2) = 0 := by linarith
  have hlast_coord : x (Fin.last D) = 1 := by
    have hsq := (mul_eq_zero.mp (by linarith : (levyCoord (x (Fin.last D)) - 1) ^ 2 *
      (1 + Real.sin (2 * Real.pi * levyCoord (x (Fin.last D))) ^ 2) = 0)).resolve_right
        (by positivity)
    have hw := sq_eq_zero_iff.mp hsq; unfold levyCoord at hw; linarith
  have hcast_coord : ∀ i : Fin D, x i.castSucc = 1 := fun i ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp
      hsum_zero i (Finset.mem_univ i)
    have hw := sq_eq_zero_iff.mp (mul_eq_zero.mp hi |>.resolve_right (by positivity))
    unfold levyCoord at hw; linarith
  ext j; exact Fin.lastCases hlast_coord hcast_coord j

/-- The global minimum of `levyFunction` on `[-10, 10]^(D + 1)` equals `0`. -/
theorem sInf_levyFunction_eq_zero {D : ℕ} :
    sInf (levyFunction '' levyDomain (D + 1)) = 0 :=
  sInf_image_eq_of_forall_ge (x₀ := WithLp.toLp 2 (fun _ : Fin (D + 1) ↦ (1 : ℝ)))
    (fun _ ↦ by change (-10 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 10; norm_num)
    levyFunction_ones (fun x _ ↦ levyFunction_nonneg x)

/-- Standard `D`-dimensional Rosenbrock benchmark function on `EuclideanSpace ℝ (Fin D)`. -/
def rosenbrockFunction {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ i : Fin (D - 1),
    (100 * (x ⟨i.1 + 1, by omega⟩ - (x ⟨i.1, by omega⟩) ^ 2) ^ 2 + (x ⟨i.1, by omega⟩ - 1) ^ 2)

/-- Definitional unfolding of `rosenbrockFunction`. -/
theorem rosenbrockFunction_def {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    rosenbrockFunction x =
      ∑ i : Fin (D - 1),
        (100 * (x ⟨i.1 + 1, by omega⟩ - (x ⟨i.1, by omega⟩) ^ 2) ^ 2 +
          (x ⟨i.1, by omega⟩ - 1) ^ 2) := rfl

/-- Standard search box `[-5, 10]^D` for the Rosenbrock benchmark problem. -/
def rosenbrockDomain (D : ℕ) : Set (EuclideanSpace ℝ (Fin D)) :=
  hyperbox (fun _ ↦ -5) (fun _ ↦ 10)

/-- The `D`-dimensional Rosenbrock function is continuous everywhere on
`EuclideanSpace ℝ (Fin D)`. -/
theorem continuous_rosenbrockFunction {D : ℕ} : Continuous (rosenbrockFunction (D := D)) := by
  unfold rosenbrockFunction; refine continuous_finset_sum Finset.univ fun i _ ↦ ?_
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦ x ⟨i.1, by omega⟩) :=
    continuous_coord ⟨i.1, by omega⟩
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin D) ↦ x ⟨i.1 + 1, by omega⟩) :=
    continuous_coord ⟨i.1 + 1, by omega⟩
  exact (continuous_const.mul ((hc1.sub (hc0.pow 2)).pow 2)).add ((hc0.sub continuous_const).pow 2)

/-- The Rosenbrock function vanishes at the all-ones vector `(1, …, 1)`. -/
@[simp, grind =]
theorem rosenbrockFunction_ones {D : ℕ} :
    rosenbrockFunction (WithLp.toLp 2 (fun _ : Fin D ↦ (1 : ℝ))) = 0 := by
  unfold rosenbrockFunction; simp

/-- The Rosenbrock function is globally nonnegative. -/
theorem rosenbrockFunction_nonneg {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ rosenbrockFunction x := Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For `2 ≤ D`, the all-ones vector `(1, …, 1)` is the unique global root and minimizer of
`rosenbrockFunction`. -/
theorem rosenbrockFunction_eq_zero_iff {D : ℕ} (hD : 2 ≤ D) (x : EuclideanSpace ℝ (Fin D)) :
    rosenbrockFunction x = 0 ↔ x = WithLp.toLp 2 (fun _ ↦ 1) := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ rosenbrockFunction_ones⟩
  unfold rosenbrockFunction at hx
  have hterm : ∀ i : Fin (D - 1), 100 * (x ⟨i.1 + 1, by omega⟩ - (x ⟨i.1, by omega⟩) ^ 2) ^ 2 +
      (x ⟨i.1, by omega⟩ - 1) ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hx i (Finset.mem_univ i)
  have hfirst : ∀ i : Fin (D - 1), x ⟨i.1, by omega⟩ = 1 := fun i ↦ by
    linarith [sq_eq_zero_iff.mp (show (x ⟨i.1, by omega⟩ - 1) ^ 2 = 0 by
      nlinarith [hterm i, sq_nonneg (x ⟨i.1 + 1, by omega⟩ - (x ⟨i.1, by omega⟩) ^ 2),
        sq_nonneg (x ⟨i.1, by omega⟩ - 1)])]
  have hnext : ∀ i : Fin (D - 1), x ⟨i.1 + 1, by omega⟩ = (x ⟨i.1, by omega⟩) ^ 2 := fun i ↦ by
    linarith [sq_eq_zero_iff.mp (show (x ⟨i.1 + 1, by omega⟩ - (x ⟨i.1, by omega⟩) ^ 2) ^ 2 = 0 by
      nlinarith [hterm i, sq_nonneg (x ⟨i.1 + 1, by omega⟩ - (x ⟨i.1, by omega⟩) ^ 2),
        sq_nonneg (x ⟨i.1, by omega⟩ - 1)])]
  ext k; change x k = 1
  by_cases hk : k.1 < D - 1
  · exact hfirst ⟨k.1, hk⟩
  · let idx : Fin (D - 1) := ⟨D - 2, by omega⟩
    have hidx_next : (⟨idx.1 + 1, by omega⟩ : Fin D) = k := Fin.ext (by change D - 2 + 1 = _; omega)
    rw [← hidx_next, hnext idx, hfirst idx]; norm_num

/-- The global minimum of `rosenbrockFunction` on `[-5, 10]^D` equals `0`. -/
theorem sInf_rosenbrockFunction_eq_zero {D : ℕ} :
    sInf (rosenbrockFunction '' rosenbrockDomain D) = 0 :=
  sInf_image_eq_of_forall_ge (x₀ := WithLp.toLp 2 (fun _ : Fin D ↦ (1 : ℝ)))
    (fun _ ↦ by change (-5 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 10; norm_num)
    rosenbrockFunction_ones (fun x _ ↦ rosenbrockFunction_nonneg x)

/-- Standard `D`-dimensional Rastrigin benchmark function on `EuclideanSpace ℝ (Fin D)`. -/
def rastriginFunction {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  10 * (D : ℝ) + ∑ i : Fin D, ((x i) ^ 2 - 10 * Real.cos (2 * Real.pi * x i))

/-- Definitional unfolding of `rastriginFunction`. -/
theorem rastriginFunction_def {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    rastriginFunction x =
      10 * (D : ℝ) + ∑ i : Fin D, ((x i) ^ 2 - 10 * Real.cos (2 * Real.pi * x i)) := rfl

/-- Standard search box `[-5.12, 5.12]^D` for the Rastrigin benchmark problem. -/
def rastriginDomain (D : ℕ) : Set (EuclideanSpace ℝ (Fin D)) :=
  hyperbox (fun _ ↦ -512 / 100) (fun _ ↦ 512 / 100)

private theorem rastriginFunction_eq_sum {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    rastriginFunction x = ∑ i : Fin D, ((x i) ^ 2 + 10 * (1 - Real.cos (2 * Real.pi * x i))) := by
  unfold rastriginFunction
  rw [show (10 : ℝ) * (D : ℝ) = ∑ _ : Fin D, (10 : ℝ) by simp [mul_comm], ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The `D`-dimensional Rastrigin function is continuous everywhere on
`EuclideanSpace ℝ (Fin D)`. -/
theorem continuous_rastriginFunction {D : ℕ} : Continuous (rastriginFunction (D := D)) := by
  unfold rastriginFunction
  exact continuous_const.add (continuous_finset_sum Finset.univ fun i _ ↦
    ((continuous_coord i).pow 2).sub
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_coord i)))))

/-- The Rastrigin function vanishes at the origin. -/
@[simp, grind =]
theorem rastriginFunction_zero {D : ℕ} :
    rastriginFunction (0 : EuclideanSpace ℝ (Fin D)) = 0 := by rw [rastriginFunction_eq_sum]; simp

/-- The Rastrigin function is globally nonnegative. -/
theorem rastriginFunction_nonneg {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ rastriginFunction x := by
  rw [rastriginFunction_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ by
    nlinarith [sq_nonneg (x i), Real.cos_le_one (2 * Real.pi * x i)]

/-- The origin is the unique global root and minimizer of `rastriginFunction`. -/
theorem rastriginFunction_eq_zero_iff {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    rastriginFunction x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ rastriginFunction_zero⟩
  rw [rastriginFunction_eq_sum] at hx
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
    nlinarith [sq_nonneg (x i), Real.cos_le_one (2 * Real.pi * x i)]).mp hx
  ext i
  exact sq_eq_zero_iff.mp (by
    nlinarith [hterm i (Finset.mem_univ i), sq_nonneg (x i), Real.cos_le_one (2 * Real.pi * x i)])

/-- The global minimum of `rastriginFunction` on `[-5.12, 5.12]^D` equals `0`. -/
theorem sInf_rastriginFunction_eq_zero {D : ℕ} :
    sInf (rastriginFunction '' rastriginDomain D) = 0 :=
  sInf_image_eq_of_forall_ge (x₀ := 0)
    (fun _ ↦ by change (-512 / 100 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 512 / 100; norm_num)
    rastriginFunction_zero (fun x _ ↦ rastriginFunction_nonneg x)

/-! ### Styblinski–Tang Separability, Critical Equation, and Exact SOS Enclosure -/

/-- One-dimensional coordinate summand `(t^4 - 16 t^2 + 5 t) / 2` of the Styblinski–Tang
benchmark function. -/
def styblinskiTang1D (t : ℝ) : ℝ := (t ^ 4 - 16 * t ^ 2 + 5 * t) / 2

/-- Definitional unfolding of `styblinskiTang1D`. -/
theorem styblinskiTang1D_def (t : ℝ) :
    styblinskiTang1D t = (t ^ 4 - 16 * t ^ 2 + 5 * t) / 2 := rfl

/-- Standard `D`-dimensional Styblinski–Tang benchmark function on `EuclideanSpace ℝ (Fin D)`. -/
def styblinskiTangFunction {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ i : Fin D, styblinskiTang1D (x i)

/-- Definitional unfolding of `styblinskiTangFunction`. -/
theorem styblinskiTangFunction_def {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    styblinskiTangFunction x = ∑ i : Fin D, styblinskiTang1D (x i) := rfl

/-- Standard search box `[-5, 5]^D` for the Styblinski–Tang benchmark problem. -/
def styblinskiTangDomain (D : ℕ) : Set (EuclideanSpace ℝ (Fin D)) :=
  hyperbox (fun _ ↦ -5) (fun _ ↦ 5)

/-- Continuity of the one-dimensional Styblinski–Tang polynomial summand. -/
theorem continuous_styblinskiTang1D : Continuous styblinskiTang1D := by
  unfold styblinskiTang1D
  exact (((continuous_id.pow 4).sub (continuous_const.mul (continuous_id.pow 2))).add
    (continuous_const.mul continuous_id)).div_const 2

/-- Continuity of the `D`-dimensional Styblinski–Tang benchmark function. -/
theorem continuous_styblinskiTangFunction {D : ℕ} :
    Continuous (styblinskiTangFunction (D := D)) := by
  unfold styblinskiTangFunction
  exact continuous_finset_sum Finset.univ fun i _ ↦
    continuous_styblinskiTang1D.comp (continuous_coord i)

/-- Existence of a global minimizer of `styblinskiTang1D` on `[-5, 5]`. -/
theorem exists_isMinOn_styblinskiTang1D :
    ∃ tStar ∈ Set.Icc (-5 : ℝ) 5, IsMinOn styblinskiTang1D (Set.Icc (-5 : ℝ) 5) tStar :=
  isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ continuous_styblinskiTang1D.continuousOn

/-- Coordinate separability of the `D`-dimensional Styblinski–Tang box infimum:
`sInf (styblinskiTangFunction '' [-5, 5]^D) = D * sInf (styblinskiTang1D '' [-5, 5])`. -/
theorem sInf_styblinskiTangFunction_eq_mul (D : ℕ) :
    sInf (styblinskiTangFunction '' styblinskiTangDomain D) =
      (D : ℝ) * sInf (styblinskiTang1D '' Set.Icc (-5 : ℝ) 5) := by
  obtain ⟨tStar, htStar, hmin⟩ := exists_isMinOn_styblinskiTang1D
  rw [sInf_image_eq_of_forall_ge htStar rfl (fun _ ht ↦ hmin ht)]
  refine sInf_image_eq_of_forall_ge (x₀ := WithLp.toLp 2 (fun _ : Fin D ↦ tStar))
    (fun _ ↦ htStar) (by unfold styblinskiTangFunction; simp) fun x hx ↦ ?_
  unfold styblinskiTangFunction
  calc (D : ℝ) * styblinskiTang1D tStar
      = ∑ _ : Fin D, styblinskiTang1D tStar := by simp
    _ ≤ ∑ i : Fin D, styblinskiTang1D (x i) := Finset.sum_le_sum fun i _ ↦ hmin (hx i)

private theorem hasDerivAt_styblinskiTang1D (t : ℝ) :
    HasDerivAt styblinskiTang1D ((4 * t ^ 3 - 32 * t + 5) / 2) t := by
  unfold styblinskiTang1D
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
  have h2 : HasDerivAt (fun s : ℝ ↦ 16 * s ^ 2) (16 * (2 * t ^ 1)) t :=
    (hasDerivAt_pow 2 t).const_mul 16
  have h3 : HasDerivAt (fun s : ℝ ↦ 5 * s) (5 * 1) t := (hasDerivAt_id t).const_mul 5
  exact (show HasDerivAt (fun s : ℝ ↦ s ^ 4 - 16 * s ^ 2 + 5 * s) (4 * t ^ 3 - 32 * t + 5) t by
    convert (h1.sub h2).add h3 using 1; ring).div_const 2

/-- Every global minimizer `tStar ∈ [-5, 5]` of `styblinskiTang1D` lies strictly in `(-5, 5)` and
satisfies the depressed cubic critical-point equation `4 tStar^3 - 32 tStar + 5 = 0`. -/
theorem styblinskiTang1D_minimizer_mem_Ioo_and_cubic_eq_zero {tStar : ℝ}
    (ht : tStar ∈ Set.Icc (-5 : ℝ) 5)
    (hmin : IsMinOn styblinskiTang1D (Set.Icc (-5 : ℝ) 5) tStar) :
    tStar ∈ Set.Ioo (-5 : ℝ) 5 ∧ 4 * tStar ^ 3 - 32 * tStar + 5 = 0 := by
  have hle0 : styblinskiTang1D tStar ≤ 0 := (hmin (by norm_num : (0 : ℝ) ∈ Set.Icc (-5) 5)).trans_eq
    (by unfold styblinskiTang1D; norm_num)
  have ht_oo : tStar ∈ Set.Ioo (-5 : ℝ) 5 :=
    ⟨lt_of_le_of_ne ht.1 (by rintro rfl; unfold styblinskiTang1D at hle0; norm_num at hle0),
      lt_of_le_of_ne ht.2 (by rintro rfl; unfold styblinskiTang1D at hle0; norm_num at hle0)⟩
  have hloc :=
    hmin.isLocalMin (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_oo) Set.Ioo_subset_Icc_self)
  exact ⟨ht_oo, by linarith [hloc.hasDerivAt_eq_zero (hasDerivAt_styblinskiTang1D tStar)]⟩

/-- Exact rational sum-of-squares decomposition of `t^4 - 16 t^2 + 5 t` centered at
`t0 = -2903534 / 1000000`. -/
theorem styblinskiTang_sos_identity (t : ℝ) :
    let t0 : ℝ := -2903534 / 1000000
    let k : ℝ := -5 / (2 * t0)
    let b : ℝ := (-16 - k) / 2
    t ^ 4 - 16 * t ^ 2 + 5 * t = (t ^ 2 + b) ^ 2 + k * (t - t0) ^ 2 - (b ^ 2 + k * t0 ^ 2) := by
  norm_num; ring

/-- Global lower bound `-39.16617 ≤ styblinskiTang1D t` valid for all `t : ℝ`. -/
theorem styblinskiTang1D_lower_bound (t : ℝ) :
    -3916617 / 100000 ≤ styblinskiTang1D t := by
  have hsos := styblinskiTang_sos_identity t; dsimp only at hsos
  unfold styblinskiTang1D; rw [hsos]
  linarith [sq_nonneg (t ^ 2 + (-16 - -5 / (2 * (-2903534 / 1000000 : ℝ))) / 2),
    sq_nonneg (t - (-2903534 / 1000000 : ℝ))]

/-- Witness evaluation bound `styblinskiTang1D (-2.903534) ≤ -39.16616`. -/
theorem styblinskiTang1D_upper_witness :
    styblinskiTang1D (-2903534 / 1000000) ≤ -3916616 / 100000 := by
  unfold styblinskiTang1D; norm_num

/-- Tight enclosure `-39.16617 * D ≤ sInf (styblinskiTangFunction '' [-5, 5]^D) ≤ -39.16616 * D`
of the `D`-dimensional Styblinski–Tang global minimum. -/
theorem sInf_styblinskiTangFunction_enclosure (D : ℕ) :
    (-3916617 / 100000 : ℝ) * (D : ℝ) ≤
        sInf (styblinskiTangFunction '' styblinskiTangDomain D) ∧
      sInf (styblinskiTangFunction '' styblinskiTangDomain D) ≤
        (-3916616 / 100000 : ℝ) * (D : ℝ) := by
  rw [sInf_styblinskiTangFunction_eq_mul]
  have hbdd : BddBelow (styblinskiTang1D '' Set.Icc (-5 : ℝ) 5) :=
    ⟨-3916617 / 100000, by rintro _ ⟨t, _, rfl⟩; exact styblinskiTang1D_lower_bound t⟩
  have hlow1D : (-3916617 / 100000 : ℝ) ≤ sInf (styblinskiTang1D '' Set.Icc (-5 : ℝ) 5) :=
    le_csInf ⟨styblinskiTang1D 0, 0, by norm_num, rfl⟩
      (by rintro _ ⟨t, _, rfl⟩; exact styblinskiTang1D_lower_bound t)
  have hupp1D :=
    (csInf_le hbdd ⟨-2903534 / 1000000, by norm_num, rfl⟩).trans styblinskiTang1D_upper_witness
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  exact ⟨by nlinarith, by nlinarith⟩

/-! ### Four-Dimensional Shekel 5 and Shekel 7 Benchmark Functions -/

/-- Standard search box `[0, 10]^4` for the 4-dimensional Shekel benchmark problems. -/
def shekelDomain : Set (EuclideanSpace ℝ (Fin 4)) := hyperbox (fun _ ↦ 0) (fun _ ↦ 10)

/-- Center vectors `C_i ∈ ℝ^4` (`i < 7`) for the 4-dimensional Shekel benchmark family. -/
def shekelCenter : Fin 7 → Fin 4 → ℝ :=
  ![![4, 4, 4, 4], ![1, 1, 1, 1], ![8, 8, 8, 8], ![6, 6, 6, 6],
    ![3, 7, 3, 7], ![2, 9, 2, 9], ![5, 5, 3, 3]]

/-- Offset vector `β ∈ ℝ^7` for the 4-dimensional Shekel benchmark family. -/
def shekelBeta : Fin 7 → ℝ := ![1 / 10, 2 / 10, 2 / 10, 4 / 10, 4 / 10, 6 / 10, 3 / 10]

/-- Standard 4-dimensional Shekel 5 benchmark function on `EuclideanSpace ℝ (Fin 4)`. -/
def shekel5Function (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  - ∑ i : Fin 5, ((∑ j : Fin 4, (x j - shekelCenter (Fin.castLE (by decide) i) j) ^ 2) +
    shekelBeta (Fin.castLE (by decide) i))⁻¹

/-- Definitional unfolding of `shekel5Function`. -/
theorem shekel5Function_def (x : EuclideanSpace ℝ (Fin 4)) :
    shekel5Function x = - ∑ i : Fin 5,
      ((∑ j : Fin 4, (x j - shekelCenter (Fin.castLE (by decide) i) j) ^ 2) +
        shekelBeta (Fin.castLE (by decide) i))⁻¹ := rfl

/-- Standard 4-dimensional Shekel 7 benchmark function on `EuclideanSpace ℝ (Fin 4)`. -/
def shekel7Function (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  - ∑ i : Fin 7, ((∑ j : Fin 4, (x j - shekelCenter i j) ^ 2) + shekelBeta i)⁻¹

/-- Definitional unfolding of `shekel7Function`. -/
theorem shekel7Function_def (x : EuclideanSpace ℝ (Fin 4)) :
    shekel7Function x =
      - ∑ i : Fin 7, ((∑ j : Fin 4, (x j - shekelCenter i j) ^ 2) + shekelBeta i)⁻¹ := rfl

private theorem shekelBeta_pos (i : Fin 7) : 0 < shekelBeta i := by
  fin_cases i <;> simp [shekelBeta]

private def shekelDistSq (i : Fin 7) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ j : Fin 4, (x j - shekelCenter i j) ^ 2

private def shekelTerm (i : Fin 7) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (shekelDistSq i x + shekelBeta i)⁻¹

private theorem shekelDistSq_nonneg (i : Fin 7) (x : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ shekelDistSq i x := Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j - shekelCenter i j)

private theorem continuous_shekelTerm (i : Fin 7) : Continuous (shekelTerm i) :=
  Continuous.inv₀ ((continuous_finset_sum Finset.univ fun j _ ↦
      ((continuous_coord j).sub continuous_const).pow 2).add continuous_const)
    fun x ↦ by linarith [shekelDistSq_nonneg i x, shekelBeta_pos i]

/-- The 4-dimensional Shekel 5 benchmark function is continuous on `EuclideanSpace ℝ (Fin 4)`. -/
theorem continuous_shekel5Function : Continuous shekel5Function :=
  continuous_neg.comp (continuous_finset_sum Finset.univ fun i _ ↦
    continuous_shekelTerm (Fin.castLE (by decide) i))

/-- The 4-dimensional Shekel 7 benchmark function is continuous on `EuclideanSpace ℝ (Fin 4)`. -/
theorem continuous_shekel7Function : Continuous shekel7Function :=
  continuous_neg.comp (continuous_finset_sum Finset.univ fun i _ ↦ continuous_shekelTerm i)

/-- Existence of a global minimizer of `shekel5Function` on `shekelDomain = [0, 10]^4`. -/
theorem exists_isMinOn_shekel5Function :
    ∃ xStar ∈ shekelDomain, IsMinOn shekel5Function shekelDomain xStar :=
  (isCompact_hyperbox _ _).exists_isMinOn (hyperbox_nonempty fun _ ↦ by norm_num)
    continuous_shekel5Function.continuousOn

/-- Existence of a global minimizer of `shekel7Function` on `shekelDomain = [0, 10]^4`. -/
theorem exists_isMinOn_shekel7Function :
    ∃ xStar ∈ shekelDomain, IsMinOn shekel7Function shekelDomain xStar :=
  (isCompact_hyperbox _ _).exists_isMinOn (hyperbox_nonempty fun _ ↦ by norm_num)
    continuous_shekel7Function.continuousOn

private theorem shekelTerm_le_of_distSq_ge {i : Fin 7} {x : EuclideanSpace ℝ (Fin 4)} {B : ℝ}
    (hB : 0 ≤ B) (h : B ≤ shekelDistSq i x) : shekelTerm i x ≤ (B + shekelBeta i)⁻¹ :=
  (inv_le_inv₀ (by linarith [shekelBeta_pos i]) (by linarith [shekelBeta_pos i])).mpr (by linarith)

private theorem sq_dist_lower_of_le_one {x : EuclideanSpace ℝ (Fin 4)} (k i : Fin 7) {C : ℝ}
    (hC : 1 < C) (hk : shekelDistSq k x ≤ 1)
    (hki : C ^ 2 ≤ ∑ j : Fin 4, (shekelCenter k j - shekelCenter i j) ^ 2) :
    (C - 1) ^ 2 ≤ shekelDistSq i x := by
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    (show (C - 1) * (shekelCenter k j - shekelCenter i j) ^ 2 ≤
        C * (C - 1) * (x j - shekelCenter k j) ^ 2 + C * (x j - shekelCenter i j) ^ 2 by
      linarith [sq_nonneg ((C - 1) * (x j - shekelCenter k j) + (x j - shekelCenter i j)),
        show C * (C - 1) * (x j - shekelCenter k j) ^ 2 + C * (x j - shekelCenter i j) ^ 2 -
          (C - 1) * (shekelCenter k j - shekelCenter i j) ^ 2 =
          ((C - 1) * (x j - shekelCenter k j) + (x j - shekelCenter i j)) ^ 2 by ring])
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  unfold shekelDistSq at hk ⊢
  have h1 := mul_le_mul_of_nonneg_left hki (show 0 ≤ C - 1 by linarith)
  have h2 := mul_le_mul_of_nonneg_left hk (show 0 ≤ C * (C - 1) by nlinarith)
  exact le_of_mul_le_mul_left (a := C)
    (by linarith [show (C - 1) * C ^ 2 - C * (C - 1) * 1 = C * (C - 1) ^ 2 by ring]) (by linarith)

private theorem sum_mul_sq_le_four (a b : Fin 4 → ℝ) :
    (∑ j : Fin 4, a j * b j) ^ 2 ≤ (∑ j : Fin 4, a j ^ 2) * (∑ j : Fin 4, b j ^ 2) := by
  simp only [Fin.sum_univ_four]
  linarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
    sq_nonneg (a 0 * b 3 - a 3 * b 0), sq_nonneg (a 1 * b 2 - a 2 * b 1),
    sq_nonneg (a 1 * b 3 - a 3 * b 1), sq_nonneg (a 2 * b 3 - a 3 * b 2),
    show (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 + b 3 ^ 2) -
        (a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3) ^ 2 =
      (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 + (a 0 * b 3 - a 3 * b 0) ^ 2 +
      (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 1 * b 3 - a 3 * b 1) ^ 2 + (a 2 * b 3 - a 3 * b 2) ^ 2
      by ring]

private theorem inv_term_upper_bound {h v : Fin 4 → ℝ} {β m D L : ℝ}
    (hm : 0 < m) (hv : ∑ j : Fin 4, v j ^ 2 ≤ m ^ 2)
    (hD_eq : D = (∑ j : Fin 4, v j ^ 2) + β) (hL_eq : L = D - m / 5) (hL : 0 < L)
    (hs : ∑ j : Fin 4, h j ^ 2 ≤ 1 / 100) :
    ((∑ j : Fin 4, (h j - v j) ^ 2) + β)⁻¹ ≤ 1 / D + (2 / D ^ 2) * (∑ j : Fin 4, h j * v j) +
      ((2 * m + 1 / 10) ^ 2 / (D ^ 2 * L) - 1 / D ^ 2) * (∑ j : Fin 4, h j ^ 2) := by
  set s := ∑ j : Fin 4, h j ^ 2; set p := ∑ j : Fin 4, h j * v j; set u := 2 * p - s
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ sq_nonneg (h j)
  have hD : 0 < D := by linarith
  have hp_sq : p ^ 2 ≤ s * m ^ 2 :=
    (sum_mul_sq_le_four h v).trans (mul_le_mul_of_nonneg_left hv hs0)
  have hp_sq10 : p ^ 2 ≤ (m / 10) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg m),
      show (1 / 100 : ℝ) * m ^ 2 = (m / 10) ^ 2 by ring]
  have hp_le : p ≤ m / 10 := by nlinarith
  have hs_sq : s ^ 2 ≤ (1 / 100) * s := by nlinarith
  have hps_sq : (p * s) ^ 2 ≤ ((m / 10) * s) ^ 2 :=
    (show (p * s) ^ 2 = p ^ 2 * s ^ 2 by ring).trans_le
      ((mul_le_mul hp_sq hs_sq (sq_nonneg s) (by positivity)).trans_eq (by ring))
  have hps_le : -(p * s) ≤ (m / 10) * s := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ m / 10) hs0]
  have hu_sq : u ^ 2 ≤ (2 * m + 1 / 10) ^ 2 * s := by
    linarith [show u ^ 2 = 4 * p ^ 2 - 4 * (p * s) + s ^ 2 by ring,
      show 4 * (s * m ^ 2) + 4 * ((m / 10) * s) + (1 / 100) * s = (2 * m + 1 / 10) ^ 2 * s by ring]
  have hDu : L ≤ D - u := by linarith
  have hsum_eq : (∑ j : Fin 4, (h j - v j) ^ 2) + β = D - u := by
    simp only [s, p, u, hD_eq, Fin.sum_univ_four]; ring
  have hinv : (D - u)⁻¹ = 1 / D + u / D ^ 2 + u ^ 2 / (D ^ 2 * (D - u)) := by
    have : D - u ≠ 0 := by linarith
    have : D ≠ 0 := hD.ne'
    field_simp; ring
  have hrem : u ^ 2 / (D ^ 2 * (D - u)) ≤ ((2 * m + 1 / 10) ^ 2 / (D ^ 2 * L)) * s :=
    (div_le_div_of_nonneg_left (sq_nonneg u) (mul_pos (sq_pos_of_pos hD) hL)
      (mul_le_mul_of_nonneg_left hDu (sq_nonneg D))).trans
      ((div_le_div_of_nonneg_right hu_sq (by positivity)).trans_eq (mul_div_right_comm _ _ _))
  rw [hsum_eq, hinv]
  linarith [show 1 / D + u / D ^ 2 + ((2 * m + 1 / 10) ^ 2 / (D ^ 2 * L)) * s =
    1 / D + (2 / D ^ 2) * p + ((2 * m + 1 / 10) ^ 2 / (D ^ 2 * L) - 1 / D ^ 2) * s by
    simp only [u]; ring]

private theorem quad_four_upper_bound (h g : Fin 4 → ℝ) {B C M : ℝ} (hC : 0 < C)
    (hM : B + (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2) / (4 * C) ≤ M) :
    B + (g 0 * h 0 + g 1 * h 1 + g 2 * h 2 + g 3 * h 3) -
      C * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 + h 3 ^ 2) ≤ M := by
  have hC0 : C ≠ 0 := hC.ne'
  have hid : B + (g 0 * h 0 + g 1 * h 1 + g 2 * h 2 + g 3 * h 3) -
        C * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 + h 3 ^ 2) =
      B + (g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 + g 3 ^ 2) / (4 * C) -
        C * ((h 0 - g 0 / (2 * C)) ^ 2 + (h 1 - g 1 / (2 * C)) ^ 2 +
          (h 2 - g 2 / (2 * C)) ^ 2 + (h 3 - g 3 / (2 * C)) ^ 2) := by field_simp; ring
  linarith [show 0 ≤ C * ((h 0 - g 0 / (2 * C)) ^ 2 + (h 1 - g 1 / (2 * C)) ^ 2 +
      (h 2 - g 2 / (2 * C)) ^ 2 + (h 3 - g 3 / (2 * C)) ^ 2) by positivity]

private theorem shekel_sum_le_of_one_le (x : EuclideanSpace ℝ (Fin 4))
    (h0 : 1 ≤ shekelDistSq 0 x) : ∑ i : Fin 7, shekelTerm i x ≤ 10 := by
  by_cases hall : ∀ k : Fin 7, 1 ≤ shekelDistSq k x
  · refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      shekelTerm_le_of_distSq_ge (by norm_num) (hall i)).trans ?_
    simp [Fin.sum_univ_seven, shekelBeta]; norm_num
  · push Not at hall; obtain ⟨k, hk_lt⟩ := hall
    have hpt : ∀ i : Fin 7, shekelTerm i x ≤
        if i = k then (0 + shekelBeta k)⁻¹ else (1 + shekelBeta i)⁻¹ := fun i ↦ by
      split_ifs with hik
      · subst hik; exact shekelTerm_le_of_distSq_ge le_rfl (shekelDistSq_nonneg i x)
      · refine shekelTerm_le_of_distSq_ge (by norm_num) ?_
        have hd : (2 : ℝ) ^ 2 ≤ ∑ j : Fin 4, (shekelCenter k j - shekelCenter i j) ^ 2 := by
          fin_cases k <;> fin_cases i <;>
            (try exact False.elim (hik rfl)) <;> simp [Fin.sum_univ_four, shekelCenter] <;> norm_num
        linarith [sq_dist_lower_of_le_one k i (C := 2) (by norm_num) hk_lt.le hd]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    fin_cases k
    · dsimp at hk_lt; linarith
    all_goals exact hsum.trans (by simp [Fin.sum_univ_seven, shekelBeta]; norm_num)

private def shekelAnnulusRad : Fin 7 → ℝ := ![0, 6, 8, 4, 4, 7, 2]

private theorem shekel_annulus_bounds (x : EuclideanSpace ℝ (Fin 4))
    (hlo : 1 / 100 ≤ shekelDistSq 0 x) (hhi : shekelDistSq 0 x ≤ 1) :
    ∑ i : Fin 5, shekelTerm (Fin.castLE (by decide) i) x ≤ 101533 / 10000 ∧
      ∑ i : Fin 7, shekelTerm i x ≤ 104030 / 10000 := by
  have hpt : ∀ i : Fin 7, shekelTerm i x ≤
      ((if i = 0 then (1 / 100 : ℝ) else (shekelAnnulusRad i - 1) ^ 2) + shekelBeta i)⁻¹ :=
    fun i ↦ by
      split_ifs with hi0
      · subst hi0; exact shekelTerm_le_of_distSq_ge (by norm_num) hlo
      · refine shekelTerm_le_of_distSq_ge (sq_nonneg _)
          (sq_dist_lower_of_le_one 0 i (C := shekelAnnulusRad i) ?_ hhi ?_)
        · fin_cases i <;> (try exact False.elim (hi0 rfl)) <;> simp [shekelAnnulusRad]
        · fin_cases i <;> (try exact False.elim (hi0 rfl)) <;>
            simp [Fin.sum_univ_four, shekelAnnulusRad, shekelCenter] <;> norm_num
  exact ⟨(Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt (Fin.castLE (by decide) i)).trans
      (by simp [Fin.sum_univ_five, shekelAnnulusRad, shekelBeta]; norm_num),
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i).trans
      (by simp [Fin.sum_univ_seven, shekelAnnulusRad, shekelBeta]; norm_num)⟩

private def shekelMaxNorm : Fin 7 → ℝ := ![0, 6, 8, 4, 9 / 2, 39 / 5, 2]
private def shekelD0 : Fin 7 → ℝ := ![1 / 10, 362 / 10, 642 / 10, 164 / 10, 204 / 10, 586 / 10,
  43 / 10]
private def shekelQuadCoeff (i : Fin 7) : ℝ :=
  (2 * shekelMaxNorm i + 1 / 10) ^ 2 /
    (shekelD0 i ^ 2 * (shekelD0 i - shekelMaxNorm i / 5)) - 1 / shekelD0 i ^ 2

private theorem shekel_ball_bounds (x : EuclideanSpace ℝ (Fin 4))
    (hs : shekelDistSq 0 x ≤ 1 / 100) :
    ∑ i : Fin 5, shekelTerm (Fin.castLE (by decide) i) x ≤ 101533 / 10000 ∧
      ∑ i : Fin 7, shekelTerm i x ≤ 104030 / 10000 := by
  let h : Fin 4 → ℝ := fun j ↦ x j - 4
  let v : Fin 7 → Fin 4 → ℝ := fun i j ↦ shekelCenter i j - 4
  set s := ∑ j : Fin 4, h j ^ 2
  have hs_eq : s = shekelDistSq 0 x := by simp [s, h, shekelDistSq, Fin.sum_univ_four, shekelCenter]
  have hs' : s ≤ 1 / 100 := hs_eq.trans_le hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ sq_nonneg (h j)
  have hb0 : shekelTerm 0 x ≤ 10 - (1000 / 11) * s := by
    rw [show shekelTerm 0 x = (s + 1 / 10)⁻¹ by simp [shekelTerm, hs_eq, shekelBeta],
      inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith [mul_nonneg hs0 (sub_nonneg.mpr hs'),
      show (10 - 1000 / 11 * s) * (s + 1 / 10) - 1 = 1000 / 11 * (s * (1 / 100 - s)) by ring]
  have hbi : ∀ i : Fin 7, i ≠ 0 → shekelTerm i x ≤ 1 / shekelD0 i +
      (2 / shekelD0 i ^ 2) * (∑ j : Fin 4, h j * v i j) + shekelQuadCoeff i * s := fun i hi ↦ by
    rw [show shekelTerm i x = ((∑ j : Fin 4, (h j - v i j) ^ 2) + shekelBeta i)⁻¹ by
      unfold shekelTerm shekelDistSq
      congr 2; exact Finset.sum_congr rfl fun j _ ↦ by simp only [h, v]; ring]
    refine inv_term_upper_bound (m := shekelMaxNorm i) (D := shekelD0 i)
      (L := shekelD0 i - shekelMaxNorm i / 5) ?_ ?_ ?_ rfl ?_ hs'
    · fin_cases i <;> (try exact False.elim (hi rfl)) <;> simp [shekelMaxNorm]
    · fin_cases i <;> (try exact False.elim (hi rfl)) <;>
        simp [v, Fin.sum_univ_four, shekelCenter, shekelMaxNorm] <;> norm_num
    · fin_cases i <;> (try exact False.elim (hi rfl)) <;>
        simp [v, Fin.sum_univ_four, shekelCenter, shekelBeta, shekelD0] <;> norm_num
    · fin_cases i <;> (try exact False.elim (hi rfl)) <;> simp [shekelD0, shekelMaxNorm] <;>
        norm_num
  have hb1 := hbi 1 (by decide); have hb2 := hbi 2 (by decide); have hb3 := hbi 3 (by decide)
  have hb4 := hbi 4 (by decide); have hb5 := hbi 5 (by decide); have hb6 := hbi 6 (by decide)
  simp only [s, Fin.sum_univ_four] at hb0 hb1 hb2 hb3 hb4 hb5 hb6
  let g5 : Fin 4 → ℝ := fun j ↦ (2 / shekelD0 1 ^ 2) * v 1 j + (2 / shekelD0 2 ^ 2) * v 2 j +
    (2 / shekelD0 3 ^ 2) * v 3 j + (2 / shekelD0 4 ^ 2) * v 4 j
  let g7 : Fin 4 → ℝ := fun j ↦ g5 j + (2 / shekelD0 5 ^ 2) * v 5 j + (2 / shekelD0 6 ^ 2) * v 6 j
  let B5 : ℝ := 10 + (1 / shekelD0 1 + 1 / shekelD0 2 + 1 / shekelD0 3 + 1 / shekelD0 4)
  let C5 : ℝ := 1000 / 11 -
    (shekelQuadCoeff 1 + shekelQuadCoeff 2 + shekelQuadCoeff 3 + shekelQuadCoeff 4)
  refine ⟨(show ∑ i : Fin 5, shekelTerm (Fin.castLE (by decide) i) x ≤
      B5 + (g5 0 * h 0 + g5 1 * h 1 + g5 2 * h 2 + g5 3 * h 3) -
        C5 * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 + h 3 ^ 2) by
    simp only [Fin.sum_univ_five]
    change shekelTerm 0 x + shekelTerm 1 x + shekelTerm 2 x + shekelTerm 3 x + shekelTerm 4 x ≤ _
    dsimp only [B5, C5, g5]; linarith).trans (quad_four_upper_bound h g5
      (by simp [C5, shekelQuadCoeff, shekelD0, shekelMaxNorm]; norm_num)
      (by simp [B5, C5, g5, v, shekelQuadCoeff, shekelD0, shekelMaxNorm, shekelCenter]; norm_num)),
    (show ∑ i : Fin 7, shekelTerm i x ≤ (B5 + 1 / shekelD0 5 + 1 / shekelD0 6) +
        (g7 0 * h 0 + g7 1 * h 1 + g7 2 * h 2 + g7 3 * h 3) -
        (C5 - shekelQuadCoeff 5 - shekelQuadCoeff 6) * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 + h 3 ^ 2) by
      simp only [Fin.sum_univ_seven]; dsimp only [B5, C5, g7, g5]; linarith).trans
      (quad_four_upper_bound h g7
        (by simp [C5, shekelQuadCoeff, shekelD0, shekelMaxNorm]; norm_num)
        (by simp [B5, C5, g7, g5, v, shekelQuadCoeff, shekelD0, shekelMaxNorm, shekelCenter]
            norm_num))⟩

private theorem shekel_global_lower_bounds (x : EuclideanSpace ℝ (Fin 4)) :
    -101533 / 10000 ≤ shekel5Function x ∧ -104030 / 10000 ≤ shekel7Function x := by
  suffices h : ∑ i : Fin 5, shekelTerm (Fin.castLE (by decide) i) x ≤ 101533 / 10000 ∧
      ∑ i : Fin 7, shekelTerm i x ≤ 104030 / 10000 by
    exact ⟨by unfold shekel5Function shekelTerm shekelDistSq at *; linarith [h.1],
      by unfold shekel7Function shekelTerm shekelDistSq at *; linarith [h.2]⟩
  rcases le_total 1 (shekelDistSq 0 x) with h1 | h1
  · have h7 := shekel_sum_le_of_one_le x h1
    have ht : ∀ i : Fin 7, 0 ≤ shekelTerm i x := fun i ↦
      inv_nonneg.mpr (by linarith [shekelDistSq_nonneg i x, shekelBeta_pos i])
    have h5_le_7 : ∑ i : Fin 5, shekelTerm (Fin.castLE (by decide) i) x ≤
        ∑ i : Fin 7, shekelTerm i x := by
      simp only [Fin.sum_univ_five, Fin.sum_univ_seven]
      change shekelTerm 0 x + shekelTerm 1 x + shekelTerm 2 x + shekelTerm 3 x + shekelTerm 4 x ≤ _
      linarith [ht 5, ht 6]
    exact ⟨by linarith, by linarith⟩
  · rcases le_total (1 / 100) (shekelDistSq 0 x) with h2 | h2
    · exact shekel_annulus_bounds x h2 h1
    · exact shekel_ball_bounds x h2

/-- Sharp rational enclosure `-10.1533 ≤ sInf (shekel5Function '' [0, 10]^4) ≤ -10.1531` of the
4-dimensional Shekel 5 global minimum. -/
theorem sInf_shekel5Function_enclosure :
    -101533 / 10000 ≤ sInf (shekel5Function '' shekelDomain) ∧
      sInf (shekel5Function '' shekelDomain) ≤ -101531 / 10000 := by
  let x5 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![4, 4, 4, 4]
  have hx5 : x5 ∈ shekelDomain := fun j ↦ by fin_cases j <;> simp [x5] <;> norm_num
  refine ⟨le_csInf ⟨_, Set.mem_image_of_mem shekel5Function hx5⟩
    (by rintro _ ⟨x, _, rfl⟩; exact (shekel_global_lower_bounds x).1),
    (csInf_le ⟨-101533 / 10000, by rintro _ ⟨x, _, rfl⟩; exact (shekel_global_lower_bounds x).1⟩
      (Set.mem_image_of_mem shekel5Function hx5)).trans ?_⟩
  unfold shekel5Function; simp [x5, Fin.sum_univ_five, Fin.sum_univ_four, shekelCenter, shekelBeta]
  norm_num

/-- Sharp rational enclosure `-10.4030 ≤ sInf (shekel7Function '' [0, 10]^4) ≤ -10.4029` of the
4-dimensional Shekel 7 global minimum. -/
theorem sInf_shekel7Function_enclosure :
    -104030 / 10000 ≤ sInf (shekel7Function '' shekelDomain) ∧
      sInf (shekel7Function '' shekelDomain) ≤ -104029 / 10000 := by
  let x7 : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![40006 / 10000, 40007 / 10000, 39995 / 10000, 39996 / 10000]
  have hx7 : x7 ∈ shekelDomain := fun j ↦ by fin_cases j <;> simp [x7] <;> norm_num
  refine ⟨le_csInf ⟨_, Set.mem_image_of_mem shekel7Function hx7⟩
    (by rintro _ ⟨x, _, rfl⟩; exact (shekel_global_lower_bounds x).2),
    (csInf_le ⟨-104030 / 10000, by rintro _ ⟨x, _, rfl⟩; exact (shekel_global_lower_bounds x).2⟩
      (Set.mem_image_of_mem shekel7Function hx7)).trans ?_⟩
  unfold shekel7Function; simp [x7, Fin.sum_univ_seven, Fin.sum_univ_four, shekelCenter, shekelBeta]
  norm_num

/-! ### Low-Rank Orthogonal Rotation and Effective/Constant Subspaces -/

/-- Zero-padded extension `h(x) = hBar(x_1, …, x_{d_e})` of a `d_e`-dimensional function `hBar`
to `D`-dimensional Euclidean space (`d_e ≤ D`). -/
def zeroPadFunction {d_e D : ℕ} (hd_e : d_e ≤ D) (hBar : EuclideanSpace ℝ (Fin d_e) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  hBar (WithLp.toLp 2 fun i : Fin d_e ↦ x (Fin.castLE hd_e i))

/-- Evaluation rule for `zeroPadFunction`. -/
@[simp, grind =]
theorem zeroPadFunction_apply {d_e D : ℕ} (hd_e : d_e ≤ D)
    (hBar : EuclideanSpace ℝ (Fin d_e) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    zeroPadFunction hd_e hBar x =
      hBar (WithLp.toLp 2 fun i : Fin d_e ↦ x (Fin.castLE hd_e i)) := rfl

/-- Orthogonally rotated `D`-dimensional low-rank test function `f(x) = h(Q x)`. -/
def rotatedLowRankFunction {d_e D : ℕ} (hd_e : d_e ≤ D) (Q : Matrix (Fin D) (Fin D) ℝ)
    (hBar : EuclideanSpace ℝ (Fin d_e) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  zeroPadFunction hd_e hBar (WithLp.toLp 2 (Q *ᵥ x.ofLp))

/-- Evaluation rule for `rotatedLowRankFunction`. -/
@[simp, grind =]
theorem rotatedLowRankFunction_apply {d_e D : ℕ} (hd_e : d_e ≤ D) (Q : Matrix (Fin D) (Fin D) ℝ)
    (hBar : EuclideanSpace ℝ (Fin d_e) → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    rotatedLowRankFunction hd_e Q hBar x =
      hBar (WithLp.toLp 2 fun i : Fin d_e ↦ (Q *ᵥ x.ofLp) (Fin.castLE hd_e i)) := rfl

/-- The `i`-th row (`i < d_e`) of `Q` viewed as a vector in `EuclideanSpace ℝ (Fin D)`. -/
def effectiveRow {d_e D : ℕ} (hd_e : d_e ≤ D) (Q : Matrix (Fin D) (Fin D) ℝ)
    (i : Fin d_e) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun m : Fin D ↦ Q (Fin.castLE hd_e i) m)

/-- The `(d_e + j)`-th row (`j < D - d_e`) of `Q` viewed as a vector in
`EuclideanSpace ℝ (Fin D)`. -/
def constantRow {d_e D : ℕ} (hd_e : d_e ≤ D) (Q : Matrix (Fin D) (Fin D) ℝ)
    (j : Fin (D - d_e)) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 (fun m : Fin D ↦ Q ⟨d_e + j.1, by omega⟩ m)

/-- Effective subspace `\mathcal{T} ⊆ ℝ^D` spanned by the first `d_e` rows of `Q`. -/
def effectiveSubspace {d_e D : ℕ} (hd_e : d_e ≤ D)
    (Q : Matrix (Fin D) (Fin D) ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin D)) :=
  Submodule.span ℝ (Set.range (effectiveRow hd_e Q))

/-- Constant subspace spanned by the last `D - d_e` rows of `Q`. -/
def constantSubspace {d_e D : ℕ} (hd_e : d_e ≤ D)
    (Q : Matrix (Fin D) (Fin D) ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin D)) :=
  Submodule.span ℝ (Set.range (constantRow hd_e Q))

private theorem inner_row_eq_mulVec {D : ℕ} (Q : Matrix (Fin D) (Fin D) ℝ)
    (a : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (WithLp.toLp 2 (fun m : Fin D ↦ Q a m)) x =
      (Q *ᵥ x.ofLp) a := by
  rw [PiLp.inner_apply]; change (∑ m : Fin D, x.ofLp m * Q a m) = ∑ m : Fin D, Q a m * x.ofLp m
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem inner_rows_of_mem_orthogonalGroup {D : ℕ} {Q : Matrix (Fin D) (Fin D) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ) (a b : Fin D) :
    @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (WithLp.toLp 2 (fun m : Fin D ↦ Q a m))
        (WithLp.toLp 2 (fun m : Fin D ↦ Q b m)) = if a = b then 1 else 0 := by
  have hentry := congrArg (fun M ↦ M a b) ((Matrix.mem_orthogonalGroup_iff (Fin D) ℝ).mp hQ)
  rw [PiLp.inner_apply]
  have hsum : (∑ m : Fin D, Q b m * Q a m) = (Q * Qᵀ) a b := by simp [Matrix.mul_apply, mul_comm]
  simpa [Matrix.one_apply] using hsum.trans hentry

/-- For orthogonal `Q`, the first `d_e` rows `effectiveRow hd_e Q` form an orthonormal family in
`EuclideanSpace ℝ (Fin D)`. -/
theorem orthonormal_effectiveRow {d_e D : ℕ} (hd_e : d_e ≤ D) {Q : Matrix (Fin D) (Fin D) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    Orthonormal ℝ (effectiveRow hd_e Q) := by
  rw [orthonormal_iff_ite]; intro i i'; unfold effectiveRow
  rw [inner_rows_of_mem_orthogonalGroup hQ]; simp [(Fin.castLE_injective hd_e).eq_iff]

/-- For orthogonal `Q`, the first `d_e` rows `effectiveRow hd_e Q` are linearly independent. -/
theorem linearIndependent_effectiveRow {d_e D : ℕ} (hd_e : d_e ≤ D)
    {Q : Matrix (Fin D) (Fin D) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    LinearIndependent ℝ (effectiveRow hd_e Q) :=
  (orthonormal_effectiveRow hd_e hQ).linearIndependent

/-- For orthogonal `Q`, the effective subspace has dimension `d_e`. -/
theorem finrank_effectiveSubspace {d_e D : ℕ} (hd_e : d_e ≤ D) {Q : Matrix (Fin D) (Fin D) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    Module.finrank ℝ (effectiveSubspace hd_e Q) = d_e := by
  unfold effectiveSubspace
  rw [finrank_span_eq_card (linearIndependent_effectiveRow hd_e hQ), Fintype.card_fin]

/-- For orthogonal `Q`, the last `D - d_e` rows `constantRow hd_e Q` form an orthonormal family in
`EuclideanSpace ℝ (Fin D)`. -/
theorem orthonormal_constantRow {d_e D : ℕ} (hd_e : d_e ≤ D) {Q : Matrix (Fin D) (Fin D) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    Orthonormal ℝ (constantRow hd_e Q) := by
  rw [orthonormal_iff_ite]; intro j j'; unfold constantRow
  rw [inner_rows_of_mem_orthogonalGroup hQ]
  have hinj : ((⟨d_e + j.1, by omega⟩ : Fin D) = ⟨d_e + j'.1, by omega⟩) ↔ j = j' :=
    ⟨fun h ↦ Fin.ext (by have hval : d_e + j.1 = d_e + j'.1 := congrArg Fin.val h; omega),
      fun h ↦ h ▸ rfl⟩
  simp [hinj]

/-- For orthogonal `Q`, the last `D - d_e` rows `constantRow hd_e Q` are linearly independent. -/
theorem linearIndependent_constantRow {d_e D : ℕ} (hd_e : d_e ≤ D)
    {Q : Matrix (Fin D) (Fin D) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    LinearIndependent ℝ (constantRow hd_e Q) :=
  (orthonormal_constantRow hd_e hQ).linearIndependent

/-- For orthogonal `Q`, the constant subspace has dimension `D - d_e`. -/
theorem finrank_constantSubspace {d_e D : ℕ} (hd_e : d_e ≤ D) {Q : Matrix (Fin D) (Fin D) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    Module.finrank ℝ (constantSubspace hd_e Q) = D - d_e := by
  unfold constantSubspace
  rw [finrank_span_eq_card (linearIndependent_constantRow hd_e hQ), Fintype.card_fin]

/-- For orthogonal `Q`, the constant subspace spanned by the last `D - d_e` rows of `Q` equals the
orthogonal complement `(effectiveSubspace hd_e Q)ᗮ` of the effective subspace. -/
theorem constantSubspace_eq_orthogonal {d_e D : ℕ} (hd_e : d_e ≤ D)
    {Q : Matrix (Fin D) (Fin D) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    constantSubspace hd_e Q = (effectiveSubspace hd_e Q)ᗮ := by
  have hle : constantSubspace hd_e Q ≤ (effectiveSubspace hd_e Q)ᗮ := by
    unfold constantSubspace; rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]; intro u hu; unfold effectiveSubspace at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨i, rfl⟩; unfold effectiveRow constantRow
      rw [inner_rows_of_mem_orthogonalGroup hQ]
      have hne : (Fin.castLE hd_e i : Fin D) ≠ ⟨d_e + j.1, by omega⟩ := fun h ↦ by
        have hval : i.1 = d_e + j.1 := congrArg Fin.val h; omega
      simp [hne]
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]
  have hfin_orth : Module.finrank ℝ ((effectiveSubspace hd_e Q)ᗮ) = D - d_e := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (effectiveSubspace hd_e Q)
    rw [finrank_effectiveSubspace hd_e hQ, finrank_euclideanSpace_fin] at hsum; omega
  exact Submodule.eq_of_le_of_finrank_eq hle
    ((finrank_constantSubspace hd_e hQ).trans hfin_orth.symm)

/-- `rotatedLowRankFunction` is invariant under translation by any vector in the orthogonal
complement `(effectiveSubspace hd_e Q)ᗮ`. -/
theorem rotatedLowRankFunction_add_mem_orthogonal {d_e D : ℕ} (hd_e : d_e ≤ D)
    (Q : Matrix (Fin D) (Fin D) ℝ) (hBar : EuclideanSpace ℝ (Fin d_e) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) {v : EuclideanSpace ℝ (Fin D)}
    (hv : v ∈ (effectiveSubspace hd_e Q)ᗮ) :
    rotatedLowRankFunction hd_e Q hBar (x + v) = rotatedLowRankFunction hd_e Q hBar x := by
  simp only [rotatedLowRankFunction_apply]; congr 1; ext i
  have hv_zero : (Q *ᵥ v.ofLp) (Fin.castLE hd_e i) = 0 := by
    rw [← inner_row_eq_mulVec Q (Fin.castLE hd_e i) v]
    exact (Submodule.mem_orthogonal (effectiveSubspace hd_e Q) v).mp hv _
      (Submodule.subset_span ⟨i, rfl⟩)
  simp [show (x + v).ofLp = x.ofLp + v.ofLp from rfl, Matrix.mulVec_add, hv_zero]

/-- For orthogonal `Q`, `rotatedLowRankFunction` is constant along `constantSubspace hd_e Q`. -/
theorem rotatedLowRankFunction_add_mem_constantSubspace {d_e D : ℕ} (hd_e : d_e ≤ D)
    {Q : Matrix (Fin D) (Fin D) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hBar : EuclideanSpace ℝ (Fin d_e) → ℝ) (x : EuclideanSpace ℝ (Fin D))
    {v : EuclideanSpace ℝ (Fin D)} (hv : v ∈ constantSubspace hd_e Q) :
    rotatedLowRankFunction hd_e Q hBar (x + v) = rotatedLowRankFunction hd_e Q hBar x := by
  rw [constantSubspace_eq_orthogonal hd_e hQ] at hv
  exact rotatedLowRankFunction_add_mem_orthogonal hd_e Q hBar x hv

/-- `rotatedLowRankFunction` factors through orthogonal projection onto `effectiveSubspace hd_e Q`.
-/
theorem rotatedLowRankFunction_starProjection {d_e D : ℕ} (hd_e : d_e ≤ D)
    (Q : Matrix (Fin D) (Fin D) ℝ) (hBar : EuclideanSpace ℝ (Fin d_e) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    rotatedLowRankFunction hd_e Q hBar x =
      rotatedLowRankFunction hd_e Q hBar ((effectiveSubspace hd_e Q).starProjection x) := by
  set p := (effectiveSubspace hd_e Q).starProjection x
  conv_lhs => rw [(add_sub_cancel p x).symm]
  exact rotatedLowRankFunction_add_mem_orthogonal hd_e Q hBar p
    (Submodule.sub_starProjection_mem_orthogonal x)

/-- For orthogonal `Q`, the global range of `rotatedLowRankFunction hd_e Q hBar` coincides with the
global range of `hBar`. -/
theorem range_rotatedLowRankFunction {d_e D : ℕ} (hd_e : d_e ≤ D) {Q : Matrix (Fin D) (Fin D) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ) (hBar : EuclideanSpace ℝ (Fin d_e) → ℝ) :
    Set.range (rotatedLowRankFunction hd_e Q hBar) = Set.range hBar := by
  ext val
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨WithLp.toLp 2 fun i ↦ (Q *ᵥ x.ofLp) (Fin.castLE hd_e i), hx⟩, ?_⟩
  rintro ⟨z, rfl⟩
  let w : Fin D → ℝ := fun m ↦ if hm : m.1 < d_e then z ⟨m.1, hm⟩ else 0
  refine ⟨WithLp.toLp 2 (Qᵀ *ᵥ w), ?_⟩
  simp only [rotatedLowRankFunction_apply]; congr 1; ext i
  change (Q *ᵥ (Qᵀ *ᵥ w)) (Fin.castLE hd_e i) = z i
  rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin D) ℝ).mp hQ, Matrix.one_mulVec]
  simp [w, i.2]

/-- For orthogonal `Q`, orthogonal low-rank rotation preserves the global infimum. -/
theorem sInf_range_rotatedLowRankFunction {d_e D : ℕ} (hd_e : d_e ≤ D)
    {Q : Matrix (Fin D) (Fin D) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hBar : EuclideanSpace ℝ (Fin d_e) → ℝ) :
    sInf (Set.range (rotatedLowRankFunction hd_e Q hBar)) = sInf (Set.range hBar) := by
  rw [range_rotatedLowRankFunction hd_e hQ hBar]

/-! ### REMBO Linear Random-Embedding Subproblem -/

/-- Reduced REMBO objective `g(y) = f(A y)` induced by a `D × d` linear embedding matrix `A`. -/
def remboObjective {D d : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (WithLp.toLp 2 (A *ᵥ y.ofLp))

/-- Evaluation rule for `remboObjective`. -/
@[simp, grind =]
theorem remboObjective_apply {D d : ℕ} (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (A : Matrix (Fin D) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    remboObjective f A y = f (WithLp.toLp 2 (A *ᵥ y.ofLp)) := rfl

/-- Symmetric latent search box `[-δ, δ]^d` for the REMBO subproblem. -/
def remboBox (d : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  hyperbox (fun _ ↦ -δ) (fun _ ↦ δ)

/-- For `0 ≤ δ`, the REMBO latent box `[-δ, δ]^d` is nonempty. -/
theorem remboBox_nonempty {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) : (remboBox d δ).Nonempty :=
  hyperbox_nonempty fun _ ↦ by linarith

/-- Whenever `f` is bounded below and `0 ≤ δ`, the global infimum of `f` bounds below the
box-constrained REMBO infimum on `[-δ, δ]^d`. -/
theorem sInf_range_le_sInf_remboObjective {D d : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : BddBelow (Set.range f)) (A : Matrix (Fin D) (Fin d) ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    sInf (Set.range f) ≤ sInf (remboObjective f A '' remboBox d δ) := by
  obtain ⟨y, hy⟩ := remboBox_nonempty (d := d) hδ
  exact csInf_le_csInf hf ⟨remboObjective f A y, y, hy, rfl⟩
    (by rintro _ ⟨y', _, rfl⟩; exact ⟨WithLp.toLp 2 (A *ᵥ y'.ofLp), rfl⟩)

/-- Unconstrained REMBO range equivalence: if the effective-row projection `y ↦ ((Q * A) y)_{< d_e}`
is surjective and `Q` is orthogonal, then the unconstrained reduced objective `y ↦ f(A y)` has the
exact same global range as `f = rotatedLowRankFunction hd_e Q hBar`. -/
theorem range_remboObjective_rotatedLowRankFunction {d_e D d : ℕ} (hd_e : d_e ≤ D)
    {Q : Matrix (Fin D) (Fin D) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hBar : EuclideanSpace ℝ (Fin d_e) → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (hSurj : Function.Surjective
      (fun y : Fin d → ℝ ↦ fun i : Fin d_e ↦ ((Q * A) *ᵥ y) (Fin.castLE hd_e i))) :
    Set.range (remboObjective (rotatedLowRankFunction hd_e Q hBar) A) =
      Set.range (rotatedLowRankFunction hd_e Q hBar) := by
  rw [range_rotatedLowRankFunction hd_e hQ hBar]; ext val; constructor
  · rintro ⟨y, rfl⟩; refine ⟨WithLp.toLp 2 fun i ↦ ((Q * A) *ᵥ y.ofLp) (Fin.castLE hd_e i), ?_⟩
    simp only [remboObjective_apply, rotatedLowRankFunction_apply, Matrix.mulVec_mulVec]
  · rintro ⟨z, rfl⟩; obtain ⟨y, hy⟩ := hSurj z.ofLp; refine ⟨WithLp.toLp 2 y, ?_⟩
    simp only [remboObjective_apply, rotatedLowRankFunction_apply]; congr 1; ext i
    change ((Q *ᵥ (A *ᵥ y)) (Fin.castLE hd_e i)) = z i
    rw [Matrix.mulVec_mulVec]; exact congrFun hy i

/-- Unconstrained REMBO infimum equivalence under surjective effective-coordinate projection. -/
theorem sInf_range_remboObjective_rotatedLowRankFunction {d_e D d : ℕ} (hd_e : d_e ≤ D)
    {Q : Matrix (Fin D) (Fin D) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hBar : EuclideanSpace ℝ (Fin d_e) → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (hSurj : Function.Surjective
      (fun y : Fin d → ℝ ↦ fun i : Fin d_e ↦ ((Q * A) *ᵥ y) (Fin.castLE hd_e i))) :
    sInf (Set.range (remboObjective (rotatedLowRankFunction hd_e Q hBar) A)) =
      sInf (Set.range (rotatedLowRankFunction hd_e Q hBar)) := by
  rw [range_remboObjective_rotatedLowRankFunction hd_e hQ hBar A hSurj]

/-- Constructive existence of an embedding matrix `A : Matrix (Fin D) (Fin d) ℝ` with surjective
effective-coordinate projection whenever `d_e ≤ d` and `Q` is orthogonal. -/
theorem exists_embedding_surjective_effectiveProj {d_e D d : ℕ} (hd_e : d_e ≤ D) (hd : d_e ≤ d)
    {Q : Matrix (Fin D) (Fin D) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    ∃ A : Matrix (Fin D) (Fin d) ℝ, Function.Surjective
      (fun y : Fin d → ℝ ↦ fun i : Fin d_e ↦ ((Q * A) *ᵥ y) (Fin.castLE hd_e i)) := by
  refine ⟨Matrix.of fun m j ↦
      if hj : j.1 < d_e then Q (Fin.castLE hd_e ⟨j.1, hj⟩) m else 0, fun z ↦ ?_⟩
  refine ⟨fun j ↦ if hj : j.1 < d_e then z ⟨j.1, hj⟩ else 0, funext fun i ↦ ?_⟩
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin D) ℝ).mp hQ
  have hQA_row : ∀ j : Fin d, (Q * Matrix.of (fun m k : _ ↦
      if hk : k.1 < d_e then Q (Fin.castLE hd_e ⟨k.1, hk⟩) m else 0)) (Fin.castLE hd_e i) j =
      if hj : j.1 < d_e then (if i = ⟨j.1, hj⟩ then 1 else 0) else 0 := fun j ↦ by
    by_cases hj : j.1 < d_e
    · simp only [hj, ↓reduceDIte, Matrix.mul_apply, Matrix.of_apply]
      have hentry := congrArg (fun M ↦ M (Fin.castLE hd_e i) (Fin.castLE hd_e ⟨j.1, hj⟩)) hQQ
      have hsum : (∑ m : Fin D, Q (Fin.castLE hd_e i) m * Q (Fin.castLE hd_e ⟨j.1, hj⟩) m) =
          (Q * Qᵀ) (Fin.castLE hd_e i) (Fin.castLE hd_e ⟨j.1, hj⟩) := by simp [Matrix.mul_apply]
      rw [hsum, hentry, Matrix.one_apply]; simp only [(Fin.castLE_injective hd_e).eq_iff]
    · simp [hj, Matrix.mul_apply]
  simp only [Matrix.mulVec, dotProduct, hQA_row]
  let iPad : Fin d := Fin.castLE hd i
  rw [Finset.sum_eq_single iPad]
  · simp [iPad]
  · intro j _ hjne; by_cases hj : j.1 < d_e
    · simp [hj, show i ≠ ⟨j.1, hj⟩ from fun h ↦ hjne (Fin.ext (congrArg Fin.val h).symm)]
    · simp [hj]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ iPad))

/-- Box-constrained REMBO exact attainment: if `hBar` is bounded below, `Q` is orthogonal, and some
point `yStar ∈ [-δ, δ]^d` maps onto a global minimizer `zStar` of `hBar` in the effective
coordinates, then the box-constrained REMBO infimum equals the global infimum of
`rotatedLowRankFunction hd_e Q hBar`. -/
theorem sInf_remboObjective_eq_of_attained {d_e D d : ℕ} (hd_e : d_e ≤ D)
    {Q : Matrix (Fin D) (Fin D) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    {hBar : EuclideanSpace ℝ (Fin d_e) → ℝ} (hBdd : BddBelow (Set.range hBar))
    (A : Matrix (Fin D) (Fin d) ℝ) (δ : ℝ)
    (hAtt : ∃ zStar : EuclideanSpace ℝ (Fin d_e),
      hBar zStar = sInf (Set.range hBar) ∧
      ∃ yStar ∈ remboBox d δ,
        ∀ i : Fin d_e, ((Q * A) *ᵥ yStar.ofLp) (Fin.castLE hd_e i) = zStar i) :
    sInf (remboObjective (rotatedLowRankFunction hd_e Q hBar) A '' remboBox d δ) =
      sInf (Set.range (rotatedLowRankFunction hd_e Q hBar)) := by
  obtain ⟨zStar, hzStar, yStar, hyStar_mem, hyStar_eq⟩ := hAtt
  have hrange := range_rotatedLowRankFunction hd_e hQ hBar
  have hBddRot : BddBelow (Set.range (rotatedLowRankFunction hd_e Q hBar)) := hrange ▸ hBdd
  have hsub : remboObjective (rotatedLowRankFunction hd_e Q hBar) A '' remboBox d δ ⊆
      Set.range (rotatedLowRankFunction hd_e Q hBar) := by
    rintro _ ⟨y, _, rfl⟩; exact ⟨WithLp.toLp 2 (A *ᵥ y.ofLp), rfl⟩
  have hval : remboObjective (rotatedLowRankFunction hd_e Q hBar) A yStar =
      sInf (Set.range (rotatedLowRankFunction hd_e Q hBar)) := by
    rw [remboObjective_apply, rotatedLowRankFunction_apply, hrange, ← hzStar]; congr 1; ext i
    change (Q *ᵥ (A *ᵥ yStar.ofLp)) (Fin.castLE hd_e i) = zStar i
    rw [Matrix.mulVec_mulVec]; exact hyStar_eq i
  exact le_antisymm
    ((csInf_le (hBddRot.mono hsub) ⟨yStar, hyStar_mem, rfl⟩).trans_eq hval)
    (csInf_le_csInf hBddRot ⟨_, yStar, hyStar_mem, rfl⟩ hsub)

/-- Corollary of `sInf_remboObjective_eq_of_attained` when `zStar` is given directly by the global
optimality condition `∀ z, hBar zStar ≤ hBar z`. -/
theorem sInf_remboObjective_eq_of_forall_le {d_e D d : ℕ} (hd_e : d_e ≤ D)
    {Q : Matrix (Fin D) (Fin D) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    {hBar : EuclideanSpace ℝ (Fin d_e) → ℝ} (A : Matrix (Fin D) (Fin d) ℝ) (δ : ℝ)
    {zStar : EuclideanSpace ℝ (Fin d_e)} (hzStar : ∀ z, hBar zStar ≤ hBar z)
    {yStar : EuclideanSpace ℝ (Fin d)} (hyStar_mem : yStar ∈ remboBox d δ)
    (hyStar_eq : ∀ i : Fin d_e, ((Q * A) *ᵥ yStar.ofLp) (Fin.castLE hd_e i) = zStar i) :
    sInf (remboObjective (rotatedLowRankFunction hd_e Q hBar) A '' remboBox d δ) =
      sInf (Set.range (rotatedLowRankFunction hd_e Q hBar)) := by
  have hBdd : BddBelow (Set.range hBar) := ⟨hBar zStar, by rintro _ ⟨z, rfl⟩; exact hzStar z⟩
  have hsInf : hBar zStar = sInf (Set.range hBar) := le_antisymm
    (le_csInf ⟨hBar zStar, zStar, rfl⟩ (by rintro _ ⟨z, rfl⟩; exact hzStar z))
    (csInf_le hBdd ⟨zStar, rfl⟩)
  exact sInf_remboObjective_eq_of_attained hd_e hQ hBdd A δ
    ⟨zStar, hsInf, yStar, hyStar_mem, hyStar_eq⟩

/-! ### Moré–Wild Performance Ratios, Performance Profiles, and Data Profiles -/

/-- Moré–Wild relative accuracy stopping criterion `f_k ≤ f* + τ (f_0 - f*)`. -/
def meetsAccuracyCriterion (fStar f0 τ fk : ℝ) : Prop :=
  fk ≤ fStar + τ * (f0 - fStar)

/-- Unfolding equivalence for `meetsAccuracyCriterion`. -/
@[simp, grind =]
theorem meetsAccuracyCriterion_iff (fStar f0 τ fk : ℝ) :
    meetsAccuracyCriterion fStar f0 τ fk ↔ fk ≤ fStar + τ * (f0 - fStar) := Iff.rfl

/-- Monotonicity of `meetsAccuracyCriterion` in the accuracy tolerance `τ` when `fStar ≤ f0`. -/
theorem meetsAccuracyCriterion_mono_tau {fStar f0 τ₁ τ₂ fk : ℝ} (hf : fStar ≤ f0)
    (hτ : τ₁ ≤ τ₂) (h : meetsAccuracyCriterion fStar f0 τ₁ fk) :
    meetsAccuracyCriterion fStar f0 τ₂ fk := by
  simp only [meetsAccuracyCriterion_iff] at h ⊢
  linarith [mul_le_mul_of_nonneg_right hτ (sub_nonneg.mpr hf)]

/-- Minimum evaluation index `N_p(s; τ) ∈ ℕ∞` at which a solver trace meets the relative accuracy
criterion `meetsAccuracyCriterion fStar f0 τ`, equal to `⊤` if never met. -/
def evalsToAccuracy (fStar f0 τ : ℝ) (trace : ℕ → ℝ) : ENat :=
  sInf {k : ENat | ∃ n : ℕ, k = (n : ENat) ∧ meetsAccuracyCriterion fStar f0 τ (trace n)}

/-- Definitional unfolding of `evalsToAccuracy`. -/
theorem evalsToAccuracy_def (fStar f0 τ : ℝ) (trace : ℕ → ℝ) :
    evalsToAccuracy fStar f0 τ trace =
      sInf {k : ENat | ∃ n : ℕ, k = (n : ENat) ∧ meetsAccuracyCriterion fStar f0 τ (trace n)} := rfl

/-- `evalsToAccuracy` equals `⊤` if and only if no evaluation in the trace satisfies the accuracy
criterion. -/
@[simp, grind =]
theorem evalsToAccuracy_eq_top_iff (fStar f0 τ : ℝ) (trace : ℕ → ℝ) :
    evalsToAccuracy fStar f0 τ trace = ⊤ ↔
      ∀ n : ℕ, ¬ meetsAccuracyCriterion fStar f0 τ (trace n) := by
  rw [evalsToAccuracy_def, sInf_eq_top]
  exact ⟨fun h n hn ↦ ENat.natCast_ne_top n (h (n : ENat) ⟨n, rfl, hn⟩),
    fun h _ ⟨n, _, hn⟩ ↦ False.elim (h n hn)⟩

/-- If evaluation `n` meets the accuracy criterion, `evalsToAccuracy` is at most `n`. -/
theorem evalsToAccuracy_le_coe {fStar f0 τ : ℝ} {trace : ℕ → ℝ} {n : ℕ}
    (h : meetsAccuracyCriterion fStar f0 τ (trace n)) :
    evalsToAccuracy fStar f0 τ trace ≤ (n : ENat) :=
  sInf_le ⟨n, rfl, h⟩

/-- Antitonicity of `evalsToAccuracy` with respect to accuracy tolerance `τ`: relaxing accuracy from
`τ₁` to `τ₂ ≥ τ₁` never increases the required evaluation count when `fStar ≤ f0`. -/
theorem evalsToAccuracy_anti_tau {fStar f0 τ₁ τ₂ : ℝ} (hf : fStar ≤ f0) (hτ : τ₁ ≤ τ₂)
    (trace : ℕ → ℝ) :
    evalsToAccuracy fStar f0 τ₂ trace ≤ evalsToAccuracy fStar f0 τ₁ trace :=
  sInf_le_sInf fun _ ⟨n, hk, hn⟩ ↦ ⟨n, hk, meetsAccuracyCriterion_mono_tau hf hτ hn⟩

/-- Moré–Wild performance ratio `r_{p, s} = M_{p, s} / min_{s' ∈ S} M_{p, s'}` in `ℝ≥0∞`, assigning
`⊤` whenever solver `s` fails to solve problem `p` (`M p s = ⊤`). -/
def performanceRatio {P S : Type*} (M : P → S → ENNReal) (p : P) (s : S) : ENNReal :=
  if M p s = ⊤ then ⊤ else M p s / ⨅ s' : S, M p s'

/-- Definitional unfolding of `performanceRatio`. -/
theorem performanceRatio_def {P S : Type*} (M : P → S → ENNReal) (p : P) (s : S) :
    performanceRatio M p s = if M p s = ⊤ then ⊤ else M p s / ⨅ s' : S, M p s' := rfl

/-- A failed run (`M p s = ⊤`) always has infinite performance ratio `⊤`. -/
@[simp, grind =]
theorem performanceRatio_of_eq_top {P S : Type*} {M : P → S → ENNReal} {p : P} {s : S}
    (h : M p s = ⊤) : performanceRatio M p s = ⊤ := by simp [performanceRatio_def, h]

/-- For a successful run (`M p s ≠ ⊤`), `performanceRatio M p s = M p s / ⨅ s', M p s'`. -/
theorem performanceRatio_of_ne_top {P S : Type*} {M : P → S → ENNReal} {p : P} {s : S}
    (h : M p s ≠ ⊤) : performanceRatio M p s = M p s / ⨅ s' : S, M p s' := by
  simp [performanceRatio_def, h]

/-- Moré–Wild cumulative performance profile `π_s(α)` measuring the fraction of problems `p ∈ P`
with `performanceRatio M p s ≤ α`. -/
def performanceProfile {P S : Type*} [Fintype P]
    (M : P → S → ENNReal) (s : S) (α : ENNReal) : ℝ := by
  classical
  exact ((Finset.univ.filter fun p : P ↦ performanceRatio M p s ≤ α).card : ℝ) /
    (Fintype.card P : ℝ)

/-- Moré–Wild data profile `d_{s, τ}(α)` measuring the fraction of problems `p ∈ P` solved within
dimension-scaled evaluation budget `α (dim p + 1)`. -/
def dataProfile {P S : Type*} [Fintype P] (N : P → S → ℝ → ENat)
    (dim : P → ℕ) (s : S) (τ α : ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun p : P ↦
      ((N p s τ : ENat) : ENNReal) ≤ ENNReal.ofReal (α * ((dim p : ℝ) + 1))).card : ℝ) /
    (Fintype.card P : ℝ)

private theorem iInf_metric_ne_zero_ne_top {P S : Type*} [Finite S] [Nonempty S]
    {M : P → S → ENNReal} {p : P} (hpos : ∀ s' : S, 0 < M p s')
    (hfin : ∃ s' : S, M p s' ≠ ⊤) :
    (⨅ s' : S, M p s') ≠ 0 ∧ (⨅ s' : S, M p s') ≠ ⊤ := by
  cases nonempty_fintype S
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_min_image Finset.univ (M p) Finset.univ_nonempty
  have heq : (⨅ s' : S, M p s') = M p s₀ :=
    le_antisymm (iInf_le (M p) s₀) (le_iInf fun s' ↦ hs₀ s' (Finset.mem_univ s'))
  obtain ⟨s₁, hs₁⟩ := hfin
  exact ⟨heq ▸ (hpos s₀).ne', ne_top_of_le_ne_top hs₁ (iInf_le (M p) s₁)⟩

/-- Performance profiles are globally nonnegative. -/
theorem performanceProfile_nonneg {P S : Type*} [Fintype P]
    (M : P → S → ENNReal) (s : S) (α : ENNReal) :
    0 ≤ performanceProfile M s α := by classical unfold performanceProfile; positivity

/-- On any nonempty finite problem set `P`, `performanceProfile M s α ≤ 1`. -/
theorem performanceProfile_le_one {P S : Type*} [Fintype P] [Nonempty P]
    (M : P → S → ENNReal) (s : S) (α : ENNReal) :
    performanceProfile M s α ≤ 1 := by
  classical unfold performanceProfile
  rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast Finset.card_filter_le Finset.univ _

/-- On any nonempty finite problem set `P`, `performanceProfile M s ⊤ = 1`. -/
@[simp]
theorem performanceProfile_top {P S : Type*} [Fintype P] [Nonempty P]
    (M : P → S → ENNReal) (s : S) :
    performanceProfile M s ⊤ = 1 := by
  classical unfold performanceProfile
  rw [Finset.filter_true_of_mem fun _ _ ↦ le_top, Finset.card_univ,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- `performanceProfile M s` is monotone in the ratio threshold `α`. -/
theorem monotone_performanceProfile {P S : Type*} [Fintype P]
    (M : P → S → ENNReal) (s : S) :
    Monotone (performanceProfile M s) := by
  classical intro α₁ α₂ hα; unfold performanceProfile
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_))
    (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.trans hα

/-- For any finite threshold `α ≠ ⊤`, `performanceProfile M s α` never exceeds the fraction of
problems solved by `s` (`M p s ≠ ⊤`). -/
theorem performanceProfile_le_solved_fraction {P S : Type*} [Fintype P]
    (M : P → S → ENNReal) (s : S) {α : ENNReal} (hα : α ≠ ⊤) :
    performanceProfile M s α ≤
      by classical exact
        ((Finset.univ.filter fun p : P ↦ M p s ≠ ⊤).card : ℝ) / (Fintype.card P : ℝ) := by
  classical unfold performanceProfile
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_))
    (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  intro htop; rw [performanceRatio_of_eq_top htop, top_le_iff] at hp; exact hα hp

/-- If solver `s` fails on every problem (`∀ p, M p s = ⊤`), its performance profile vanishes at
every finite threshold `α ≠ ⊤`. -/
theorem performanceProfile_eq_zero_of_forall_eq_top {P S : Type*} [Fintype P]
    {M : P → S → ENNReal} {s : S} (hfail : ∀ p : P, M p s = ⊤) {α : ENNReal} (hα : α ≠ ⊤) :
    performanceProfile M s α = 0 := by
  refine le_antisymm ((performanceProfile_le_solved_fraction M s hα).trans_eq ?_)
    (performanceProfile_nonneg M s α)
  classical
  rw [show (Finset.univ.filter fun p : P ↦ M p s ≠ ⊤) = ∅ by ext p; simp [hfail p]]; simp

/-- When all solver metrics on problem `p` are positive, every solver has performance ratio
`1 ≤ performanceRatio M p s`. -/
theorem one_le_performanceRatio {P S : Type*} [Finite S] [Nonempty S]
    {M : P → S → ENNReal} {p : P} (hpos : ∀ s' : S, 0 < M p s') (s : S) :
    1 ≤ performanceRatio M p s := by
  by_cases htop : M p s = ⊤
  · simp [htop]
  · obtain ⟨hm0, hmtop⟩ := iInf_metric_ne_zero_ne_top hpos ⟨s, htop⟩
    rw [performanceRatio_of_ne_top htop, ← ENNReal.div_self hm0 hmtop]
    exact ENNReal.div_le_div_right (iInf_le (M p) s) _

/-- Characterization of unit performance ratio: `performanceRatio M p s ≤ 1` holds if and only if
solver `s` finishes (`M p s ≠ ⊤`) and achieves the minimum metric `⨅ s', M p s'` on problem `p`. -/
theorem performanceRatio_le_one_iff {P S : Type*} [Finite S] [Nonempty S]
    {M : P → S → ENNReal} {p : P} (hpos : ∀ s' : S, 0 < M p s') (s : S) :
    performanceRatio M p s ≤ 1 ↔ M p s ≠ ⊤ ∧ M p s = ⨅ s' : S, M p s' := by
  by_cases htop : M p s = ⊤
  · simp [htop]
  · obtain ⟨hm0, hmtop⟩ := iInf_metric_ne_zero_ne_top hpos ⟨s, htop⟩
    rw [performanceRatio_of_ne_top htop, ENNReal.div_le_iff hm0 hmtop, one_mul]
    exact ⟨fun hle ↦ ⟨htop, le_antisymm hle (iInf_le (M p) s)⟩, fun ⟨_, heq⟩ ↦ heq.le⟩

/-- For `α < 1`, `performanceProfile M s α = 0` whenever all solver metrics are positive. -/
theorem performanceProfile_of_lt_one {P S : Type*} [Fintype P] [Finite S] [Nonempty S]
    {M : P → S → ENNReal} (hpos : ∀ p s', 0 < M p s')
    (s : S) {α : ENNReal} (hα : α < 1) :
    performanceProfile M s α = 0 := by
  classical unfold performanceProfile
  rw [Finset.filter_eq_empty_iff.mpr fun p _ hle ↦
    not_le_of_gt hα ((one_le_performanceRatio (hpos p) s).trans hle)]; simp

/-- At `α = 1`, `performanceProfile M s 1` equals the fraction of problems solved by `s` on which
solver `s` attains the best metric `⨅ s', M p s'`. -/
theorem performanceProfile_one {P S : Type*} [Fintype P] [Finite S] [Nonempty S]
    {M : P → S → ENNReal} (hpos : ∀ p s', 0 < M p s') (s : S) :
    performanceProfile M s 1 =
      by classical exact
        ((Finset.univ.filter fun p : P ↦ M p s ≠ ⊤ ∧ M p s = ⨅ s' : S, M p s').card : ℝ) /
          (Fintype.card P : ℝ) := by
  classical
  have hfilt : (Finset.univ.filter fun p : P ↦ performanceRatio M p s ≤ 1) =
      (Finset.univ.filter fun p : P ↦ M p s ≠ ⊤ ∧ M p s = ⨅ s' : S, M p s') := by
    ext p; simp [performanceRatio_le_one_iff (hpos p) s]
  simp [performanceProfile, hfilt]

/-- Data profiles are globally nonnegative. -/
theorem dataProfile_nonneg {P S : Type*} [Fintype P] (N : P → S → ℝ → ENat)
    (dim : P → ℕ) (s : S) (τ α : ℝ) :
    0 ≤ dataProfile N dim s τ α := by classical unfold dataProfile; positivity

/-- On any nonempty finite problem set `P`, `dataProfile N dim s τ α ≤ 1`. -/
theorem dataProfile_le_one {P S : Type*} [Fintype P] [Nonempty P] (N : P → S → ℝ → ENat)
    (dim : P → ℕ) (s : S) (τ α : ℝ) :
    dataProfile N dim s τ α ≤ 1 := by
  classical unfold dataProfile
  rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast Finset.card_filter_le Finset.univ _

/-- Monotonicity of `dataProfile` in the scaled evaluation budget `α`. -/
theorem monotone_dataProfile_budget {P S : Type*} [Fintype P] (N : P → S → ℝ → ENat)
    (dim : P → ℕ) (s : S) (τ : ℝ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    dataProfile N dim s τ α₁ ≤ dataProfile N dim s τ α₂ := by
  classical unfold dataProfile
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_))
    (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hα (by positivity)))

/-- Monotonicity of `dataProfile` in the accuracy tolerance `τ`: when evaluation counts come from
`evalsToAccuracy` with `fStar p ≤ f0 p`, a looser tolerance `τ₂ ≥ τ₁` solves at least as large a
fraction of problems at every budget `α`. -/
theorem monotone_dataProfile_accuracy {P S : Type*} [Fintype P]
    (fStar f0 : P → ℝ) (trace : P → S → ℕ → ℝ) (dim : P → ℕ)
    (hf : ∀ p : P, fStar p ≤ f0 p) (s : S) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (α : ℝ) :
    dataProfile (fun p s' τ ↦ evalsToAccuracy (fStar p) (f0 p) τ (trace p s')) dim s τ₁ α ≤
      dataProfile (fun p s' τ ↦ evalsToAccuracy (fStar p) (f0 p) τ (trace p s')) dim s τ₂ α := by
  classical unfold dataProfile
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ ?_))
    (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact (ENat.toENNReal_mono (evalsToAccuracy_anti_tau (hf p) hτ (trace p s))).trans hp

end

end Papers.arxiv_2412_09183

end
