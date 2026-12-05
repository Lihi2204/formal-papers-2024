module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinesha Peiris, Duy Khoa Pham, Nadezda
   Sukhorukova, "Best free knot linear spline approximation and its application to neural
   networks", arXiv:2404.00008, https://arxiv.org/abs/2404.00008v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Alternation
public import PaperLib.NumericalAnalysis.Approximation.FreeKnotSpline

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Preliminaries: Free-Knot Linear Splines, Chebyshev Alternation, and Shallow ReLU Networks

This module formalizes the foundational definitions and structural equivalences for univariate best
free-knot linear spline approximation in the Chebyshev (uniform) norm and its correspondence with
one-hidden-layer ReLU neural networks, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_00008.IsOrderedKnotVector`, `Papers.arxiv_2404_00008.freeKnotSpline`,
  `Papers.arxiv_2404_00008.freeKnotSplineMap`, `Papers.arxiv_2404_00008.bestFreeKnotError`:
  ordered knot vectors on `[c, d]`, global truncated-power linear splines, continuous-map
  restrictions, and best uniform free-knot approximation error.
* `Papers.arxiv_2404_00008.discreteChebyshevDev` and
  `Papers.arxiv_2404_00008.bestDiscreteFreeKnotError`: discretised Chebyshev maximum absolute
  deviation on finite grids and best discretised free-knot error.
* `Papers.arxiv_2404_00008.oneKnotSpline`, `Papers.arxiv_2404_00008.oneKnotSplineMap`,
  `Papers.arxiv_2404_00008.IsSinglePieceOn`, `Papers.arxiv_2404_00008.HasTwoDistinctPiecesOn`,
  `Papers.arxiv_2404_00008.bestOneKnotError`, `Papers.arxiv_2404_00008.IsBestOneKnotSpline`,
  `Papers.arxiv_2404_00008.bestDiscreteOneKnotError`, and
  `Papers.arxiv_2404_00008.IsBestDiscreteOneKnotSpline`: one-internal-knot linear splines,
  cellwise affine formulas, joined two-piece affine characterization, single-piece versus
  two-distinct-piece dichotomy, and continuous/discrete optimality interfaces.
* `Papers.arxiv_2404_00008.chebyshev_alternation_iff` and
  `Papers.arxiv_2404_00008.chebyshev_linear_alternation_iff`: Chebyshev's alternation theorem for
  degree-`n` polynomials and its degree-`1` three-point specialization on `[c, d]`.
* `Papers.arxiv_2404_00008.relu_affine_of_pos`, `Papers.arxiv_2404_00008.relu_affine_of_neg`,
  `Papers.arxiv_2404_00008.relu_affine_of_zero`, `Papers.arxiv_2404_00008.reluHiddenNet`,
  `Papers.arxiv_2404_00008.reluNetInternalKnots`,
  `Papers.arxiv_2404_00008.card_reluNetInternalKnots_le`,
  `Papers.arxiv_2404_00008.differentiableAt_reluHiddenNet_of_notMem`, and
  `Papers.arxiv_2404_00008.exists_reluHiddenNet_eq_freeKnotSpline`: single-neuron ReLU knot
  analysis, one-hidden-layer ReLU networks, internal-knot cardinality bound, differentiability off
  internal knots, and global equivalence with truncated-power linear splines.

## Source correspondence

`mainArxiv.tex`, Section 2 (`\label{sec:Prelim}`, lines 90–268):
* Section 2.1, ordered knots and continuous free-knot Chebyshev objective:
  `IsOrderedKnotVector`, `freeKnotSpline`, `freeKnotSplineMap`, `freeKnotSpline_eq_reluExpansion`,
  `norm_sub_eq_sSup_Icc`, `bestFreeKnotError`, `bestFreeKnotError_nonneg`,
  `bestFreeKnotError_le_of_isOrderedKnotVector`.
* Section 2.1, discretised free-knot Chebyshev objective (`\label{eq:free_disc}`, where the source
  writes `f(t)` for the grid evaluation `f(t_j)`): `discreteChebyshevDev`,
  `discreteChebyshevDev_le_norm`, `bestDiscreteFreeKnotError`.
* Section 2.1, specialisation to `n = 2` subintervals (`m = 1` internal knot, lines 110–112):
  `oneKnotSpline`, `oneKnotSplineMap`, `exists_oneKnotSpline_eqOn_iff_joined_affine`,
  `IsSinglePieceOn`, `HasTwoDistinctPiecesOn`, `bestOneKnotError`, `IsBestOneKnotSpline`,
  `bestDiscreteOneKnotError`, `IsBestDiscreteOneKnotSpline`.
* Section 2.1, Chebyshev's alternation theorem (`\label{thm:cheb}`, lines 118–121):
  `chebyshev_alternation_iff`, `chebyshev_linear_alternation_iff`.
* Section 2.3, ReLU neurons, one-hidden-layer ReLU networks, and linear splines
  (`\label{fig:ReLU}`, lines 139–267): `relu_affine_of_pos`,
  `relu_affine_of_neg`, `relu_affine_of_zero`, `reluHiddenNet`,
  `reluHiddenNet_mem_rawShallowReLUNetworkSpace`, `reluHiddenNet_mem_shallowReLUNetworkSpace`,
  `reluNetInternalKnots`, `card_reluNetInternalKnots_le`,
  `differentiableAt_reluHiddenNet_of_notMem`, `exists_reluHiddenNet_eq_freeKnotSpline`,
  `exists_reluHiddenNet_two_eq_oneKnotSpline`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2404_00008

/-! ### 1. General Free-Knot Linear Splines and Chebyshev Objectives -/

/-- An `(m + 2)`-node vector `θ` is an ordered knot vector on `[c, d]` (with external knots
`θ 0 = c` and `θ (Fin.last (m + 1)) = d` and `m` internal knots joining `m + 1` subintervals) if
`θ` is monotone and anchored at `c` and `d`. -/
def IsOrderedKnotVector (c d : ℝ) {m : ℕ} (θ : Fin (m + 2) → ℝ) : Prop :=
  θ 0 = c ∧ θ (Fin.last (m + 1)) = d ∧ Monotone θ

/-- Definitional unfolding of `IsOrderedKnotVector`. -/
theorem isOrderedKnotVector_def (c d : ℝ) {m : ℕ} (θ : Fin (m + 2) → ℝ) :
    IsOrderedKnotVector c d θ = (θ 0 = c ∧ θ (Fin.last (m + 1)) = d ∧ Monotone θ) := by rfl

/-- Characterization of `IsOrderedKnotVector` by endpoint anchoring and monotonicity. -/
@[simp, grind =]
theorem isOrderedKnotVector_iff {c d : ℝ} {m : ℕ} {θ : Fin (m + 2) → ℝ} :
    IsOrderedKnotVector c d θ ↔ θ 0 = c ∧ θ (Fin.last (m + 1)) = d ∧ Monotone θ := by rfl

/-- Equivalence between `IsOrderedKnotVector c d θ` and `Order.IsIntervalSubdivision θ c d`. -/
theorem isOrderedKnotVector_iff_isIntervalSubdivision {c d : ℝ} {m : ℕ} {θ : Fin (m + 2) → ℝ} :
    IsOrderedKnotVector c d θ ↔ Order.IsIntervalSubdivision θ c d := by
  rw [isOrderedKnotVector_iff, Order.isIntervalSubdivision_iff]; tauto

/-- Every ordered knot vector on `[c, d]` witnesses `c ≤ d`. -/
theorem le_of_isOrderedKnotVector {c d : ℝ} {m : ℕ} {θ : Fin (m + 2) → ℝ}
    (hθ : IsOrderedKnotVector c d θ) : c ≤ d :=
  hθ.1 ▸ hθ.2.1 ▸ hθ.2.2 (Fin.zero_le _)

/-- Every knot of an ordered knot vector on `[c, d]` lies in `Set.Icc c d`. -/
theorem mem_Icc_of_isOrderedKnotVector {c d : ℝ} {m : ℕ} {θ : Fin (m + 2) → ℝ}
    (hθ : IsOrderedKnotVector c d θ) (i : Fin (m + 2)) : θ i ∈ Set.Icc c d :=
  ⟨hθ.1 ▸ hθ.2.2 (Fin.zero_le i), hθ.2.1 ▸ hθ.2.2 (Fin.le_last i)⟩

/-- For `c ≤ d`, `FreeKnotSpline.uniformKnots c d m` forms an ordered knot vector on `[c, d]`. -/
theorem isOrderedKnotVector_uniformKnots {c d : ℝ} (hcd : c ≤ d) (m : ℕ) :
    IsOrderedKnotVector c d (FreeKnotSpline.uniformKnots c d m) := by
  refine ⟨FreeKnotSpline.uniformKnots_zero c d m, FreeKnotSpline.uniformKnots_last c d m,
    fun i j hij ↦ ?_⟩
  rw [FreeKnotSpline.uniformKnots_apply, FreeKnotSpline.uniformKnots_apply]
  have : 0 ≤ d - c := sub_nonneg.mpr hcd
  have : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  gcongr

/-- Global truncated-power (ReLU) linear spline `t ↦ a₀ + ∑ i : Fin n, a i * relu (t - θ i)` on
`n` subintervals with intercept `a₀`, slope increments `a`, and active knots `θ`. -/
noncomputable def freeKnotSpline {n : ℕ} (a₀ : ℝ) (a θ : Fin n → ℝ) (t : ℝ) : ℝ :=
  a₀ + ∑ i : Fin n, a i * FreeKnotSpline.relu (t - θ i)

/-- Definitional unfolding of `freeKnotSpline`. -/
theorem freeKnotSpline_def {n : ℕ} (a₀ : ℝ) (a θ : Fin n → ℝ) (t : ℝ) :
    freeKnotSpline a₀ a θ t = a₀ + ∑ i : Fin n, a i * FreeKnotSpline.relu (t - θ i) := by rfl

/-- Explicit `max`-form evaluation `a₀ + ∑ i, a i * max 0 (t - θ i)` of `freeKnotSpline`. -/
theorem freeKnotSpline_apply_max {n : ℕ} (a₀ : ℝ) (a θ : Fin n → ℝ) (t : ℝ) :
    freeKnotSpline a₀ a θ t = a₀ + ∑ i : Fin n, a i * max 0 (t - θ i) := by
  simp [freeKnotSpline_def]

/-- Global continuity of `freeKnotSpline a₀ a θ` on `ℝ`. -/
@[fun_prop]
theorem continuous_freeKnotSpline {n : ℕ} (a₀ : ℝ) (a θ : Fin n → ℝ) :
    Continuous (freeKnotSpline a₀ a θ) := by
  rw [show freeKnotSpline a₀ a θ = fun t ↦ a₀ + ∑ i : Fin n, a i * FreeKnotSpline.relu (t - θ i)
    from funext (freeKnotSpline_def a₀ a θ)]; fun_prop

/-- Continuous-map restriction of `freeKnotSpline a₀ a θ` to `Set.Icc c d`. -/
noncomputable def freeKnotSplineMap (c d : ℝ) {n : ℕ} (a₀ : ℝ) (a θ : Fin n → ℝ) :
    C(Set.Icc c d, ℝ) :=
  ⟨fun t ↦ freeKnotSpline a₀ a θ t.1,
    (continuous_freeKnotSpline a₀ a θ).comp continuous_subtype_val⟩

/-- Definitional unfolding of `freeKnotSplineMap`. -/
theorem freeKnotSplineMap_def (c d : ℝ) {n : ℕ} (a₀ : ℝ) (a θ : Fin n → ℝ) :
    freeKnotSplineMap c d a₀ a θ = ⟨fun t ↦ freeKnotSpline a₀ a θ t.1,
      (continuous_freeKnotSpline a₀ a θ).comp continuous_subtype_val⟩ := by rfl

/-- Pointwise evaluation of `freeKnotSplineMap` on `Set.Icc c d`. -/
@[simp, grind =]
theorem freeKnotSplineMap_apply (c d : ℝ) {n : ℕ} (a₀ : ℝ) (a θ : Fin n → ℝ) (t : Set.Icc c d) :
    freeKnotSplineMap c d a₀ a θ t = freeKnotSpline a₀ a θ t.1 := by rfl

/-- Bridge from `freeKnotSpline` on `m + 1` subintervals to `FreeKnotSpline.reluExpansion`. -/
theorem freeKnotSpline_eq_reluExpansion {m : ℕ} (θ coeff : Fin (m + 2) → ℝ) (t : ℝ) :
    freeKnotSpline (coeff 0) (fun j : Fin (m + 1) ↦ coeff j.succ)
      (fun j : Fin (m + 1) ↦ θ j.castSucc) t =
    FreeKnotSpline.reluExpansion θ coeff t := by
  rw [freeKnotSpline_def, FreeKnotSpline.reluExpansion_eq_add_sum]

/-- Continuous uniform (Chebyshev) deviation identity on `[c, d]`: for `c ≤ d` and
`g f : C(Set.Icc c d, ℝ)`, `‖g - f‖` equals the supremum of `|g t - f t|` over `Set.Icc c d`. -/
theorem norm_sub_eq_sSup_Icc {c d : ℝ} (hcd : c ≤ d) (g f : C(Set.Icc c d, ℝ)) :
    ‖g - f‖ = sSup ((fun t : Set.Icc c d ↦ |g t - f t|) '' Set.univ) := by
  set S : Set ℝ := (fun t : Set.Icc c d ↦ |g t - f t|) '' Set.univ
  let t₀ : Set.Icc c d := ⟨c, Set.left_mem_Icc.mpr hcd⟩
  have hS_ne : S.Nonempty := ⟨|g t₀ - f t₀|, t₀, Set.mem_univ t₀, rfl⟩
  have hS_bdd : BddAbove S := ⟨‖g - f‖, by
    rintro _ ⟨t, -, rfl⟩; simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (g - f) t⟩
  have hsSup_nonneg : 0 ≤ sSup S :=
    (abs_nonneg (g t₀ - f t₀)).trans (le_csSup hS_bdd ⟨t₀, Set.mem_univ t₀, rfl⟩)
  refine le_antisymm ((ContinuousMap.norm_le (g - f) hsSup_nonneg).mpr fun t ↦ ?_)
    (csSup_le hS_ne ?_)
  · simpa [Real.norm_eq_abs] using le_csSup hS_bdd ⟨t, Set.mem_univ t, rfl⟩
  · rintro _ ⟨t, -, rfl⟩; simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (g - f) t

/-- Best continuous Chebyshev approximation error of `f : C(Set.Icc c d, ℝ)` by free-knot linear
splines on `[c, d]` with `m` internal knots (`m + 1` subintervals). -/
noncomputable def bestFreeKnotError (c d : ℝ) (m : ℕ) (f : C(Set.Icc c d, ℝ)) : ℝ :=
  sInf {e : ℝ | ∃ (coeff θ : Fin (m + 2) → ℝ), IsOrderedKnotVector c d θ ∧
    e = ‖(⟨FreeKnotSpline.reluExpansion θ coeff ∘ Subtype.val,
      (FreeKnotSpline.continuous_reluExpansion θ coeff).comp continuous_subtype_val⟩ :
        C(Set.Icc c d, ℝ)) - f‖}

/-- Definitional unfolding of `bestFreeKnotError`. -/
theorem bestFreeKnotError_def (c d : ℝ) (m : ℕ) (f : C(Set.Icc c d, ℝ)) :
    bestFreeKnotError c d m f =
      sInf {e : ℝ | ∃ (coeff θ : Fin (m + 2) → ℝ), IsOrderedKnotVector c d θ ∧
        e = ‖(⟨FreeKnotSpline.reluExpansion θ coeff ∘ Subtype.val,
          (FreeKnotSpline.continuous_reluExpansion θ coeff).comp continuous_subtype_val⟩ :
            C(Set.Icc c d, ℝ)) - f‖} := by rfl

/-- `bestFreeKnotError c d m f` is globally nonnegative. -/
theorem bestFreeKnotError_nonneg (c d : ℝ) (m : ℕ) (f : C(Set.Icc c d, ℝ)) :
    0 ≤ bestFreeKnotError c d m f :=
  Real.sInf_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact norm_nonneg _)

/-- Upper bound on `bestFreeKnotError c d m f` from any feasible knot vector `θ` on `[c, d]` and
coefficient vector `coeff`. -/
theorem bestFreeKnotError_le_of_isOrderedKnotVector {c d : ℝ} {m : ℕ} (f : C(Set.Icc c d, ℝ))
    (coeff : Fin (m + 2) → ℝ) {θ : Fin (m + 2) → ℝ} (hθ : IsOrderedKnotVector c d θ) :
    bestFreeKnotError c d m f ≤
      ‖(⟨FreeKnotSpline.reluExpansion θ coeff ∘ Subtype.val,
        (FreeKnotSpline.continuous_reluExpansion θ coeff).comp continuous_subtype_val⟩ :
          C(Set.Icc c d, ℝ)) - f‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact norm_nonneg _⟩ ⟨coeff, θ, hθ, rfl⟩

/-- Greatest-lower-bound characterization of `bestFreeKnotError c d m f` for `c ≤ d`. -/
theorem le_bestFreeKnotError_iff {c d : ℝ} (hcd : c ≤ d) (m : ℕ) (f : C(Set.Icc c d, ℝ)) {b : ℝ} :
    b ≤ bestFreeKnotError c d m f ↔
      ∀ (coeff θ : Fin (m + 2) → ℝ), IsOrderedKnotVector c d θ →
        b ≤ ‖(⟨FreeKnotSpline.reluExpansion θ coeff ∘ Subtype.val,
          (FreeKnotSpline.continuous_reluExpansion θ coeff).comp continuous_subtype_val⟩ :
            C(Set.Icc c d, ℝ)) - f‖ := by
  refine ⟨fun hb coeff θ hθ ↦ hb.trans (bestFreeKnotError_le_of_isOrderedKnotVector f coeff hθ),
    fun h ↦ le_csInf ⟨_, 0, FreeKnotSpline.uniformKnots c d m,
      isOrderedKnotVector_uniformKnots hcd m, rfl⟩ ?_⟩
  rintro _ ⟨coeff, θ, hθ, rfl⟩; exact h coeff θ hθ

/-- Discretised Chebyshev (maximum absolute) deviation `max_j |g (t j) - f (t j)|` over a nonempty
finite grid `t : Fin N → ℝ` (`0 < N`). -/
noncomputable def discreteChebyshevDev {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (g f : ℝ → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ |g (t j) - f (t j)|)

/-- Definitional unfolding of `discreteChebyshevDev`. -/
theorem discreteChebyshevDev_def {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (g f : ℝ → ℝ) :
    discreteChebyshevDev hN t g f =
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun j ↦ |g (t j) - f (t j)|) := by rfl

/-- `discreteChebyshevDev` is nonnegative. -/
theorem discreteChebyshevDev_nonneg {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (g f : ℝ → ℝ) :
    0 ≤ discreteChebyshevDev hN t g f :=
  (abs_nonneg (g (t ⟨0, hN⟩) - f (t ⟨0, hN⟩))).trans
    (Finset.le_sup' (fun j : Fin N ↦ |g (t j) - f (t j)|) (Finset.mem_univ ⟨0, hN⟩))

/-- Every grid residual `|g (t j) - f (t j)|` is bounded above by `discreteChebyshevDev`. -/
theorem abs_sub_le_discreteChebyshevDev {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (g f : ℝ → ℝ)
    (j : Fin N) : |g (t j) - f (t j)| ≤ discreteChebyshevDev hN t g f :=
  Finset.le_sup' (fun i : Fin N ↦ |g (t i) - f (t i)|) (Finset.mem_univ j)

/-- Least-upper-bound characterization of `discreteChebyshevDev` over all grid indices. -/
@[simp, grind =]
theorem discreteChebyshevDev_le_iff {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (g f : ℝ → ℝ) {b : ℝ} :
    discreteChebyshevDev hN t g f ≤ b ↔ ∀ j : Fin N, |g (t j) - f (t j)| ≤ b :=
  ⟨fun hb j ↦ (abs_sub_le_discreteChebyshevDev hN t g f j).trans hb,
    fun h ↦ Finset.sup'_le ⟨⟨0, hN⟩, Finset.mem_univ _⟩ _ fun j _ ↦ h j⟩

/-- Symmetry of `discreteChebyshevDev` in the two functions `g` and `f`. -/
theorem discreteChebyshevDev_comm {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (g f : ℝ → ℝ) :
    discreteChebyshevDev hN t g f = discreteChebyshevDev hN t f g := by
  simp only [discreteChebyshevDev_def, abs_sub_comm]

/-- When every grid point `t j` belongs to `Set.Icc c d`, the discretised Chebyshev deviation of
functions continuous on `[c, d]` does not exceed their continuous uniform norm on `[c, d]`. -/
theorem discreteChebyshevDev_le_norm {c d : ℝ} {N : ℕ} (hN : 0 < N) {t : Fin N → ℝ}
    (ht : ∀ j : Fin N, t j ∈ Set.Icc c d) {g f : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc c d)) (hf : ContinuousOn f (Set.Icc c d)) :
    discreteChebyshevDev hN t g f ≤
      ‖(⟨(Set.Icc c d).domRestrict g, hg.domRestrict⟩ : C(Set.Icc c d, ℝ)) -
        ⟨(Set.Icc c d).domRestrict f, hf.domRestrict⟩‖ := by
  rw [discreteChebyshevDev_le_iff]
  intro j
  let G : C(Set.Icc c d, ℝ) := ⟨(Set.Icc c d).domRestrict g, hg.domRestrict⟩
  let F : C(Set.Icc c d, ℝ) := ⟨(Set.Icc c d).domRestrict f, hf.domRestrict⟩
  have hpt : |(G - F) ⟨t j, ht j⟩| ≤ ‖G - F‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (G - F) ⟨t j, ht j⟩
  exact hpt

/-- Best discretised Chebyshev approximation error of `f : ℝ → ℝ` on grid `t : Fin N → ℝ` over
free-knot linear splines on `[c, d]` with `m` internal knots (`m + 1` subintervals). -/
noncomputable def bestDiscreteFreeKnotError (c d : ℝ) (m : ℕ) {N : ℕ} (hN : 0 < N)
    (t : Fin N → ℝ) (f : ℝ → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ (coeff θ : Fin (m + 2) → ℝ), IsOrderedKnotVector c d θ ∧
    e = discreteChebyshevDev hN t (FreeKnotSpline.reluExpansion θ coeff) f}

/-- Definitional unfolding of `bestDiscreteFreeKnotError`. -/
theorem bestDiscreteFreeKnotError_def (c d : ℝ) (m : ℕ) {N : ℕ} (hN : 0 < N)
    (t : Fin N → ℝ) (f : ℝ → ℝ) :
    bestDiscreteFreeKnotError c d m hN t f =
      sInf {e : ℝ | ∃ (coeff θ : Fin (m + 2) → ℝ), IsOrderedKnotVector c d θ ∧
        e = discreteChebyshevDev hN t (FreeKnotSpline.reluExpansion θ coeff) f} := by rfl

/-- `bestDiscreteFreeKnotError c d m hN t f` is globally nonnegative. -/
theorem bestDiscreteFreeKnotError_nonneg (c d : ℝ) (m : ℕ) {N : ℕ} (hN : 0 < N)
    (t : Fin N → ℝ) (f : ℝ → ℝ) : 0 ≤ bestDiscreteFreeKnotError c d m hN t f :=
  Real.sInf_nonneg (by rintro _ ⟨_, _, _, rfl⟩; exact discreteChebyshevDev_nonneg _ _ _ _)

/-- Upper bound on `bestDiscreteFreeKnotError` from any feasible knot vector `θ` on `[c, d]` and
coefficient vector `coeff`. -/
theorem bestDiscreteFreeKnotError_le {c d : ℝ} {m : ℕ} {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ)
    (f : ℝ → ℝ) (coeff : Fin (m + 2) → ℝ) {θ : Fin (m + 2) → ℝ} (hθ : IsOrderedKnotVector c d θ) :
    bestDiscreteFreeKnotError c d m hN t f ≤
      discreteChebyshevDev hN t (FreeKnotSpline.reluExpansion θ coeff) f :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact discreteChebyshevDev_nonneg _ _ _ _⟩
    ⟨coeff, θ, hθ, rfl⟩

/-- Greatest-lower-bound characterization of `bestDiscreteFreeKnotError` for `c ≤ d`. -/
theorem le_bestDiscreteFreeKnotError_iff {c d : ℝ} (hcd : c ≤ d) (m : ℕ) {N : ℕ} (hN : 0 < N)
    (t : Fin N → ℝ) (f : ℝ → ℝ) {b : ℝ} :
    b ≤ bestDiscreteFreeKnotError c d m hN t f ↔
      ∀ (coeff θ : Fin (m + 2) → ℝ), IsOrderedKnotVector c d θ →
        b ≤ discreteChebyshevDev hN t (FreeKnotSpline.reluExpansion θ coeff) f := by
  refine ⟨fun hb coeff θ hθ ↦ hb.trans (bestDiscreteFreeKnotError_le hN t f coeff hθ),
    fun h ↦ le_csInf ⟨_, 0, FreeKnotSpline.uniformKnots c d m,
      isOrderedKnotVector_uniformKnots hcd m, rfl⟩ ?_⟩
  rintro _ ⟨coeff, θ, hθ, rfl⟩; exact h coeff θ hθ

/-! ### 2. One-Internal-Knot Linear Splines (`n = 2`, `m = 1`) -/

private noncomputable def mkRealAffine (m b : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun t := m * t + b
  linear := m • LinearMap.id
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]; ring

@[simp]
private lemma mkRealAffine_apply (m b t : ℝ) : mkRealAffine m b t = m * t + b := rfl

private lemma realAffine_eq_point_slope (l : ℝ →ᵃ[ℝ] ℝ) (t x₀ : ℝ) :
    l t = l x₀ + l.linear 1 * (t - x₀) := by
  have ht : t = (t - x₀) +ᵥ x₀ := by simp [vadd_eq_add]
  have hlin : l.linear (t - x₀) = l.linear 1 * (t - x₀) := by
    have hsmul : (t - x₀ : ℝ) = (t - x₀) • (1 : ℝ) := by simp
    conv_lhs => rw [hsmul]
    rw [l.linear.map_smul, smul_eq_mul, mul_comm]
  conv_lhs => rw [ht]
  rw [AffineMap.map_vadd, hlin, vadd_eq_add, add_comm]

private lemma realAffine_eq_of_eq_two {l₁ l₂ : ℝ →ᵃ[ℝ] ℝ} {u v : ℝ} (huv : u < v)
    (hu : l₁ u = l₂ u) (hv : l₁ v = l₂ v) : l₁ = l₂ := by
  have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.ne'
  have h1 := realAffine_eq_point_slope l₁ v u
  have h2 := realAffine_eq_point_slope l₂ v u
  have hslope_mul : (l₁.linear 1 - l₂.linear 1) * (v - u) = 0 := by linarith
  have hslope : l₁.linear 1 = l₂.linear 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hslope_mul).resolve_right hne)
  ext t
  rw [realAffine_eq_point_slope l₁ t u, realAffine_eq_point_slope l₂ t u, hu, hslope]

/-- Linear spline on two subintervals with left external knot `c`, internal knot `θ`, intercept
`a₀`, initial slope `a₁`, and knot slope increment `a₂`:
`t ↦ a₀ + a₁ * relu (t - c) + a₂ * relu (t - θ)`. -/
noncomputable def oneKnotSpline (c a₀ a₁ a₂ θ t : ℝ) : ℝ :=
  a₀ + a₁ * FreeKnotSpline.relu (t - c) + a₂ * FreeKnotSpline.relu (t - θ)

/-- Definitional unfolding of `oneKnotSpline`. -/
theorem oneKnotSpline_def (c a₀ a₁ a₂ θ t : ℝ) :
    oneKnotSpline c a₀ a₁ a₂ θ t =
      a₀ + a₁ * FreeKnotSpline.relu (t - c) + a₂ * FreeKnotSpline.relu (t - θ) := by rfl

/-- Explicit `max`-form evaluation of `oneKnotSpline`. -/
theorem oneKnotSpline_eq_max (c a₀ a₁ a₂ θ t : ℝ) :
    oneKnotSpline c a₀ a₁ a₂ θ t = a₀ + a₁ * max 0 (t - c) + a₂ * max 0 (t - θ) := by
  simp [oneKnotSpline_def]

/-- Global continuity of `oneKnotSpline c a₀ a₁ a₂ θ` on `ℝ`. -/
@[fun_prop]
theorem continuous_oneKnotSpline (c a₀ a₁ a₂ θ : ℝ) : Continuous (oneKnotSpline c a₀ a₁ a₂ θ) := by
  rw [show oneKnotSpline c a₀ a₁ a₂ θ =
      fun t ↦ a₀ + a₁ * FreeKnotSpline.relu (t - c) + a₂ * FreeKnotSpline.relu (t - θ)
    from funext (oneKnotSpline_def c a₀ a₁ a₂ θ)]; fun_prop

/-- Continuous-map restriction of `oneKnotSpline c a₀ a₁ a₂ θ` to `Set.Icc c d`. -/
noncomputable def oneKnotSplineMap (c d a₀ a₁ a₂ θ : ℝ) : C(Set.Icc c d, ℝ) :=
  ⟨fun t ↦ oneKnotSpline c a₀ a₁ a₂ θ t.1,
    (continuous_oneKnotSpline c a₀ a₁ a₂ θ).comp continuous_subtype_val⟩

/-- Definitional unfolding of `oneKnotSplineMap`. -/
theorem oneKnotSplineMap_def (c d a₀ a₁ a₂ θ : ℝ) :
    oneKnotSplineMap c d a₀ a₁ a₂ θ = ⟨fun t ↦ oneKnotSpline c a₀ a₁ a₂ θ t.1,
      (continuous_oneKnotSpline c a₀ a₁ a₂ θ).comp continuous_subtype_val⟩ := by rfl

/-- Pointwise evaluation of `oneKnotSplineMap` on `Set.Icc c d`. -/
@[simp, grind =]
theorem oneKnotSplineMap_apply (c d a₀ a₁ a₂ θ : ℝ) (t : Set.Icc c d) :
    oneKnotSplineMap c d a₀ a₁ a₂ θ t = oneKnotSpline c a₀ a₁ a₂ θ t.1 := by rfl

/-- On the left subinterval `Set.Icc c θ`, `oneKnotSpline c a₀ a₁ a₂ θ t` reduces to
`a₀ + a₁ * (t - c)`. -/
theorem oneKnotSpline_of_mem_left {c a₀ a₁ a₂ θ t : ℝ} (ht : t ∈ Set.Icc c θ) :
    oneKnotSpline c a₀ a₁ a₂ θ t = a₀ + a₁ * (t - c) := by
  rw [oneKnotSpline_def, FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr ht.1),
    FreeKnotSpline.relu_of_nonpos (sub_nonpos.mpr ht.2), mul_zero, add_zero]

/-- On the right subinterval `Set.Icc θ d` (when `c ≤ θ`), `oneKnotSpline c a₀ a₁ a₂ θ t` reduces
to `a₀ + a₁ * (t - c) + a₂ * (t - θ)`. -/
theorem oneKnotSpline_of_mem_right {c d a₀ a₁ a₂ θ t : ℝ} (hcθ : c ≤ θ) (ht : t ∈ Set.Icc θ d) :
    oneKnotSpline c a₀ a₁ a₂ θ t = a₀ + a₁ * (t - c) + a₂ * (t - θ) := by
  rw [oneKnotSpline_def, FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr (hcθ.trans ht.1)),
    FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr ht.1)]

/-- Joined two-piece affine characterization of `oneKnotSpline`: for `θ ∈ Set.Icc c d`, a function
`s : ℝ → ℝ` agrees on `Set.Icc c d` with `oneKnotSpline c a₀ a₁ a₂ θ` for some `(a₀, a₁, a₂)` if
and only if `s` agrees on `[c, θ]` and `[θ, d]` with two affine maps `l₁, l₂ : ℝ →ᵃ[ℝ] ℝ` that
match at `θ`. -/
theorem exists_oneKnotSpline_eqOn_iff_joined_affine {c d θ : ℝ} (hθ : θ ∈ Set.Icc c d)
    (s : ℝ → ℝ) :
    (∃ a₀ a₁ a₂ : ℝ, Set.EqOn s (oneKnotSpline c a₀ a₁ a₂ θ) (Set.Icc c d)) ↔
      ∃ l₁ l₂ : ℝ →ᵃ[ℝ] ℝ,
        l₁ θ = l₂ θ ∧ Set.EqOn s l₁ (Set.Icc c θ) ∧ Set.EqOn s l₂ (Set.Icc θ d) := by
  constructor
  · rintro ⟨a₀, a₁, a₂, hs⟩
    refine ⟨mkRealAffine a₁ (a₀ - a₁ * c), mkRealAffine (a₁ + a₂) (a₀ - a₁ * c - a₂ * θ),
      by simp; ring, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [hs ⟨ht.1, ht.2.trans hθ.2⟩, oneKnotSpline_of_mem_left ht, mkRealAffine_apply]; ring
    · rw [hs ⟨hθ.1.trans ht.1, ht.2⟩, oneKnotSpline_of_mem_right hθ.1 ht, mkRealAffine_apply]; ring
  · rintro ⟨l₁, l₂, hjoin, hs₁, hs₂⟩
    refine ⟨l₁ c, l₁.linear 1, l₂.linear 1 - l₁.linear 1, fun t ht ↦ ?_⟩
    rcases le_total t θ with htθ | hθt
    · rw [hs₁ ⟨ht.1, htθ⟩, oneKnotSpline_of_mem_left ⟨ht.1, htθ⟩,
        realAffine_eq_point_slope l₁ t c]
    · rw [hs₂ ⟨hθt, ht.2⟩, oneKnotSpline_of_mem_right hθ.1 ⟨hθt, ht.2⟩,
        realAffine_eq_point_slope l₂ t θ, ← hjoin, realAffine_eq_point_slope l₁ θ c]; ring

/-- A function `s : ℝ → ℝ` consists of a single affine piece on `[c, d]` if it agrees on
`Set.Icc c d` with a single affine map `l : ℝ →ᵃ[ℝ] ℝ`. -/
def IsSinglePieceOn (c d : ℝ) (s : ℝ → ℝ) : Prop :=
  ∃ l : ℝ →ᵃ[ℝ] ℝ, Set.EqOn s l (Set.Icc c d)

/-- Definitional unfolding of `IsSinglePieceOn`. -/
theorem isSinglePieceOn_def (c d : ℝ) (s : ℝ → ℝ) :
    IsSinglePieceOn c d s = ∃ l : ℝ →ᵃ[ℝ] ℝ, Set.EqOn s l (Set.Icc c d) := by rfl

/-- Characterization of `IsSinglePieceOn` via existence of a single affine map on `Set.Icc c d`. -/
@[simp, grind =]
theorem isSinglePieceOn_iff {c d : ℝ} {s : ℝ → ℝ} :
    IsSinglePieceOn c d s ↔ ∃ l : ℝ →ᵃ[ℝ] ℝ, Set.EqOn s l (Set.Icc c d) := by rfl

/-- When the knot slope increment vanishes (`a₂ = 0`), `oneKnotSpline` consists of a single affine
piece on `[c, d]`. -/
theorem isSinglePieceOn_oneKnotSpline_zero (c d a₀ a₁ θ : ℝ) :
    IsSinglePieceOn c d (oneKnotSpline c a₀ a₁ 0 θ) := by
  refine ⟨mkRealAffine a₁ (a₀ - a₁ * c), fun t ht ↦ ?_⟩
  rw [oneKnotSpline_def, FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr ht.1), zero_mul, add_zero,
    mkRealAffine_apply]; ring

/-- When the knot `θ` lies at or to the left of `c` (`θ ≤ c`), `oneKnotSpline` consists of a single
affine piece on `[c, d]`. -/
theorem isSinglePieceOn_oneKnotSpline_left {c d θ : ℝ} (hθ : θ ≤ c) (a₀ a₁ a₂ : ℝ) :
    IsSinglePieceOn c d (oneKnotSpline c a₀ a₁ a₂ θ) := by
  refine ⟨mkRealAffine (a₁ + a₂) (a₀ - a₁ * c - a₂ * θ), fun t ht ↦ ?_⟩
  rw [oneKnotSpline_def, FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr ht.1),
    FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr (hθ.trans ht.1)), mkRealAffine_apply]; ring

/-- When the knot `θ` lies at or to the right of `d` (`d ≤ θ`), `oneKnotSpline` consists of a
single affine piece on `[c, d]`. -/
theorem isSinglePieceOn_oneKnotSpline_right {c d θ : ℝ} (hθ : d ≤ θ) (a₀ a₁ a₂ : ℝ) :
    IsSinglePieceOn c d (oneKnotSpline c a₀ a₁ a₂ θ) := by
  refine ⟨mkRealAffine a₁ (a₀ - a₁ * c), fun t ht ↦ ?_⟩
  rw [oneKnotSpline_of_mem_left ⟨ht.1, ht.2.trans hθ⟩, mkRealAffine_apply]; ring

/-- A function `s : ℝ → ℝ` consists of two distinct joined affine pieces on `[c, d]` with internal
knot `θ` if `θ ∈ Set.Ioo c d` and there exist distinct affine maps `l₁ ≠ l₂` agreeing at `θ` and
matching `s` on `Set.Icc c θ` and `Set.Icc θ d` respectively. -/
def HasTwoDistinctPiecesOn (c d θ : ℝ) (s : ℝ → ℝ) : Prop :=
  θ ∈ Set.Ioo c d ∧
    ∃ l₁ l₂ : ℝ →ᵃ[ℝ] ℝ,
      l₁ ≠ l₂ ∧ l₁ θ = l₂ θ ∧ Set.EqOn s l₁ (Set.Icc c θ) ∧ Set.EqOn s l₂ (Set.Icc θ d)

/-- Definitional unfolding of `HasTwoDistinctPiecesOn`. -/
theorem hasTwoDistinctPiecesOn_def (c d θ : ℝ) (s : ℝ → ℝ) :
    HasTwoDistinctPiecesOn c d θ s =
      (θ ∈ Set.Ioo c d ∧ ∃ l₁ l₂ : ℝ →ᵃ[ℝ] ℝ,
        l₁ ≠ l₂ ∧ l₁ θ = l₂ θ ∧ Set.EqOn s l₁ (Set.Icc c θ) ∧ Set.EqOn s l₂ (Set.Icc θ d)) := by
  rfl

/-- Characterization of `HasTwoDistinctPiecesOn` via an interior knot and two distinct joined
affine maps. -/
@[simp, grind =]
theorem hasTwoDistinctPiecesOn_iff {c d θ : ℝ} {s : ℝ → ℝ} :
    HasTwoDistinctPiecesOn c d θ s ↔
      θ ∈ Set.Ioo c d ∧ ∃ l₁ l₂ : ℝ →ᵃ[ℝ] ℝ,
        l₁ ≠ l₂ ∧ l₁ θ = l₂ θ ∧ Set.EqOn s l₁ (Set.Icc c θ) ∧ Set.EqOn s l₂ (Set.Icc θ d) := by
  rfl

/-- Mutual exclusivity of `HasTwoDistinctPiecesOn` and `IsSinglePieceOn` on `[c, d]`: a function
with two distinct joined affine pieces at an interior knot `θ ∈ Set.Ioo c d` cannot agree on
`[c, d]` with a single affine map. -/
theorem not_isSinglePieceOn_of_hasTwoDistinctPiecesOn {c d θ : ℝ} {s : ℝ → ℝ}
    (h : HasTwoDistinctPiecesOn c d θ s) : ¬ IsSinglePieceOn c d s := by
  rcases h with ⟨hθ, l₁, l₂, hne, -, hs₁, hs₂⟩
  rintro ⟨l, hl⟩
  have hl₁ : l₁ = l := realAffine_eq_of_eq_two hθ.1
    ((hs₁ ⟨le_rfl, hθ.1.le⟩).symm.trans (hl ⟨le_rfl, hθ.1.le.trans hθ.2.le⟩))
    ((hs₁ ⟨hθ.1.le, le_rfl⟩).symm.trans (hl ⟨hθ.1.le, hθ.2.le⟩))
  have hl₂ : l₂ = l := realAffine_eq_of_eq_two hθ.2
    ((hs₂ ⟨le_rfl, hθ.2.le⟩).symm.trans (hl ⟨hθ.1.le, hθ.2.le⟩))
    ((hs₂ ⟨hθ.2.le, le_rfl⟩).symm.trans (hl ⟨hθ.1.le.trans hθ.2.le, le_rfl⟩))
  exact hne (hl₁.trans hl₂.symm)

/-- For an interior knot `θ ∈ Set.Ioo c d`, `oneKnotSpline c a₀ a₁ a₂ θ` has two distinct affine
pieces on `[c, d]` at `θ` if and only if the knot slope increment `a₂` is nonzero. -/
theorem hasTwoDistinctPiecesOn_oneKnotSpline_iff {c d θ : ℝ} (hθ : θ ∈ Set.Ioo c d)
    (a₀ a₁ a₂ : ℝ) : HasTwoDistinctPiecesOn c d θ (oneKnotSpline c a₀ a₁ a₂ θ) ↔ a₂ ≠ 0 := by
  constructor
  · intro h ha₂; subst ha₂
    exact not_isSinglePieceOn_of_hasTwoDistinctPiecesOn h
      (isSinglePieceOn_oneKnotSpline_zero c d a₀ a₁ θ)
  · intro ha₂
    refine ⟨hθ, mkRealAffine a₁ (a₀ - a₁ * c),
      mkRealAffine (a₁ + a₂) (a₀ - a₁ * c - a₂ * θ), ?_, by simp; ring,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · intro heq
      have hval := AffineMap.congr_fun heq (θ + 1)
      simp only [mkRealAffine_apply] at hval; exact ha₂ (by linarith)
    · rw [oneKnotSpline_of_mem_left ht, mkRealAffine_apply]; ring
    · rw [oneKnotSpline_of_mem_right hθ.1.le ht, mkRealAffine_apply]; ring

private lemma reluExpansion_fin3_eq_oneKnotSpline (c d a₀ a₁ a₂ θ t : ℝ) :
    FreeKnotSpline.reluExpansion ![c, θ, d] ![a₀, a₁, a₂] t = oneKnotSpline c a₀ a₁ a₂ θ t := by
  rw [FreeKnotSpline.reluExpansion_eq_add_sum, Fin.sum_univ_two]
  simp [oneKnotSpline_def, add_assoc]

private lemma isOrderedKnotVector_fin3_pair {c d θ : ℝ} (hθ : θ ∈ Set.Icc c d) :
    IsOrderedKnotVector c d ![c, θ, d] := by
  refine ⟨rfl, rfl, Fin.monotone_iff_le_succ.mpr fun i ↦ ?_⟩
  fin_cases i; exacts [hθ.1, hθ.2]

/-- Best continuous Chebyshev approximation error of `f : C(Set.Icc c d, ℝ)` over one-knot linear
splines `oneKnotSplineMap c d a₀ a₁ a₂ θ` with `θ ∈ Set.Icc c d`. -/
noncomputable def bestOneKnotError (c d : ℝ) (f : C(Set.Icc c d, ℝ)) : ℝ :=
  sInf {e : ℝ | ∃ a₀ a₁ a₂ : ℝ, ∃ θ ∈ Set.Icc c d, e = ‖oneKnotSplineMap c d a₀ a₁ a₂ θ - f‖}

/-- Definitional unfolding of `bestOneKnotError`. -/
theorem bestOneKnotError_def (c d : ℝ) (f : C(Set.Icc c d, ℝ)) :
    bestOneKnotError c d f = sInf {e : ℝ | ∃ a₀ a₁ a₂ : ℝ, ∃ θ ∈ Set.Icc c d,
      e = ‖oneKnotSplineMap c d a₀ a₁ a₂ θ - f‖} := by rfl

/-- `bestOneKnotError c d f` is globally nonnegative. -/
theorem bestOneKnotError_nonneg (c d : ℝ) (f : C(Set.Icc c d, ℝ)) : 0 ≤ bestOneKnotError c d f :=
  Real.sInf_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; exact norm_nonneg _)

/-- Upper bound on `bestOneKnotError c d f` from any feasible knot `θ ∈ Set.Icc c d` and spline
parameters `(a₀, a₁, a₂)`. -/
theorem bestOneKnotError_le {c d : ℝ} (f : C(Set.Icc c d, ℝ)) (a₀ a₁ a₂ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc c d) : bestOneKnotError c d f ≤ ‖oneKnotSplineMap c d a₀ a₁ a₂ θ - f‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, _, _, rfl⟩; exact norm_nonneg _⟩ ⟨a₀, a₁, a₂, θ, hθ, rfl⟩

/-- Greatest-lower-bound characterization of `bestOneKnotError c d f` for `c ≤ d`. -/
theorem le_bestOneKnotError_iff {c d : ℝ} (hcd : c ≤ d) (f : C(Set.Icc c d, ℝ)) {b : ℝ} :
    b ≤ bestOneKnotError c d f ↔
      ∀ (a₀ a₁ a₂ : ℝ), ∀ θ ∈ Set.Icc c d, b ≤ ‖oneKnotSplineMap c d a₀ a₁ a₂ θ - f‖ := by
  refine ⟨fun hb a₀ a₁ a₂ θ hθ ↦ hb.trans (bestOneKnotError_le f a₀ a₁ a₂ hθ),
    fun h ↦ le_csInf ⟨_, 0, 0, 0, c, ⟨le_rfl, hcd⟩, rfl⟩ ?_⟩
  rintro _ ⟨a₀, a₁, a₂, θ, hθ, rfl⟩; exact h a₀ a₁ a₂ θ hθ

/-- Exact agreement of `bestOneKnotError c d f` with the `m = 1` specialization
`bestFreeKnotError c d 1 f`. -/
theorem bestOneKnotError_eq_bestFreeKnotError_one (c d : ℝ) (f : C(Set.Icc c d, ℝ)) :
    bestOneKnotError c d f = bestFreeKnotError c d 1 f := by
  rw [bestOneKnotError_def, bestFreeKnotError_def]
  congr 1; ext e; constructor
  · rintro ⟨a₀, a₁, a₂, θ, hθ, rfl⟩
    refine ⟨![a₀, a₁, a₂], ![c, θ, d], isOrderedKnotVector_fin3_pair hθ, ?_⟩
    congr 2; ext t
    exact (reluExpansion_fin3_eq_oneKnotSpline c d a₀ a₁ a₂ θ t.1).symm
  · rintro ⟨coeff, knots, hknots, rfl⟩
    refine ⟨coeff 0, coeff 1, coeff 2, knots 1, mem_Icc_of_isOrderedKnotVector hknots 1, ?_⟩
    congr 2; ext t
    change FreeKnotSpline.reluExpansion knots coeff t.1 =
      oneKnotSpline c (coeff 0) (coeff 1) (coeff 2) (knots 1) t.1
    rw [FreeKnotSpline.reluExpansion_eq_add_sum, Fin.sum_univ_two]
    simp [oneKnotSpline_def, hknots.1, add_assoc]

/-- Parameters `(a₀, a₁, a₂, θ)` define a best uniform one-knot linear spline approximant to
`f : C(Set.Icc c d, ℝ)` on `[c, d]` if `θ ∈ Set.Icc c d` and the uniform error attains
`bestOneKnotError c d f`. -/
def IsBestOneKnotSpline (c d : ℝ) (f : C(Set.Icc c d, ℝ)) (a₀ a₁ a₂ θ : ℝ) : Prop :=
  θ ∈ Set.Icc c d ∧ ‖oneKnotSplineMap c d a₀ a₁ a₂ θ - f‖ = bestOneKnotError c d f

/-- Definitional unfolding of `IsBestOneKnotSpline`. -/
theorem isBestOneKnotSpline_def (c d : ℝ) (f : C(Set.Icc c d, ℝ)) (a₀ a₁ a₂ θ : ℝ) :
    IsBestOneKnotSpline c d f a₀ a₁ a₂ θ =
      (θ ∈ Set.Icc c d ∧ ‖oneKnotSplineMap c d a₀ a₁ a₂ θ - f‖ = bestOneKnotError c d f) := by rfl

/-- Characterization of `IsBestOneKnotSpline` via knot feasibility and attainment of
`bestOneKnotError`. -/
@[simp, grind =]
theorem isBestOneKnotSpline_iff {c d : ℝ} {f : C(Set.Icc c d, ℝ)} {a₀ a₁ a₂ θ : ℝ} :
    IsBestOneKnotSpline c d f a₀ a₁ a₂ θ ↔
      θ ∈ Set.Icc c d ∧ ‖oneKnotSplineMap c d a₀ a₁ a₂ θ - f‖ = bestOneKnotError c d f := by rfl

/-- Direct universal-minimality characterization of `IsBestOneKnotSpline` over all competing
one-knot splines on `[c, d]`. -/
theorem isBestOneKnotSpline_iff_forall_le {c d : ℝ} {f : C(Set.Icc c d, ℝ)} {a₀ a₁ a₂ θ : ℝ} :
    IsBestOneKnotSpline c d f a₀ a₁ a₂ θ ↔
      θ ∈ Set.Icc c d ∧ ∀ a₀' a₁' a₂' : ℝ, ∀ θ' ∈ Set.Icc c d,
        ‖oneKnotSplineMap c d a₀ a₁ a₂ θ - f‖ ≤ ‖oneKnotSplineMap c d a₀' a₁' a₂' θ' - f‖ :=
  ⟨fun ⟨hθ, heq⟩ ↦ ⟨hθ, fun a₀' a₁' a₂' θ' hθ' ↦
      heq ▸ bestOneKnotError_le (θ := θ') f a₀' a₁' a₂' hθ'⟩,
    fun ⟨hθ, hle⟩ ↦ ⟨hθ, le_antisymm ((le_bestOneKnotError_iff (hθ.1.trans hθ.2) f).mpr hle)
      (bestOneKnotError_le f a₀ a₁ a₂ hθ)⟩⟩

/-- Best discretised Chebyshev approximation error of `f : ℝ → ℝ` on grid `t : Fin N → ℝ` over
one-knot linear splines `oneKnotSpline c a₀ a₁ a₂ θ` with `θ ∈ Set.Icc c d`. -/
noncomputable def bestDiscreteOneKnotError (c d : ℝ) {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ)
    (f : ℝ → ℝ) : ℝ :=
  sInf {e : ℝ | ∃ a₀ a₁ a₂ : ℝ, ∃ θ ∈ Set.Icc c d,
    e = discreteChebyshevDev hN t (oneKnotSpline c a₀ a₁ a₂ θ) f}

/-- Definitional unfolding of `bestDiscreteOneKnotError`. -/
theorem bestDiscreteOneKnotError_def (c d : ℝ) {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (f : ℝ → ℝ) :
    bestDiscreteOneKnotError c d hN t f = sInf {e : ℝ | ∃ a₀ a₁ a₂ : ℝ, ∃ θ ∈ Set.Icc c d,
      e = discreteChebyshevDev hN t (oneKnotSpline c a₀ a₁ a₂ θ) f} := by rfl

/-- `bestDiscreteOneKnotError` is globally nonnegative. -/
theorem bestDiscreteOneKnotError_nonneg (c d : ℝ) {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ)
    (f : ℝ → ℝ) : 0 ≤ bestDiscreteOneKnotError c d hN t f :=
  Real.sInf_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; exact discreteChebyshevDev_nonneg _ _ _ _)

/-- Upper bound on `bestDiscreteOneKnotError` from any feasible knot `θ ∈ Set.Icc c d` and spline
parameters `(a₀, a₁, a₂)`. -/
theorem bestDiscreteOneKnotError_le {c d : ℝ} {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (f : ℝ → ℝ)
    (a₀ a₁ a₂ : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc c d) :
    bestDiscreteOneKnotError c d hN t f ≤
      discreteChebyshevDev hN t (oneKnotSpline c a₀ a₁ a₂ θ) f :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, _, _, rfl⟩; exact discreteChebyshevDev_nonneg _ _ _ _⟩
    ⟨a₀, a₁, a₂, θ, hθ, rfl⟩

/-- Greatest-lower-bound characterization of `bestDiscreteOneKnotError` for `c ≤ d`. -/
theorem le_bestDiscreteOneKnotError_iff {c d : ℝ} (hcd : c ≤ d) {N : ℕ} (hN : 0 < N)
    (t : Fin N → ℝ) (f : ℝ → ℝ) {b : ℝ} :
    b ≤ bestDiscreteOneKnotError c d hN t f ↔
      ∀ (a₀ a₁ a₂ : ℝ), ∀ θ ∈ Set.Icc c d,
        b ≤ discreteChebyshevDev hN t (oneKnotSpline c a₀ a₁ a₂ θ) f := by
  refine ⟨fun hb a₀ a₁ a₂ θ hθ ↦ hb.trans (bestDiscreteOneKnotError_le hN t f a₀ a₁ a₂ hθ),
    fun h ↦ le_csInf ⟨_, 0, 0, 0, c, ⟨le_rfl, hcd⟩, rfl⟩ ?_⟩
  rintro _ ⟨a₀, a₁, a₂, θ, hθ, rfl⟩; exact h a₀ a₁ a₂ θ hθ

/-- Exact agreement of `bestDiscreteOneKnotError c d hN t f` with the `m = 1` specialization
`bestDiscreteFreeKnotError c d 1 hN t f`. -/
theorem bestDiscreteOneKnotError_eq_bestDiscreteFreeKnotError_one (c d : ℝ) {N : ℕ}
    (hN : 0 < N) (t : Fin N → ℝ) (f : ℝ → ℝ) :
    bestDiscreteOneKnotError c d hN t f = bestDiscreteFreeKnotError c d 1 hN t f := by
  rw [bestDiscreteOneKnotError_def, bestDiscreteFreeKnotError_def]
  congr 1; ext e; constructor
  · rintro ⟨a₀, a₁, a₂, θ, hθ, rfl⟩
    refine ⟨![a₀, a₁, a₂], ![c, θ, d], isOrderedKnotVector_fin3_pair hθ, ?_⟩
    congr 1; ext x; exact (reluExpansion_fin3_eq_oneKnotSpline c d a₀ a₁ a₂ θ x).symm
  · rintro ⟨coeff, knots, hknots, rfl⟩
    refine ⟨coeff 0, coeff 1, coeff 2, knots 1, mem_Icc_of_isOrderedKnotVector hknots 1, ?_⟩
    congr 1; ext x
    rw [FreeKnotSpline.reluExpansion_eq_add_sum, Fin.sum_univ_two]
    simp [oneKnotSpline_def, hknots.1, add_assoc]

/-- Parameters `(a₀, a₁, a₂, θ)` define a best discretised one-knot linear spline approximant to
`f : ℝ → ℝ` on grid `t : Fin N → ℝ` over `[c, d]` if `θ ∈ Set.Icc c d` and the grid Chebyshev
deviation attains `bestDiscreteOneKnotError c d hN t f`. -/
def IsBestDiscreteOneKnotSpline (c d : ℝ) {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ) (f : ℝ → ℝ)
    (a₀ a₁ a₂ θ : ℝ) : Prop :=
  θ ∈ Set.Icc c d ∧
    discreteChebyshevDev hN t (oneKnotSpline c a₀ a₁ a₂ θ) f = bestDiscreteOneKnotError c d hN t f

/-- Definitional unfolding of `IsBestDiscreteOneKnotSpline`. -/
theorem isBestDiscreteOneKnotSpline_def (c d : ℝ) {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ)
    (f : ℝ → ℝ) (a₀ a₁ a₂ θ : ℝ) :
    IsBestDiscreteOneKnotSpline c d hN t f a₀ a₁ a₂ θ =
      (θ ∈ Set.Icc c d ∧ discreteChebyshevDev hN t (oneKnotSpline c a₀ a₁ a₂ θ) f =
        bestDiscreteOneKnotError c d hN t f) := by rfl

/-- Characterization of `IsBestDiscreteOneKnotSpline` via knot feasibility and attainment of
`bestDiscreteOneKnotError`. -/
@[simp, grind =]
theorem isBestDiscreteOneKnotSpline_iff {c d : ℝ} {N : ℕ} {hN : 0 < N} {t : Fin N → ℝ}
    {f : ℝ → ℝ} {a₀ a₁ a₂ θ : ℝ} :
    IsBestDiscreteOneKnotSpline c d hN t f a₀ a₁ a₂ θ ↔
      θ ∈ Set.Icc c d ∧ discreteChebyshevDev hN t (oneKnotSpline c a₀ a₁ a₂ θ) f =
        bestDiscreteOneKnotError c d hN t f := by rfl

/-- Universal-minimality characterization of `IsBestDiscreteOneKnotSpline` over all competing
one-knot splines on `[c, d]`. -/
theorem isBestDiscreteOneKnotSpline_iff_forall_le {c d : ℝ} {N : ℕ} {hN : 0 < N} {t : Fin N → ℝ}
    {f : ℝ → ℝ} {a₀ a₁ a₂ θ : ℝ} :
    IsBestDiscreteOneKnotSpline c d hN t f a₀ a₁ a₂ θ ↔
      θ ∈ Set.Icc c d ∧ ∀ a₀' a₁' a₂' : ℝ, ∀ θ' ∈ Set.Icc c d,
        discreteChebyshevDev hN t (oneKnotSpline c a₀ a₁ a₂ θ) f ≤
          discreteChebyshevDev hN t (oneKnotSpline c a₀' a₁' a₂' θ') f :=
  ⟨fun ⟨hθ, heq⟩ ↦ ⟨hθ, fun a₀' a₁' a₂' θ' hθ' ↦
      heq ▸ bestDiscreteOneKnotError_le (θ := θ') hN t f a₀' a₁' a₂' hθ'⟩,
    fun ⟨hθ, hle⟩ ↦ ⟨hθ, le_antisymm
      ((le_bestDiscreteOneKnotError_iff (hθ.1.trans hθ.2) hN t f).mpr hle)
      (bestDiscreteOneKnotError_le hN t f a₀ a₁ a₂ hθ)⟩⟩

/-! ### 3. Chebyshev's Alternation Theorem -/

/-- **Chebyshev's alternation theorem**: on a nondegenerate compact interval `Set.Icc c d`
(`c < d`), a polynomial `p ∈ Polynomial.degreeLE ℝ n` attains `Polynomial.bestUniformError c d n f`
if and only if `p` equioscillates for `f` at `n + 2` strictly increasing points in `[c, d]`. -/
theorem chebyshev_alternation_iff {c d : ℝ} (hab : c < d) (n : ℕ) (f : C(Set.Icc c d, ℝ))
    {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ n) :
    ‖f - p.toContinuousMapOn (Set.Icc c d)‖ = Polynomial.bestUniformError c d n f ↔
      Polynomial.IsEquioscillatingOn c d n f p :=
  Polynomial.bestUniformError_eq_norm_iff_isEquioscillatingOn hab n f hp

/-- **Degree-1 Chebyshev alternation**: on `Set.Icc c d` (`c < d`), an affine polynomial
`p ∈ Polynomial.degreeLE ℝ 1` attains `Polynomial.bestUniformError c d 1 f` if and only if there
exist three strictly increasing alternating extreme points in `[c, d]`. -/
theorem chebyshev_linear_alternation_iff {c d : ℝ} (hab : c < d) (f : C(Set.Icc c d, ℝ))
    {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 1) :
    ‖f - p.toContinuousMapOn (Set.Icc c d)‖ = Polynomial.bestUniformError c d 1 f ↔
      ∃ (x : Fin 3 → ℝ) (hx : ∀ k : Fin 3, x k ∈ Set.Icc c d) (σ : ℝ),
        StrictMono x ∧ (σ = 1 ∨ σ = -1) ∧
          ∀ k : Fin 3,
            f ⟨x k, hx k⟩ - p.eval (x k) =
              σ * (-1) ^ (k : ℕ) * ‖f - p.toContinuousMapOn (Set.Icc c d)‖ := by
  have hp1 : p ∈ Polynomial.degreeLE ℝ ((1 : ℕ) : WithBot ℕ) := by simpa using hp
  rw [chebyshev_alternation_iff hab 1 f hp1, Polynomial.isEquioscillatingOn_iff]
  exact and_iff_right hp1

/-! ### 4. ReLU Networks and Linear Splines -/

/-- Single-neuron ReLU piecewise-affine formula for positive weight `0 < w`:
`relu (w * x + b)` switches from `0` to `w * x + b` at the knot `-b / w`. -/
theorem relu_affine_of_pos {w : ℝ} (hw : 0 < w) (b x : ℝ) :
    FreeKnotSpline.relu (w * x + b) = if -b / w < x then w * x + b else 0 := by
  split_ifs with h
  · have hlt : -b < x * w := (div_lt_iff₀ hw).mp h
    exact FreeKnotSpline.relu_of_nonneg (by linarith)
  · have hle : x * w ≤ -b := (le_div_iff₀ hw).mp (not_lt.mp h)
    exact FreeKnotSpline.relu_of_nonpos (by linarith)

/-- When `0 < w` and the knot `-b / w` lies outside `Set.Ioo c d`, `x ↦ relu (w * x + b)` consists
of a single affine piece on `[c, d]`. -/
theorem isSinglePieceOn_relu_affine_of_pos {c d w b : ℝ} (hw : 0 < w)
    (hnot : -b / w ∉ Set.Ioo c d) :
    IsSinglePieceOn c d (fun x ↦ FreeKnotSpline.relu (w * x + b)) := by
  by_cases hcd : c ≤ d
  · simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
    rcases hnot with hle_c | hge_d
    · refine ⟨mkRealAffine w b, fun x hx ↦ ?_⟩
      dsimp only
      have h1 : -b ≤ c * w := (div_le_iff₀ hw).mp hle_c
      rw [FreeKnotSpline.relu_of_nonneg (by nlinarith [hx.1]), mkRealAffine_apply]
    · refine ⟨AffineMap.const ℝ ℝ 0, fun x hx ↦ ?_⟩
      dsimp only
      have h1 : d * w ≤ -b := (le_div_iff₀ hw).mp hge_d
      rw [FreeKnotSpline.relu_of_nonpos (by nlinarith [hx.2]), AffineMap.coe_const,
        Function.const_apply]
  · exact ⟨AffineMap.const ℝ ℝ 0, by rw [Set.Icc_eq_empty hcd]; exact Set.eqOn_empty _ _⟩

/-- When `0 < w` and the knot `-b / w` lies inside `Set.Ioo c d`, `x ↦ relu (w * x + b)` has two
distinct joined affine pieces on `[c, d]` at `-b / w`. -/
theorem hasTwoDistinctPiecesOn_relu_affine_of_pos {c d w b : ℝ} (hw : 0 < w)
    (hmem : -b / w ∈ Set.Ioo c d) :
    HasTwoDistinctPiecesOn c d (-b / w) (fun x ↦ FreeKnotSpline.relu (w * x + b)) := by
  have hroot : w * (-b / w) + b = 0 := by rw [mul_div_cancel₀ (-b) hw.ne', neg_add_cancel]
  refine ⟨hmem, AffineMap.const ℝ ℝ 0, mkRealAffine w b, ?_, by simp [hroot],
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · intro heq
    have hval := AffineMap.congr_fun heq ((-b / w) + 1)
    simp only [AffineMap.coe_const, Function.const_apply, mkRealAffine_apply] at hval; linarith
  · dsimp only
    have h1 : x * w ≤ -b := (le_div_iff₀ hw).mp hx.2
    rw [FreeKnotSpline.relu_of_nonpos (by linarith), AffineMap.coe_const, Function.const_apply]
  · dsimp only
    have h1 : -b ≤ x * w := (div_le_iff₀ hw).mp hx.1
    rw [FreeKnotSpline.relu_of_nonneg (by linarith), mkRealAffine_apply]

/-- Single-neuron ReLU piecewise-affine formula for negative weight `w < 0`:
`relu (w * x + b)` switches from `w * x + b` to `0` at the knot `-b / w`. -/
theorem relu_affine_of_neg {w : ℝ} (hw : w < 0) (b x : ℝ) :
    FreeKnotSpline.relu (w * x + b) = if x < -b / w then w * x + b else 0 := by
  have hroot : w * (-b / w) + b = 0 := by rw [mul_div_cancel₀ (-b) hw.ne, neg_add_cancel]
  split_ifs with h
  · have hlt : w * (-b / w) < w * x := mul_lt_mul_of_neg_left h hw
    exact FreeKnotSpline.relu_of_nonneg (by linarith)
  · have hle : w * x ≤ w * (-b / w) := mul_le_mul_of_nonpos_left (not_lt.mp h) hw.le
    exact FreeKnotSpline.relu_of_nonpos (by linarith)

/-- When `w < 0` and the knot `-b / w` lies outside `Set.Ioo c d`, `x ↦ relu (w * x + b)` consists
of a single affine piece on `[c, d]`. -/
theorem isSinglePieceOn_relu_affine_of_neg {c d w b : ℝ} (hw : w < 0)
    (hnot : -b / w ∉ Set.Ioo c d) :
    IsSinglePieceOn c d (fun x ↦ FreeKnotSpline.relu (w * x + b)) := by
  have hroot : w * (-b / w) + b = 0 := by rw [mul_div_cancel₀ (-b) hw.ne, neg_add_cancel]
  by_cases hcd : c ≤ d
  · simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
    rcases hnot with hle_c | hge_d
    · refine ⟨AffineMap.const ℝ ℝ 0, fun x hx ↦ ?_⟩
      dsimp only
      have hle : w * x ≤ w * (-b / w) := mul_le_mul_of_nonpos_left (hle_c.trans hx.1) hw.le
      rw [FreeKnotSpline.relu_of_nonpos (by linarith), AffineMap.coe_const, Function.const_apply]
    · refine ⟨mkRealAffine w b, fun x hx ↦ ?_⟩
      dsimp only
      have hge : w * (-b / w) ≤ w * x := mul_le_mul_of_nonpos_left (hx.2.trans hge_d) hw.le
      rw [FreeKnotSpline.relu_of_nonneg (by linarith), mkRealAffine_apply]
  · exact ⟨AffineMap.const ℝ ℝ 0, by rw [Set.Icc_eq_empty hcd]; exact Set.eqOn_empty _ _⟩

/-- When `w < 0` and the knot `-b / w` lies inside `Set.Ioo c d`, `x ↦ relu (w * x + b)` has two
distinct joined affine pieces on `[c, d]` at `-b / w`. -/
theorem hasTwoDistinctPiecesOn_relu_affine_of_neg {c d w b : ℝ} (hw : w < 0)
    (hmem : -b / w ∈ Set.Ioo c d) :
    HasTwoDistinctPiecesOn c d (-b / w) (fun x ↦ FreeKnotSpline.relu (w * x + b)) := by
  have hroot : w * (-b / w) + b = 0 := by rw [mul_div_cancel₀ (-b) hw.ne, neg_add_cancel]
  refine ⟨hmem, mkRealAffine w b, AffineMap.const ℝ ℝ 0, ?_, by simp [hroot],
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · intro heq
    have hval := AffineMap.congr_fun heq ((-b / w) + 1)
    simp only [mkRealAffine_apply, AffineMap.coe_const, Function.const_apply] at hval; linarith
  · dsimp only
    have hge : w * (-b / w) ≤ w * x := mul_le_mul_of_nonpos_left hx.2 hw.le
    rw [FreeKnotSpline.relu_of_nonneg (by linarith), mkRealAffine_apply]
  · dsimp only
    have hle : w * x ≤ w * (-b / w) := mul_le_mul_of_nonpos_left hx.1 hw.le
    rw [FreeKnotSpline.relu_of_nonpos (by linarith), AffineMap.coe_const, Function.const_apply]

/-- Single-neuron ReLU formula for zero weight `w = 0`: `relu (0 * x + b) = max 0 b`. -/
theorem relu_affine_of_zero (b x : ℝ) : FreeKnotSpline.relu (0 * x + b) = max 0 b := by simp

/-- When `w = 0`, `x ↦ relu (0 * x + b)` is constant and therefore consists of a single affine
piece on `[c, d]`. -/
theorem isSinglePieceOn_relu_affine_of_zero (c d b : ℝ) :
    IsSinglePieceOn c d (fun x ↦ FreeKnotSpline.relu (0 * x + b)) :=
  ⟨AffineMap.const ℝ ℝ (max 0 b), fun _ _ ↦ by simp⟩

/-- One-hidden-layer ReLU neural network `x ↦ (∑ j : Fin n, w₂ j * relu (w₁ j * x + b₁ j)) + b₂`
with `n` hidden nodes, input weights `w₁`, hidden biases `b₁`, output weights `w₂`, and output bias
`b₂`. -/
noncomputable def reluHiddenNet {n : ℕ} (w₁ b₁ w₂ : Fin n → ℝ) (b₂ : ℝ) (x : ℝ) : ℝ :=
  (∑ j : Fin n, w₂ j * FreeKnotSpline.relu (w₁ j * x + b₁ j)) + b₂

/-- Definitional unfolding of `reluHiddenNet`. -/
theorem reluHiddenNet_def {n : ℕ} (w₁ b₁ w₂ : Fin n → ℝ) (b₂ : ℝ) (x : ℝ) :
    reluHiddenNet w₁ b₁ w₂ b₂ x =
      (∑ j : Fin n, w₂ j * FreeKnotSpline.relu (w₁ j * x + b₁ j)) + b₂ := by rfl

/-- Global continuity of `reluHiddenNet w₁ b₁ w₂ b₂` on `ℝ`. -/
@[fun_prop]
theorem continuous_reluHiddenNet {n : ℕ} (w₁ b₁ w₂ : Fin n → ℝ) (b₂ : ℝ) :
    Continuous (reluHiddenNet w₁ b₁ w₂ b₂) := by
  rw [show reluHiddenNet w₁ b₁ w₂ b₂ =
      fun x ↦ (∑ j : Fin n, w₂ j * FreeKnotSpline.relu (w₁ j * x + b₁ j)) + b₂
    from funext (reluHiddenNet_def w₁ b₁ w₂ b₂)]; fun_prop

/-- Every `n`-node `reluHiddenNet` belongs to `FreeKnotSpline.rawShallowReLUNetworkSpace n`. -/
theorem reluHiddenNet_mem_rawShallowReLUNetworkSpace {n : ℕ} (w₁ b₁ w₂ : Fin n → ℝ) (b₂ : ℝ) :
    reluHiddenNet w₁ b₁ w₂ b₂ ∈ FreeKnotSpline.rawShallowReLUNetworkSpace n := by
  rw [FreeKnotSpline.mem_rawShallowReLUNetworkSpace_iff]
  refine ⟨b₂, w₂, w₁, fun j ↦ -b₁ j, ?_⟩
  ext x; simp [reluHiddenNet_def, sub_neg_eq_add, add_comm]

/-- For `c < d`, every `n`-node `reluHiddenNet` belongs to the canonical reduced space
`FreeKnotSpline.shallowReLUNetworkSpace n c d` (hence agrees on `[c, d]` with a linear spline on
at most `n` internal knots). -/
theorem reluHiddenNet_mem_shallowReLUNetworkSpace {c d : ℝ} (hab : c < d) {n : ℕ}
    (w₁ b₁ w₂ : Fin n → ℝ) (b₂ : ℝ) :
    reluHiddenNet w₁ b₁ w₂ b₂ ∈ FreeKnotSpline.shallowReLUNetworkSpace n c d :=
  FreeKnotSpline.rawShallowReLUNetworkSpace_subset_shallowReLUNetworkSpace hab
    (reluHiddenNet_mem_rawShallowReLUNetworkSpace w₁ b₁ w₂ b₂)

/-- Finite set of candidate internal knots in `Set.Ioo c d` generated by the `n` hidden ReLU
neurons `x ↦ relu (w₁ j * x + b₁ j)`. -/
noncomputable def reluNetInternalKnots (c d : ℝ) {n : ℕ} (w₁ b₁ : Fin n → ℝ) : Finset ℝ := by
  classical
  exact (Finset.univ.filter
    (fun j : Fin n ↦ w₁ j ≠ 0 ∧ -b₁ j / w₁ j ∈ Set.Ioo c d)).image (fun j ↦ -b₁ j / w₁ j)

/-- Membership characterization for `reluNetInternalKnots c d w₁ b₁`. -/
@[simp, grind =]
theorem mem_reluNetInternalKnots_iff {c d : ℝ} {n : ℕ} {w₁ b₁ : Fin n → ℝ} {x : ℝ} :
    x ∈ reluNetInternalKnots c d w₁ b₁ ↔
      ∃ j : Fin n, (w₁ j ≠ 0 ∧ -b₁ j / w₁ j ∈ Set.Ioo c d) ∧ -b₁ j / w₁ j = x := by
  unfold reluNetInternalKnots; classical simp

/-- Every point of `reluNetInternalKnots c d w₁ b₁` lies strictly inside `Set.Ioo c d`. -/
theorem mem_Ioo_of_mem_reluNetInternalKnots {c d : ℝ} {n : ℕ} {w₁ b₁ : Fin n → ℝ} {x : ℝ}
    (hx : x ∈ reluNetInternalKnots c d w₁ b₁) : x ∈ Set.Ioo c d := by
  obtain ⟨j, ⟨-, hj_mem⟩, rfl⟩ := mem_reluNetInternalKnots_iff.mp hx; exact hj_mem

/-- **Internal-knot cardinality bound**: the number of distinct internal knots in `(c, d)` of an
`n`-node one-hidden-layer ReLU neural network never exceeds the hidden width `n`. -/
theorem card_reluNetInternalKnots_le (c d : ℝ) {n : ℕ} (w₁ b₁ : Fin n → ℝ) :
    (reluNetInternalKnots c d w₁ b₁).card ≤ n := by
  unfold reluNetInternalKnots; classical
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (Fintype.card_fin n).le)

/-- Off its finite internal-knot set `reluNetInternalKnots c d w₁ b₁`, `reluHiddenNet` is
differentiable at every point `x ∈ Set.Ioo c d`. -/
theorem differentiableAt_reluHiddenNet_of_notMem {c d : ℝ} {n : ℕ} (w₁ b₁ w₂ : Fin n → ℝ)
    (b₂ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo c d) (hnot : x ∉ reluNetInternalKnots c d w₁ b₁) :
    DifferentiableAt ℝ (reluHiddenNet w₁ b₁ w₂ b₂) x := by
  have hterm : ∀ j : Fin n,
      DifferentiableAt ℝ (fun y ↦ w₂ j * FreeKnotSpline.relu (w₁ j * y + b₁ j)) x := by
    intro j
    by_cases hw0 : w₁ j = 0
    · simp only [hw0, zero_mul, zero_add]; exact differentiableAt_const _
    · have hval_ne : w₁ j * x + b₁ j ≠ 0 := fun hz ↦ hnot <|
        have hxeq : -b₁ j / w₁ j = x := (div_eq_iff hw0).mpr (by linarith)
        mem_reluNetInternalKnots_iff.mpr ⟨j, ⟨hw0, hxeq ▸ hx⟩, hxeq⟩
      have haff_cont : Continuous (fun y : ℝ ↦ w₁ j * y + b₁ j) := by fun_prop
      rcases lt_or_gt_of_ne hval_ne with hneg | hpos
      · have hev : (fun y : ℝ ↦ w₂ j * FreeKnotSpline.relu (w₁ j * y + b₁ j)) =ᶠ[nhds x]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_lt haff_cont continuous_const).mem_nhds hneg] with y hy
          rw [FreeKnotSpline.relu_of_nonpos (le_of_lt hy), mul_zero]
        exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev
      · have hev : (fun y : ℝ ↦ w₂ j * FreeKnotSpline.relu (w₁ j * y + b₁ j)) =ᶠ[nhds x]
            fun y ↦ w₂ j * (w₁ j * y + b₁ j) := by
          filter_upwards [(isOpen_lt continuous_const haff_cont).mem_nhds hpos] with y hy
          rw [FreeKnotSpline.relu_of_nonneg (le_of_lt hy)]
        have hdiff : DifferentiableAt ℝ (fun y : ℝ ↦ w₂ j * (w₁ j * y + b₁ j)) x := by fun_prop
        exact hdiff.congr_of_eventuallyEq hev
  rw [show reluHiddenNet w₁ b₁ w₂ b₂ =
      fun y ↦ (∑ j : Fin n, w₂ j * FreeKnotSpline.relu (w₁ j * y + b₁ j)) + b₂
    from funext (reluHiddenNet_def w₁ b₁ w₂ b₂)]
  exact (DifferentiableAt.fun_sum fun j _ ↦ hterm j).add (differentiableAt_const b₂)

/-- Every `freeKnotSpline a₀ a θ` on `n` subintervals equals `reluHiddenNet (fun _ ↦ 1) (-θ) a a₀`
globally on `ℝ`. -/
theorem reluHiddenNet_one_neg_eq_freeKnotSpline {n : ℕ} (a₀ : ℝ) (a θ : Fin n → ℝ) (x : ℝ) :
    reluHiddenNet (fun _ ↦ 1) (fun i ↦ -θ i) a a₀ x = freeKnotSpline a₀ a θ x := by
  simp [reluHiddenNet_def, freeKnotSpline_def, sub_eq_add_neg, add_comm]

/-- Global realization of every `n`-subinterval `freeKnotSpline a₀ a θ` as a width-`n`
one-hidden-layer ReLU neural network on `ℝ`. -/
theorem exists_reluHiddenNet_eq_freeKnotSpline {n : ℕ} (a₀ : ℝ) (a θ : Fin n → ℝ) :
    ∃ (w₁ b₁ w₂ : Fin n → ℝ) (b₂ : ℝ),
      reluHiddenNet w₁ b₁ w₂ b₂ = freeKnotSpline a₀ a θ :=
  ⟨fun _ ↦ 1, fun i ↦ -θ i, a, a₀, funext (reluHiddenNet_one_neg_eq_freeKnotSpline a₀ a θ)⟩

/-- Global realization of every one-knot linear spline `oneKnotSpline c a₀ a₁ a₂ θ` as a width-`2`
one-hidden-layer ReLU neural network on `ℝ`. -/
theorem exists_reluHiddenNet_two_eq_oneKnotSpline (c a₀ a₁ a₂ θ : ℝ) :
    ∃ (w₁ b₁ w₂ : Fin 2 → ℝ) (b₂ : ℝ),
      reluHiddenNet w₁ b₁ w₂ b₂ = oneKnotSpline c a₀ a₁ a₂ θ := by
  refine ⟨![1, 1], ![-c, -θ], ![a₁, a₂], a₀, funext fun x ↦ ?_⟩
  simp [reluHiddenNet_def, oneKnotSpline_def, Fin.sum_univ_two, sub_eq_add_neg]; ring

/-- Non-vacuity benchmark on `[-1, 1]`: `t ↦ |t|` is represented with zero uniform error by the
genuinely two-piece one-knot spline `oneKnotSpline (-1) 1 (-1) 2 0` at internal knot `0`. -/
theorem isBestOneKnotSpline_abs_Icc :
    HasTwoDistinctPiecesOn (-1) 1 0 (oneKnotSpline (-1) 1 (-1) 2 0) ∧
      IsBestOneKnotSpline (-1) 1 ⟨fun t ↦ |t.1|, by fun_prop⟩ 1 (-1) 2 0 := by
  let fAbs : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun t ↦ |t.1|, by fun_prop⟩
  have hzero : oneKnotSplineMap (-1) 1 1 (-1) 2 0 - fAbs = 0 := by
    ext t
    simp only [fAbs, ContinuousMap.sub_apply, oneKnotSplineMap_apply, ContinuousMap.coe_mk,
      ContinuousMap.zero_apply, sub_eq_zero]
    rcases le_total t.1 0 with ht0 | ht0
    · rw [oneKnotSpline_of_mem_left ⟨t.2.1, ht0⟩, abs_of_nonpos ht0]; ring
    · rw [oneKnotSpline_of_mem_right (by norm_num : (-1 : ℝ) ≤ 0) ⟨ht0, t.2.2⟩, abs_of_nonneg ht0]
      ring
  have hnorm : ‖oneKnotSplineMap (-1) 1 1 (-1) 2 0 - fAbs‖ = 0 := by rw [hzero, norm_zero]
  have hbest : bestOneKnotError (-1) 1 fAbs = 0 := le_antisymm
    ((bestOneKnotError_le fAbs 1 (-1) 2 (by norm_num)).trans_eq hnorm)
    (bestOneKnotError_nonneg (-1) 1 fAbs)
  exact ⟨(hasTwoDistinctPiecesOn_oneKnotSpline_iff (by norm_num) 1 (-1) 2).mpr (by norm_num),
    isBestOneKnotSpline_iff.mpr ⟨by norm_num, hnorm.trans hbest.symm⟩⟩

end Papers.arxiv_2404_00008
