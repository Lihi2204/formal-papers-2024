module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ana-Maria Acu, Heiner Gonska,
"Overiteration of d-variate tensor product Bernstein operators: a quantitative result",
arXiv:2402.16485 (v1), https://arxiv.org/abs/2402.16485. Original paper copyright (c) 2024
Ana-Maria Acu, Heiner Gonska, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Approximation.HaarSubspace
public import PaperLib.NumericalAnalysis.PeetreKFunctional.SecondModulus

import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Univariate Zhuk Extension, Burkill's Theorem, and Interval Second-Order Moduli

Quantitative smoothing of continuous functions on compact intervals via best uniform affine
approximation (Burkill's theorem) and Zhuk's hat-kernel Steklov averaging (`arXiv:2402.16485v1`,
Subsection 3.1):

- **Interval second-order modulus of smoothness**: `ContinuousMap.intervalSecondModulus` on
  `C(Set.Icc a b, ℝ)` via centered second differences, restriction monotonicity, affine
  invariance, and exact equality with `ContinuousMap.secondModulusOfContinuity` on `unitInterval`.
- **Best uniform affine approximation and Burkill's theorem (1952)**:
  `ContinuousMap.affineSubspace`, `ContinuousMap.bestAffineError`,
  `ContinuousMap.bestAffineMap`, `ContinuousMap.bestAffinePoly`, and
  `ContinuousMap.bestAffineError_le_half_intervalSecondModulus`.
- **Univariate Zhuk extension and smoothing**: `ContinuousMap.zhukLeftPoly`,
  `ContinuousMap.zhukRightPoly`, `ContinuousMap.zhukExt`, `ContinuousMap.zhukSmoothFn`, and
  `ContinuousMap.zhukSmooth`, proving `ContinuousMap.norm_sub_zhukSmooth_le`,
  `ContinuousMap.contDiffOn_one_zhukSmoothFn`, `ContinuousMap.memLp_top_secondDeriv_zhukSmoothFn`,
  `ContinuousMap.eLpNorm_secondDeriv_zhukSmoothFn_toReal_le`, and
  `ContinuousMap.abs_derivWithin_zhukSmoothFn_sub_le_eLpNorm`.

## Main declarations

- `ContinuousMap.restrictSubIcc`, `ContinuousMap.intervalSecondModulus`,
  `ContinuousMap.intervalSecondModulus_unitInterval_eq`,
  `ContinuousMap.secondModulusOfContinuity_eq_sSup_centeredSecondDiff`.
- `ContinuousMap.affineSubspace`, `ContinuousMap.bestAffineError`, `ContinuousMap.bestAffineMap`,
  `ContinuousMap.bestAffinePoly`, `ContinuousMap.bestAffineError_le_half_intervalSecondModulus`.
- `ContinuousMap.zhukLeftPoly`, `ContinuousMap.zhukRightPoly`, `ContinuousMap.zhukExt`,
  `ContinuousMap.zhukSmoothFn`, `ContinuousMap.zhukSmooth`,
  `ContinuousMap.norm_sub_zhukSmooth_le`, `ContinuousMap.contDiffOn_one_zhukSmoothFn`,
  `ContinuousMap.memLp_top_secondDeriv_zhukSmoothFn`,
  `ContinuousMap.eLpNorm_secondDeriv_zhukSmoothFn_toReal_le`,
  `ContinuousMap.abs_derivWithin_zhukSmoothFn_sub_le_eLpNorm`,
  `ContinuousMap.norm_sub_zhukSmooth_unitInterval_le`,
  `ContinuousMap.eLpNorm_secondDeriv_zhukSmoothFn_unitInterval_toReal_le`.

## Source correspondence

- `Acu_Gonska.tex` (`arXiv:2402.16485v1`), Subsection 3.1
  (lines 189–211) and centered second-difference characterization from Subsection 3.2.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Polynomial

namespace Papers.arxiv_2402_16485

open ContinuousMap

private lemma abs_secondDiff_le_four_mul_norm {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (f : C(α, ℝ)) (u v w : α) : |f u - 2 * f v + f w| ≤ 4 * ‖f‖ := by
  have b0 : |f u| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm u
  have b1 : |f v| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm v
  have b2 : |f w| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm w
  have t1 := abs_add_le (f u - 2 * f v) (f w)
  have t2 := abs_sub_le (f u) 0 (2 * f v)
  rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_two] at t2; linarith

/-! ### Restriction between nested compact intervals -/

section RestrictSubIcc

/-- Restriction of `f : C(Set.Icc a b, ℝ)` to a subinterval `Set.Icc c d` with `a ≤ c`, `d ≤ b`. -/
def restrictSubIcc {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (f : C(Set.Icc a b, ℝ)) : C(Set.Icc c d, ℝ) :=
  ⟨fun x ↦ f ⟨x.1, hac.trans x.2.1, x.2.2.trans hdb⟩,
    f.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩

/-- Explicit unfolding of `ContinuousMap.restrictSubIcc`. -/
theorem restrictSubIcc_def {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) (f : C(Set.Icc a b, ℝ)) :
    restrictSubIcc hac hdb f = ⟨fun x ↦ f ⟨x.1, hac.trans x.2.1, x.2.2.trans hdb⟩,
      f.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)⟩ := rfl

@[simp, grind =]
theorem restrictSubIcc_apply {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (f : C(Set.Icc a b, ℝ)) (x : Set.Icc c d) :
    restrictSubIcc hac hdb f x = f ⟨x.1, hac.trans x.2.1, x.2.2.trans hdb⟩ := rfl

end RestrictSubIcc

/-! ### Interval second-order modulus of smoothness and unit-interval bridge -/

section IntervalSecondModulus

/-- Second-order modulus of smoothness $\omega_2(f; h)$ on `C(Set.Icc a b, ℝ)` via centered second
differences. -/
noncomputable def intervalSecondModulus {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (h : ℝ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ (δ x : ℝ) (hx_sub : x - δ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
    (hx_add : x + δ ∈ Set.Icc a b),
    |δ| ≤ h ∧ r = |f ⟨x - δ, hx_sub⟩ - 2 * f ⟨x, hx⟩ + f ⟨x + δ, hx_add⟩|})

/-- Explicit unfolding of `ContinuousMap.intervalSecondModulus`. -/
theorem intervalSecondModulus_def {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (h : ℝ) :
    intervalSecondModulus f h =
      sSup ({0} ∪ {r : ℝ | ∃ (δ x : ℝ) (hx_sub : x - δ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
        (hx_add : x + δ ∈ Set.Icc a b),
        |δ| ≤ h ∧ r = |f ⟨x - δ, hx_sub⟩ - 2 * f ⟨x, hx⟩ + f ⟨x + δ, hx_add⟩|}) := rfl

private lemma compactSpace_Icc_real (a b : ℝ) : CompactSpace (Set.Icc a b) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private lemma bddAbove_intervalSecondModulusSet {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (h : ℝ) :
    BddAbove ({0} ∪ {r : ℝ | ∃ (δ x : ℝ) (hx_sub : x - δ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
      (hx_add : x + δ ∈ Set.Icc a b),
      |δ| ≤ h ∧ r = |f ⟨x - δ, hx_sub⟩ - 2 * f ⟨x, hx⟩ + f ⟨x + δ, hx_add⟩|}) := by
  have : CompactSpace (Set.Icc a b) := compactSpace_Icc_real a b
  refine ⟨4 * ‖f‖, ?_⟩
  rintro r (rfl | ⟨δ, x, hx_sub, hx, hx_add, _, rfl⟩)
  · positivity
  · exact abs_secondDiff_le_four_mul_norm f ⟨x - δ, hx_sub⟩ ⟨x, hx⟩ ⟨x + δ, hx_add⟩

/-- Nonnegativity $0 \le \omega_2(f; h)$ on `Set.Icc a b`. -/
theorem intervalSecondModulus_nonneg {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (h : ℝ) :
    0 ≤ intervalSecondModulus f h :=
  le_csSup (bddAbove_intervalSecondModulusSet f h) (Set.mem_union_left _ (Set.mem_singleton 0))

/-- Global upper bound $\omega_2(f; h) \le 4 \|f\|_{C([a, b])}$. -/
theorem intervalSecondModulus_le_four_mul_norm {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (h : ℝ) :
    intervalSecondModulus f h ≤ 4 * ‖f‖ := by
  have : CompactSpace (Set.Icc a b) := compactSpace_Icc_real a b
  refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨δ, x, hx_sub, hx, hx_add, _, rfl⟩)
  · positivity
  · exact abs_secondDiff_le_four_mul_norm f ⟨x - δ, hx_sub⟩ ⟨x, hx⟩ ⟨x + δ, hx_add⟩

/-- Vanishing $\omega_2(f; h) = 0$ whenever $h \le 0$. -/
@[simp, grind =]
theorem intervalSecondModulus_of_nonpos {a b : ℝ} (f : C(Set.Icc a b, ℝ)) {h : ℝ} (hh : h ≤ 0) :
    intervalSecondModulus f h = 0 := by
  refine le_antisymm ?_ (intervalSecondModulus_nonneg f h)
  rw [intervalSecondModulus_def]; refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨δ, x, hx_sub, hx, hx_add, hδ, rfl⟩)
  · exact le_rfl
  · have hδ0 : δ = 0 := abs_eq_zero.mp (le_antisymm (hδ.trans hh) (abs_nonneg δ))
    subst hδ0
    rw [show (⟨x - 0, hx_sub⟩ : Set.Icc a b) = ⟨x, hx⟩ from Subtype.ext (by ring),
      show (⟨x + 0, hx_add⟩ : Set.Icc a b) = ⟨x, hx⟩ from Subtype.ext (by ring),
      show f ⟨x, hx⟩ - 2 * f ⟨x, hx⟩ + f ⟨x, hx⟩ = 0 by ring, abs_zero]

/-- Monotonicity of `intervalSecondModulus f` in `h`. -/
theorem intervalSecondModulus_mono {a b : ℝ} (f : C(Set.Icc a b, ℝ)) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    intervalSecondModulus f h₁ ≤ intervalSecondModulus f h₂ := by
  rw [intervalSecondModulus_def]; refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨δ, x, hx_sub, hx, hx_add, hδ, rfl⟩)
  · exact intervalSecondModulus_nonneg f h₂
  · exact le_csSup (bddAbove_intervalSecondModulusSet f h₂)
      (Set.mem_union_right _ ⟨δ, x, hx_sub, hx, hx_add, hδ.trans hh, rfl⟩)

/-- Pointwise centered second-difference bound by `intervalSecondModulus f h`. -/
theorem abs_centeredSecondDiff_le_intervalSecondModulus {a b : ℝ} (f : C(Set.Icc a b, ℝ))
    {δ h x : ℝ} (hδ : |δ| ≤ h)
    (hx_sub : x - δ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) (hx_add : x + δ ∈ Set.Icc a b) :
    |f ⟨x - δ, hx_sub⟩ - 2 * f ⟨x, hx⟩ + f ⟨x + δ, hx_add⟩| ≤ intervalSecondModulus f h :=
  le_csSup (bddAbove_intervalSecondModulusSet f h)
    (Set.mem_union_right _ ⟨δ, x, hx_sub, hx, hx_add, hδ, rfl⟩)

/-- Affine invariance of `intervalSecondModulus`. -/
theorem intervalSecondModulus_sub_affine {a b : ℝ} (f : C(Set.Icc a b, ℝ)) (α β h : ℝ) :
    intervalSecondModulus (f - ⟨fun t : Set.Icc a b ↦ α + β * (t : ℝ), by fun_prop⟩) h =
      intervalSecondModulus f h := by
  let L : C(Set.Icc a b, ℝ) := ⟨fun t : Set.Icc a b ↦ α + β * (t : ℝ), by fun_prop⟩
  have hL : ∀ (δ x : ℝ) (hx_sub : x - δ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b)
      (hx_add : x + δ ∈ Set.Icc a b),
      (f - L) ⟨x - δ, hx_sub⟩ - 2 * (f - L) ⟨x, hx⟩ + (f - L) ⟨x + δ, hx_add⟩ =
        f ⟨x - δ, hx_sub⟩ - 2 * f ⟨x, hx⟩ + f ⟨x + δ, hx_add⟩ := fun _ _ _ _ _ ↦ by
    simp only [L, ContinuousMap.sub_apply, ContinuousMap.coe_mk]; ring
  simp only [intervalSecondModulus_def]; congr 2; ext r
  constructor <;> rintro ⟨δ, x, hx_sub, hx, hx_add, hδ, rfl⟩ <;>
    exact ⟨δ, x, hx_sub, hx, hx_add, hδ, by rw [hL]⟩

/-- Restricting `f : C(Set.Icc a b, ℝ)` to `[c, d] ⊆ [a, b]` cannot increase
`intervalSecondModulus`. -/
theorem intervalSecondModulus_restrict_subset {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (f : C(Set.Icc a b, ℝ)) (h : ℝ) :
    intervalSecondModulus (restrictSubIcc hac hdb f) h ≤ intervalSecondModulus f h := by
  rw [intervalSecondModulus_def]; refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨δ, x, hx_sub, hx, hx_add, hδ, rfl⟩)
  · exact intervalSecondModulus_nonneg f h
  · exact abs_centeredSecondDiff_le_intervalSecondModulus f hδ
      ⟨hac.trans hx_sub.1, hx_sub.2.trans hdb⟩ ⟨hac.trans hx.1, hx.2.trans hdb⟩
      ⟨hac.trans hx_add.1, hx_add.2.trans hdb⟩

/-- Exact equality on `unitInterval` between `intervalSecondModulus` and
`secondModulusOfContinuity`. -/
theorem intervalSecondModulus_unitInterval_eq (f : C(unitInterval, ℝ)) (h : ℝ) :
    intervalSecondModulus f h = f.secondModulusOfContinuity h := by
  rcases le_or_gt h 0 with hh | hh
  · rw [intervalSecondModulus_of_nonpos f hh, f.secondModulusOfContinuity_of_nonpos hh]
  · refine le_antisymm ?_ ?_
    · rw [intervalSecondModulus_def]; refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
      rintro r (rfl | ⟨δ, x, hx_sub, hx, hx_add, hδ, rfl⟩)
      · exact f.secondModulusOfContinuity_nonneg h
      · rcases le_or_gt 0 δ with hδ0 | hδ0
        · rw [abs_of_nonneg hδ0] at hδ
          have hb := f.abs_centeredSecondDiff_le_secondModulusOfContinuity hδ0 hδ hx_sub hx hx_add
          rwa [show f ⟨x - δ, hx_sub⟩ - 2 * f ⟨x, hx⟩ + f ⟨x + δ, hx_add⟩ =
            f ⟨x + δ, hx_add⟩ - 2 * f ⟨x, hx⟩ + f ⟨x - δ, hx_sub⟩ by ring]
        · have hneg_le : -δ ≤ h := by rwa [abs_of_neg hδ0] at hδ
          have hx_sub' : x - (-δ) ∈ unitInterval := by convert hx_add using 1; ring
          have hx_add' : x + (-δ) ∈ unitInterval := by rwa [← sub_eq_add_neg]
          have hb := f.abs_centeredSecondDiff_le_secondModulusOfContinuity
            (by linarith) hneg_le hx_sub' hx hx_add'
          have e1 : (⟨x + -δ, hx_add'⟩ : unitInterval) = ⟨x - δ, hx_sub⟩ := Subtype.ext (by ring)
          have e2 : (⟨x - -δ, hx_sub'⟩ : unitInterval) = ⟨x + δ, hx_add⟩ := Subtype.ext (by ring)
          rwa [e1, e2] at hb
    · rw [secondModulusOfContinuity_def]; refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
      rintro r (rfl | ⟨δ, x, hx1, hx2, hδ0, hδ, rfl⟩)
      · exact intervalSecondModulus_nonneg f h
      · have hy_sub : ((x : ℝ) + δ) - δ ∈ unitInterval := by simp [add_sub_cancel_right]
        have hy_add : ((x : ℝ) + δ) + δ ∈ unitInterval := by convert hx2 using 1; ring
        have hb := abs_centeredSecondDiff_le_intervalSecondModulus f
          (by rwa [abs_of_pos hδ0] : |δ| ≤ h) hy_sub hx1 hy_add
        have e1 : (⟨(x : ℝ) + δ - δ, hy_sub⟩ : unitInterval) = x := Subtype.ext (by ring)
        have e2 : (⟨(x : ℝ) + δ + δ, hy_add⟩ : unitInterval) = ⟨(x : ℝ) + 2 * δ, hx2⟩ :=
          Subtype.ext (by ring)
        rw [e1, e2, show f x - 2 * f ⟨(x : ℝ) + δ, hx1⟩ + f ⟨(x : ℝ) + 2 * δ, hx2⟩ =
          f ⟨(x : ℝ) + 2 * δ, hx2⟩ - 2 * f ⟨(x : ℝ) + δ, hx1⟩ + f x by ring] at hb
        exact hb

/-- Centered second-difference supremum characterization of `secondModulusOfContinuity`. -/
theorem secondModulusOfContinuity_eq_sSup_centeredSecondDiff (f : C(unitInterval, ℝ)) (h : ℝ) :
    f.secondModulusOfContinuity h =
      sSup ({0} ∪ {r : ℝ | ∃ (δ x : ℝ) (hx_sub : x - δ ∈ unitInterval)
        (hx : x ∈ unitInterval) (hx_add : x + δ ∈ unitInterval),
        |δ| ≤ h ∧ r = |f ⟨x - δ, hx_sub⟩ - 2 * f ⟨x, hx⟩ + f ⟨x + δ, hx_add⟩|}) :=
  (intervalSecondModulus_unitInterval_eq f h).symm

end IntervalSecondModulus

/-! ### Best uniform affine approximation and Burkill's theorem -/

section BestAffine

/-- Subspace $\Pi_1 \subseteq C([a, b], \mathbb{R})$ of degree-$\le 1$ polynomials. -/
noncomputable def affineSubspace (a b : ℝ) : Submodule ℝ C(Set.Icc a b, ℝ) :=
  (Polynomial.degreeLE ℝ 1).map (Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).toLinearMap

/-- Explicit unfolding of `ContinuousMap.affineSubspace`. -/
theorem affineSubspace_def (a b : ℝ) :
    affineSubspace a b = (Polynomial.degreeLE ℝ 1).map
      (Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).toLinearMap := rfl

@[simp, grind =]
theorem mem_affineSubspace_iff {a b : ℝ} {g : C(Set.Icc a b, ℝ)} :
    g ∈ affineSubspace a b ↔
      ∃ p : ℝ[X], p.degree ≤ 1 ∧ p.toContinuousMapOn (Set.Icc a b) = g := by
  simp [affineSubspace_def, Polynomial.mem_degreeLE]

/-- Best uniform affine approximation error $E_1(f; a, b)$ on `Set.Icc a b`. -/
noncomputable def bestAffineError {a b : ℝ} (f : C(Set.Icc a b, ℝ)) : ℝ :=
  Metric.infDist f (affineSubspace a b)

/-- Explicit unfolding of `ContinuousMap.bestAffineError`. -/
theorem bestAffineError_def {a b : ℝ} (f : C(Set.Icc a b, ℝ)) :
    bestAffineError f = Metric.infDist f (affineSubspace a b) := rfl

/-- Nonnegativity $0 \le E_1(f; a, b)$. -/
theorem bestAffineError_nonneg {a b : ℝ} (f : C(Set.Icc a b, ℝ)) : 0 ≤ bestAffineError f :=
  Metric.infDist_nonneg

/-- Upper bound $E_1(f; a, b) \le \|f - g\|_{C[a, b]}$ for any $g \in \Pi_1$. -/
theorem bestAffineError_le_norm_sub {a b : ℝ} (f : C(Set.Icc a b, ℝ)) {g : C(Set.Icc a b, ℝ)}
    (hg : g ∈ affineSubspace a b) : bestAffineError f ≤ ‖f - g‖ := by
  rw [bestAffineError_def, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hg

/-- Chebyshev uniqueness of `affineSubspace a b` when `a < b`. -/
theorem isChebyshev_affineSubspace {a b : ℝ} (hab : a < b) :
    NormedSpace.IsChebyshev (affineSubspace a b : Set C(Set.Icc a b, ℝ)) :=
  isChebyshev_polynomialDegreeLE hab 1

/-- Unique best uniform affine approximant to `f` in `affineSubspace a b` (`a < b`). -/
noncomputable def bestAffineMap {a b : ℝ} (hab : a < b)
    (f : C(Set.Icc a b, ℝ)) : C(Set.Icc a b, ℝ) :=
  NormedSpace.chebyshevProj (isChebyshev_affineSubspace hab) f

/-- Explicit unfolding of `ContinuousMap.bestAffineMap`. -/
theorem bestAffineMap_def {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) :
    bestAffineMap hab f = NormedSpace.chebyshevProj (isChebyshev_affineSubspace hab) f := rfl

/-- Membership of `bestAffineMap hab f` in `affineSubspace a b`. -/
@[grind .]
theorem bestAffineMap_mem {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) :
    bestAffineMap hab f ∈ affineSubspace a b :=
  NormedSpace.chebyshevProj_mem (isChebyshev_affineSubspace hab) f

/-- The best uniform affine approximant attains `bestAffineError f`. -/
@[simp, grind =]
theorem norm_sub_bestAffineMap_eq {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) :
    ‖f - bestAffineMap hab f‖ = bestAffineError f :=
  NormedSpace.norm_sub_chebyshevProj_eq_infDist (isChebyshev_affineSubspace hab) f

/-- Canonical degree-$\le 1$ polynomial realizing `bestAffineMap hab f` from endpoint values. -/
noncomputable def bestAffinePoly {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) : ℝ[X] :=
  let ga := bestAffineMap hab f ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  let gb := bestAffineMap hab f ⟨b, Set.right_mem_Icc.mpr hab.le⟩
  Polynomial.C ((b * ga - a * gb) / (b - a)) + Polynomial.C ((gb - ga) / (b - a)) * Polynomial.X

/-- Explicit unfolding of `ContinuousMap.bestAffinePoly`. -/
theorem bestAffinePoly_def {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) :
    bestAffinePoly hab f =
      Polynomial.C ((b * bestAffineMap hab f ⟨a, Set.left_mem_Icc.mpr hab.le⟩ -
        a * bestAffineMap hab f ⟨b, Set.right_mem_Icc.mpr hab.le⟩) / (b - a)) +
      Polynomial.C ((bestAffineMap hab f ⟨b, Set.right_mem_Icc.mpr hab.le⟩ -
        bestAffineMap hab f ⟨a, Set.left_mem_Icc.mpr hab.le⟩) / (b - a)) * Polynomial.X := rfl

private lemma degree_C_add_C_mul_X_le (c₀ c₁ : ℝ) :
    (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X).degree ≤ 1 :=
  (Polynomial.degree_add_le _ _).trans
    (max_le (Polynomial.degree_C_le.trans (by decide))
      ((Polynomial.degree_C_mul_X_le _).trans le_rfl))

/-- `bestAffinePoly hab f` has polynomial degree at most $1$. -/
theorem degree_bestAffinePoly_le {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) :
    (bestAffinePoly hab f).degree ≤ 1 := by
  rw [bestAffinePoly_def]; exact degree_C_add_C_mul_X_le _ _

/-- Restricting `bestAffinePoly hab f` to `Set.Icc a b` recovers `bestAffineMap hab f`. -/
@[simp, grind =]
theorem toContinuousMapOn_bestAffinePoly {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) :
    (bestAffinePoly hab f).toContinuousMapOn (Set.Icc a b) = bestAffineMap hab f := by
  obtain ⟨q, hq_deg, hq_eq⟩ := mem_affineSubspace_iff.mp (bestAffineMap_mem hab f)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hqa : bestAffineMap hab f ⟨a, Set.left_mem_Icc.mpr hab.le⟩ = q.coeff 1 * a + q.coeff 0 := by
    rw [← hq_eq, Polynomial.toContinuousMapOn_apply, Polynomial.eq_X_add_C_of_degree_le_one hq_deg]
    simp
  have hqb : bestAffineMap hab f ⟨b, Set.right_mem_Icc.mpr hab.le⟩ =
      q.coeff 1 * b + q.coeff 0 := by
    rw [← hq_eq, Polynomial.toContinuousMapOn_apply, Polynomial.eq_X_add_C_of_degree_le_one hq_deg]
    simp
  suffices bestAffinePoly hab f = q by rw [this, hq_eq]
  rw [bestAffinePoly_def, hqa, hqb]; conv_rhs => rw [Polynomial.eq_X_add_C_of_degree_le_one hq_deg]
  have hc0 : (b * (q.coeff 1 * a + q.coeff 0) - a * (q.coeff 1 * b + q.coeff 0)) / (b - a) =
      q.coeff 0 := by field_simp [hba]; ring
  have hc1 : (q.coeff 1 * b + q.coeff 0 - (q.coeff 1 * a + q.coeff 0)) / (b - a) =
      q.coeff 1 := by field_simp [hba]; ring
  rw [hc0, hc1, add_comm]

/-- Uniform error identity $\|f - P\|_{C[a, b]} = E_1(f; a, b)$ for `P = bestAffinePoly hab f`. -/
theorem norm_sub_bestAffinePoly_eq {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) :
    ‖f - (bestAffinePoly hab f).toContinuousMapOn (Set.Icc a b)‖ = bestAffineError f := by
  rw [toContinuousMapOn_bestAffinePoly, norm_sub_bestAffineMap_eq]

/-- Pointwise centered second differences of `bestAffinePoly hab f` vanish identically. -/
@[simp, grind =]
theorem eval_bestAffinePoly_centeredSecondDiff {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ))
    (x t : ℝ) :
    (bestAffinePoly hab f).eval (x - t) - 2 * (bestAffinePoly hab f).eval x +
      (bestAffinePoly hab f).eval (x + t) = 0 := by
  rw [bestAffinePoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring

private lemma abs_le_intervalSecondModulus_of_endpoints_zero {c d : ℝ} (hcd : c < d)
    (g : C(Set.Icc c d, ℝ))
    (hgc : g ⟨c, Set.left_mem_Icc.mpr hcd.le⟩ = 0)
    (hgd : g ⟨d, Set.right_mem_Icc.mpr hcd.le⟩ = 0) (x : Set.Icc c d) :
    |g x| ≤ intervalSecondModulus g ((d - c) / 2) := by
  have hne : (Set.univ : Set (Set.Icc c d)).Nonempty :=
    ⟨⟨c, Set.left_mem_Icc.mpr hcd.le⟩, Set.mem_univ _⟩
  obtain ⟨x₀, -, hx₀_max⟩ := isCompact_univ.exists_isMaxOn hne
    (continuous_abs.comp g.continuous).continuousOn
  refine (hx₀_max (Set.mem_univ x)).trans ?_
  let δ : ℝ := min ((x₀ : ℝ) - c) (d - (x₀ : ℝ))
  have hδ0 : 0 ≤ δ := le_min (sub_nonneg.mpr x₀.2.1) (sub_nonneg.mpr x₀.2.2)
  have hδ_le : |δ| ≤ (d - c) / 2 := by
    rw [abs_of_nonneg hδ0]
    linarith [min_le_left ((x₀ : ℝ) - c) (d - (x₀ : ℝ)),
      min_le_right ((x₀ : ℝ) - c) (d - (x₀ : ℝ))]
  have hx_sub : (x₀ : ℝ) - δ ∈ Set.Icc c d :=
    ⟨by linarith [min_le_left ((x₀ : ℝ) - c) (d - (x₀ : ℝ))], by linarith [x₀.2.2]⟩
  have hx_add : (x₀ : ℝ) + δ ∈ Set.Icc c d :=
    ⟨by linarith [x₀.2.1], by linarith [min_le_right ((x₀ : ℝ) - c) (d - (x₀ : ℝ))]⟩
  have hdiff := abs_centeredSecondDiff_le_intervalSecondModulus g hδ_le hx_sub x₀.2 hx_add
  have h2gx : |2 * g x₀| = 2 * |g x₀| := by rw [abs_mul, abs_two]
  rcases le_total ((x₀ : ℝ) - c) (d - (x₀ : ℝ)) with hcase | hcase
  · have hδ_eq : δ = (x₀ : ℝ) - c := min_eq_left hcase
    have esub : (⟨(x₀ : ℝ) - δ, hx_sub⟩ : Set.Icc c d) = ⟨c, Set.left_mem_Icc.mpr hcd.le⟩ :=
      Subtype.ext (by linarith)
    rw [esub, hgc, zero_sub] at hdiff
    have hadd_le : |g ⟨(x₀ : ℝ) + δ, hx_add⟩| ≤ |g x₀| := hx₀_max (Set.mem_univ _)
    have htri := abs_add_le (-2 * g x₀ + g ⟨(x₀ : ℝ) + δ, hx_add⟩) (-g ⟨(x₀ : ℝ) + δ, hx_add⟩)
    rw [show -2 * g x₀ + g ⟨(x₀ : ℝ) + δ, hx_add⟩ + -g ⟨(x₀ : ℝ) + δ, hx_add⟩ = -(2 * g x₀) by
      ring, abs_neg, h2gx, abs_neg] at htri
    have hdiff' : |-2 * g x₀ + g ⟨(x₀ : ℝ) + δ, hx_add⟩| ≤
        intervalSecondModulus g ((d - c) / 2) := by simpa [neg_mul] using hdiff
    change |g x₀| ≤ _; linarith
  · have hδ_eq : δ = d - (x₀ : ℝ) := min_eq_right hcase
    have eadd : (⟨(x₀ : ℝ) + δ, hx_add⟩ : Set.Icc c d) = ⟨d, Set.right_mem_Icc.mpr hcd.le⟩ :=
      Subtype.ext (by linarith)
    rw [eadd, hgd, add_zero] at hdiff
    have hsub_le : |g ⟨(x₀ : ℝ) - δ, hx_sub⟩| ≤ |g x₀| := hx₀_max (Set.mem_univ _)
    have htri := abs_add_le (g ⟨(x₀ : ℝ) - δ, hx_sub⟩ - 2 * g x₀) (-g ⟨(x₀ : ℝ) - δ, hx_sub⟩)
    rw [show g ⟨(x₀ : ℝ) - δ, hx_sub⟩ - 2 * g x₀ + -g ⟨(x₀ : ℝ) - δ, hx_sub⟩ = -(2 * g x₀) by
      ring, abs_neg, h2gx, abs_neg] at htri
    change |g x₀| ≤ _; linarith

private lemma burkill_three_point_slope {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ))
    {x₁ x₂ x₃ : ℝ} (hx₁ : a ≤ x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (hx₃ : x₃ ≤ b) :
    (x₂ - x₁) * (x₃ - x₂) *
      |(f (Set.projIcc a b hab.le x₃) - f (Set.projIcc a b hab.le x₂)) / (x₃ - x₂) -
        (f (Set.projIcc a b hab.le x₂) - f (Set.projIcc a b hab.le x₁)) / (x₂ - x₁)| ≤
      intervalSecondModulus f ((b - a) / 2) * (x₃ - x₁) := by
  have h13 : x₁ < x₃ := h12.trans h23
  let r : C(Set.Icc x₁ x₃, ℝ) := restrictSubIcc hx₁ hx₃ f
  let f₁ := r ⟨x₁, Set.left_mem_Icc.mpr h13.le⟩; let f₃ := r ⟨x₃, Set.right_mem_Icc.mpr h13.le⟩
  let β := (f₃ - f₁) / (x₃ - x₁); let α := f₁ - β * x₁
  let L : C(Set.Icc x₁ x₃, ℝ) := ⟨fun t : Set.Icc x₁ x₃ ↦ α + β * (t : ℝ), by fun_prop⟩
  have hg₁ : (r - L) ⟨x₁, Set.left_mem_Icc.mpr h13.le⟩ = 0 := by
    simp only [L, α, ContinuousMap.sub_apply, ContinuousMap.coe_mk]; ring
  have hg₃ : (r - L) ⟨x₃, Set.right_mem_Icc.mpr h13.le⟩ = 0 := by
    simp only [L, α, β, ContinuousMap.sub_apply, ContinuousMap.coe_mk]
    field_simp [sub_ne_zero.mpr h13.ne']; ring
  have hmod : intervalSecondModulus (r - L) ((x₃ - x₁) / 2) ≤
      intervalSecondModulus f ((b - a) / 2) := by
    rw [intervalSecondModulus_sub_affine]
    exact (intervalSecondModulus_restrict_subset hx₁ hx₃ f _).trans
      (intervalSecondModulus_mono f (by linarith))
  have hb := (abs_le_intervalSecondModulus_of_endpoints_zero h13 (r - L) hg₁ hg₃
    ⟨x₂, h12.le, h23.le⟩).trans hmod
  have hid : (x₂ - x₁) * (x₃ - x₂) *
      ((r ⟨x₃, Set.right_mem_Icc.mpr h13.le⟩ - r ⟨x₂, h12.le, h23.le⟩) / (x₃ - x₂) -
        (r ⟨x₂, h12.le, h23.le⟩ - r ⟨x₁, Set.left_mem_Icc.mpr h13.le⟩) / (x₂ - x₁)) =
      -(x₃ - x₁) * ((r - L) ⟨x₂, h12.le, h23.le⟩) := by
    simp only [L, α, β, f₁, f₃, ContinuousMap.sub_apply, ContinuousMap.coe_mk]
    field_simp [(sub_ne_zero.mpr h12.ne'), (sub_ne_zero.mpr h23.ne'),
      (sub_ne_zero.mpr h13.ne')]; ring
  have hmul : |(x₃ - x₁) * ((r - L) ⟨x₂, h12.le, h23.le⟩)| ≤
      intervalSecondModulus f ((b - a) / 2) * (x₃ - x₁) := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr h13), mul_comm]
    exact mul_le_mul_of_nonneg_right hb (sub_pos.mpr h13).le
  have hlhs : (x₂ - x₁) * (x₃ - x₂) *
      |(r ⟨x₃, Set.right_mem_Icc.mpr h13.le⟩ - r ⟨x₂, h12.le, h23.le⟩) / (x₃ - x₂) -
        (r ⟨x₂, h12.le, h23.le⟩ - r ⟨x₁, Set.left_mem_Icc.mpr h13.le⟩) / (x₂ - x₁)| =
      |(x₃ - x₁) * ((r - L) ⟨x₂, h12.le, h23.le⟩)| := by
    rw [← abs_of_pos (mul_pos (sub_pos.mpr h12) (sub_pos.mpr h23)), ← abs_mul, hid,
      neg_mul, abs_neg]
  rw [Set.projIcc_of_mem hab.le ⟨hx₁, h13.le.trans hx₃⟩,
    Set.projIcc_of_mem hab.le ⟨hx₁.trans h12.le, h23.le.trans hx₃⟩,
    Set.projIcc_of_mem hab.le ⟨hx₁.trans h13.le, hx₃⟩]
  exact hlhs.trans_le hmul

private lemma burkill_endpoint_slope {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ))
    {A u v B : ℝ} (hA : a ≤ A) (hAu : A ≤ u) (huv : u < v) (hvB : v ≤ B) (hB : B ≤ b)
    (hend : u = A ∨ v = B) :
    |(f (Set.projIcc a b hab.le v) - f (Set.projIcc a b hab.le u)) / (v - u) -
      (f (Set.projIcc a b hab.le B) - f (Set.projIcc a b hab.le A)) / (B - A)| ≤
      intervalSecondModulus f ((b - a) / 2) / (v - u) := by
  set ω := intervalSecondModulus f ((b - a) / 2)
  let g : ℝ → ℝ := fun t ↦ f (Set.projIcc a b hab.le t)
  have hω : 0 ≤ ω := intervalSecondModulus_nonneg f _
  have hd : 0 < v - u := sub_pos.mpr huv
  have hD : 0 < B - A := sub_pos.mpr ((hAu.trans_lt huv).trans_le hvB)
  rcases hend with rfl | rfl
  · rcases eq_or_lt_of_le hvB with rfl | hvB_lt
    · simp only [sub_self, abs_zero]; positivity
    · have h3 := burkill_three_point_slope hab f hA huv hvB_lt hB
      have hid : (B - u) * ((g v - g u) / (v - u) - (g B - g u) / (B - u)) =
          (B - v) * ((g v - g u) / (v - u) - (g B - g v) / (B - v)) := by
        field_simp [hd.ne', (sub_pos.mpr hvB_lt).ne', hD.ne']; ring
      have hmul : (v - u) * (B - u) * |(g v - g u) / (v - u) - (g B - g u) / (B - u)| ≤
          ω * (B - u) := by
        calc (v - u) * (B - u) * |(g v - g u) / (v - u) - (g B - g u) / (B - u)|
          _ = (v - u) * |(B - u) * ((g v - g u) / (v - u) - (g B - g u) / (B - u))| := by
              rw [mul_assoc, abs_mul, abs_of_pos hD]
          _ = (v - u) * (B - v) * |(g B - g v) / (B - v) - (g v - g u) / (v - u)| := by
              rw [hid, abs_mul, abs_of_pos (sub_pos.mpr hvB_lt), abs_sub_comm, mul_assoc]
          _ ≤ ω * (B - u) := h3
      rw [le_div_iff₀ hd]; exact le_of_mul_le_mul_right (by linarith) hD
  · rcases eq_or_lt_of_le hAu with rfl | hAu_lt
    · simp only [sub_self, abs_zero]; positivity
    · have h3 := burkill_three_point_slope hab f hA hAu_lt huv hB
      have hid : (v - A) * ((g v - g u) / (v - u) - (g v - g A) / (v - A)) =
          (u - A) * ((g v - g u) / (v - u) - (g u - g A) / (u - A)) := by
        field_simp [(sub_pos.mpr hAu_lt).ne', hd.ne', hD.ne']; ring
      have hmul : (v - u) * (v - A) * |(g v - g u) / (v - u) - (g v - g A) / (v - A)| ≤
          ω * (v - A) := by
        calc (v - u) * (v - A) * |(g v - g u) / (v - u) - (g v - g A) / (v - A)|
          _ = (v - u) * |(v - A) * ((g v - g u) / (v - u) - (g v - g A) / (v - A))| := by
              rw [mul_assoc, abs_mul, abs_of_pos hD]
          _ = (u - A) * (v - u) * |(g v - g u) / (v - u) - (g u - g A) / (u - A)| := by
              rw [hid, abs_mul, abs_of_pos (sub_pos.mpr hAu_lt)]; ring
          _ ≤ ω * (v - A) := h3
      rw [le_div_iff₀ hd]; exact le_of_mul_le_mul_right (by linarith) hD

private lemma burkill_subinterval_slope {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ))
    {A u v B : ℝ} (hA : a ≤ A) (hAu : A ≤ u) (huv : u < v) (hvB : v ≤ B) (hB : B ≤ b) :
    |(f (Set.projIcc a b hab.le v) - f (Set.projIcc a b hab.le u)) / (v - u) -
      (f (Set.projIcc a b hab.le B) - f (Set.projIcc a b hab.le A)) / (B - A)| ≤
      intervalSecondModulus f ((b - a) / 2) / (v - u) +
        intervalSecondModulus f ((b - a) / 2) / (B - A) := by
  set ω := intervalSecondModulus f ((b - a) / 2)
  let g : ℝ → ℝ := fun t ↦ f (Set.projIcc a b hab.le t)
  have hω : 0 ≤ ω := intervalSecondModulus_nonneg f _
  have hd₂ : 0 < v - u := sub_pos.mpr huv
  have hD : 0 < B - A := sub_pos.mpr ((hAu.trans_lt huv).trans_le hvB)
  rcases eq_or_lt_of_le hAu with rfl | hAu_lt
  · exact (burkill_endpoint_slope hab f hA le_rfl huv hvB hB (Or.inl rfl)).trans
      (le_add_of_nonneg_right (by positivity))
  · rcases eq_or_lt_of_le hvB with rfl | hvB_lt
    · exact (burkill_endpoint_slope hab f hA hAu_lt.le huv le_rfl hB (Or.inr rfl)).trans
        (le_add_of_nonneg_right (by positivity))
    · have h_left := burkill_three_point_slope hab f hA hAu_lt huv (hvB_lt.le.trans hB)
      have h_right := burkill_three_point_slope hab f (hA.trans hAu_lt.le) huv hvB_lt hB
      let s₁ := (g u - g A) / (u - A); let s₂ := (g v - g u) / (v - u)
      let s₃ := (g B - g v) / (B - v); let sAB := (g B - g A) / (B - A)
      have hid : (B - A) * (s₂ - sAB) = (u - A) * (s₂ - s₁) + (B - v) * (s₂ - s₃) := by
        dsimp [s₁, s₂, s₃, sAB]
        field_simp [(sub_pos.mpr hAu_lt).ne', hd₂.ne', (sub_pos.mpr hvB_lt).ne', hD.ne']; ring
      have hprod : (v - u) * (B - A) * |s₂ - sAB| ≤ ω * ((B - A) + (v - u)) := by
        have htri := abs_add_le ((u - A) * (s₂ - s₁)) ((B - v) * (s₂ - s₃))
        rw [← hid, abs_mul, abs_of_pos hD, abs_mul, abs_of_pos (sub_pos.mpr hAu_lt),
          abs_mul, abs_of_pos (sub_pos.mpr hvB_lt), abs_sub_comm s₂ s₃] at htri
        linarith [mul_le_mul_of_nonneg_left htri hd₂.le, add_le_add h_left h_right]
      rw [div_add_div _ _ hd₂.ne' hD.ne', le_div_iff₀ (mul_pos hd₂ hD)]; linarith

private lemma burkill_interval_sep {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ))
    {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc a b) (hv₁ : v₁ ∈ Set.Icc a b) (h1 : u₁ < v₁)
    (hu₂ : u₂ ∈ Set.Icc a b) (hv₂ : v₂ ∈ Set.Icc a b) (h2 : u₂ < v₂) :
    (f ⟨v₁, hv₁⟩ - f ⟨u₁, hu₁⟩ - intervalSecondModulus f ((b - a) / 2)) / (v₁ - u₁) ≤
      (f ⟨v₂, hv₂⟩ - f ⟨u₂, hu₂⟩ + intervalSecondModulus f ((b - a) / 2)) / (v₂ - u₂) := by
  set ω := intervalSecondModulus f ((b - a) / 2)
  let g : ℝ → ℝ := fun t ↦ f (Set.projIcc a b hab.le t)
  rw [show f ⟨u₁, hu₁⟩ = g u₁ by simp [g, Set.projIcc_of_mem hab.le hu₁],
    show f ⟨v₁, hv₁⟩ = g v₁ by simp [g, Set.projIcc_of_mem hab.le hv₁],
    show f ⟨u₂, hu₂⟩ = g u₂ by simp [g, Set.projIcc_of_mem hab.le hu₂],
    show f ⟨v₂, hv₂⟩ = g v₂ by simp [g, Set.projIcc_of_mem hab.le hv₂], sub_div, add_div]
  let A := min u₁ u₂; let B := max v₁ v₂
  have hA : a ≤ A := le_min hu₁.1 hu₂.1; have hB : B ≤ b := max_le hv₁.2 hv₂.2
  rcases min_choice u₁ u₂ with huA | huA <;> rcases max_choice v₁ v₂ with hvB | hvB
  · have hb2 := burkill_subinterval_slope hab f hA (min_le_right u₁ u₂) h2 (le_max_right v₁ v₂) hB
    have hdiff : (g B - g A) / (B - A) - (g v₂ - g u₂) / (v₂ - u₂) ≤
        ω / (v₂ - u₂) + ω / (B - A) := (le_abs_self _).trans (by rwa [abs_sub_comm])
    have hsAB : (g B - g A) / (B - A) = (g v₁ - g u₁) / (v₁ - u₁) := by dsimp [A, B]; rw [huA, hvB]
    have hBA : B - A = v₁ - u₁ := by dsimp [A, B]; rw [huA, hvB]
    rw [hsAB, hBA] at hdiff; linarith
  · have hb1 := burkill_endpoint_slope hab f hA (min_le_left u₁ u₂) h1
      (le_max_left v₁ v₂) hB (Or.inl huA.symm)
    have hb2 := burkill_endpoint_slope hab f hA (min_le_right u₁ u₂) h2
      (le_max_right v₁ v₂) hB (Or.inr hvB.symm)
    linarith [(le_abs_self _).trans hb1,
      (le_abs_self _).trans (by rwa [abs_sub_comm] at hb2 :
        |(g B - g A) / (B - A) - (g v₂ - g u₂) / (v₂ - u₂)| ≤ ω / (v₂ - u₂))]
  · have hb1 := burkill_endpoint_slope hab f hA (min_le_left u₁ u₂) h1
      (le_max_left v₁ v₂) hB (Or.inr hvB.symm)
    have hb2 := burkill_endpoint_slope hab f hA (min_le_right u₁ u₂) h2
      (le_max_right v₁ v₂) hB (Or.inl huA.symm)
    linarith [(le_abs_self _).trans hb1,
      (le_abs_self _).trans (by rwa [abs_sub_comm] at hb2 :
        |(g B - g A) / (B - A) - (g v₂ - g u₂) / (v₂ - u₂)| ≤ ω / (v₂ - u₂))]
  · have hb1 := burkill_subinterval_slope hab f hA (min_le_left u₁ u₂) h1 (le_max_left v₁ v₂) hB
    have hdiff : (g v₁ - g u₁) / (v₁ - u₁) - (g B - g A) / (B - A) ≤
        ω / (v₁ - u₁) + ω / (B - A) := (le_abs_self _).trans hb1
    have hsAB : (g B - g A) / (B - A) = (g v₂ - g u₂) / (v₂ - u₂) := by dsimp [A, B]; rw [huA, hvB]
    have hBA : B - A = v₂ - u₂ := by dsimp [A, B]; rw [huA, hvB]
    rw [hsAB, hBA] at hdiff; linarith

/-- **Burkill's theorem (1952)**: for every $a < b$ and $f \in C([a, b], \mathbb{R})$,
$$E_1(f; a, b) \le \frac{1}{2}\,\omega_2\!\left(f; \frac{b - a}{2}\right).$$ -/
theorem bestAffineError_le_half_intervalSecondModulus {a b : ℝ} (hab : a < b)
    (f : C(Set.Icc a b, ℝ)) :
    bestAffineError f ≤ (1 / 2) * intervalSecondModulus f ((b - a) / 2) := by
  set ω := intervalSecondModulus f ((b - a) / 2)
  have hω : 0 ≤ ω := intervalSecondModulus_nonneg f _
  let T : Set ℝ := {r : ℝ | ∃ (u v : ℝ) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b),
    u < v ∧ r = (f ⟨v, hv⟩ - f ⟨u, hu⟩ - ω) / (v - u)}
  have hT_ne : T.Nonempty := ⟨_, a, b, Set.left_mem_Icc.mpr hab.le,
    Set.right_mem_Icc.mpr hab.le, hab, rfl⟩
  have hT_bdd : BddAbove T := ⟨(f ⟨b, Set.right_mem_Icc.mpr hab.le⟩ -
      f ⟨a, Set.left_mem_Icc.mpr hab.le⟩ + ω) / (b - a), fun r ⟨u, v, hu, hv, huv, hr⟩ ↦ hr ▸
    burkill_interval_sep hab f hu hv huv
      (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab⟩
  let β : ℝ := sSup T
  have hβ_bounds : ∀ {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b), u < v →
      |(f ⟨v, hv⟩ - β * v) - (f ⟨u, hu⟩ - β * u)| ≤ ω := fun {u v} hu hv huv ↦ by
    have hd : 0 < v - u := sub_pos.mpr huv
    have hlow := (div_le_iff₀ hd).mp (le_csSup hT_bdd ⟨u, v, hu, hv, huv, rfl⟩)
    have hhigh := (le_div_iff₀ hd).mp <| csSup_le hT_ne fun r ⟨u₁, v₁, hu₁, hv₁, h1, hr⟩ ↦
      hr ▸ burkill_interval_sep hab f hu₁ hv₁ h1 hu hv huv
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let q : C(Set.Icc a b, ℝ) := f - ⟨fun x : Set.Icc a b ↦ β * (x : ℝ), by fun_prop⟩
  have hosc : ∀ x y : Set.Icc a b, q x - q y ≤ ω := fun x y ↦ by
    rcases lt_trichotomy (x : ℝ) (y : ℝ) with hxy | hxy | hxy
    · have hb := (abs_le.mp (hβ_bounds x.2 y.2 hxy)).1
      simp only [q, ContinuousMap.sub_apply, ContinuousMap.coe_mk]; linarith
    · rw [Subtype.ext hxy, sub_self]; exact hω
    · have hb := (abs_le.mp (hβ_bounds y.2 x.2 hxy)).2
      simp only [q, ContinuousMap.sub_apply, ContinuousMap.coe_mk]; linarith
  have hne_univ : (Set.univ : Set (Set.Icc a b)).Nonempty :=
    ⟨⟨a, Set.left_mem_Icc.mpr hab.le⟩, Set.mem_univ _⟩
  obtain ⟨xmax, -, hmax⟩ := isCompact_univ.exists_isMaxOn hne_univ q.continuous.continuousOn
  obtain ⟨xmin, -, hmin⟩ := isCompact_univ.exists_isMinOn hne_univ q.continuous.continuousOn
  let α : ℝ := (q xmax + q xmin) / 2
  let P : ℝ[X] := Polynomial.C α + Polynomial.C β * Polynomial.X
  refine (bestAffineError_le_norm_sub f
    (mem_affineSubspace_iff.mpr ⟨P, degree_C_add_C_mul_X_le _ _, rfl⟩)).trans ?_
  rw [ContinuousMap.norm_le _ (by positivity)]; intro x
  have hqx_le : q x ≤ q xmax := hmax (Set.mem_univ x)
  have hqx_ge : q xmin ≤ q x := hmin (Set.mem_univ x)
  have hspan : q xmax - q xmin ≤ ω := hosc xmax xmin
  have heval : (f - P.toContinuousMapOn (Set.Icc a b)) x = q x - α := by simp [P, q]; ring
  rw [heval, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩

end BestAffine

/-! ### Univariate Zhuk extension and Zhuk's smoothing lemma -/

section UnivariateZhuk

/-- Left boundary best uniform affine polynomial $P_-$ on $[a, a + 2h]$. -/
noncomputable def zhukLeftPoly {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) : ℝ[X] :=
  bestAffinePoly (by linarith : a < a + 2 * h)
    (restrictSubIcc le_rfl (by linarith : a + 2 * h ≤ b) f)

/-- Explicit unfolding of `ContinuousMap.zhukLeftPoly`. -/
theorem zhukLeftPoly_def {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) :
    zhukLeftPoly hh0 hhb f = bestAffinePoly (by linarith : a < a + 2 * h)
      (restrictSubIcc le_rfl (by linarith : a + 2 * h ≤ b) f) := rfl

/-- Right boundary best uniform affine polynomial $P_+$ on $[b - 2h, b]$. -/
noncomputable def zhukRightPoly {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) : ℝ[X] :=
  bestAffinePoly (by linarith : b - 2 * h < b)
    (restrictSubIcc (by linarith : a ≤ b - 2 * h) le_rfl f)

/-- Explicit unfolding of `ContinuousMap.zhukRightPoly`. -/
theorem zhukRightPoly_def {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) :
    zhukRightPoly hh0 hhb f = bestAffinePoly (by linarith : b - 2 * h < b)
      (restrictSubIcc (by linarith : a ≤ b - 2 * h) le_rfl f) := rfl

/-- `zhukLeftPoly hh0 hhb f` has degree at most $1$. -/
theorem degree_zhukLeftPoly_le {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) : (zhukLeftPoly hh0 hhb f).degree ≤ 1 := degree_bestAffinePoly_le _ _

/-- `zhukRightPoly hh0 hhb f` has degree at most $1$. -/
theorem degree_zhukRightPoly_le {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) : (zhukRightPoly hh0 hhb f).degree ≤ 1 := degree_bestAffinePoly_le _ _

/-- Uniform error identity $\|f - P_-\|_{C[a, a + 2h]} = E_1(f; a, a + 2h)$. -/
theorem norm_restrictSubIcc_sub_zhukLeftPoly_eq {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) :
    ‖restrictSubIcc le_rfl (by linarith : a + 2 * h ≤ b) f -
        (zhukLeftPoly hh0 hhb f).toContinuousMapOn (Set.Icc a (a + 2 * h))‖ =
      bestAffineError (restrictSubIcc le_rfl (by linarith : a + 2 * h ≤ b) f) :=
  norm_sub_bestAffinePoly_eq _ _

/-- Uniform error identity $\|f - P_+\|_{C[b - 2h, b]} = E_1(f; b - 2h, b)$. -/
theorem norm_restrictSubIcc_sub_zhukRightPoly_eq {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) :
    ‖restrictSubIcc (by linarith : a ≤ b - 2 * h) le_rfl f -
        (zhukRightPoly hh0 hhb f).toContinuousMapOn (Set.Icc (b - 2 * h) b)‖ =
      bestAffineError (restrictSubIcc (by linarith : a ≤ b - 2 * h) le_rfl f) :=
  norm_sub_bestAffinePoly_eq _ _

/-- Uniform bound $\|f - P_-\|_{C[a, a + 2h]} \le \frac{1}{2}\,\omega_2(f; h)$. -/
theorem norm_restrictSubIcc_sub_zhukLeftPoly_le {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) :
    ‖restrictSubIcc le_rfl (by linarith : a + 2 * h ≤ b) f -
        (zhukLeftPoly hh0 hhb f).toContinuousMapOn (Set.Icc a (a + 2 * h))‖ ≤
      (1 / 2) * intervalSecondModulus f h := by
  rw [norm_restrictSubIcc_sub_zhukLeftPoly_eq]
  refine (bestAffineError_le_half_intervalSecondModulus (by linarith) _).trans ?_
  rw [show (a + 2 * h - a) / 2 = h by ring]
  exact mul_le_mul_of_nonneg_left (intervalSecondModulus_restrict_subset _ _ f h) (by norm_num)

/-- Uniform bound $\|f - P_+\|_{C[b - 2h, b]} \le \frac{1}{2}\,\omega_2(f; h)$. -/
theorem norm_restrictSubIcc_sub_zhukRightPoly_le {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) :
    ‖restrictSubIcc (by linarith : a ≤ b - 2 * h) le_rfl f -
        (zhukRightPoly hh0 hhb f).toContinuousMapOn (Set.Icc (b - 2 * h) b)‖ ≤
      (1 / 2) * intervalSecondModulus f h := by
  rw [norm_restrictSubIcc_sub_zhukRightPoly_eq]
  refine (bestAffineError_le_half_intervalSecondModulus (by linarith) _).trans ?_
  rw [show (b - (b - 2 * h)) / 2 = h by ring]
  exact mul_le_mul_of_nonneg_left (intervalSecondModulus_restrict_subset _ _ f h) (by norm_num)

/-- Zhuk's piecewise extension $f_h : \mathbb{R} \to \mathbb{R}$ ($P_-$ left, $f$ on $[a, b]$,
$P_+$ right). -/
noncomputable def zhukExt {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (x : ℝ) : ℝ :=
  if hx1 : x < a then (zhukLeftPoly hh0 hhb f).eval x
  else if hx2 : x ≤ b then f ⟨x, not_lt.mp hx1, hx2⟩
  else (zhukRightPoly hh0 hhb f).eval x

/-- Explicit unfolding of `ContinuousMap.zhukExt`. -/
theorem zhukExt_def {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (x : ℝ) :
    zhukExt hh0 hhb f x =
      if hx1 : x < a then (zhukLeftPoly hh0 hhb f).eval x
      else if hx2 : x ≤ b then f ⟨x, not_lt.mp hx1, hx2⟩
      else (zhukRightPoly hh0 hhb f).eval x := rfl

@[simp, grind =]
theorem zhukExt_of_lt_left {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) {x : ℝ} (hx : x < a) :
    zhukExt hh0 hhb f x = (zhukLeftPoly hh0 hhb f).eval x := by simp [zhukExt_def, hx]

@[simp, grind =]
theorem zhukExt_of_mem_Icc {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    zhukExt hh0 hhb f x = f ⟨x, hx⟩ := by simp [zhukExt_def, not_lt.mpr hx.1, hx.2]

@[simp, grind =]
theorem zhukExt_of_right_lt {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) {x : ℝ} (hx : b < x) :
    zhukExt hh0 hhb f x = (zhukRightPoly hh0 hhb f).eval x := by
  have hab : a < b := by linarith
  simp [zhukExt_def, not_lt.mpr (hab.trans hx).le, not_le.mpr hx]

private lemma abs_sub_zhukPoly_eval_le {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) :
    (∀ {u : ℝ} (hu : u ∈ Set.Icc a (a + 2 * h)),
      |f ⟨u, hu.1, hu.2.trans (by linarith)⟩ - (zhukLeftPoly hh0 hhb f).eval u| ≤
        (1 / 2) * intervalSecondModulus f h) ∧
    (∀ {u : ℝ} (hu : u ∈ Set.Icc (b - 2 * h) b),
      |f ⟨u, (by linarith : a ≤ b - 2 * h).trans hu.1, hu.2⟩ - (zhukRightPoly hh0 hhb f).eval u| ≤
        (1 / 2) * intervalSecondModulus f h) := by
  refine ⟨fun {u} hu ↦ ?_, fun {u} hu ↦ ?_⟩
  · let d := restrictSubIcc le_rfl (by linarith : a + 2 * h ≤ b) f -
      (zhukLeftPoly hh0 hhb f).toContinuousMapOn (Set.Icc a (a + 2 * h))
    have hpt : |d ⟨u, hu⟩| ≤ ‖d‖ := by
      simpa [Real.norm_eq_abs] using d.norm_coe_le_norm ⟨u, hu⟩
    simpa [d] using hpt.trans (norm_restrictSubIcc_sub_zhukLeftPoly_le hh0 hhb f)
  · let d := restrictSubIcc (by linarith : a ≤ b - 2 * h) le_rfl f -
      (zhukRightPoly hh0 hhb f).toContinuousMapOn (Set.Icc (b - 2 * h) b)
    have hpt : |d ⟨u, hu⟩| ≤ ‖d‖ := by
      simpa [Real.norm_eq_abs] using d.norm_coe_le_norm ⟨u, hu⟩
    simpa [d] using hpt.trans (norm_restrictSubIcc_sub_zhukRightPoly_le hh0 hhb f)

/-- Uniform centered second-difference bound for `zhukExt`: for $x \in [a, b]$ and $t \in [0, h]$,
$|f_h(x - t) - 2 f_h(x) + f_h(x + t)| \le \frac{3}{2}\,\omega_2(f; h)$. -/
theorem abs_zhukExt_centeredSecondDiff_le {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) {x t : ℝ} (hx : x ∈ Set.Icc a b) (ht : t ∈ Set.Icc 0 h) :
    |zhukExt hh0 hhb f (x - t) - 2 * zhukExt hh0 hhb f x + zhukExt hh0 hhb f (x + t)| ≤
      (3 / 2) * intervalSecondModulus f h := by
  have hω : 0 ≤ intervalSecondModulus f h := intervalSecondModulus_nonneg f h
  rw [zhukExt_of_mem_Icc hh0 hhb f hx]
  by_cases hleft : x - t < a
  · have hxt_mem : x + t ∈ Set.Icc a b := ⟨by linarith [hx.1, ht.1], by linarith [ht.2]⟩
    rw [zhukExt_of_lt_left hh0 hhb f hleft, zhukExt_of_mem_Icc hh0 hhb f hxt_mem]
    have hb_x := (abs_sub_zhukPoly_eval_le hh0 hhb f).1 ⟨hx.1, by linarith [ht.2]⟩
    have hb_xt := (abs_sub_zhukPoly_eval_le hh0 hhb f).1
      (show x + t ∈ Set.Icc a (a + 2 * h) from ⟨by linarith [hx.1, ht.1], by linarith [ht.2]⟩)
    have hvan : (zhukLeftPoly hh0 hhb f).eval (x - t) - 2 * (zhukLeftPoly hh0 hhb f).eval x +
        (zhukLeftPoly hh0 hhb f).eval (x + t) = 0 := by
      rw [zhukLeftPoly_def]; exact eval_bestAffinePoly_centeredSecondDiff _ _ x t
    set ex := f ⟨x, hx⟩ - (zhukLeftPoly hh0 hhb f).eval x
    set ext := f ⟨x + t, hxt_mem⟩ - (zhukLeftPoly hh0 hhb f).eval (x + t)
    rw [show (zhukLeftPoly hh0 hhb f).eval (x - t) - 2 * f ⟨x, hx⟩ + f ⟨x + t, hxt_mem⟩ =
      ext - 2 * ex by dsimp [ex, ext]; linarith]
    have htri := abs_sub_le ext 0 (2 * ex)
    rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_two] at htri; linarith
  · by_cases hright : b < x + t
    · have hxt_mem : x - t ∈ Set.Icc a b := ⟨not_lt.mp hleft, by linarith [hx.2, ht.1]⟩
      rw [zhukExt_of_mem_Icc hh0 hhb f hxt_mem, zhukExt_of_right_lt hh0 hhb f hright]
      have hb_x := (abs_sub_zhukPoly_eval_le hh0 hhb f).2 ⟨by linarith [ht.2], hx.2⟩
      have hb_xt := (abs_sub_zhukPoly_eval_le hh0 hhb f).2
        (show x - t ∈ Set.Icc (b - 2 * h) b from ⟨by linarith [ht.2], by linarith [hx.2, ht.1]⟩)
      have hvan : (zhukRightPoly hh0 hhb f).eval (x - t) - 2 * (zhukRightPoly hh0 hhb f).eval x +
          (zhukRightPoly hh0 hhb f).eval (x + t) = 0 := by
        rw [zhukRightPoly_def]; exact eval_bestAffinePoly_centeredSecondDiff _ _ x t
      set ex := f ⟨x, hx⟩ - (zhukRightPoly hh0 hhb f).eval x
      set ext := f ⟨x - t, hxt_mem⟩ - (zhukRightPoly hh0 hhb f).eval (x - t)
      rw [show f ⟨x - t, hxt_mem⟩ - 2 * f ⟨x, hx⟩ + (zhukRightPoly hh0 hhb f).eval (x + t) =
        ext - 2 * ex by dsimp [ex, ext]; linarith]
      have htri := abs_sub_le ext 0 (2 * ex)
      rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_two] at htri; linarith
    · have hsub_mem : x - t ∈ Set.Icc a b := ⟨not_lt.mp hleft, by linarith [hx.2, ht.1]⟩
      have hadd_mem : x + t ∈ Set.Icc a b := ⟨by linarith [hx.1, ht.1], not_lt.mp hright⟩
      rw [zhukExt_of_mem_Icc hh0 hhb f hsub_mem, zhukExt_of_mem_Icc hh0 hhb f hadd_mem]
      have ht_le : |t| ≤ h := by rw [abs_of_nonneg ht.1]; exact ht.2
      exact (abs_centeredSecondDiff_le_intervalSecondModulus f ht_le hsub_mem hx hadd_mem).trans
        (by linarith)

private noncomputable def zhukExtRight {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (x : ℝ) : ℝ :=
  if hx1 : x < a then (zhukLeftPoly hh0 hhb f).eval x
  else if hx2 : x < b then f ⟨x, not_lt.mp hx1, hx2.le⟩
  else (zhukRightPoly hh0 hhb f).eval x

private noncomputable def zhukMajorant {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (x : ℝ) : ℝ :=
  max |(zhukLeftPoly hh0 hhb f).eval x|
    (max |f (Set.projIcc a b (by linarith) x)| |(zhukRightPoly hh0 hhb f).eval x|)

private lemma continuous_zhukMajorant {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) : Continuous (zhukMajorant hh0 hhb f) := by
  unfold zhukMajorant
  have hcL := Polynomial.continuous (zhukLeftPoly hh0 hhb f)
  have hcM := f.continuous.comp (continuous_projIcc (h := (by linarith : a ≤ b)))
  have hcR := Polynomial.continuous (zhukRightPoly hh0 hhb f)
  fun_prop

private lemma measurable_zhukExt {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) : Measurable (zhukExt hh0 hhb f) := by
  have hab : a ≤ b := by linarith
  have heq : zhukExt hh0 hhb f = (Set.Iio a).piecewise (fun x ↦ (zhukLeftPoly hh0 hhb f).eval x)
      ((Set.Iic b).piecewise (fun x ↦ f (Set.projIcc a b hab x))
        (fun x ↦ (zhukRightPoly hh0 hhb f).eval x)) := by
    ext x; by_cases hx1 : x < a
    · simp [hx1, Set.piecewise, Set.mem_Iio.mpr hx1]
    · by_cases hx2 : x ≤ b
      · simp [zhukExt_def, hx1, hx2, Set.piecewise, Set.mem_Iio, Set.mem_Iic,
          Set.projIcc_of_mem hab (⟨not_lt.mp hx1, hx2⟩ : x ∈ Set.Icc a b)]
      · simp [zhukExt_def, hx1, hx2, Set.piecewise, Set.mem_Iio, Set.mem_Iic]
  rw [heq]
  exact Measurable.piecewise measurableSet_Iio (Polynomial.continuous _).measurable
    (Measurable.piecewise measurableSet_Iic (f.continuous.comp continuous_projIcc).measurable
      (Polynomial.continuous _).measurable)

private lemma measurable_zhukExtRight {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) : Measurable (zhukExtRight hh0 hhb f) := by
  have hab : a ≤ b := by linarith
  have heq : zhukExtRight hh0 hhb f =
      (Set.Iio a).piecewise (fun x ↦ (zhukLeftPoly hh0 hhb f).eval x)
        ((Set.Iio b).piecewise (fun x ↦ f (Set.projIcc a b hab x))
          (fun x ↦ (zhukRightPoly hh0 hhb f).eval x)) := by
    ext x; by_cases hx1 : x < a
    · simp [zhukExtRight, hx1, Set.piecewise, Set.mem_Iio.mpr hx1]
    · by_cases hx2 : x < b
      · simp [zhukExtRight, hx1, hx2, Set.piecewise, Set.mem_Iio,
          Set.projIcc_of_mem hab (⟨not_lt.mp hx1, hx2.le⟩ : x ∈ Set.Icc a b)]
      · simp [zhukExtRight, hx1, hx2, Set.piecewise, Set.mem_Iio]
  rw [heq]
  exact Measurable.piecewise measurableSet_Iio (Polynomial.continuous _).measurable
    (Measurable.piecewise measurableSet_Iio (f.continuous.comp continuous_projIcc).measurable
      (Polynomial.continuous _).measurable)

private lemma norm_zhukExt_le_majorant {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (x : ℝ) : ‖zhukExt hh0 hhb f x‖ ≤ zhukMajorant hh0 hhb f x := by
  have hab : a ≤ b := by linarith
  rw [Real.norm_eq_abs]; by_cases hx1 : x < a
  · rw [zhukExt_of_lt_left hh0 hhb f hx1]; exact le_max_left _ _
  · by_cases hx2 : x ≤ b
    · have hmem : x ∈ Set.Icc a b := ⟨not_lt.mp hx1, hx2⟩
      rw [zhukExt_of_mem_Icc hh0 hhb f hmem,
        show f ⟨x, hmem⟩ = f (Set.projIcc a b hab x) by rw [Set.projIcc_of_mem hab hmem]]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [zhukExt_of_right_lt hh0 hhb f (not_le.mp hx2)]
      exact (le_max_right _ _).trans (le_max_right _ _)

private lemma norm_zhukExtRight_le_majorant {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (x : ℝ) : ‖zhukExtRight hh0 hhb f x‖ ≤ zhukMajorant hh0 hhb f x := by
  have hab : a ≤ b := by linarith
  rw [Real.norm_eq_abs]; by_cases hx1 : x < a
  · simp only [zhukExtRight, hx1, ↓reduceDIte]; exact le_max_left _ _
  · by_cases hx2 : x < b
    · have hmem : x ∈ Set.Icc a b := ⟨not_lt.mp hx1, hx2.le⟩
      simp only [zhukExtRight, hx1, hx2, ↓reduceDIte]
      rw [show f ⟨x, hmem⟩ = f (Set.projIcc a b hab x) by rw [Set.projIcc_of_mem hab hmem]]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · simp only [zhukExtRight, hx1, hx2, ↓reduceDIte]
      exact (le_max_right _ _).trans (le_max_right _ _)

private lemma intervalIntegrable_zhukExt {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (u v : ℝ) : IntervalIntegrable (zhukExt hh0 hhb f) volume u v :=
  ((continuous_zhukMajorant hh0 hhb f).intervalIntegrable u v).mono_fun'
    (measurable_zhukExt hh0 hhb f).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ norm_zhukExt_le_majorant hh0 hhb f x)

private lemma intervalIntegrable_zhukExtRight {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (u v : ℝ) : IntervalIntegrable (zhukExtRight hh0 hhb f) volume u v :=
  ((continuous_zhukMajorant hh0 hhb f).intervalIntegrable u v).mono_fun'
    (measurable_zhukExtRight hh0 hhb f).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ norm_zhukExtRight_le_majorant hh0 hhb f x)

private lemma zhukExt_eq_zhukExtRight_of_ne {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) {x : ℝ} (hxb : x ≠ b) :
    zhukExt hh0 hhb f x = zhukExtRight hh0 hhb f x := by
  by_cases hx1 : x < a
  · simp [zhukExtRight, hx1]
  · by_cases hx2 : x ≤ b
    · simp [zhukExt_def, zhukExtRight, hx1, hx2, lt_of_le_of_ne hx2 hxb]
    · simp [zhukExt_def, zhukExtRight, hx1, hx2, show ¬ x < b from fun hlt ↦ hx2 hlt.le]

private lemma zhukExt_ae_eq_zhukExtRight {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) : zhukExt hh0 hhb f =ᵐ[volume] zhukExtRight hh0 hhb f := by
  filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := b))] with x hx
  exact zhukExt_eq_zhukExtRight_of_ne hh0 hhb f (Set.mem_compl_singleton_iff.mp hx)

private lemma continuousWithinAt_zhukExtRight_Ioi {a b h : ℝ} (hh0 : 0 < h)
    (hhb : h ≤ (b - a) / 2) (f : C(Set.Icc a b, ℝ)) (u : ℝ) :
    ContinuousWithinAt (zhukExtRight hh0 hhb f) (Set.Ioi u) u := by
  have hab : a ≤ b := by linarith
  by_cases hu1 : u < a
  · refine (Polynomial.continuous
      (zhukLeftPoly hh0 hhb f)).continuousAt.continuousWithinAt.congr_of_eventuallyEq
      ?_ (by simp [zhukExtRight, hu1])
    filter_upwards [Ioo_mem_nhdsGT hu1] with x hx; simp [zhukExtRight, hx.2]
  · by_cases hu2 : u < b
    · have hc : Continuous (fun x : ℝ ↦ f (Set.projIcc a b hab x)) :=
        f.continuous.comp (continuous_projIcc (h := hab))
      refine hc.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
        (by simp [zhukExtRight, hu1, hu2,
          Set.projIcc_of_mem hab (⟨not_lt.mp hu1, hu2.le⟩ : u ∈ Set.Icc a b)])
      filter_upwards [Ioo_mem_nhdsGT hu2] with x hx
      have hx1 : ¬ x < a := not_lt.mpr ((not_lt.mp hu1).trans hx.1.le)
      simp [zhukExtRight, hx1, hx.2,
        Set.projIcc_of_mem hab (⟨not_lt.mp hx1, hx.2.le⟩ : x ∈ Set.Icc a b)]
    · refine (Polynomial.continuous
        (zhukRightPoly hh0 hhb f)).continuousAt.continuousWithinAt.congr_of_eventuallyEq
        ?_ (by simp [zhukExtRight, hu1, hu2])
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx_gt : u < x := hx
      simp [zhukExtRight, not_lt.mpr ((not_lt.mp hu1).trans hx_gt.le),
        not_lt.mpr ((not_lt.mp hu2).trans hx_gt.le)]

private lemma continuousAt_zhukExt_of_ne {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) {u : ℝ} (hua : u ≠ a) (hub : u ≠ b) :
    ContinuousAt (zhukExt hh0 hhb f) u := by
  have hab : a ≤ b := by linarith
  rcases lt_or_gt_of_ne hua with hu_lt_a | ha_lt_u
  · refine (Polynomial.continuous (zhukLeftPoly hh0 hhb f)).continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds hu_lt_a] with x hx; exact (zhukExt_of_lt_left hh0 hhb f hx).symm
  · rcases lt_or_gt_of_ne hub with hu_lt_b | hb_lt_u
    · refine (f.continuous.comp (continuous_projIcc (h := hab))).continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds ha_lt_u hu_lt_b] with x hx
      have hmem : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
      change f (Set.projIcc a b hab x) = zhukExt hh0 hhb f x
      rw [zhukExt_of_mem_Icc hh0 hhb f hmem, Set.projIcc_of_mem hab hmem]
    · refine (Polynomial.continuous (zhukRightPoly hh0 hhb f)).continuousAt.congr ?_
      filter_upwards [Ioi_mem_nhds hb_lt_u] with x hx
      exact (zhukExt_of_right_lt hh0 hhb f hx).symm

private noncomputable def zhukPrim1 {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, zhukExt hh0 hhb f s

private lemma continuous_zhukPrim1 {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) : Continuous (zhukPrim1 hh0 hhb f) := by
  rw [continuous_iff_continuousAt]; intro u
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := u - 1) (b := u + 1)).bddAbove_image
    (continuous_zhukMajorant hh0 hhb f).continuousOn
  let C := max K 0 + 1; have hC_pos : 0 < C := by positivity
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC_pos), fun v hv ↦ ?_⟩
  rw [Real.dist_eq] at hv ⊢
  have hv_lt1 : |v - u| < 1 := hv.trans_le (min_le_left _ _)
  have hv_ltC : |v - u| < ε / C := hv.trans_le (min_le_right _ _)
  have hdiff : zhukPrim1 hh0 hhb f v - zhukPrim1 hh0 hhb f u =
      ∫ s in u..v, zhukExt hh0 hhb f s := by
    dsimp [zhukPrim1]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_zhukExt hh0 hhb f 0 u) (intervalIntegrable_zhukExt hh0 hhb f u v)]
  rw [hdiff]
  have hbound : ∀ s ∈ Set.uIoc u v, ‖zhukExt hh0 hhb f s‖ ≤ C := fun s hs ↦ by
    have hs_mem : s ∈ Set.Icc (u - 1) (u + 1) := by
      rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hs) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [(abs_lt.mp hv_lt1).1], by linarith [(abs_lt.mp hv_lt1).2]⟩
    exact (norm_zhukExt_le_majorant hh0 hhb f s).trans
      (by dsimp [C]; linarith [hK ⟨s, hs_mem, rfl⟩, le_max_left K 0])
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at hint
  calc |∫ s in u..v, zhukExt hh0 hhb f s| ≤ C * |v - u| := hint
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hv_ltC hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

private lemma hasDerivWithinAt_zhukPrim1_Ioi {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (u : ℝ) :
    HasDerivWithinAt (zhukPrim1 hh0 hhb f) (zhukExtRight hh0 hhb f u) (Set.Ioi u) u := by
  have heq : zhukPrim1 hh0 hhb f = fun v ↦ ∫ s in (0 : ℝ)..v, zhukExtRight hh0 hhb f s := funext
    fun v ↦ intervalIntegral.integral_congr_ae
      ((zhukExt_ae_eq_zhukExtRight hh0 hhb f).mono fun _ hx _ ↦ hx)
  rw [heq]
  exact (intervalIntegral.integral_hasDerivWithinAt_right
    (intervalIntegrable_zhukExtRight hh0 hhb f 0 u)
    (measurable_zhukExtRight hh0 hhb f).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousWithinAt_zhukExtRight_Ioi hh0 hhb f u)).mono Set.Ioi_subset_Ici_self

private lemma hasDerivAt_zhukPrim1_of_ne {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) {u : ℝ} (hua : u ≠ a) (hub : u ≠ b) :
    HasDerivAt (zhukPrim1 hh0 hhb f) (zhukExt hh0 hhb f u) u :=
  (intervalIntegral.integral_hasStrictDerivAt_right
    (intervalIntegrable_zhukExt hh0 hhb f 0 u)
    (measurable_zhukExt hh0 hhb f).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_zhukExt_of_ne hh0 hhb f hua hub)).hasDerivAt

private noncomputable def zhukPrim2 {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (v : ℝ) : ℝ := ∫ u in (0 : ℝ)..v, zhukPrim1 hh0 hhb f u

private lemma hasDerivAt_zhukPrim2 {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (v : ℝ) :
    HasDerivAt (zhukPrim2 hh0 hhb f) (zhukPrim1 hh0 hhb f v) v :=
  ((continuous_zhukPrim1 hh0 hhb f).integral_hasStrictDerivAt 0 v).hasDerivAt

private lemma hasDerivWithinAt_shift_Ioi {G : ℝ → ℝ} {g' x c : ℝ}
    (hG : HasDerivWithinAt G g' (Set.Ioi (x + c)) (x + c)) :
    HasDerivWithinAt (fun y ↦ G (y + c)) g' (Set.Ioi x) x := by
  have hid : HasDerivWithinAt (fun y : ℝ ↦ y + c) 1 (Set.Ioi x) x :=
    ((hasDerivAt_id x).add_const c).hasDerivWithinAt
  exact (hG.scomp x hid (fun y hy ↦ by
    have hy' : x < y := hy; change x + c < y + c; linarith)).congr_deriv (one_smul ℝ g')

/-- Zhuk's hat-kernel smoothing function on $\mathbb{R}$:
$$S_h(f; x) = \frac{1}{h} \int_{-h}^{h} \left(1 - \frac{|t|}{h}\right) f_h(x + t)\,dt.$$ -/
noncomputable def zhukSmoothFn {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (x : ℝ) : ℝ :=
  h⁻¹ * ∫ t in (-h)..h, (1 - |t| / h) * zhukExt hh0 hhb f (x + t)

/-- Explicit unfolding of `ContinuousMap.zhukSmoothFn`. -/
theorem zhukSmoothFn_def {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (x : ℝ) :
    zhukSmoothFn hh0 hhb f x =
      h⁻¹ * ∫ t in (-h)..h, (1 - |t| / h) * zhukExt hh0 hhb f (x + t) := rfl

private lemma intervalIntegrable_hat_mul_zhukExt {a b h : ℝ} (hh0 : 0 < h)
    (hhb : h ≤ (b - a) / 2) (f : C(Set.Icc a b, ℝ)) (x u v : ℝ) :
    IntervalIntegrable (fun t ↦ (1 - |t| / h) * zhukExt hh0 hhb f (x + t)) volume u v := by
  have hcont : Continuous (fun t ↦ |1 - |t| / h| * zhukMajorant hh0 hhb f (x + t)) := by
    have hcM := continuous_zhukMajorant hh0 hhb f; fun_prop
  have hmeas : Measurable (fun t ↦ (1 - |t| / h) * zhukExt hh0 hhb f (x + t)) :=
    (by fun_prop : Continuous fun t : ℝ ↦ 1 - |t| / h).measurable.mul
      ((measurable_zhukExt hh0 hhb f).comp (measurable_const_add x))
  refine (hcont.intervalIntegrable u v).mono_fun' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_zhukExt_le_majorant hh0 hhb f (x + t)) (abs_nonneg _)

private lemma zhukSmoothFn_eq_secondDiff_prim2 {a b h : ℝ} (hh0 : 0 < h)
    (hhb : h ≤ (b - a) / 2) (f : C(Set.Icc a b, ℝ)) (x : ℝ) :
    zhukSmoothFn hh0 hhb f x =
      h⁻¹ ^ 2 * (zhukPrim2 hh0 hhb f (x + h) - 2 * zhukPrim2 hh0 hhb f x +
        zhukPrim2 hh0 hhb f (x - h)) := by
  let F := zhukExt hh0 hhb f; let Fr := zhukExtRight hh0 hhb f
  let F₁ := zhukPrim1 hh0 hhb f; let F₂ := zhukPrim2 hh0 hhb f
  have hae_shift : (fun t ↦ Fr (x + t)) =ᵐ[volume] (fun t ↦ F (x + t)) := by
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := b - x))] with t ht
    exact (zhukExt_eq_zhukExtRight_of_ne hh0 hhb f
      fun heq ↦ (Set.mem_compl_singleton_iff.mp ht) (by linarith)).symm
  have hc1 : Continuous F₁ := continuous_zhukPrim1 hh0 hhb f
  have hc2 : Continuous F₂ :=
    continuous_iff_continuousAt.mpr fun v ↦ (hasDerivAt_zhukPrim2 hh0 hhb f v).continuousAt
  have hd_F1 : ∀ t : ℝ, HasDerivWithinAt (fun s ↦ F₁ (x + s)) (Fr (x + t)) (Set.Ioi t) t :=
    fun t ↦ by
      simpa [add_comm] using hasDerivWithinAt_shift_Ioi (x := t) (c := x)
        (by simpa [add_comm] using hasDerivWithinAt_zhukPrim1_Ioi hh0 hhb f (x + t))
  have hd_F2 : ∀ t : ℝ, HasDerivWithinAt (fun s ↦ h⁻¹ * F₂ (x + s)) (h⁻¹ * F₁ (x + t))
      (Set.Ioi t) t := fun t ↦ by
    have hcomp := (hasDerivAt_zhukPrim2 hh0 hhb f (x + t)).comp t ((hasDerivAt_id t).const_add x)
    exact (by simpa [Function.comp_def, add_comm] using
      (hcomp.const_mul h⁻¹).congr_deriv (by ring) :
      HasDerivAt (fun s ↦ h⁻¹ * F₂ (x + s)) (h⁻¹ * F₁ (x + t)) t).hasDerivWithinAt
  let Φp : ℝ → ℝ := fun t ↦ (1 - t / h) * F₁ (x + t) + h⁻¹ * F₂ (x + t)
  have hΦp_cont : Continuous Φp := by dsimp [Φp]; fun_prop
  have hΦp_deriv : ∀ t : ℝ, HasDerivWithinAt Φp ((1 - t / h) * Fr (x + t)) (Set.Ioi t) t :=
    fun t ↦ by
      have d_lin : HasDerivWithinAt (fun s : ℝ ↦ 1 - s / h) (-h⁻¹) (Set.Ioi t) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const h)).congr_deriv
          (by ring)).hasDerivWithinAt
      exact ((d_lin.mul (hd_F1 t)).add (hd_F2 t)).congr_deriv (by ring)
  have hint_pos_Fr : IntervalIntegrable (fun t ↦ (1 - t / h) * Fr (x + t)) volume 0 h := by
    have hp : IntervalIntegrable (fun t ↦ (1 - t / h) * F (x + t)) volume 0 h := by
      refine (intervalIntegrable_hat_mul_zhukExt hh0 hhb f x 0 h).congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le hh0.le] at ht
      change (1 - |t| / h) * F (x + t) = (1 - t / h) * F (x + t); rw [abs_of_nonneg ht.1.le]
    exact hp.congr_ae (ae_mono Measure.restrict_le_self
      (hae_shift.symm.mono fun t (ht : F (x + t) = Fr (x + t)) ↦ by dsimp only; rw [ht]))
  have h_int_pos : (∫ t in (0 : ℝ)..h, (1 - |t| / h) * F (x + t)) =
      h⁻¹ * F₂ (x + h) - F₁ x - h⁻¹ * F₂ x := by
    have heq1 : (∫ t in (0 : ℝ)..h, (1 - |t| / h) * F (x + t)) =
        ∫ t in (0 : ℝ)..h, (1 - t / h) * Fr (x + t) := by
      refine intervalIntegral.integral_congr_ae ?_; filter_upwards [hae_shift] with t ht hmem
      rw [Set.uIoc_of_le hh0.le] at hmem; rw [abs_of_nonneg hmem.1.le, ht]
    rw [heq1, intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hh0.le
      hΦp_cont.continuousOn (fun t _ ↦ hΦp_deriv t) hint_pos_Fr]
    dsimp [Φp]; rw [div_self hh0.ne', sub_self, zero_mul, zero_add, zero_div, sub_zero, one_mul,
      add_zero]; ring
  let Φm : ℝ → ℝ := fun t ↦ (1 + t / h) * F₁ (x + t) - h⁻¹ * F₂ (x + t)
  have hΦm_cont : Continuous Φm := by dsimp [Φm]; fun_prop
  have hΦm_deriv : ∀ t : ℝ, HasDerivWithinAt Φm ((1 + t / h) * Fr (x + t)) (Set.Ioi t) t :=
    fun t ↦ by
      have d_lin : HasDerivWithinAt (fun s : ℝ ↦ 1 + s / h) (h⁻¹) (Set.Ioi t) t :=
        (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).div_const h)).congr_deriv
          (by ring)).hasDerivWithinAt
      exact ((d_lin.mul (hd_F1 t)).sub (hd_F2 t)).congr_deriv (by ring)
  have hint_neg_Fr : IntervalIntegrable (fun t ↦ (1 + t / h) * Fr (x + t)) volume (-h) 0 := by
    have hm : IntervalIntegrable (fun t ↦ (1 + t / h) * F (x + t)) volume (-h) 0 := by
      refine (intervalIntegrable_hat_mul_zhukExt hh0 hhb f x (-h) 0).congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le (by linarith)] at ht
      change (1 - |t| / h) * F (x + t) = (1 + t / h) * F (x + t); rw [abs_of_nonpos ht.2]; ring
    exact hm.congr_ae (ae_mono Measure.restrict_le_self
      (hae_shift.symm.mono fun t (ht : F (x + t) = Fr (x + t)) ↦ by dsimp only; rw [ht]))
  have h_int_neg : (∫ t in (-h)..(0 : ℝ), (1 - |t| / h) * F (x + t)) =
      F₁ x - h⁻¹ * F₂ x + h⁻¹ * F₂ (x - h) := by
    have heq1 : (∫ t in (-h)..(0 : ℝ), (1 - |t| / h) * F (x + t)) =
        ∫ t in (-h)..(0 : ℝ), (1 + t / h) * Fr (x + t) := by
      refine intervalIntegral.integral_congr_ae ?_; filter_upwards [hae_shift] with t ht hmem
      rw [Set.uIoc_of_le (by linarith)] at hmem; rw [abs_of_nonpos hmem.2, ht]; ring
    rw [heq1, intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by linarith)
      hΦm_cont.continuousOn (fun t _ ↦ hΦm_deriv t) hint_neg_Fr]
    dsimp [Φm]; rw [zero_div, add_zero, one_mul, add_zero, neg_div, div_self hh0.ne',
      add_neg_cancel, zero_mul, zero_sub, sub_neg_eq_add, ← sub_eq_add_neg x h]
  rw [zhukSmoothFn_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_hat_mul_zhukExt hh0 hhb f x (-h) 0)
    (intervalIntegrable_hat_mul_zhukExt hh0 hhb f x 0 h)]
  change h⁻¹ * ((∫ t in (-h)..(0 : ℝ), (1 - |t| / h) * F (x + t)) +
    ∫ t in (0 : ℝ)..h, (1 - |t| / h) * F (x + t)) = _
  rw [h_int_neg, h_int_pos]; ring

private lemma hasDerivAt_zhukSmoothFn {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (x : ℝ) :
    HasDerivAt (zhukSmoothFn hh0 hhb f) (h⁻¹ ^ 2 * (zhukPrim1 hh0 hhb f (x + h) -
      2 * zhukPrim1 hh0 hhb f x + zhukPrim1 hh0 hhb f (x - h))) x := by
  rw [funext (zhukSmoothFn_eq_secondDiff_prim2 hh0 hhb f)]
  have d_add : HasDerivAt (fun y ↦ zhukPrim2 hh0 hhb f (y + h))
      (zhukPrim1 hh0 hhb f (x + h)) x := by
    have hcomp := (hasDerivAt_zhukPrim2 hh0 hhb f (x + h)).comp x ((hasDerivAt_id x).add_const h)
    simpa [Function.comp_def] using hcomp.congr_deriv (by ring)
  have d_mid : HasDerivAt (fun y ↦ 2 * zhukPrim2 hh0 hhb f y)
      (2 * zhukPrim1 hh0 hhb f x) x := (hasDerivAt_zhukPrim2 hh0 hhb f x).const_mul 2
  have d_sub : HasDerivAt (fun y ↦ zhukPrim2 hh0 hhb f (y - h))
      (zhukPrim1 hh0 hhb f (x - h)) x := by
    have hcomp := (hasDerivAt_zhukPrim2 hh0 hhb f (x - h)).comp x ((hasDerivAt_id x).sub_const h)
    simpa [Function.comp_def] using hcomp.congr_deriv (by ring)
  exact ((d_add.sub d_mid).add d_sub).const_mul (h⁻¹ ^ 2)

/-- Global $C^1$ regularity of `zhukSmoothFn hh0 hhb f` on $\mathbb{R}$. -/
theorem contDiff_one_zhukSmoothFn {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) : ContDiff ℝ 1 (zhukSmoothFn hh0 hhb f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_zhukSmoothFn hh0 hhb f x).differentiableAt, ?_⟩
  rw [funext fun x ↦ (hasDerivAt_zhukSmoothFn hh0 hhb f x).deriv]
  have hc1 := continuous_zhukPrim1 hh0 hhb f; fun_prop

/-- Zhuk's smoothed function `zhukSmoothFn hh0 hhb f` restricted to `C(Set.Icc a b, ℝ)`. -/
noncomputable def zhukSmooth {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) : C(Set.Icc a b, ℝ) :=
  ⟨fun x ↦ zhukSmoothFn hh0 hhb f x.1,
    (contDiff_one_zhukSmoothFn hh0 hhb f).continuous.comp continuous_subtype_val⟩

/-- Explicit unfolding of `ContinuousMap.zhukSmooth`. -/
theorem zhukSmooth_def {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2) (f : C(Set.Icc a b, ℝ)) :
    zhukSmooth hh0 hhb f = ⟨fun x ↦ zhukSmoothFn hh0 hhb f x.1,
      (contDiff_one_zhukSmoothFn hh0 hhb f).continuous.comp continuous_subtype_val⟩ := rfl

@[simp, grind =]
theorem zhukSmooth_apply {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    zhukSmooth hh0 hhb f x = zhukSmoothFn hh0 hhb f x.1 := rfl

private lemma integral_hat_pos {h : ℝ} (hh0 : 0 < h) :
    (∫ t in (0 : ℝ)..h, (1 - t / h)) = h / 2 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun s ↦ s - s ^ 2 / (2 * h)) (1 - t / h) t := fun t _ ↦ by
    have h2 : HasDerivAt (fun s ↦ s * s) (1 * t + t * 1) t :=
      (hasDerivAt_id t).mul (hasDerivAt_id t)
    have h2' : HasDerivAt (fun s ↦ s ^ 2 / (2 * h)) (t / h) t := by
      rw [show (fun s : ℝ ↦ s ^ 2 / (2 * h)) = fun s ↦ s * s / (2 * h) from
        funext fun s ↦ by rw [sq]]
      exact (h2.div_const (2 * h)).congr_deriv (by field_simp [hh0.ne']; ring)
    exact ((hasDerivAt_id t).sub h2').congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t / h).intervalIntegrable 0 h)]
  field_simp [hh0.ne']; ring

/-- Uniform approximation bound $\|f - S_h f\|_{C[a, b]} \le \frac{3}{4}\,\omega_2(f; h)$ for
Zhuk's smoothing operator ($0 < h \le (b - a) / 2$). -/
theorem norm_sub_zhukSmooth_le {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) :
    ‖f - zhukSmooth hh0 hhb f‖ ≤ (3 / 4) * intervalSecondModulus f h := by
  set ω := intervalSecondModulus f h; have hω : 0 ≤ ω := intervalSecondModulus_nonneg f h
  rw [ContinuousMap.norm_le _ (by positivity)]; intro x
  rw [ContinuousMap.sub_apply, zhukSmooth_apply, Real.norm_eq_abs, abs_sub_comm]
  let F := zhukExt hh0 hhb f; have hFx : F x.1 = f x := zhukExt_of_mem_Icc hh0 hhb f x.2
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_hat_mul_zhukExt hh0 hhb f x.1 (-h) 0)
    (intervalIntegrable_hat_mul_zhukExt hh0 hhb f x.1 0 h)).symm
  have hneg_flip : (∫ t in (-h)..(0 : ℝ), (1 - |t| / h) * F (x.1 + t)) =
      ∫ t in (0 : ℝ)..h, (1 - t / h) * F (x.1 - t) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun t ↦ (1 - |t| / h) * F (x.1 + t)) (a := 0) (b := h)
    rw [neg_zero] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le hh0.le] at ht; rw [abs_neg, abs_of_pos ht.1, sub_eq_add_neg x.1 t]
  have hpos_abs : (∫ t in (0 : ℝ)..h, (1 - |t| / h) * F (x.1 + t)) =
      ∫ t in (0 : ℝ)..h, (1 - t / h) * F (x.1 + t) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le hh0.le] at ht; rw [abs_of_pos ht.1]
  have int_minus : IntervalIntegrable (fun t ↦ (1 - t / h) * F (x.1 - t)) volume 0 h := by
    have hcont : Continuous (fun t ↦ |1 - t / h| * zhukMajorant hh0 hhb f (x.1 - t)) := by
      have hcM := continuous_zhukMajorant hh0 hhb f; fun_prop
    refine (hcont.intervalIntegrable 0 h).mono_fun'
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t / h).measurable.mul
        ((measurable_zhukExt hh0 hhb f).comp
          (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_zhukExt_le_majorant hh0 hhb f (x.1 - t)) (abs_nonneg _)
  have int_plus : IntervalIntegrable (fun t ↦ (1 - t / h) * F (x.1 + t)) volume 0 h := by
    refine (intervalIntegrable_hat_mul_zhukExt hh0 hhb f x.1 0 h).congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le hh0.le] at ht; change (1 - |t| / h) * F (x.1 + t) = _; rw [abs_of_pos ht.1]
  have int_const : IntervalIntegrable (fun t ↦ (1 - t / h) * (2 * F x.1)) volume 0 h :=
    (by fun_prop : Continuous fun t : ℝ ↦ (1 - t / h) * (2 * F x.1)).intervalIntegrable 0 h
  have hconst_val : (∫ t in (0 : ℝ)..h, (1 - t / h) * (2 * F x.1)) = h * F x.1 := by
    rw [intervalIntegral.integral_mul_const, integral_hat_pos hh0]; ring
  have hdiff_eq : zhukSmoothFn hh0 hhb f x.1 - f x =
      h⁻¹ * ∫ t in (0 : ℝ)..h, (1 - t / h) * (F (x.1 - t) - 2 * F x.1 + F (x.1 + t)) := by
    rw [zhukSmoothFn_def, hsplit, hneg_flip, hpos_abs, ← hFx]
    have h1 : (∫ t in (0 : ℝ)..h, (1 - t / h) * F (x.1 - t)) +
        (∫ t in (0 : ℝ)..h, (1 - t / h) * F (x.1 + t)) =
        ∫ t in (0 : ℝ)..h, ((1 - t / h) * F (x.1 - t) + (1 - t / h) * F (x.1 + t)) := by
      simpa using (intervalIntegral.integral_add int_minus int_plus).symm
    have h2 : (∫ t in (0 : ℝ)..h, ((1 - t / h) * F (x.1 - t) + (1 - t / h) * F (x.1 + t))) -
        (∫ t in (0 : ℝ)..h, (1 - t / h) * (2 * F x.1)) =
        ∫ t in (0 : ℝ)..h, ((1 - t / h) * F (x.1 - t) + (1 - t / h) * F (x.1 + t) -
          (1 - t / h) * (2 * F x.1)) := by
      simpa using (intervalIntegral.integral_sub (int_minus.add int_plus) int_const).symm
    have hcongr : ∫ t in (0 : ℝ)..h, ((1 - t / h) * F (x.1 - t) + (1 - t / h) * F (x.1 + t) -
          (1 - t / h) * (2 * F x.1)) =
        ∫ t in (0 : ℝ)..h, (1 - t / h) * (F (x.1 - t) - 2 * F x.1 + F (x.1 + t)) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    calc h⁻¹ * ((∫ t in (0 : ℝ)..h, (1 - t / h) * F (x.1 - t)) +
          ∫ t in (0 : ℝ)..h, (1 - t / h) * F (x.1 + t)) - F x.1
      _ = h⁻¹ * (((∫ t in (0 : ℝ)..h, (1 - t / h) * F (x.1 - t)) +
          ∫ t in (0 : ℝ)..h, (1 - t / h) * F (x.1 + t)) - h * F x.1) := by field_simp [hh0.ne']
      _ = h⁻¹ * ((∫ t in (0 : ℝ)..h, (1 - t / h) * F (x.1 - t) +
          (1 - t / h) * F (x.1 + t)) - ∫ t in (0 : ℝ)..h, (1 - t / h) * (2 * F x.1)) := by
          rw [h1, hconst_val]
      _ = h⁻¹ * ∫ t in (0 : ℝ)..h, (1 - t / h) * (F (x.1 - t) - 2 * F x.1 + F (x.1 + t)) := by
          rw [h2, hcongr]
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hh0)]
  have hmaj_int : IntervalIntegrable (fun t ↦ (1 - t / h) * ((3 / 2) * ω)) volume 0 h :=
    (by fun_prop : Continuous fun t : ℝ ↦ (1 - t / h) * ((3 / 2) * ω)).intervalIntegrable 0 h
  have hpt_le : ∀ᵐ t ∂volume, t ∈ Set.Ioc 0 h →
      ‖(1 - t / h) * (F (x.1 - t) - 2 * F x.1 + F (x.1 + t))‖ ≤
        (1 - t / h) * ((3 / 2) * ω) := Eventually.of_forall fun t ht ↦ by
    have hnonneg : 0 ≤ 1 - t / h := sub_nonneg.mpr ((div_le_one hh0).mpr ht.2)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (abs_zhukExt_centeredSecondDiff_le hh0 hhb f x.2 ⟨ht.1.le, ht.2⟩) hnonneg
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le hh0.le hpt_le hmaj_int
  rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, integral_hat_pos hh0] at hint_le
  calc h⁻¹ * |∫ t in (0 : ℝ)..h, (1 - t / h) * (F (x.1 - t) - 2 * F x.1 + F (x.1 + t))|
    _ ≤ h⁻¹ * (h / 2 * (3 / 2 * ω)) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hh0.le)
    _ = (3 / 4) * ω := by field_simp [hh0.ne']; ring

/-- $C^1([a, b])$ smoothness of `zhukSmoothFn hh0 hhb f` on `Set.Icc a b`. -/
theorem contDiffOn_one_zhukSmoothFn {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) : ContDiffOn ℝ 1 (zhukSmoothFn hh0 hhb f) (Set.Icc a b) :=
  (contDiff_one_zhukSmoothFn hh0 hhb f).contDiffOn

private lemma derivWithin_zhukSmoothFn_eq_on_Icc {a b h : ℝ} (hh0 : 0 < h)
    (hhb : h ≤ (b - a) / 2) (f : C(Set.Icc a b, ℝ)) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    derivWithin (zhukSmoothFn hh0 hhb f) (Set.Icc a b) x =
      h⁻¹ ^ 2 * (zhukPrim1 hh0 hhb f (x + h) - 2 * zhukPrim1 hh0 hhb f x +
        zhukPrim1 hh0 hhb f (x - h)) :=
  (hasDerivAt_zhukSmoothFn hh0 hhb f x).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by linarith) x hx)

private lemma secondDeriv_zhukSmoothFn_ae_eq {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) :
    derivWithin (derivWithin (zhukSmoothFn hh0 hhb f) (Set.Icc a b)) (Set.Icc a b) =ᵐ[
      volume.restrict (Set.Icc a b)]
      fun x ↦ h⁻¹ ^ 2 * (zhukExt hh0 hhb f (x - h) - 2 * zhukExt hh0 hhb f x +
        zhukExt hh0 hhb f (x + h)) := by
  let S : Set ℝ := {a, b, a + h, b - h}
  have hS_ae : Sᶜ ∈ ae (volume.restrict (Set.Icc a b)) := ae_mono Measure.restrict_le_self
    (compl_mem_ae_iff.mpr ((by simp [S] : S.Finite).measure_zero volume))
  filter_upwards [ae_restrict_mem measurableSet_Icc, hS_ae] with x hx hxS
  have hxa : x ≠ a := fun heq ↦ hxS (by simp [S, heq])
  have hxb : x ≠ b := fun heq ↦ hxS (by simp [S, heq])
  have hxah : x ≠ a + h := fun heq ↦ hxS (by simp [S, heq])
  have hxbh : x ≠ b - h := fun heq ↦ hxS (by simp [S, heq])
  have hx_ioo : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hx.1 hxa.symm, lt_of_le_of_ne hx.2 hxb⟩
  let ψ : ℝ → ℝ := fun u ↦ h⁻¹ ^ 2 * (zhukPrim1 hh0 hhb f (u + h) -
    2 * zhukPrim1 hh0 hhb f u + zhukPrim1 hh0 hhb f (u - h))
  have hd_add : HasDerivAt (fun u ↦ zhukPrim1 hh0 hhb f (u + h))
      (zhukExt hh0 hhb f (x + h)) x := by
    have hcomp := (hasDerivAt_zhukPrim1_of_ne hh0 hhb f
      (by linarith [hx_ioo.1] : x + h ≠ a) (fun heq ↦ hxbh (by linarith))).comp x
      ((hasDerivAt_id x).add_const h)
    simpa [Function.comp_def] using hcomp.congr_deriv (by ring)
  have hd_mid : HasDerivAt (fun u ↦ 2 * zhukPrim1 hh0 hhb f u)
      (2 * zhukExt hh0 hhb f x) x := (hasDerivAt_zhukPrim1_of_ne hh0 hhb f hxa hxb).const_mul 2
  have hd_sub : HasDerivAt (fun u ↦ zhukPrim1 hh0 hhb f (u - h))
      (zhukExt hh0 hhb f (x - h)) x := by
    have hcomp := (hasDerivAt_zhukPrim1_of_ne hh0 hhb f
      (fun heq ↦ hxah (by linarith)) (by linarith [hx_ioo.2] : x - h ≠ b)).comp x
      ((hasDerivAt_id x).sub_const h)
    simpa [Function.comp_def] using hcomp.congr_deriv (by ring)
  have hd_ψ : HasDerivAt ψ (h⁻¹ ^ 2 * (zhukExt hh0 hhb f (x - h) -
      2 * zhukExt hh0 hhb f x + zhukExt hh0 hhb f (x + h))) x :=
    (((hd_add.sub hd_mid).add hd_sub).const_mul (h⁻¹ ^ 2)).congr_deriv (by ring)
  have heq_nhds : derivWithin (zhukSmoothFn hh0 hhb f) (Set.Icc a b) =ᶠ[𝓝 x] ψ := by
    filter_upwards [Icc_mem_nhds hx_ioo.1 hx_ioo.2] with u hu
    exact derivWithin_zhukSmoothFn_eq_on_Icc hh0 hhb f hu
  exact (hd_ψ.congr_of_eventuallyEq heq_nhds).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by linarith) x hx)

/-- Essential boundedness (`MemLp · ⊤`) on `[a, b]` of the second derivative of Zhuk's smoothed
function. -/
theorem memLp_top_secondDeriv_zhukSmoothFn {a b h : ℝ} (hh0 : 0 < h) (hhb : h ≤ (b - a) / 2)
    (f : C(Set.Icc a b, ℝ)) :
    MeasureTheory.MemLp
      (derivWithin (derivWithin (zhukSmoothFn hh0 hhb f) (Set.Icc a b)) (Set.Icc a b))
      ⊤ (MeasureTheory.volume.restrict (Set.Icc a b)) := by
  let g₂ : ℝ → ℝ := fun x ↦ h⁻¹ ^ 2 * (zhukExt hh0 hhb f (x - h) -
    2 * zhukExt hh0 hhb f x + zhukExt hh0 hhb f (x + h))
  have hg₂_meas : Measurable g₂ := by
    have hm := measurable_zhukExt hh0 hhb f
    exact measurable_const.mul (((hm.comp (measurable_sub_const h)).sub
      (measurable_const.mul hm)).add (hm.comp (measurable_add_const h)))
  have hg₂_mem : MemLp g₂ ⊤ (volume.restrict (Set.Icc a b)) := by
    refine memLp_top_of_bound hg₂_meas.aestronglyMeasurable
      ((3 / 2) * h⁻¹ ^ 2 * intervalSecondModulus f h) ?_
    refine (ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_
    dsimp only [g₂]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    have hb := abs_zhukExt_centeredSecondDiff_le hh0 hhb f hx ⟨hh0.le, le_rfl⟩
    calc h⁻¹ ^ 2 * |zhukExt hh0 hhb f (x - h) - 2 * zhukExt hh0 hhb f x +
          zhukExt hh0 hhb f (x + h)|
      _ ≤ h⁻¹ ^ 2 * ((3 / 2) * intervalSecondModulus f h) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (3 / 2) * h⁻¹ ^ 2 * intervalSecondModulus f h := by ring
  exact hg₂_mem.ae_eq (secondDeriv_zhukSmoothFn_ae_eq hh0 hhb f).symm

/-- Zhuk's $L^\infty[a, b]$ second-derivative bound:
$$\|(S_h f)''\|_{L^\infty[a, b]} \le \frac{3}{2}\,h^{-2}\,\omega_2(f; h).$$ -/
theorem eLpNorm_secondDeriv_zhukSmoothFn_toReal_le {a b h : ℝ} (hh0 : 0 < h)
    (hhb : h ≤ (b - a) / 2) (f : C(Set.Icc a b, ℝ)) :
    (MeasureTheory.eLpNorm
      (derivWithin (derivWithin (zhukSmoothFn hh0 hhb f) (Set.Icc a b)) (Set.Icc a b))
      ⊤ (MeasureTheory.volume.restrict (Set.Icc a b))).toReal ≤
      (3 / 2) * h⁻¹ ^ 2 * intervalSecondModulus f h := by
  let μ := volume.restrict (Set.Icc a b)
  let D₂ := derivWithin (derivWithin (zhukSmoothFn hh0 hhb f) (Set.Icc a b)) (Set.Icc a b)
  let C := (3 / 2) * h⁻¹ ^ 2 * intervalSecondModulus f h
  have hω : 0 ≤ intervalSecondModulus f h := intervalSecondModulus_nonneg f h
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmem := memLp_top_secondDeriv_zhukSmoothFn hh0 hhb f
  have hae_bound : ∀ᵐ x ∂μ, ‖D₂ x‖ ≤ C := by
    filter_upwards [secondDeriv_zhukSmoothFn_ae_eq hh0 hhb f,
      ae_restrict_mem measurableSet_Icc] with x hx_eq hx_mem
    dsimp only [D₂]; rw [hx_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    have hb := abs_zhukExt_centeredSecondDiff_le hh0 hhb f hx_mem ⟨hh0.le, le_rfl⟩
    calc h⁻¹ ^ 2 * |zhukExt hh0 hhb f (x - h) - 2 * zhukExt hh0 hhb f x +
          zhukExt hh0 hhb f (x + h)|
      _ ≤ h⁻¹ ^ 2 * ((3 / 2) * intervalSecondModulus f h) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C := by dsimp [C]; ring
  have heLp : eLpNorm D₂ ⊤ μ ≤ ENNReal.ofReal C := by
    rw [eLpNorm_exponent_top hmem.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound hae_bound
  exact ENNReal.toReal_le_of_le_ofReal hC heLp

/-- Lipschitz bound on `derivWithin (zhukSmoothFn hh0 hhb f) (Set.Icc a b)` controlled by the
$L^\infty[a, b]$ essential supremum norm of its second derivative. -/
theorem abs_derivWithin_zhukSmoothFn_sub_le_eLpNorm {a b h : ℝ} (hh0 : 0 < h)
    (hhb : h ≤ (b - a) / 2) (f : C(Set.Icc a b, ℝ)) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |derivWithin (zhukSmoothFn hh0 hhb f) (Set.Icc a b) y -
        derivWithin (zhukSmoothFn hh0 hhb f) (Set.Icc a b) x| ≤
      (MeasureTheory.eLpNorm
        (derivWithin (derivWithin (zhukSmoothFn hh0 hhb f) (Set.Icc a b)) (Set.Icc a b))
        ⊤ (MeasureTheory.volume.restrict (Set.Icc a b))).toReal * |y - x| := by
  let μ := volume.restrict (Set.Icc a b)
  let D₁ := derivWithin (zhukSmoothFn hh0 hhb f) (Set.Icc a b)
  let D₂ := derivWithin D₁ (Set.Icc a b)
  let ψ : ℝ → ℝ := fun u ↦ h⁻¹ ^ 2 * (zhukPrim1 hh0 hhb f (u + h) -
    2 * zhukPrim1 hh0 hhb f u + zhukPrim1 hh0 hhb f (u - h))
  let ψr : ℝ → ℝ := fun u ↦ h⁻¹ ^ 2 * (zhukExtRight hh0 hhb f (u + h) -
    2 * zhukExtRight hh0 hhb f u + zhukExtRight hh0 hhb f (u - h))
  have hψ_cont : Continuous ψ := by have hc1 := continuous_zhukPrim1 hh0 hhb f; dsimp [ψ]; fun_prop
  have hψ_deriv : ∀ u : ℝ, HasDerivWithinAt ψ (ψr u) (Set.Ioi u) u := fun u ↦ by
    have d_add := hasDerivWithinAt_shift_Ioi (hasDerivWithinAt_zhukPrim1_Ioi hh0 hhb f (u + h))
    have d_mid := (hasDerivWithinAt_zhukPrim1_Ioi hh0 hhb f u).const_mul 2
    have d_sub : HasDerivWithinAt (fun s ↦ zhukPrim1 hh0 hhb f (s - h))
        (zhukExtRight hh0 hhb f (u - h)) (Set.Ioi u) u := by
      simpa [sub_eq_add_neg] using hasDerivWithinAt_shift_Ioi (c := -h) (x := u)
        (by simpa [sub_eq_add_neg] using hasDerivWithinAt_zhukPrim1_Ioi hh0 hhb f (u - h))
    exact ((d_add.sub d_mid).add d_sub).const_mul (h⁻¹ ^ 2)
  have hψr_int : ∀ u v : ℝ, IntervalIntegrable ψr volume u v := fun u v ↦ by
    have hi1 : IntervalIntegrable (fun s ↦ zhukExtRight hh0 hhb f (s + h)) volume u v := by
      simpa using (intervalIntegrable_zhukExtRight hh0 hhb f (u + h) (v + h)).comp_add_right h
    have hi2 := intervalIntegrable_zhukExtRight hh0 hhb f u v
    have hi3 : IntervalIntegrable (fun s ↦ zhukExtRight hh0 hhb f (s - h)) volume u v := by
      simpa using (intervalIntegrable_zhukExtRight hh0 hhb f (u - h) (v - h)).comp_sub_right h
    exact ((hi1.sub (hi2.const_mul 2)).add hi3).const_mul (h⁻¹ ^ 2)
  have hψr_ae_D₂ : ψr =ᵐ[μ] D₂ := by
    let E : Set ℝ := {b, b - h, b + h}
    have hE_ae : Eᶜ ∈ ae μ := ae_mono Measure.restrict_le_self
      (compl_mem_ae_iff.mpr ((by simp [E] : E.Finite).measure_zero volume))
    filter_upwards [secondDeriv_zhukSmoothFn_ae_eq hh0 hhb f, hE_ae] with u hu_eq huE
    dsimp only [D₂, ψr]
    rw [hu_eq,
      ← zhukExt_eq_zhukExtRight_of_ne hh0 hhb f
        (fun heq ↦ huE (by simp [E, show u = b - h by linarith])),
      ← zhukExt_eq_zhukExtRight_of_ne hh0 hhb f (fun heq ↦ huE (by simp [E, heq])),
      ← zhukExt_eq_zhukExtRight_of_ne hh0 hhb f
        (fun heq ↦ huE (by simp [E, show u = b + h by linarith]))]
    ring
  have hmem := memLp_top_secondDeriv_zhukSmoothFn hh0 hhb f
  have hae_le : ∀ᵐ u ∂μ, ‖ψr u‖ ≤ (eLpNorm D₂ ⊤ μ).toReal := by
    filter_upwards [hψr_ae_D₂, eNorm_ae_le_eLpNormEssSup D₂ μ] with u hu_eq hu_le
    rw [← hu_eq, ← eLpNorm_exponent_top hmem.aestronglyMeasurable] at hu_le
    have htr := ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne hu_le
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ← Real.norm_eq_abs] at htr
  have hstep : ∀ {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      |D₁ v - D₁ u| ≤ (eLpNorm D₂ ⊤ μ).toReal * |v - u| := fun {u v} hu hv huv ↦ by
    dsimp only [D₁]
    rw [derivWithin_zhukSmoothFn_eq_on_Icc hh0 hhb f hu,
      derivWithin_zhukSmoothFn_eq_on_Icc hh0 hhb f hv]
    change |ψ v - ψ u| ≤ _
    rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le huv hψ_cont.continuousOn
      (fun s _ ↦ hψ_deriv s) (hψr_int u v), ← Real.norm_eq_abs]
    have hsub : Set.uIoc u v ⊆ Set.Icc a b := by
      rw [Set.uIoc_of_le huv]; exact fun s hs ↦ ⟨hu.1.trans hs.1.le, hs.2.trans hv.2⟩
    have hae_sub : ∀ᵐ s ∂volume, s ∈ Set.uIoc u v → ‖ψr s‖ ≤ (eLpNorm D₂ ⊤ μ).toReal := by
      rw [← ae_restrict_iff' measurableSet_uIoc]
      exact ae_mono (Measure.restrict_mono hsub le_rfl) hae_le
    exact intervalIntegral.norm_integral_le_of_norm_le_const_ae hae_sub
  rcases le_total x y with hxy | hyx
  · exact hstep hx hy hxy
  · rw [abs_sub_comm (D₁ y) (D₁ x), abs_sub_comm y x]; exact hstep hy hx hyx

/-- Unit-interval specialization of `norm_sub_zhukSmooth_le` for $0 < h \le 1 / 2$. -/
theorem norm_sub_zhukSmooth_unitInterval_le {h : ℝ} (hh0 : 0 < h) (hhb : h ≤ 1 / 2)
    (g : C(unitInterval, ℝ)) :
    ‖g - zhukSmooth hh0 (by linarith : h ≤ ((1 : ℝ) - 0) / 2) g‖ ≤
      (3 / 4) * g.secondModulusOfContinuity h := by
  rw [← intervalSecondModulus_unitInterval_eq]; exact norm_sub_zhukSmooth_le hh0 (by linarith) g

/-- Unit-interval specialization of `eLpNorm_secondDeriv_zhukSmoothFn_toReal_le` for
$0 < h \le 1 / 2$. -/
theorem eLpNorm_secondDeriv_zhukSmoothFn_unitInterval_toReal_le {h : ℝ} (hh0 : 0 < h)
    (hhb : h ≤ 1 / 2) (g : C(unitInterval, ℝ)) :
    (MeasureTheory.eLpNorm
      (derivWithin
        (derivWithin (zhukSmoothFn hh0 (by linarith : h ≤ ((1 : ℝ) - 0) / 2) g) unitInterval)
        unitInterval)
      ⊤ (MeasureTheory.volume.restrict unitInterval)).toReal ≤
      (3 / 2) * h⁻¹ ^ 2 * g.secondModulusOfContinuity h := by
  rw [← intervalSecondModulus_unitInterval_eq]
  exact eLpNorm_secondDeriv_zhukSmoothFn_toReal_le hh0 (by linarith) g

end UnivariateZhuk

end Papers.arxiv_2402_16485
end
