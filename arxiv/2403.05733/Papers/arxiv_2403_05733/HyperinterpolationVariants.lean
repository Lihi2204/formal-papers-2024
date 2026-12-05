module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, "Numerical cubature and
   hyperinterpolation over Spherical Polygons", arXiv:2403.05733,
   https://arxiv.org/abs/2403.05733. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.SphericalQuadrature.Lebedev
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2403_05733.HyperinterpolationBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Filtered, Lasso, and Hybrid Hyperinterpolation Variants

Formalization of the filtered, Lasso, and hybrid hyperinterpolation variants, their variational
optimality characterizations, sparsity bounds, and concrete $S^2$ counterexamples from Section 3 of
Alvise Sommariva, *"Numerical cubature and hyperinterpolation over Spherical Polygons"*
(`arXiv:2403.05733`, `sphpoly.tex`):

1. **Filtered hyperinterpolation**: admissible filter predicate `IsFilterFunction`, the smooth
   trigonometric filter `arsFilter`, the linear operator `filteredHyperinterp`, polynomial degree
   reduction to `ℙ_{n-1}(S²)`, and exact polynomial reproduction on `ℙ_{⌊n/2⌋}(S²)` under both
   $Q$-orthonormality and $L^2(\Omega)$-orthonormality with ADE `n - 1 + n / 2` (as well as QR
   orthonormal bases).
2. **Lasso hyperinterpolation**: equivalence
   `max 0 (a - k) + min 0 (a + k) = Real.softThreshold k a` with piecewise branch formula,
   `lassoHyperinterp`, deadzone coefficient dismissal, $\ell_1$-LS unique variational optimality,
   and concrete `S²` witnesses on `lebedevAxialRule6` showing non-idempotence and basis
   non-invariance.
3. **Hybrid hyperinterpolation**: `hybridHyperinterp`, $\ell^2_2$-$\ell_1$ regularized least-squares
   unique optimality (both unconstrained general form and filtered-subspace constrained form for
   admissible positive filters such as `arsFilter`), active support Finsets `lassoSupport` and
   `hybridSupport`, and sparsity bounds `hybridSupport.card ≤ lassoSupport.card` and `≤ n^2`.

## Main declarations

* `Papers.arxiv_2403_05733.IsFilterFunction`, `Papers.arxiv_2403_05733.arsFilter`,
  `Papers.arxiv_2403_05733.filteredHyperinterp`,
  `Papers.arxiv_2403_05733.filteredHyperinterp_mem_spherePolySubmodule`,
  `Papers.arxiv_2403_05733.filteredHyperinterp_eq_self_of_mem_spherePolySubmodule`,
  `Papers.arxiv_2403_05733.filteredHyperinterp_qrBasis_eq_self`.
* `Papers.arxiv_2403_05733.softThreshold_eq_max_add_min`,
  `Papers.arxiv_2403_05733.lassoHyperinterp`,
  `Papers.arxiv_2403_05733.lassoHyperinterp_variational_optimality`,
  `Papers.arxiv_2403_05733.not_idempotent_lassoHyperinterp`,
  `Papers.arxiv_2403_05733.lassoHyperinterp_not_basis_invariant`.
* `Papers.arxiv_2403_05733.hybridHyperinterp`,
  `Papers.arxiv_2403_05733.l2_l1_variational_optimality_iff`,
  `Papers.arxiv_2403_05733.hybridHyperinterp_variational_optimality`,
  `Papers.arxiv_2403_05733.lassoSupport`, `Papers.arxiv_2403_05733.hybridSupport`,
  `Papers.arxiv_2403_05733.hybridSupport_card_le_lassoSupport`,
  `Papers.arxiv_2403_05733.hybridSupport_card_le_sq`.

## Source correspondence

* `sphpoly.tex` (`Section 3`): filtered hyperinterpolation
  (`equ:filtered`, `filt`), Lasso hyperinterpolation (`Lasso`), and hybrid hyperinterpolation
  (`hyb`, `[ARS, Thm. 4.2]`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Measure Metric Set Real
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2403_05733

/-! ### Section 1: Filtered Hyperinterpolation -/

section FilteredHyperinterpolation

/-- A continuous nonnegative-ray filter function equal to `1` on `[0, 1 / 2]` and `0` on
`[1, ∞)`. -/
def IsFilterFunction (h : ℝ → ℝ) : Prop :=
  ContinuousOn h (Set.Ici 0) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), h x = 1) ∧
    (∀ x ∈ Set.Ici (1 : ℝ), h x = 0)

/-- Definitional unfolding of `IsFilterFunction`. -/
theorem isFilterFunction_def (h : ℝ → ℝ) :
    IsFilterFunction h =
      (ContinuousOn h (Set.Ici 0) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), h x = 1) ∧
        (∀ x ∈ Set.Ici (1 : ℝ), h x = 0)) := rfl

/-- Equivalence unfolding `IsFilterFunction`. -/
@[simp, grind =]
theorem isFilterFunction_iff {h : ℝ → ℝ} :
    IsFilterFunction h ↔
      ContinuousOn h (Set.Ici 0) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), h x = 1) ∧
        (∀ x ∈ Set.Ici (1 : ℝ), h x = 0) := Iff.rfl

/-- An admissible filter vanishes at `1`. -/
theorem IsFilterFunction.apply_one_eq_zero {h : ℝ → ℝ} (hh : IsFilterFunction h) : h 1 = 0 :=
  hh.2.2 1 le_rfl

/-- Smooth trigonometric filter `1` on `(-∞, 1/2]`, `sin²(πx)` on `[1/2, 1]`, and `0` on
`[1, ∞)`. -/
def arsFilter (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 1 else if x ≤ 1 then Real.sin (Real.pi * x) ^ 2 else 0

/-- Definitional unfolding of `arsFilter`. -/
theorem arsFilter_def (x : ℝ) :
    arsFilter x = if x ≤ 1 / 2 then 1 else if x ≤ 1 then Real.sin (Real.pi * x) ^ 2 else 0 := rfl

/-- Evaluation of `arsFilter` for `x ≤ 1 / 2`. -/
theorem arsFilter_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : arsFilter x = 1 := by
  rw [arsFilter_def]
  split_ifs
  rfl

/-- Evaluation of `arsFilter` on `[1 / 2, 1]`. -/
theorem arsFilter_of_half_le_of_le_one {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 1) :
    arsFilter x = Real.sin (Real.pi * x) ^ 2 := by
  rw [arsFilter_def]
  split_ifs with h1
  · have hhalf : x = 1 / 2 := le_antisymm h1 hx1
    rw [hhalf]
    have hpi : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    rw [hpi, Real.sin_pi_div_two, one_pow]
  · rfl

/-- Evaluation of `arsFilter` for `1 ≤ x`. -/
theorem arsFilter_of_one_le {x : ℝ} (hx : 1 ≤ x) : arsFilter x = 0 := by
  rw [arsFilter_def]
  split_ifs with h1 h2
  · linarith
  · have hone : x = 1 := le_antisymm h2 hx
    rw [hone, mul_one, Real.sin_pi, sq, mul_zero]
  · rfl

/-- `arsFilter 1 = 0`. -/
@[simp]
theorem arsFilter_one : arsFilter 1 = 0 := arsFilter_of_one_le le_rfl

/-- `arsFilter` is globally non-negative. -/
theorem arsFilter_nonneg (x : ℝ) : 0 ≤ arsFilter x := by
  rw [arsFilter_def]
  split_ifs <;> positivity

/-- `arsFilter` is globally bounded above by `1`. -/
theorem arsFilter_le_one (x : ℝ) : arsFilter x ≤ 1 := by
  rw [arsFilter_def]
  split_ifs
  · exact le_rfl
  · rw [sq_le_one_iff_abs_le_one]
    exact Real.abs_sin_le_one _
  · exact zero_le_one

/-- `arsFilter x` is strictly positive whenever `x < 1`. -/
theorem arsFilter_pos_of_lt_one {x : ℝ} (hx : x < 1) : 0 < arsFilter x := by
  rw [arsFilter_def]
  split_ifs with h1 h2
  · exact zero_lt_one
  · have hx_half : 1 / 2 < x := lt_of_not_ge h1
    have hsin_pos : 0 < Real.sin (Real.pi * x) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (by linarith)) (mul_lt_of_lt_one_right Real.pi_pos hx)
    exact pow_pos hsin_pos 2
  · exact absurd hx.le h2

/-- Global continuity of `arsFilter` on `ℝ`. -/
theorem continuous_arsFilter : Continuous arsFilter := by
  let g : ℝ → ℝ := fun x ↦ if x ≤ 1 then Real.sin (Real.pi * x) ^ 2 else 0
  have hg : Continuous g := by
    refine continuous_if_le continuous_id continuous_const (by fun_prop) continuousOn_const
      fun x hx ↦ ?_
    rw [hx, mul_one, Real.sin_pi, sq, mul_zero]
  have hmain : Continuous (fun x ↦ if x ≤ 1 / 2 then (1 : ℝ) else g x) := by
    refine continuous_if_le continuous_id continuous_const continuousOn_const hg.continuousOn
      fun x hx ↦ ?_
    dsimp only [g]
    rw [hx]
    split_ifs with h
    · have hpi : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
      rw [hpi, Real.sin_pi_div_two, one_pow]
    · norm_num at h
  have heq : arsFilter = fun x ↦ if x ≤ 1 / 2 then (1 : ℝ) else g x := funext fun _ ↦ rfl
  exact heq ▸ hmain

/-- `arsFilter` satisfies `IsFilterFunction`. -/
theorem isFilterFunction_arsFilter : IsFilterFunction arsFilter :=
  ⟨continuous_arsFilter.continuousOn,
    fun _ hx ↦ arsFilter_of_le_half hx.2,
    fun _ hx ↦ arsFilter_of_one_le hx⟩

/-- For `1 ≤ n` and `d < n`, `0 < arsFilter (d / n) ≤ 1`. -/
theorem arsFilter_pos_and_le_one_of_lt {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    0 < arsFilter ((d : ℝ) / n) ∧ arsFilter ((d : ℝ) / n) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : (d : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast hd)
  exact ⟨arsFilter_pos_of_lt_one hlt, arsFilter_le_one _⟩

/-- Discrete filtered hyperinterpolation operator
`∑ j, h (deg j / n) * quadInner w x f (p j) * p j a`. -/
def filteredHyperinterp {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (n : ℕ) (f : α → ℝ) (a : α) : ℝ :=
  ∑ j : ι, h ((deg j : ℝ) / n) * Quadrature.quadInner w x f (p j) * p j a

/-- Definitional unfolding of `filteredHyperinterp`. -/
theorem filteredHyperinterp_def {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (n : ℕ) (f : α → ℝ) :
    filteredHyperinterp w x p deg h n f = fun a ↦
      ∑ j : ι, h ((deg j : ℝ) / n) * Quadrature.quadInner w x f (p j) * p j a := rfl

/-- Evaluation equation for `filteredHyperinterp`. -/
@[simp, grind =]
theorem filteredHyperinterp_apply {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (n : ℕ) (f : α → ℝ) (a : α) :
    filteredHyperinterp w x p deg h n f a =
      ∑ j : ι, h ((deg j : ℝ) / n) * Quadrature.quadInner w x f (p j) * p j a := rfl

/-- Function-space sum expansion of `filteredHyperinterp`. -/
theorem filteredHyperinterp_eq_sum_smul {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (n : ℕ) (f : α → ℝ) :
    filteredHyperinterp w x p deg h n f =
      ∑ j : ι, (h ((deg j : ℝ) / n) * Quadrature.quadInner w x f (p j)) • p j := by
  ext a
  simp [Finset.sum_apply, smul_eq_mul]

/-- Zero preservation of `filteredHyperinterp`. -/
theorem filteredHyperinterp_zero {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ) (h : ℝ → ℝ) (n : ℕ) :
    filteredHyperinterp w x p deg h n 0 = 0 := by
  ext a; simp

/-- Additivity of `filteredHyperinterp`. -/
theorem filteredHyperinterp_add {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (n : ℕ) (f g : α → ℝ) :
    filteredHyperinterp w x p deg h n (f + g) =
      filteredHyperinterp w x p deg h n f + filteredHyperinterp w x p deg h n g := by
  ext a
  simp only [filteredHyperinterp_apply, Pi.add_apply, Quadrature.quadInner_add_left,
    mul_add, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `filteredHyperinterp`. -/
theorem filteredHyperinterp_smul {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (n : ℕ) (c : ℝ) (f : α → ℝ) :
    filteredHyperinterp w x p deg h n (c • f) =
      c • filteredHyperinterp w x p deg h n f := by
  ext a
  simp only [filteredHyperinterp_apply, Pi.smul_apply, smul_eq_mul,
    Quadrature.quadInner_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Subtraction linearity of `filteredHyperinterp`. -/
theorem filteredHyperinterp_sub {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (n : ℕ) (f g : α → ℝ) :
    filteredHyperinterp w x p deg h n (f - g) =
      filteredHyperinterp w x p deg h n f - filteredHyperinterp w x p deg h n g := by
  ext a
  simp only [filteredHyperinterp_apply, Pi.sub_apply, Quadrature.quadInner_sub_left,
    mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- Bundled `ℝ`-linear map realizing `filteredHyperinterp`. -/
def filteredHyperinterpLinear {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (n : ℕ) : (α → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun := filteredHyperinterp w x p deg h n
  map_add' := filteredHyperinterp_add w x p deg h n
  map_smul' := filteredHyperinterp_smul w x p deg h n

/-- Definitional unfolding of `filteredHyperinterpLinear`. -/
theorem filteredHyperinterpLinear_def {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (n : ℕ) :
    (filteredHyperinterpLinear w x p deg h n : (α → ℝ) → (α → ℝ)) =
      filteredHyperinterp w x p deg h n := rfl

/-- Evaluation equation for `filteredHyperinterpLinear`. -/
@[simp, grind =]
theorem filteredHyperinterpLinear_apply {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (n : ℕ) (f : α → ℝ) :
    filteredHyperinterpLinear w x p deg h n f = filteredHyperinterp w x p deg h n f := rfl

/-- `filteredHyperinterp` maps into `Submodule.span ℝ (Set.range p)`. -/
theorem filteredHyperinterp_mem_span {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (n : ℕ) (f : α → ℝ) :
    filteredHyperinterp w x p deg h n f ∈ Submodule.span ℝ (Set.range p) := by
  rw [filteredHyperinterp_eq_sum_smul]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Filtered degree reduction**: if `1 ≤ n`, `h 1 = 0`, `∀ j, deg j ≤ n`, and each `p j` lies
in `spherePolySubmodule (deg j)`, then `filteredHyperinterp w x p deg h n f` lies in
`Quadrature.spherePolySubmodule (n - 1)`. -/
theorem filteredHyperinterp_mem_spherePolySubmodule {M ι : Type*} [Fintype M] [Fintype ι]
    (w : M → ℝ) (x : M → Metric.sphere (0 : E3) 1)
    {p : ι → (Metric.sphere (0 : E3) 1 → ℝ)} {deg : ι → ℕ}
    {h : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hh1 : h 1 = 0)
    (hdeg_le : ∀ j, deg j ≤ n)
    (hp_deg : ∀ j, p j ∈ Quadrature.spherePolySubmodule (deg j))
    (f : Metric.sphere (0 : E3) 1 → ℝ) :
    filteredHyperinterp w x p deg h n f ∈ Quadrature.spherePolySubmodule (n - 1) := by
  rw [filteredHyperinterp_eq_sum_smul]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hlt : deg j < n
  · exact Submodule.smul_mem _ _
      (Quadrature.spherePolySubmodule_mono (Nat.le_pred_of_lt hlt) (hp_deg j))
  · have hdeq : deg j = n := le_antisymm (hdeg_le j) (not_lt.mp hlt)
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hdiv1 : (deg j : ℝ) / n = 1 := by rw [hdeq, div_self hn_ne]
    rw [hdiv1, hh1, zero_mul, zero_smul]
    exact Submodule.zero_mem _

private lemma div_nat_mem_Icc_half {d n : ℕ} (hn : 1 ≤ n) (hd : d ≤ n / 2) :
    (d : ℝ) / n ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨div_nonneg (Nat.cast_nonneg d) hn_pos.le, ?_⟩
  rw [div_le_div_iff₀ hn_pos zero_lt_two]
  have h2d : 2 * d ≤ n := (Nat.mul_le_mul_left 2 hd).trans (Nat.mul_div_le n 2)
  exact_mod_cast show d * 2 ≤ 1 * n by omega

/-- **Filtered exact reproduction ($Q$-orthonormal form)**: if `1 ≤ n`, `IsFilterFunction hh`,
`p` is `Q`-orthonormal, and `∀ j, p j ∈ spherePolySubmodule (triangularDeg j.1)`, then
`filteredHyperinterp` reproduces every `q ∈ Quadrature.spherePolySubmodule (n / 2)`. -/
theorem filteredHyperinterp_eq_self_of_isQuadOrthonormal {M n : ℕ}
    {Q : Quadrature.SphericalQuadratureRule (Fin M)}
    {p : Fin ((n + 1) ^ 2) → (Metric.sphere (0 : E3) 1 → ℝ)}
    {hh : ℝ → ℝ} (hn : 1 ≤ n) (hhh : IsFilterFunction hh)
    (hp_orth : Quadrature.IsQuadOrthonormal Q.weights Q.nodes p)
    (hp_deg : ∀ j : Fin ((n + 1) ^ 2), p j ∈ Quadrature.spherePolySubmodule (triangularDeg j.1))
    {q : Metric.sphere (0 : E3) 1 → ℝ} (hq : q ∈ Quadrature.spherePolySubmodule (n / 2)) :
    filteredHyperinterp Q.weights Q.nodes p (fun j ↦ triangularDeg j.1) hh n q = q := by
  have hspan := span_filter_le_of_isQuadOrthonormal_triangular hp_orth hp_deg (n / 2)
    (Nat.div_le_self n 2)
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun ℝ] at hq
  rcases hq with ⟨c, rfl⟩
  ext u
  rw [filteredHyperinterp_apply, Finset.sum_apply]
  have hterm (j : Fin ((n + 1) ^ 2)) :
      hh ((triangularDeg j.1 : ℝ) / n) *
          Quadrature.quadInner Q.weights Q.nodes
            (∑ i : {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ n / 2}, c i • p i.1) (p j) *
          p j u =
        if hj : triangularDeg j.1 ≤ n / 2 then c ⟨j, hj⟩ * p j u else 0 := by
    rw [Quadrature.quadInner_sum_left]
    have hcoeff :
        (∑ i : {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ n / 2},
            Quadrature.quadInner Q.weights Q.nodes (c i • p i.1) (p j)) =
          if hj : triangularDeg j.1 ≤ n / 2 then c ⟨j, hj⟩ else 0 := by
      split_ifs with hj
      · rw [Finset.sum_eq_single_of_mem ⟨j, hj⟩ (Finset.mem_univ _)]
        · rw [Quadrature.quadInner_smul_left, hp_orth.quadInner_self j, mul_one]
        · intro i _ hij
          have hne : i.1 ≠ j := fun h ↦ hij (Subtype.ext h)
          rw [Quadrature.quadInner_smul_left, hp_orth.quadInner_ne hne, mul_zero]
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : i.1 ≠ j := fun h ↦ hj (h ▸ i.2)
        rw [Quadrature.quadInner_smul_left, hp_orth.quadInner_ne hne, mul_zero]
    rw [hcoeff]
    split_ifs with hj
    · rw [hhh.2.1 _ (div_nat_mem_Icc_half hn hj), one_mul]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_dite]
  simp only [Finset.sum_const_zero, add_zero]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun j ↦ ?_) _ _ fun _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Filtered exact reproduction ($L^2(\Omega)$-orthonormal Sloan–Womersley form)**:
if `1 ≤ n`, `IsFilterFunction hh`, `Q` is exact of degree `n - 1 + n / 2` on `Ω`, `p` is
$L^2(\Omega)$-orthonormal with `p j ∈ spherePolySubmodule (triangularDeg j.1)`, then
`filteredHyperinterp` reproduces every `q ∈ Quadrature.spherePolySubmodule (n / 2)`. -/
theorem filteredHyperinterp_eq_self_of_mem_spherePolySubmodule {M n : ℕ}
    {Q : Quadrature.SphericalQuadratureRule (Fin M)} {Ω : Set (Metric.sphere (0 : E3) 1)}
    {p : Fin ((n + 1) ^ 2) → (Metric.sphere (0 : E3) 1 → ℝ)}
    {hh : ℝ → ℝ} (hn : 1 ≤ n) (hhh : IsFilterFunction hh)
    (hQ : IsExactOfDegreeOn Q Ω (n - 1 + n / 2))
    (hp_orth : ∀ i j, ∫ u in Ω, p i u * p j u ∂(volume : Measure E3).toSphere =
      if i = j then 1 else 0)
    (hp_deg : ∀ j : Fin ((n + 1) ^ 2), p j ∈ Quadrature.spherePolySubmodule (triangularDeg j.1))
    {q : Metric.sphere (0 : E3) 1 → ℝ} (hq : q ∈ Quadrature.spherePolySubmodule (n / 2)) :
    filteredHyperinterp Q.weights Q.nodes p (fun j ↦ triangularDeg j.1) hh n q = q := by
  have hspan := span_filter_le_of_l2_orthonormal_triangular hp_orth hp_deg (n / 2)
    (Nat.div_le_self n 2)
  have hq_poly := Quadrature.mem_spherePolySubmodule_iff.mp hq
  rcases hq_poly with ⟨Pq, hPq_deg, hPq_eval⟩
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun ℝ] at hq
  rcases hq with ⟨c, rfl⟩
  ext u
  rw [filteredHyperinterp_apply, Finset.sum_apply]
  have hp_int (i j : Fin ((n + 1) ^ 2)) :
      IntegrableOn (fun v ↦ p i v * p j v) Ω (volume : Measure E3).toSphere := by
    have hcont : Continuous (fun v ↦ p i v * p j v) :=
      (Quadrature.continuous_of_mem_spherePolySubmodule (hp_deg i)).mul
        (Quadrature.continuous_of_mem_spherePolySubmodule (hp_deg j))
    exact (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
  have hterm (j : Fin ((n + 1) ^ 2)) :
      hh ((triangularDeg j.1 : ℝ) / n) *
          Quadrature.quadInner Q.weights Q.nodes
            (∑ i : {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ n / 2}, c i • p i.1) (p j) *
          p j u =
        if hj : triangularDeg j.1 ≤ n / 2 then c ⟨j, hj⟩ * p j u else 0 := by
    by_cases hjn : triangularDeg j.1 < n
    · rcases Quadrature.mem_spherePolySubmodule_iff.mp (hp_deg j) with ⟨Pj, hPj_deg, hPj_eval⟩
      have hdeg_mul : (Pq * Pj).totalDegree ≤ n - 1 + n / 2 :=
        (MvPolynomial.totalDegree_mul Pq Pj).trans (by omega)
      have hexact := hQ (Pq * Pj) hdeg_mul
      have hq_quad :
          Quadrature.quadInner Q.weights Q.nodes
            (∑ i : {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ n / 2}, c i • p i.1) (p j) =
            ∫ v in Ω,
              (∑ i : {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ n / 2}, c i • p i.1) v *
                p j v ∂(volume : Measure E3).toSphere := by
        rw [Quadrature.quadInner_apply]
        calc ∑ k : Fin M, Q.weights k *
              (∑ i : {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ n / 2}, c i • p i.1)
                (Q.nodes k) * p j (Q.nodes k)
            = ∑ k : Fin M, Q.weights k * MvPolynomial.eval (Q.nodes k).1 (Pq * Pj) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [map_mul, ← hPq_eval (Q.nodes k), ← hPj_eval (Q.nodes k), mul_assoc]
          _ = ∫ v in Ω, MvPolynomial.eval v.1 (Pq * Pj) ∂(volume : Measure E3).toSphere := hexact
          _ = ∫ v in Ω,
                (∑ i : {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ n / 2}, c i • p i.1) v *
                  p j v ∂(volume : Measure E3).toSphere := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
              dsimp only
              rw [map_mul, ← hPq_eval v, ← hPj_eval v]
      have hint_sum :
          ∫ v in Ω,
            (∑ i : {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ n / 2}, c i • p i.1) v *
              p j v ∂(volume : Measure E3).toSphere =
            ∑ i : {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ n / 2},
              c i * ∫ v in Ω, p i.1 v * p j v ∂(volume : Measure E3).toSphere := by
        have hfun :
            (fun v ↦
              (∑ i : {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ n / 2}, c i • p i.1) v *
                p j v) =
              fun v ↦ ∑ i : {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ n / 2},
                c i * (p i.1 v * p j v) := by
          ext v
          simp only [Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [hfun, MeasureTheory.integral_finsetSum _ fun i _ ↦ (hp_int i.1 j).const_mul (c i)]
        refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
      rw [hq_quad, hint_sum]
      have hcoeff :
          (∑ i : {j : Fin ((n + 1) ^ 2) // triangularDeg j.1 ≤ n / 2},
              c i * ∫ v in Ω, p i.1 v * p j v ∂(volume : Measure E3).toSphere) =
            if hj : triangularDeg j.1 ≤ n / 2 then c ⟨j, hj⟩ else 0 := by
        simp_rw [hp_orth]
        split_ifs with hj
        · rw [Finset.sum_eq_single_of_mem ⟨j, hj⟩ (Finset.mem_univ _)]
          · simp
          · intro i _ hij
            have hne : i.1 ≠ j := fun h ↦ hij (Subtype.ext h)
            simp [hne]
        · refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : i.1 ≠ j := fun h ↦ hj (h ▸ i.2)
          simp [hne]
      rw [hcoeff]
      split_ifs with hj
      · rw [hhh.2.1 _ (div_nat_mem_Icc_half hn hj), one_mul]
      · simp
    · have hj_eq : triangularDeg j.1 = n := le_antisymm (triangularDeg_le j) (not_lt.mp hjn)
      have hj_nle : ¬ triangularDeg j.1 ≤ n / 2 := by omega
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hdiv1 : (triangularDeg j.1 : ℝ) / n = 1 := by rw [hj_eq, div_self hn_ne]
      rw [hdiv1, hhh.apply_one_eq_zero, zero_mul, zero_mul]
      simp only [hj_nle, ↓reduceDIte]
  simp_rw [hterm]
  rw [Finset.sum_dite]
  simp only [Finset.sum_const_zero, add_zero]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun j ↦ ?_) _ _ fun _ ↦ rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Domain QR filtered hyperinterpolation reproduction**: under `1 ≤ n`, `Q.IsPositive`,
`(interior Ω).Nonempty`, `IsExactOfDegreeOn Q Ω (2 * n)`, and `IsFilterFunction hh`, the
QR-orthonormal basis produces filtered hyperinterpolants in `ℙ_{n - 1}(S²)` reproducing
`ℙ_{n / 2}(S²)`. -/
theorem filteredHyperinterp_qrBasis_eq_self {M n : ℕ}
    {Q : Quadrature.SphericalQuadratureRule (Fin M)} {Ω : Set (Metric.sphere (0 : E3) 1)}
    (hn : 1 ≤ n) (hpos : Q.IsPositive) (hΩ_int : (interior Ω).Nonempty)
    (hQ : IsExactOfDegreeOn Q Ω (2 * n)) {hh : ℝ → ℝ} (hhh : IsFilterFunction hh) :
    let R := qrFactorR Q.weights Q.nodes (sphericalHarmonicTriangularBasis n)
    let p := qrTransformedBasis (sphericalHarmonicTriangularBasis n) R
    (∀ f : Metric.sphere (0 : E3) 1 → ℝ,
      filteredHyperinterp Q.weights Q.nodes p (fun j ↦ triangularDeg j.1) hh n f ∈
        Quadrature.spherePolySubmodule (n - 1)) ∧
    (∀ q ∈ Quadrature.spherePolySubmodule (n / 2),
      filteredHyperinterp Q.weights Q.nodes p (fun j ↦ triangularDeg j.1) hh n q = q) := by
  intro R p
  have hqr := sphericalQRBasis_domain_orthonormal_and_degree hpos hΩ_int hQ
  have hp_deg : ∀ j : Fin ((n + 1) ^ 2),
      p j ∈ Quadrature.spherePolySubmodule (triangularDeg j.1) := fun j ↦ (hqr.2.2.2.2.2 j).1
  refine ⟨fun f ↦ filteredHyperinterp_mem_spherePolySubmodule Q.weights Q.nodes hn
    hhh.apply_one_eq_zero (fun j ↦ triangularDeg_le j) hp_deg f, fun q hq ↦ ?_⟩
  exact filteredHyperinterp_eq_self_of_mem_spherePolySubmodule hn hhh (hQ.mono (by omega))
    hqr.2.2.1 hp_deg hq

end FilteredHyperinterpolation

/-! ### Section 2: Lasso Hyperinterpolation and Concrete $S^2$ Witnesses -/

section LassoHyperinterpolation

/-- Equivalence between `max 0 (a - k) + min 0 (a + k)` and `Real.softThreshold k a`. -/
theorem softThreshold_eq_max_add_min (k a : ℝ) :
    max (0 : ℝ) (a - k) + min (0 : ℝ) (a + k) = Real.softThreshold k a := by
  rw [Real.softThreshold_def]
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- Piecewise evaluation of `Real.softThreshold k a` for `0 ≤ k`. -/
theorem softThreshold_piecewise {k : ℝ} (hk : 0 ≤ k) (a : ℝ) :
    Real.softThreshold k a = if a < -k then a + k else if a ≤ k then 0 else a - k := by
  split_ifs with h1 h2
  · exact Real.softThreshold_of_le_neg hk h1.le
  · exact Real.softThreshold_of_abs_le (abs_le.mpr ⟨not_lt.mp h1, h2⟩)
  · exact Real.softThreshold_of_ge hk (not_le.mp h2).le

private lemma softThreshold_div_of_pos {k c a : ℝ} (ha : 0 < a) :
    Real.softThreshold (k / a) (c / a) = Real.softThreshold k c / a := by
  rw [Real.softThreshold_def, Real.softThreshold_def]
  have h1 : c / a - k / a = (c - k) / a := (sub_div c k a).symm
  have h2 : -(c / a) - k / a = (-c - k) / a := by ring
  rw [h1, h2]
  rcases le_total (c - k) 0 with hc1 | hc1 <;> rcases le_total (-c - k) 0 with hc2 | hc2
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hc1 ha.le), max_eq_right hc1,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg hc2 ha.le), max_eq_right hc2]; ring
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hc1 ha.le), max_eq_right hc1,
      max_eq_left (div_nonneg hc2 ha.le), max_eq_left hc2]; ring
  · rw [max_eq_left (div_nonneg hc1 ha.le), max_eq_left hc1,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg hc2 ha.le), max_eq_right hc2]; ring
  · rw [max_eq_left (div_nonneg hc1 ha.le), max_eq_left hc1,
      max_eq_left (div_nonneg hc2 ha.le), max_eq_left hc2]; ring

/-- Lasso hyperinterpolation operator
`L^λ f = ∑ j, S_{λ μ_j}(⟨f, p_j⟩_M) p_j`. -/
def lassoHyperinterp {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ)
    (lam : ℝ) (mu : ι → ℝ) (f : α → ℝ) (a : α) : ℝ :=
  ∑ j : ι, Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) * p j a

/-- Definitional unfolding of `lassoHyperinterp`. -/
theorem lassoHyperinterp_def {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ)
    (lam : ℝ) (mu : ι → ℝ) (f : α → ℝ) :
    lassoHyperinterp w x p lam mu f = fun a ↦
      ∑ j : ι, Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) * p j a := rfl

/-- Evaluation equation for `lassoHyperinterp`. -/
@[simp, grind =]
theorem lassoHyperinterp_apply {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ)
    (lam : ℝ) (mu : ι → ℝ) (f : α → ℝ) (a : α) :
    lassoHyperinterp w x p lam mu f a =
      ∑ j : ι, Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) * p j a := rfl

/-- Function-space sum expansion of `lassoHyperinterp`. -/
theorem lassoHyperinterp_eq_sum_smul {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ)
    (lam : ℝ) (mu : ι → ℝ) (f : α → ℝ) :
    lassoHyperinterp w x p lam mu f =
      ∑ j : ι, Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) • p j := by
  ext a; simp [Finset.sum_apply, smul_eq_mul]

/-- Zero preservation of `lassoHyperinterp` for nonnegative thresholds. -/
theorem lassoHyperinterp_zero {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ)
    {lam : ℝ} {mu : ι → ℝ} (hlam : 0 ≤ lam) (hmu : ∀ j, 0 ≤ mu j) :
    lassoHyperinterp w x p lam mu 0 = 0 := by
  ext a
  simp only [lassoHyperinterp_apply, Quadrature.quadInner_zero_left, Pi.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [Real.softThreshold_zero_right_of_nonneg (mul_nonneg hlam (hmu j)), zero_mul]

/-- Oddness of `lassoHyperinterp` in the data function `f`. -/
theorem lassoHyperinterp_neg {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ)
    (lam : ℝ) (mu : ι → ℝ) (f : α → ℝ) :
    lassoHyperinterp w x p lam mu (-f) = -lassoHyperinterp w x p lam mu f := by
  ext a
  simp only [lassoHyperinterp_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hneg : Quadrature.quadInner w x (-f) (p j) = -Quadrature.quadInner w x f (p j) := by
    rw [show (-f : α → ℝ) = (-1 : ℝ) • f by ext _; simp, Quadrature.quadInner_smul_left,
      neg_one_mul]
  rw [hneg, Real.softThreshold_neg, neg_mul]

/-- `lassoHyperinterp` belongs to `Submodule.span ℝ (Set.range p)`. -/
theorem lassoHyperinterp_mem_span {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ)
    (lam : ℝ) (mu : ι → ℝ) (f : α → ℝ) :
    lassoHyperinterp w x p lam mu f ∈ Submodule.span ℝ (Set.range p) := by
  rw [lassoHyperinterp_eq_sum_smul]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- `lassoHyperinterp` belongs to `Quadrature.spherePolySubmodule n` whenever every `p j` does.
-/
theorem lassoHyperinterp_mem_spherePolySubmodule {M ι : Type*} [Fintype M] [Fintype ι]
    (w : M → ℝ) (x : M → Metric.sphere (0 : E3) 1)
    {p : ι → (Metric.sphere (0 : E3) 1 → ℝ)} {n : ℕ}
    (hp : ∀ j, p j ∈ Quadrature.spherePolySubmodule n)
    (lam : ℝ) (mu : ι → ℝ) (f : Metric.sphere (0 : E3) 1 → ℝ) :
    lassoHyperinterp w x p lam mu f ∈ Quadrature.spherePolySubmodule n :=
  Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hp j)
    (lassoHyperinterp_mem_span w x p lam mu f)

/-- **Deadzone coefficient dismissal**: for `0 ≤ lam` and `0 ≤ mu j`, the `j`-th Lasso
hyperinterpolation coefficient vanishes iff `|quadInner w x f (p j)| ≤ lam * mu j`. -/
theorem lassoHyperinterp_coeff_eq_zero_iff {α κ ι : Type*} [Fintype κ]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ)
    {lam : ℝ} {mu : ι → ℝ} (hlam : 0 ≤ lam) (hmu : ∀ j, 0 ≤ mu j)
    (f : α → ℝ) (j : ι) :
    Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) = 0 ↔
      |Quadrature.quadInner w x f (p j)| ≤ lam * mu j :=
  Real.softThreshold_eq_zero_iff (mul_nonneg hlam (hmu j))

private lemma quadInner_sum_sub_eq_sum_sq {α κ ι : Type*} [Fintype κ] [Fintype ι]
    {w : κ → ℝ} {x : κ → α} {p : ι → α → ℝ}
    (hp_orth : Quadrature.IsQuadOrthonormal w x p) (f : α → ℝ) (β : ι → ℝ) :
    Quadrature.quadInner w x ((∑ j : ι, β j • p j) - f) ((∑ j : ι, β j • p j) - f) =
      (∑ j : ι, (β j - Quadrature.quadInner w x f (p j)) ^ 2) +
        (Quadrature.quadInner w x f f - ∑ j : ι, Quadrature.quadInner w x f (p j) ^ 2) := by
  let q : α → ℝ := ∑ j : ι, β j • p j
  have hqq : Quadrature.quadInner w x q q = ∑ j : ι, β j ^ 2 := by
    dsimp only [q]
    rw [Quadrature.quadInner_sum_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Quadrature.quadInner_sum_right, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [Quadrature.quadInner_smul_left, Quadrature.quadInner_smul_right,
        hp_orth.quadInner_self j, mul_one, sq]
    · intro k _ hkj
      rw [Quadrature.quadInner_smul_left, Quadrature.quadInner_smul_right,
        hp_orth.quadInner_ne hkj.symm, mul_zero, mul_zero]
  have hqf : Quadrature.quadInner w x q f = ∑ j : ι, β j * Quadrature.quadInner w x f (p j) := by
    dsimp only [q]
    rw [Quadrature.quadInner_sum_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Quadrature.quadInner_smul_left, Quadrature.quadInner_comm]
  have hfq : Quadrature.quadInner w x f q = Quadrature.quadInner w x q f :=
    Quadrature.quadInner_comm w x f q
  have hexp :
      Quadrature.quadInner w x (q - f) (q - f) =
        Quadrature.quadInner w x q q - 2 * Quadrature.quadInner w x q f +
          Quadrature.quadInner w x f f := by
    rw [Quadrature.quadInner_sub_left, Quadrature.quadInner_comm w x q (q - f),
      Quadrature.quadInner_comm w x f (q - f), Quadrature.quadInner_sub_left,
      Quadrature.quadInner_sub_left, hfq]
    ring
  have hsum_sq :
      (∑ j : ι, (β j - Quadrature.quadInner w x f (p j)) ^ 2) =
        (∑ j : ι, β j ^ 2) - 2 * (∑ j : ι, β j * Quadrature.quadInner w x f (p j)) +
          (∑ j : ι, Quadrature.quadInner w x f (p j) ^ 2) := by
    calc (∑ j : ι, (β j - Quadrature.quadInner w x f (p j)) ^ 2)
        = ∑ j : ι, (β j ^ 2 - 2 * (β j * Quadrature.quadInner w x f (p j)) +
            Quadrature.quadInner w x f (p j) ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : ι, β j ^ 2) - 2 * (∑ j : ι, β j * Quadrature.quadInner w x f (p j)) +
            (∑ j : ι, Quadrature.quadInner w x f (p j) ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, hqq, hqf, hsum_sq]
  ring

private lemma quadInner_of_mem_span {α κ ι : Type*} [Fintype κ] [Fintype ι]
    {w : κ → ℝ} {x : κ → α} {p : ι → α → ℝ}
    (hp_orth : Quadrature.IsQuadOrthonormal w x p) (β : ι → ℝ) (j : ι) :
    Quadrature.quadInner w x (∑ i : ι, β i • p i) (p j) = β j := by
  rw [Quadrature.quadInner_sum_left, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [Quadrature.quadInner_smul_left, hp_orth.quadInner_self j, mul_one]
  · intro i _ hij
    rw [Quadrature.quadInner_smul_left, hp_orth.quadInner_ne hij, mul_zero]

private lemma l2_l1_coeff_optimality_aux {α κ ι : Type*} [Fintype κ] [Fintype ι]
    {w : κ → ℝ} {x : κ → α} {p : ι → α → ℝ}
    (hp_orth : Quadrature.IsQuadOrthonormal w x p)
    {lam1 lam2 : ℝ} {mu b : ι → ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hmu : ∀ j, 0 ≤ mu j)
    (f : α → ℝ) (P : ι → Prop) (β : ι → ℝ) (hβP : ∀ j, P j → β j = 0) :
    (∀ β' : ι → ℝ, (∀ j, P j → β' j = 0) →
        (1 / 2 : ℝ) * Quadrature.quadInner w x ((∑ j : ι, β j • p j) - f)
            ((∑ j : ι, β j • p j) - f) +
          (lam2 / 2) * (∑ j : ι, b j ^ 2 * β j ^ 2) + lam1 * (∑ j : ι, mu j * |β j|) ≤
        (1 / 2 : ℝ) * Quadrature.quadInner w x ((∑ j : ι, β' j • p j) - f)
            ((∑ j : ι, β' j • p j) - f) +
          (lam2 / 2) * (∑ j : ι, b j ^ 2 * β' j ^ 2) + lam1 * (∑ j : ι, mu j * |β' j|)) ↔
      (∀ j : ι, ¬ P j →
        β j = Real.softThreshold (lam1 * mu j) (Quadrature.quadInner w x f (p j)) /
          (1 + lam2 * b j ^ 2)) := by
  classical
  let c : ι → ℝ := fun j ↦ Quadrature.quadInner w x f (p j)
  let a : ι → ℝ := fun j ↦ 1 + lam2 * b j ^ 2
  have ha_pos (j : ι) : 0 < a j := by dsimp [a]; positivity
  have hobj (γ : ι → ℝ) :
      (1 / 2 : ℝ) * Quadrature.quadInner w x ((∑ j : ι, γ j • p j) - f)
            ((∑ j : ι, γ j • p j) - f) +
          (lam2 / 2) * (∑ j : ι, b j ^ 2 * γ j ^ 2) + lam1 * (∑ j : ι, mu j * |γ j|) =
        (∑ j : ι, a j * ((1 / 2 : ℝ) * (c j / a j - γ j) ^ 2 +
            (lam1 * mu j / a j) * |γ j|)) +
          ((1 / 2 : ℝ) * (Quadrature.quadInner w x f f - ∑ j : ι, c j ^ 2) +
            ∑ j : ι, (1 / 2 : ℝ) * (1 - 1 / a j) * c j ^ 2) := by
    have hsplit :
        (1 / 2 : ℝ) * Quadrature.quadInner w x ((∑ j : ι, γ j • p j) - f)
              ((∑ j : ι, γ j • p j) - f) +
            (lam2 / 2) * (∑ j : ι, b j ^ 2 * γ j ^ 2) + lam1 * (∑ j : ι, mu j * |γ j|) =
          (∑ j : ι, ((1 / 2 : ℝ) * (γ j - c j) ^ 2 + (lam2 / 2) * (b j ^ 2 * γ j ^ 2) +
              lam1 * (mu j * |γ j|))) +
            (1 / 2 : ℝ) * (Quadrature.quadInner w x f f - ∑ j : ι, c j ^ 2) := by
      rw [quadInner_sum_sub_eq_sum_sq hp_orth f γ, mul_add, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      simp only [Finset.sum_add_distrib]
      abel
    have hid :
        (∑ j : ι, ((1 / 2 : ℝ) * (γ j - c j) ^ 2 + (lam2 / 2) * (b j ^ 2 * γ j ^ 2) +
            lam1 * (mu j * |γ j|))) =
          (∑ j : ι, a j * ((1 / 2 : ℝ) * (c j / a j - γ j) ^ 2 +
              (lam1 * mu j / a j) * |γ j|)) +
            ∑ j : ι, (1 / 2 : ℝ) * (1 - 1 / a j) * c j ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have haj : a j ≠ 0 := (ha_pos j).ne'
      dsimp only [a] at haj ⊢
      field_simp [haj]
      ring
    linarith [hsplit, hid]
  let βStar : ι → ℝ := fun j ↦
    if P j then 0 else Real.softThreshold (lam1 * mu j) (c j) / a j
  have hβStar_P (j : ι) (hPj : P j) : βStar j = 0 := by
    dsimp only [βStar]
    simp only [hPj, ↓reduceIte]
  constructor
  · intro hmin j hjP
    let β' : ι → ℝ := fun k ↦ if k = j then βStar j else β k
    have hβ'P : ∀ k, P k → β' k = 0 := fun k hk ↦ by
      dsimp only [β']
      split_ifs with hkj
      · rw [hkj] at hk; exact hβStar_P j hk
      · exact hβP k hk
    have hle := hmin β' hβ'P
    rw [hobj β, hobj β'] at hle
    have hsum_le :
        (∑ k : ι, a k * ((1 / 2 : ℝ) * (c k / a k - β k) ^ 2 +
            (lam1 * mu k / a k) * |β k|)) ≤
          ∑ k : ι, a k * ((1 / 2 : ℝ) * (c k / a k - β' k) ^ 2 +
            (lam1 * mu k / a k) * |β' k|) := by linarith
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hsum_le
    have hrest :
        (∑ k ∈ Finset.univ.erase j,
            a k * ((1 / 2 : ℝ) * (c k / a k - β k) ^ 2 + (lam1 * mu k / a k) * |β k|)) =
          ∑ k ∈ Finset.univ.erase j,
            a k * ((1 / 2 : ℝ) * (c k / a k - β' k) ^ 2 + (lam1 * mu k / a k) * |β' k|) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [β', hkj]
    rw [hrest] at hsum_le
    have hcoord :
        a j * ((1 / 2 : ℝ) * (c j / a j - β j) ^ 2 + (lam1 * mu j / a j) * |β j|) ≤
          a j * ((1 / 2 : ℝ) * (c j / a j - β' j) ^ 2 + (lam1 * mu j / a j) * |β' j|) := by
      linarith
    have hcoord' :
        (1 / 2 : ℝ) * (c j / a j - β j) ^ 2 + (lam1 * mu j / a j) * |β j| ≤
          (1 / 2 : ℝ) * (c j / a j - β' j) ^ 2 + (lam1 * mu j / a j) * |β' j| :=
      le_of_mul_le_mul_left hcoord (ha_pos j)
    have hβ'j : β' j = Real.softThreshold (lam1 * mu j / a j) (c j / a j) := by
      simp [β', βStar, hjP, softThreshold_div_of_pos (ha_pos j)]
    rw [hβ'j] at hcoord'
    have hk_nonneg : 0 ≤ lam1 * mu j / a j := div_nonneg (mul_nonneg hlam1 (hmu j)) (ha_pos j).le
    have heq := (Real.proximal_le_iff_eq_softThreshold hk_nonneg (c j / a j) (β j)).mp hcoord'
    rwa [softThreshold_div_of_pos (ha_pos j)] at heq
  · intro hβ β' hβ'P
    rw [hobj β, hobj β']
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) le_rfl
    by_cases hPj : P j
    · rw [hβP j hPj, hβ'P j hPj]
    · rw [hβ j hPj, ← softThreshold_div_of_pos (ha_pos j)]
      have hk_nonneg : 0 ≤ lam1 * mu j / a j :=
        div_nonneg (mul_nonneg hlam1 (hmu j)) (ha_pos j).le
      have hprox := (Real.proximal_le_forall_iff_eq_softThreshold hk_nonneg (c j / a j)
        (Real.softThreshold (lam1 * mu j / a j) (c j / a j))).mpr rfl (β' j)
      exact mul_le_mul_of_nonneg_left hprox (ha_pos j).le

/-- **General $\ell^2_2$-$\ell_1$ regularized least-squares unique optimality (`[ARS, Thm. 4.2]`)**:
under `Quadrature.IsQuadOrthonormal w x p`, `0 ≤ lam1`, `0 ≤ lam2`, and `∀ j, 0 ≤ mu j`, a
coefficient vector `β : ι → ℝ` globally minimizes
`(1 / 2) ‖∑ j, β j • p j - f‖_M² + (lam2 / 2) ∑ j, b j² β j² + lam1 ∑ j, mu j |β j|` if and
only if
`β j = Real.softThreshold (lam1 * mu j) (quadInner w x f (p j)) / (1 + lam2 * b j ^ 2)`
for all `j`. -/
theorem l2_l1_variational_optimality_iff {α κ ι : Type*} [Fintype κ] [Fintype ι]
    {w : κ → ℝ} {x : κ → α} {p : ι → α → ℝ}
    (hp_orth : Quadrature.IsQuadOrthonormal w x p)
    {lam1 lam2 : ℝ} {mu : ι → ℝ} (b : ι → ℝ)
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hmu : ∀ j, 0 ≤ mu j)
    (f : α → ℝ) (β : ι → ℝ) :
    (∀ β' : ι → ℝ,
        (1 / 2 : ℝ) * Quadrature.quadInner w x ((∑ j : ι, β j • p j) - f)
            ((∑ j : ι, β j • p j) - f) +
          (lam2 / 2) * (∑ j : ι, b j ^ 2 * β j ^ 2) + lam1 * (∑ j : ι, mu j * |β j|) ≤
        (1 / 2 : ℝ) * Quadrature.quadInner w x ((∑ j : ι, β' j • p j) - f)
            ((∑ j : ι, β' j • p j) - f) +
          (lam2 / 2) * (∑ j : ι, b j ^ 2 * β' j ^ 2) + lam1 * (∑ j : ι, mu j * |β' j|)) ↔
      (∀ j : ι,
        β j = Real.softThreshold (lam1 * mu j) (Quadrature.quadInner w x f (p j)) /
          (1 + lam2 * b j ^ 2)) := by
  have haux := l2_l1_coeff_optimality_aux (b := b) hp_orth hlam1 hlam2 hmu f
    (fun _ ↦ False) β (fun _ h ↦ h.elim)
  simp only [not_false_eq_true, forall_true_left, false_implies, implies_true] at haux
  exact haux

/-- **Lasso $\ell_1$-regularized least-squares unique variational optimality (`[an2021Lasso]`)**:
under `Quadrature.IsQuadOrthonormal w x p`, `0 ≤ lam`, and `∀ j, 0 ≤ mu j`, an element
`q ∈ Submodule.span ℝ (Set.range p)` minimizes
`(1 / 2) ‖q - f‖_M² + ∑ j, lam * mu j * |⟨q, p j⟩_M|` over `Submodule.span ℝ (Set.range p)` if
and only if `q = lassoHyperinterp w x p lam mu f`. -/
theorem lassoHyperinterp_variational_optimality {α κ ι : Type*} [Fintype κ] [Fintype ι]
    {w : κ → ℝ} {x : κ → α} {p : ι → α → ℝ}
    (hp_orth : Quadrature.IsQuadOrthonormal w x p)
    {lam : ℝ} {mu : ι → ℝ} (hlam : 0 ≤ lam) (hmu : ∀ j, 0 ≤ mu j)
    (f : α → ℝ) {q : α → ℝ} (hq : q ∈ Submodule.span ℝ (Set.range p)) :
    (∀ q' ∈ Submodule.span ℝ (Set.range p),
        (1 / 2 : ℝ) * Quadrature.quadInner w x (q - f) (q - f) +
          ∑ j : ι, lam * mu j * |Quadrature.quadInner w x q (p j)| ≤
        (1 / 2 : ℝ) * Quadrature.quadInner w x (q' - f) (q' - f) +
          ∑ j : ι, lam * mu j * |Quadrature.quadInner w x q' (p j)|) ↔
      q = lassoHyperinterp w x p lam mu f := by
  let β : ι → ℝ := fun j ↦ Quadrature.quadInner w x q (p j)
  have hq_exp : q = ∑ j : ι, β j • p j := by
    have hre := Quadrature.hyperinterp_eq_self_of_mem_span hp_orth hq
    rw [Quadrature.hyperinterp_eq_sum_smul] at hre
    exact hre.symm
  have hcoef (γ : ι → ℝ) :
      (∑ j : ι, lam * mu j * |Quadrature.quadInner w x (∑ i : ι, γ i • p i) (p j)|) =
        lam * (∑ j : ι, mu j * |γ j|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [quadInner_of_mem_span hp_orth γ j, mul_assoc]
  have heqv :
      (∀ q' ∈ Submodule.span ℝ (Set.range p),
          (1 / 2 : ℝ) * Quadrature.quadInner w x (q - f) (q - f) +
            ∑ j : ι, lam * mu j * |Quadrature.quadInner w x q (p j)| ≤
          (1 / 2 : ℝ) * Quadrature.quadInner w x (q' - f) (q' - f) +
            ∑ j : ι, lam * mu j * |Quadrature.quadInner w x q' (p j)|) ↔
        (∀ β' : ι → ℝ,
          (1 / 2 : ℝ) * Quadrature.quadInner w x ((∑ j : ι, β j • p j) - f)
              ((∑ j : ι, β j • p j) - f) +
            (0 / 2 : ℝ) * (∑ j : ι, (0 : ℝ) ^ 2 * β j ^ 2) + lam * (∑ j : ι, mu j * |β j|) ≤
          (1 / 2 : ℝ) * Quadrature.quadInner w x ((∑ j : ι, β' j • p j) - f)
              ((∑ j : ι, β' j • p j) - f) +
            (0 / 2 : ℝ) * (∑ j : ι, (0 : ℝ) ^ 2 * β' j ^ 2) + lam * (∑ j : ι, mu j * |β' j|)) := by
    constructor
    · intro h β'
      have hq' := h (∑ j : ι, β' j • p j)
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      rw [hq_exp, hcoef β, hcoef β'] at hq'
      simpa only [zero_div, zero_mul, add_zero] using hq'
    · intro h q' hq'
      let β' : ι → ℝ := fun j ↦ Quadrature.quadInner w x q' (p j)
      have hq'_exp : q' = ∑ j : ι, β' j • p j := by
        have hre := Quadrature.hyperinterp_eq_self_of_mem_span hp_orth hq'
        rw [Quadrature.hyperinterp_eq_sum_smul] at hre
        exact hre.symm
      have hβ' := h β'
      simp only [zero_div, zero_mul, add_zero] at hβ'
      rw [hq_exp, hq'_exp, hcoef β, hcoef β']
      exact hβ'
  rw [heqv, l2_l1_variational_optimality_iff hp_orth (fun _ ↦ 0) hlam le_rfl hmu f β]
  simp only [sq, mul_zero, add_zero, div_one]
  constructor
  · intro h
    rw [hq_exp, lassoHyperinterp_eq_sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h j]
  · intro h j
    rw [← quadInner_of_mem_span hp_orth β j, ← hq_exp, h, lassoHyperinterp_eq_sum_smul,
      quadInner_of_mem_span hp_orth]

/-- **Concrete `S²` non-idempotence witness for Lasso hyperinterpolation**: on the 6-node Lebedev
axial rule `Quadrature.lebedevAxialRule6` and `Quadrature.sphereLinearOrthonormalBasis`,
`lassoHyperinterp` with `lam = 1` and `mu = 1` maps `2 • B 0` to `B 0`, and maps `B 0` to `0 ≠ B 0`.
-/
theorem not_idempotent_lassoHyperinterp :
    let Q := Quadrature.lebedevAxialRule6
    let B := Quadrature.sphereLinearOrthonormalBasis
    let f : Metric.sphere (0 : E3) 1 → ℝ := (2 : ℝ) • B 0
    lassoHyperinterp Q.weights Q.nodes B 1 (fun _ ↦ 1)
        (lassoHyperinterp Q.weights Q.nodes B 1 (fun _ ↦ 1) f) ≠
      lassoHyperinterp Q.weights Q.nodes B 1 (fun _ ↦ 1) f := by
  intro Q B f
  have hB : Quadrature.IsQuadOrthonormal Q.weights Q.nodes B :=
    Quadrature.isQuadOrthonormal_lebedevAxialRule6_linearBasis
  have hf1 : lassoHyperinterp Q.weights Q.nodes B 1 (fun _ ↦ 1) f = B 0 := by
    rw [lassoHyperinterp_eq_sum_smul]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)]
    · have h0 : Quadrature.quadInner Q.weights Q.nodes f (B 0) = 2 := by
        dsimp only [f]
        rw [Quadrature.quadInner_smul_left, hB.quadInner_self 0, mul_one]
      rw [h0, mul_one, Real.softThreshold_of_ge (by norm_num) (by norm_num)]
      norm_num
    · intro j _ hj0
      have hj : Quadrature.quadInner Q.weights Q.nodes f (B j) = 0 := by
        dsimp only [f]
        rw [Quadrature.quadInner_smul_left, hB.quadInner_ne hj0.symm, mul_zero]
      rw [hj, mul_one, Real.softThreshold_zero_right_of_nonneg (by norm_num), zero_smul]
  have hf2 : lassoHyperinterp Q.weights Q.nodes B 1 (fun _ ↦ 1) (B 0) = 0 := by
    rw [lassoHyperinterp_eq_sum_smul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = 0
    · subst hj
      rw [hB.quadInner_self 0, mul_one, Real.softThreshold_of_abs_le (by norm_num), zero_smul]
    · rw [hB.quadInner_ne (Ne.symm hj), mul_one,
        Real.softThreshold_zero_right_of_nonneg (by norm_num), zero_smul]
  rw [hf1, hf2]
  intro heq
  have h0 := congrFun heq northPole
  have hpos : (0 : ℝ) < B 0 northPole := by
    dsimp only [B]
    rw [Quadrature.sphereLinearOrthonormalBasis_zero]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity [Real.pi_pos]))
  rw [Pi.zero_apply] at h0
  linarith

/-- Orthogonal `(3/5, 4/5)` rotation of the first two elements of
`Quadrature.sphereLinearOrthonormalBasis` on `S²`. -/
def rotatedSphereLinearBasis : Fin 4 → (Metric.sphere (0 : E3) 1 → ℝ)
  | 0 => (3 / 5 : ℝ) • Quadrature.sphereLinearOrthonormalBasis 0 +
      (4 / 5 : ℝ) • Quadrature.sphereLinearOrthonormalBasis 1
  | 1 => (-4 / 5 : ℝ) • Quadrature.sphereLinearOrthonormalBasis 0 +
      (3 / 5 : ℝ) • Quadrature.sphereLinearOrthonormalBasis 1
  | 2 => Quadrature.sphereLinearOrthonormalBasis 2
  | 3 => Quadrature.sphereLinearOrthonormalBasis 3

private lemma quadInner_sphereLinearOrthonormalBasis (i j : Fin 4) :
    Quadrature.quadInner Quadrature.lebedevAxialRule6.weights
        Quadrature.lebedevAxialRule6.nodes
        (Quadrature.sphereLinearOrthonormalBasis i)
        (Quadrature.sphereLinearOrthonormalBasis j) =
      if i = j then 1 else 0 :=
  (Quadrature.isQuadOrthonormal_iff_ite.mp
    Quadrature.isQuadOrthonormal_lebedevAxialRule6_linearBasis) i j

/-- `rotatedSphereLinearBasis` is quadrature-orthonormal for `Quadrature.lebedevAxialRule6` and
spans `Quadrature.spherePolySubmodule 1`. -/
theorem rotatedSphereLinearBasis_orthonormal_and_span :
    Quadrature.IsQuadOrthonormal Quadrature.lebedevAxialRule6.weights
        Quadrature.lebedevAxialRule6.nodes rotatedSphereLinearBasis ∧
      Submodule.span ℝ (Set.range rotatedSphereLinearBasis) = Quadrature.spherePolySubmodule 1 := by
  have horth :
      Quadrature.IsQuadOrthonormal Quadrature.lebedevAxialRule6.weights
        Quadrature.lebedevAxialRule6.nodes rotatedSphereLinearBasis := by
    rw [Quadrature.isQuadOrthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [rotatedSphereLinearBasis, Quadrature.quadInner_add_left,
        Quadrature.quadInner_add_right, Quadrature.quadInner_smul_left,
        Quadrature.quadInner_smul_right, quadInner_sphereLinearOrthonormalBasis] <;>
      norm_num
  refine ⟨horth, ?_⟩
  rw [← Quadrature.span_sphereLinearOrthonormalBasis]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩
  · rintro _ ⟨i, rfl⟩
    have h0_eq : Quadrature.sphereLinearOrthonormalBasis 0 =
        (3 / 5 : ℝ) • rotatedSphereLinearBasis 0 + (-4 / 5 : ℝ) • rotatedSphereLinearBasis 1 := by
      ext u
      simp only [rotatedSphereLinearBasis, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h1_eq : Quadrature.sphereLinearOrthonormalBasis 1 =
        (4 / 5 : ℝ) • rotatedSphereLinearBasis 0 + (3 / 5 : ℝ) • rotatedSphereLinearBasis 1 := by
      ext u
      simp only [rotatedSphereLinearBasis, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    fin_cases i
    · change Quadrature.sphereLinearOrthonormalBasis 0 ∈ _
      rw [h0_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · change Quadrature.sphereLinearOrthonormalBasis 1 ∈ _
      rw [h1_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩

/-- **Concrete `S²` basis non-invariance witness for Lasso hyperinterpolation**: changing from
`Quadrature.sphereLinearOrthonormalBasis` to the `Q`-orthonormal rotated basis
`rotatedSphereLinearBasis` of `Quadrature.spherePolySubmodule 1` alters
`lassoHyperinterp Q.weights Q.nodes · 1 (fun _ ↦ 1) ((2 : ℝ) • B 0)`. -/
theorem lassoHyperinterp_not_basis_invariant :
    let Q := Quadrature.lebedevAxialRule6
    let B := Quadrature.sphereLinearOrthonormalBasis
    let f : Metric.sphere (0 : E3) 1 → ℝ := (2 : ℝ) • B 0
    lassoHyperinterp Q.weights Q.nodes rotatedSphereLinearBasis 1 (fun _ ↦ 1) f ≠
      lassoHyperinterp Q.weights Q.nodes B 1 (fun _ ↦ 1) f := by
  intro Q B f
  have hB : Quadrature.IsQuadOrthonormal Q.weights Q.nodes B :=
    Quadrature.isQuadOrthonormal_lebedevAxialRule6_linearBasis
  have hfB : lassoHyperinterp Q.weights Q.nodes B 1 (fun _ ↦ 1) f = B 0 := by
    rw [lassoHyperinterp_eq_sum_smul, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)]
    · have h0 : Quadrature.quadInner Q.weights Q.nodes f (B 0) = 2 := by
        dsimp only [f]; rw [Quadrature.quadInner_smul_left, hB.quadInner_self 0, mul_one]
      rw [h0, mul_one, Real.softThreshold_of_ge (by norm_num) (by norm_num)]
      norm_num
    · intro j _ hj0
      have hj : Quadrature.quadInner Q.weights Q.nodes f (B j) = 0 := by
        dsimp only [f]; rw [Quadrature.quadInner_smul_left, hB.quadInner_ne hj0.symm, mul_zero]
      rw [hj, mul_one, Real.softThreshold_zero_right_of_nonneg (by norm_num), zero_smul]
  have hfR :
      lassoHyperinterp Q.weights Q.nodes rotatedSphereLinearBasis 1 (fun _ ↦ 1) f =
        (3 / 5 : ℝ) • B 0 + (-1 / 5 : ℝ) • B 1 := by
    have hc0 : Quadrature.quadInner Q.weights Q.nodes f (rotatedSphereLinearBasis 0) = 6 / 5 := by
      dsimp only [f, rotatedSphereLinearBasis]
      rw [Quadrature.quadInner_smul_left, Quadrature.quadInner_add_right,
        Quadrature.quadInner_smul_right, Quadrature.quadInner_smul_right,
        hB.quadInner_self 0, hB.quadInner_ne (by decide : (0 : Fin 4) ≠ 1)]
      norm_num
    have hc1 :
        Quadrature.quadInner Q.weights Q.nodes f (rotatedSphereLinearBasis 1) = -8 / 5 := by
      dsimp only [f, rotatedSphereLinearBasis]
      rw [Quadrature.quadInner_smul_left, Quadrature.quadInner_add_right,
        Quadrature.quadInner_smul_right, Quadrature.quadInner_smul_right,
        hB.quadInner_self 0, hB.quadInner_ne (by decide : (0 : Fin 4) ≠ 1)]
      norm_num
    have hc2 : Quadrature.quadInner Q.weights Q.nodes f (rotatedSphereLinearBasis 2) = 0 := by
      dsimp only [f, rotatedSphereLinearBasis]
      rw [Quadrature.quadInner_smul_left, hB.quadInner_ne (by decide : (0 : Fin 4) ≠ 2), mul_zero]
    have hc3 : Quadrature.quadInner Q.weights Q.nodes f (rotatedSphereLinearBasis 3) = 0 := by
      dsimp only [f, rotatedSphereLinearBasis]
      rw [Quadrature.quadInner_smul_left, hB.quadInner_ne (by decide : (0 : Fin 4) ≠ 3), mul_zero]
    rw [lassoHyperinterp_eq_sum_smul, Fin.sum_univ_four, hc0, hc1, hc2, hc3]
    have hs0 : Real.softThreshold (1 * (1 : ℝ)) (6 / 5) = 1 / 5 := by
      rw [mul_one, Real.softThreshold_of_ge (by norm_num) (by norm_num)]
      norm_num
    have hs1 : Real.softThreshold (1 * (1 : ℝ)) (-8 / 5) = -3 / 5 := by
      rw [mul_one, Real.softThreshold_of_le_neg (by norm_num) (by norm_num)]
      norm_num
    have hs2 : Real.softThreshold (1 * (1 : ℝ)) 0 = 0 := by
      rw [mul_one, Real.softThreshold_zero_right_of_nonneg (by norm_num)]
    simp only [hs0, hs1, hs2, zero_smul, add_zero]
    ext u
    simp only [rotatedSphereLinearBasis, Pi.add_apply, Pi.smul_apply, smul_eq_mul, B]
    ring
  intro heq
  rw [hfB, hfR] at heq
  have hinn := congrArg (fun g ↦ Quadrature.quadInner Q.weights Q.nodes g (B 0)) heq
  rw [Quadrature.quadInner_add_left, Quadrature.quadInner_smul_left,
    Quadrature.quadInner_smul_left, hB.quadInner_self 0,
    hB.quadInner_ne (by decide : (1 : Fin 4) ≠ 0)] at hinn
  norm_num at hinn

end LassoHyperinterpolation

/-! ### Section 3: Hybrid Hyperinterpolation, $\ell^2_2$-$\ell_1$ Optimality, and Sparsity -/

section HybridHyperinterpolation

/-- Hybrid hyperinterpolation operator
`H_n^λ f = ∑ j, h (deg j / n) * S_{λ μ_j}(⟨f, p_j⟩_M) p_j`. -/
def hybridHyperinterp {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (lam : ℝ) (mu : ι → ℝ) (n : ℕ) (f : α → ℝ) (a : α) : ℝ :=
  ∑ j : ι, h ((deg j : ℝ) / n) *
    Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) * p j a

/-- Definitional unfolding of `hybridHyperinterp`. -/
theorem hybridHyperinterp_def {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (lam : ℝ) (mu : ι → ℝ) (n : ℕ) (f : α → ℝ) :
    hybridHyperinterp w x p deg h lam mu n f = fun a ↦
      ∑ j : ι, h ((deg j : ℝ) / n) *
        Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) * p j a := rfl

/-- Evaluation equation for `hybridHyperinterp`. -/
@[simp, grind =]
theorem hybridHyperinterp_apply {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (lam : ℝ) (mu : ι → ℝ) (n : ℕ) (f : α → ℝ) (a : α) :
    hybridHyperinterp w x p deg h lam mu n f a =
      ∑ j : ι, h ((deg j : ℝ) / n) *
        Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) * p j a := rfl

/-- Function-space sum expansion of `hybridHyperinterp`. -/
theorem hybridHyperinterp_eq_sum_smul {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (lam : ℝ) (mu : ι → ℝ) (n : ℕ) (f : α → ℝ) :
    hybridHyperinterp w x p deg h lam mu n f =
      ∑ j : ι, (h ((deg j : ℝ) / n) *
        Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j))) • p j := by
  ext a; simp [Finset.sum_apply, smul_eq_mul]

/-- Zero preservation of `hybridHyperinterp` for nonnegative thresholds. -/
theorem hybridHyperinterp_zero {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ) (h : ℝ → ℝ)
    {lam : ℝ} {mu : ι → ℝ} (hlam : 0 ≤ lam) (hmu : ∀ j, 0 ≤ mu j) (n : ℕ) :
    hybridHyperinterp w x p deg h lam mu n 0 = 0 := by
  ext a
  simp only [hybridHyperinterp_apply, Quadrature.quadInner_zero_left, Pi.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [Real.softThreshold_zero_right_of_nonneg (mul_nonneg hlam (hmu j)), mul_zero, zero_mul]

/-- Oddness of `hybridHyperinterp` in the data function `f`. -/
theorem hybridHyperinterp_neg {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (lam : ℝ) (mu : ι → ℝ) (n : ℕ) (f : α → ℝ) :
    hybridHyperinterp w x p deg h lam mu n (-f) = -hybridHyperinterp w x p deg h lam mu n f := by
  ext a
  simp only [hybridHyperinterp_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hneg : Quadrature.quadInner w x (-f) (p j) = -Quadrature.quadInner w x f (p j) := by
    rw [show (-f : α → ℝ) = (-1 : ℝ) • f by ext _; simp, Quadrature.quadInner_smul_left,
      neg_one_mul]
  rw [hneg, Real.softThreshold_neg, mul_neg, neg_mul]

/-- `hybridHyperinterp` belongs to `Submodule.span ℝ (Set.range p)`. -/
theorem hybridHyperinterp_mem_span {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (lam : ℝ) (mu : ι → ℝ) (n : ℕ) (f : α → ℝ) :
    hybridHyperinterp w x p deg h lam mu n f ∈ Submodule.span ℝ (Set.range p) := by
  rw [hybridHyperinterp_eq_sum_smul]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- `hybridHyperinterp` belongs to the lower-degree span `{p j | deg j < n}` whenever
`1 ≤ n`, `h 1 = 0`, and `∀ j, deg j ≤ n`. -/
theorem hybridHyperinterp_mem_filtered_span {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    {h : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hh1 : h 1 = 0) (hdeg_le : ∀ j, deg j ≤ n)
    (lam : ℝ) (mu : ι → ℝ) (f : α → ℝ) :
    hybridHyperinterp w x p deg h lam mu n f ∈
      Submodule.span ℝ (Set.range fun j : {j : ι // deg j < n} ↦ p j.1) := by
  rw [hybridHyperinterp_eq_sum_smul]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hlt : deg j < n
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hlt⟩, rfl⟩)
  · have hdeq : deg j = n := le_antisymm (hdeg_le j) (not_lt.mp hlt)
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hdiv1 : (deg j : ℝ) / n = 1 := by rw [hdeq, div_self hn_ne]
    rw [hdiv1, hh1, zero_mul, zero_smul]
    exact Submodule.zero_mem _

/-- **Hybrid degree reduction**: if `1 ≤ n`, `h 1 = 0`, `∀ j, deg j ≤ n`, and each `p j` lies in
`spherePolySubmodule (deg j)`, then `hybridHyperinterp w x p deg h lam mu n f` lies in
`Quadrature.spherePolySubmodule (n - 1)`. -/
theorem hybridHyperinterp_mem_spherePolySubmodule {M ι : Type*} [Fintype M] [Fintype ι]
    (w : M → ℝ) (x : M → Metric.sphere (0 : E3) 1)
    {p : ι → (Metric.sphere (0 : E3) 1 → ℝ)} {deg : ι → ℕ}
    {h : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hh1 : h 1 = 0)
    (hdeg_le : ∀ j, deg j ≤ n)
    (hp_deg : ∀ j, p j ∈ Quadrature.spherePolySubmodule (deg j))
    (lam : ℝ) (mu : ι → ℝ) (f : Metric.sphere (0 : E3) 1 → ℝ) :
    hybridHyperinterp w x p deg h lam mu n f ∈ Quadrature.spherePolySubmodule (n - 1) := by
  refine Submodule.span_le.mpr ?_
    (hybridHyperinterp_mem_filtered_span w x p deg hn hh1 hdeg_le lam mu f)
  rintro _ ⟨j, rfl⟩
  exact Quadrature.spherePolySubmodule_mono (Nat.le_pred_of_lt j.2) (hp_deg j.1)

/-- **Hybrid hyperinterpolation constrained $\ell^2_2$-$\ell_1$ variational optimality
(`[ARS, Thm. 4.2]`)**: if `1 ≤ n`, `Quadrature.IsQuadOrthonormal w x p`, `0 ≤ lam`, `∀ j, 0 ≤ mu j`,
`h 1 = 0`, `∀ j, deg j ≤ n`, and `∀ j, deg j < n → 0 < h (deg j / n) ∧ h (deg j / n) ≤ 1` (e.g.
`arsFilter`), then setting `b j := if deg j < n then √(1 / h (deg j / n) - 1) else 0`, a
polynomial `q` in the lower-degree span `span {p j | deg j < n}` minimizes
`(1 / 2) ‖q - f‖_M² + (1 / 2) ∑ j, b j² ⟨q, p j⟩_M² + lam ∑ j, mu j |⟨q, p j⟩_M|` over that
subspace if and only if `q = hybridHyperinterp w x p deg h lam mu n f`. -/
theorem hybridHyperinterp_variational_optimality {α κ ι : Type*} [Fintype κ] [Fintype ι]
    {w : κ → ℝ} {x : κ → α} {p : ι → α → ℝ}
    (hp_orth : Quadrature.IsQuadOrthonormal w x p) (deg : ι → ℕ)
    {h : ℝ → ℝ} {lam : ℝ} {mu : ι → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hh1 : h 1 = 0) (hdeg_le : ∀ j, deg j ≤ n)
    (hh_pos : ∀ j, deg j < n → 0 < h ((deg j : ℝ) / n) ∧ h ((deg j : ℝ) / n) ≤ 1)
    (hlam : 0 ≤ lam) (hmu : ∀ j, 0 ≤ mu j) (f : α → ℝ) {q : α → ℝ}
    (hq : q ∈ Submodule.span ℝ (Set.range fun j : {j : ι // deg j < n} ↦ p j.1)) :
    let b : ι → ℝ := fun j ↦ if deg j < n then Real.sqrt (1 / h ((deg j : ℝ) / n) - 1) else 0
    (∀ q' ∈ Submodule.span ℝ (Set.range fun j : {j : ι // deg j < n} ↦ p j.1),
        (1 / 2 : ℝ) * Quadrature.quadInner w x (q - f) (q - f) +
          (1 / 2 : ℝ) * (∑ j : ι, b j ^ 2 * Quadrature.quadInner w x q (p j) ^ 2) +
          lam * (∑ j : ι, mu j * |Quadrature.quadInner w x q (p j)|) ≤
        (1 / 2 : ℝ) * Quadrature.quadInner w x (q' - f) (q' - f) +
          (1 / 2 : ℝ) * (∑ j : ι, b j ^ 2 * Quadrature.quadInner w x q' (p j) ^ 2) +
          lam * (∑ j : ι, mu j * |Quadrature.quadInner w x q' (p j)|)) ↔
      q = hybridHyperinterp w x p deg h lam mu n f := by
  intro b
  have hsub_span : Submodule.span ℝ (Set.range fun j : {j : ι // deg j < n} ↦ p j.1) ≤
      Submodule.span ℝ (Set.range p) :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j.1, rfl⟩)
  have hmem_span_iff (g : α → ℝ) :
      g ∈ Submodule.span ℝ (Set.range fun j : {j : ι // deg j < n} ↦ p j.1) ↔
        g ∈ Submodule.span ℝ (Set.range p) ∧
          ∀ j : ι, n ≤ deg j → Quadrature.quadInner w x g (p j) = 0 := by
    constructor
    · intro hg
      refine ⟨hsub_span hg, fun j hj ↦ ?_⟩
      induction hg using Submodule.span_induction with
      | mem _ hi =>
        rcases hi with ⟨i, rfl⟩
        have hi_lt : deg i.1 < n := i.2
        have hne : i.1 ≠ j := fun heq ↦ by rw [heq] at hi_lt; omega
        exact hp_orth.quadInner_ne hne
      | zero => exact Quadrature.quadInner_zero_left w x _
      | add _ _ _ _ ih1 ih2 => rw [Quadrature.quadInner_add_left, ih1, ih2, add_zero]
      | smul c _ _ ih => rw [Quadrature.quadInner_smul_left, ih, mul_zero]
    · rintro ⟨hg, hzero⟩
      have hre := Quadrature.hyperinterp_eq_self_of_mem_span hp_orth hg
      rw [← hre, Quadrature.hyperinterp_eq_sum_smul]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hj : deg j < n
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      · rw [Quadrature.hyperinterpCoeff_apply, hzero j (not_lt.mp hj), zero_smul]
        exact Submodule.zero_mem _
  let β : ι → ℝ := fun j ↦ Quadrature.quadInner w x q (p j)
  have hq_pair := (hmem_span_iff q).mp hq
  have hq_exp : q = ∑ j : ι, β j • p j := by
    have hre := Quadrature.hyperinterp_eq_self_of_mem_span hp_orth hq_pair.1
    rw [Quadrature.hyperinterp_eq_sum_smul] at hre
    exact hre.symm
  have hcoef (γ : ι → ℝ) :
      (∑ j : ι, b j ^ 2 * Quadrature.quadInner w x (∑ i : ι, γ i • p i) (p j) ^ 2) =
        ∑ j : ι, b j ^ 2 * γ j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [quadInner_of_mem_span hp_orth γ j]
  have hcoef1 (γ : ι → ℝ) :
      (∑ j : ι, mu j * |Quadrature.quadInner w x (∑ i : ι, γ i • p i) (p j)|) =
        ∑ j : ι, mu j * |γ j| :=
    Finset.sum_congr rfl fun j _ ↦ by rw [quadInner_of_mem_span hp_orth γ j]
  have heqv :
      (∀ q' ∈ Submodule.span ℝ (Set.range fun j : {j : ι // deg j < n} ↦ p j.1),
          (1 / 2 : ℝ) * Quadrature.quadInner w x (q - f) (q - f) +
            (1 / 2 : ℝ) * (∑ j : ι, b j ^ 2 * Quadrature.quadInner w x q (p j) ^ 2) +
            lam * (∑ j : ι, mu j * |Quadrature.quadInner w x q (p j)|) ≤
          (1 / 2 : ℝ) * Quadrature.quadInner w x (q' - f) (q' - f) +
            (1 / 2 : ℝ) * (∑ j : ι, b j ^ 2 * Quadrature.quadInner w x q' (p j) ^ 2) +
            lam * (∑ j : ι, mu j * |Quadrature.quadInner w x q' (p j)|)) ↔
        (∀ β' : ι → ℝ, (∀ j : ι, n ≤ deg j → β' j = 0) →
          (1 / 2 : ℝ) * Quadrature.quadInner w x ((∑ j : ι, β j • p j) - f)
              ((∑ j : ι, β j • p j) - f) +
            (1 / 2 : ℝ) * (∑ j : ι, b j ^ 2 * β j ^ 2) + lam * (∑ j : ι, mu j * |β j|) ≤
          (1 / 2 : ℝ) * Quadrature.quadInner w x ((∑ j : ι, β' j • p j) - f)
              ((∑ j : ι, β' j • p j) - f) +
            (1 / 2 : ℝ) * (∑ j : ι, b j ^ 2 * β' j ^ 2) + lam * (∑ j : ι, mu j * |β' j|)) := by
    constructor
    · intro hmin β' hβ'
      have hq'_mem : (∑ j : ι, β' j • p j) ∈
          Submodule.span ℝ (Set.range fun j : {j : ι // deg j < n} ↦ p j.1) := by
        rw [hmem_span_iff]
        refine ⟨Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
          fun j hj ↦ ?_⟩
        rw [quadInner_of_mem_span hp_orth β' j, hβ' j hj]
      have hmin' := hmin (∑ j : ι, β' j • p j) hq'_mem
      rw [hq_exp, hcoef β, hcoef1 β, hcoef β', hcoef1 β'] at hmin'
      exact hmin'
    · intro hmin q' hq'
      let β' : ι → ℝ := fun j ↦ Quadrature.quadInner w x q' (p j)
      have hq'_pair := (hmem_span_iff q').mp hq'
      have hq'_exp : q' = ∑ j : ι, β' j • p j := by
        have hre := Quadrature.hyperinterp_eq_self_of_mem_span hp_orth hq'_pair.1
        rw [Quadrature.hyperinterp_eq_sum_smul] at hre
        exact hre.symm
      have hmin' := hmin β' hq'_pair.2
      rw [hq_exp, hq'_exp, hcoef β, hcoef1 β, hcoef β', hcoef1 β']
      exact hmin'
  rw [heqv, l2_l1_coeff_optimality_aux (b := b) hp_orth hlam zero_le_one hmu f
    (fun j ↦ n ≤ deg j) β hq_pair.2]
  have hterm (j : ι) (hj : deg j < n) :
      Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) /
          (1 + 1 * b j ^ 2) =
        h ((deg j : ℝ) / n) *
          Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) := by
    obtain ⟨hh_pos, hh_le1⟩ := hh_pos j hj
    have hge1 : (1 : ℝ) ≤ 1 / h ((deg j : ℝ) / n) := by
      rw [le_div_iff₀ hh_pos, one_mul]
      exact hh_le1
    have hsub : 0 ≤ 1 / h ((deg j : ℝ) / n) - 1 := sub_nonneg.mpr hge1
    have hb_sq : b j ^ 2 = 1 / h ((deg j : ℝ) / n) - 1 := by
      dsimp only [b]
      simp only [hj, ↓reduceIte, Real.sq_sqrt hsub]
    rw [hb_sq, one_mul, add_sub_cancel, one_div, div_inv_eq_mul, mul_comm]
  constructor
  · intro hmin
    rw [hq_exp, hybridHyperinterp_eq_sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : deg j < n
    · rw [hmin j (not_le.mpr hj), hterm j hj]
    · have hdeq : deg j = n := le_antisymm (hdeg_le j) (not_lt.mp hj)
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hdiv1 : (deg j : ℝ) / n = 1 := by rw [hdeq, div_self hn_ne]
      dsimp only [β]
      rw [hq_pair.2 j (not_lt.mp hj), hdiv1, hh1, zero_mul]
  · intro hq_eq j hj
    have hjlt : deg j < n := not_le.mp hj
    rw [hterm j hjlt]
    dsimp only [β]
    rw [hq_eq, hybridHyperinterp_eq_sum_smul, quadInner_of_mem_span hp_orth]

/-- Active-coefficient support `Finset` for `lassoHyperinterp`. -/
def lassoSupport {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ)
    (lam : ℝ) (mu : ι → ℝ) (f : α → ℝ) : Finset ι :=
  Finset.univ.filter fun j ↦
    Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) ≠ 0

/-- Definitional unfolding of `lassoSupport`. -/
theorem lassoSupport_def {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ)
    (lam : ℝ) (mu : ι → ℝ) (f : α → ℝ) :
    lassoSupport w x p lam mu f =
      Finset.univ.filter (fun j ↦
        Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) ≠ 0) := rfl

/-- Membership characterization for `lassoSupport`. -/
@[simp, grind =]
theorem mem_lassoSupport_iff {α κ ι : Type*} [Fintype κ] [Fintype ι]
    {w : κ → ℝ} {x : κ → α} {p : ι → α → ℝ}
    {lam : ℝ} {mu : ι → ℝ} {f : α → ℝ} {j : ι} :
    j ∈ lassoSupport w x p lam mu f ↔
      Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) ≠ 0 := by
  rw [lassoSupport_def, Finset.mem_filter]
  simp

/-- Active-coefficient support `Finset` for `hybridHyperinterp`. -/
def hybridSupport {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (lam : ℝ) (mu : ι → ℝ) (n : ℕ) (f : α → ℝ) : Finset ι :=
  Finset.univ.filter fun j ↦
    h ((deg j : ℝ) / n) *
      Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) ≠ 0

/-- Definitional unfolding of `hybridSupport`. -/
theorem hybridSupport_def {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (lam : ℝ) (mu : ι → ℝ) (n : ℕ) (f : α → ℝ) :
    hybridSupport w x p deg h lam mu n f =
      Finset.univ.filter (fun j ↦
        h ((deg j : ℝ) / n) *
          Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) ≠ 0) := rfl

/-- Membership characterization for `hybridSupport`. -/
@[simp, grind =]
theorem mem_hybridSupport_iff {α κ ι : Type*} [Fintype κ] [Fintype ι]
    {w : κ → ℝ} {x : κ → α} {p : ι → α → ℝ} {deg : ι → ℕ}
    {h : ℝ → ℝ} {lam : ℝ} {mu : ι → ℝ} {n : ℕ} {f : α → ℝ} {j : ι} :
    j ∈ hybridSupport w x p deg h lam mu n f ↔
      h ((deg j : ℝ) / n) *
        Real.softThreshold (lam * mu j) (Quadrature.quadInner w x f (p j)) ≠ 0 := by
  rw [hybridSupport_def, Finset.mem_filter]
  simp

/-- Inclusion `hybridSupport ⊆ lassoSupport`. -/
theorem hybridSupport_subset_lassoSupport {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (lam : ℝ) (mu : ι → ℝ) (n : ℕ) (f : α → ℝ) :
    hybridSupport w x p deg h lam mu n f ⊆ lassoSupport w x p lam mu f := fun _ hj ↦ by
  rw [mem_lassoSupport_iff]
  intro hz
  rw [mem_hybridSupport_iff, hz, mul_zero] at hj
  exact hj rfl

/-- **Sparsity comparison**: `(hybridSupport ...).card ≤ (lassoSupport ...).card`. -/
theorem hybridSupport_card_le_lassoSupport {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ)
    (h : ℝ → ℝ) (lam : ℝ) (mu : ι → ℝ) (n : ℕ) (f : α → ℝ) :
    (hybridSupport w x p deg h lam mu n f).card ≤ (lassoSupport w x p lam mu f).card :=
  Finset.card_le_card (hybridSupport_subset_lassoSupport w x p deg h lam mu n f)

/-- **Hybrid sparsity upper bound**: for `1 ≤ n` and `h 1 = 0` on the triangular basis index
`Fin ((n + 1) ^ 2)`, every nonzero hybrid coefficient lies strictly below degree `n`, so
`(hybridSupport ...).card ≤ n ^ 2 < (n + 1) ^ 2`. -/
theorem hybridSupport_card_le_sq {M n : ℕ}
    (w : Fin M → ℝ) (x : Fin M → Metric.sphere (0 : E3) 1)
    (p : Fin ((n + 1) ^ 2) → (Metric.sphere (0 : E3) 1 → ℝ))
    {h : ℝ → ℝ} (hn : 1 ≤ n) (hh1 : h 1 = 0)
    (lam : ℝ) (mu : Fin ((n + 1) ^ 2) → ℝ) (f : Metric.sphere (0 : E3) 1 → ℝ) :
    (hybridSupport w x p (fun j ↦ triangularDeg j.1) h lam mu n f).card ≤ n ^ 2 ∧
      n ^ 2 < (n + 1) ^ 2 := by
  have hlt : n ^ 2 < (n + 1) ^ 2 := by nlinarith
  let lower : Finset (Fin ((n + 1) ^ 2)) := Finset.univ.filter fun j ↦ j.1 < n ^ 2
  have hsub : hybridSupport w x p (fun j ↦ triangularDeg j.1) h lam mu n f ⊆ lower := by
    intro j hj
    rw [mem_hybridSupport_iff] at hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j, ?_⟩
    by_contra hge
    have htri : triangularDeg j.1 = n := by
      have hj1 : n ^ 2 ≤ j.1 := not_lt.mp hge
      have hle : triangularDeg j.1 ≤ n := triangularDeg_le j
      have hge_deg : n ≤ triangularDeg j.1 := Nat.le_sqrt.mpr (by simpa [sq] using hj1)
      exact le_antisymm hle hge_deg
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hdiv1 : (triangularDeg j.1 : ℝ) / n = 1 := by rw [htri, div_self hn_ne]
    rw [hdiv1, hh1, zero_mul] at hj
    exact hj rfl
  have heq_card : lower.card = n ^ 2 := by
    have hbij : lower ≃ Fin (n ^ 2) :=
      { toFun := fun j ↦ ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩
        invFun := fun k ↦ ⟨⟨k.1, lt_trans k.isLt hlt⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, k.isLt⟩⟩
        left_inv := fun j ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun k ↦ Fin.ext rfl }
    rw [← Fintype.card_coe lower, Fintype.card_congr hbij, Fintype.card_fin]
  exact ⟨(Finset.card_le_card hsub).trans_eq heq_card, hlt⟩

/-- **Threshold-quantile sparsity bound**: when `0 ≤ lam` and `0 ≤ mu j`, both `lassoSupport`
and `hybridSupport` have cardinality at most the number of coefficients strictly exceeding
`lam * mu j` in magnitude. -/
theorem lassoSupport_card_le_of_count_gt {α κ ι : Type*} [Fintype κ] [Fintype ι]
    (w : κ → ℝ) (x : κ → α) (p : ι → α → ℝ) (deg : ι → ℕ) (h : ℝ → ℝ)
    {lam : ℝ} {mu : ι → ℝ} (hlam : 0 ≤ lam) (hmu : ∀ j, 0 ≤ mu j)
    (n : ℕ) (f : α → ℝ) {k : ℕ}
    (hk : (Finset.univ.filter fun j ↦ lam * mu j < |Quadrature.quadInner w x f (p j)|).card ≤ k) :
    (lassoSupport w x p lam mu f).card ≤ k ∧
      (hybridSupport w x p deg h lam mu n f).card ≤ k := by
  have hsub : lassoSupport w x p lam mu f ⊆
      Finset.univ.filter fun j ↦ lam * mu j < |Quadrature.quadInner w x f (p j)| := by
    intro j hj
    rw [mem_lassoSupport_iff] at hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j, ?_⟩
    by_contra hle
    exact hj ((lassoHyperinterp_coeff_eq_zero_iff w x p hlam hmu f j).mpr (not_lt.mp hle))
  have h1 : (lassoSupport w x p lam mu f).card ≤ k := (Finset.card_le_card hsub).trans hk
  exact ⟨h1, (hybridSupport_card_le_lassoSupport w x p deg h lam mu n f).trans h1⟩

end HybridHyperinterpolation

end Papers.arxiv_2403_05733

end
