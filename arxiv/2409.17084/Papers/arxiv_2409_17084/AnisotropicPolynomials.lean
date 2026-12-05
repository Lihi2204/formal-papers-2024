module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miltiadis Poursanidis, Patrick Link, Jochen
   Schmid, Uwe Teicher, "Incorporating Shape Knowledge into Regression Models",
   arXiv:2409.17084 (v1), https://arxiv.org/abs/2409.17084v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Function

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anisotropic Polynomial Feature Maps, Box Scaling, Reference Grids, and the Artificial Benchmark

This module formalizes, under standard Lean axioms, the concrete geometric domains, affine
min--max box scaling, equidistant reference grids, anisotropic multivariate polynomial feature
maps, exact polynomial basis dimensions, and the five-dimensional artificial ground-truth benchmark
function studied in *Incorporating Shape Knowledge into Regression Models* (`arXiv:2409.17084v1`).

## Main declarations

- `Papers.arxiv_2409_17084.unitCube`, `Papers.arxiv_2409_17084.paramBox`,
  `Papers.arxiv_2409_17084.symmParamBox`, `Papers.arxiv_2409_17084.inputBox`: compact convex
  input cubes, parameter boxes, and physical input boxes in Euclidean space, together with
  nonemptiness of the interior of `[0, 1]^d` (`interior_unitCube_nonempty`).
- `Papers.arxiv_2409_17084.scaleToUnitCube`, `Papers.arxiv_2409_17084.scaleFromUnitCube`,
  `Papers.arxiv_2409_17084.millingLo`, `Papers.arxiv_2409_17084.millingHi`: affine min--max
  bijection between `[lo_1, hi_1] × ⋯ × [lo_d, hi_d]` and `[0, 1]^d` (`bijOn_scaleToUnitCube`),
  instantiated on the physical milling box `[0.07, 0.5] × [100, 1000] × [0.025, 0.25]`
  (`bijOn_millingScaleToUnitCube`).
- `Papers.arxiv_2409_17084.equidistantAxisPoints`, `Papers.arxiv_2409_17084.equidistantGrid`:
  finite equidistant tensor-product reference grids inside `[0, 1]^d`.
- `Papers.arxiv_2409_17084.anisotropicMonomials`, `Papers.arxiv_2409_17084.evalMonomial`,
  `Papers.arxiv_2409_17084.monomialFeatureMap`,
  `Papers.arxiv_2409_17084.anisotropicFeatureMap`: anisotropic polynomial multi-index sets,
  smooth monomial evaluation, smooth feature mappings, exact coordinate Fréchet derivatives
  (`fderiv_evalMonomial_single`), and exact basis dimensions `54`, `136`, `19`, and `20`
  (`card_pressHardeningMonomials`, `card_brushingMonomials`, `card_millingMonomials`,
  `card_isotropicDegreeThreeMonomials`).
- `Papers.arxiv_2409_17084.toyComp1`..`Papers.arxiv_2409_17084.toyComp5`,
  `Papers.arxiv_2409_17084.toyFunc`, `Papers.arxiv_2409_17084.toyFuncPrinted`,
  `Papers.arxiv_2409_17084.IsAdditivelySeparableOn`: the artificial benchmark function on
  `[0, 1]^5`, its polynomial/non-polynomial univariate structure, smoothness, range bounds
  `[0.087, 0.8]`, monotonicity, strict antitonicity, strict convexity, and exact `49 / 324`
  rebound inequalities.

## Source correspondence

- `author.tex`, `\label{sec:realworldexamples}` (equidistant `20`-point-per-axis SIAMOR reference
  grid): `equidistantAxisPoints`, `equidistantGrid`, `equidistantGrid_subset_unitCube`,
  `finite_equidistantGrid`, `card_equidistantAxisPoints`.
- `author.tex`, `\label{sec:presshardening}` (unit-cube input space `[0, 1]^4`, anisotropic degrees
  `(4, 1, 3, 4)`, parameter box `[-10^5, 10^5]^{54}`): `unitCube`, `symmParamBox`,
  `anisotropicMonomials`, `anisotropicFeatureMap`, `card_pressHardeningMonomials`.
- `author.tex`, `\label{sec:brushing}` (unit-cube input space `[0, 1]^5`, anisotropic degrees
  `(1, 5, 2, 2, 2)`, parameter box `[-10^5, 10^5]^{136}`): `card_brushingMonomials`.
- `author.tex`, `\label{sec:milling}` (physical box `[0.07, 0.5] × [100, 1000] × [0.025, 0.25]`,
  anisotropic degrees `(3, 2, 3)`): `millingLo`, `millingHi`, `bijOn_millingScaleToUnitCube`,
  `card_millingMonomials`, `card_isotropicDegreeThreeMonomials`,
  `sdiff_isotropic_millingMonomials`.
- `author.tex`, `\label{sec:artificialexample}` (ground-truth function `f^{\mathrm{toy}}` on
  `[0, 1]^5`): `toyComp1`..`toyComp5`, `toyFunc`, `toyFuncPrinted`,
  `isAdditivelySeparableOn_toyFunc`, `not_isAdditivelySeparableOn_toyFuncPrinted`,
  `not_exists_polynomial_eqOn_toyComp2`, `contDiffOn_toyFunc`, `toyFunc_bounds_of_mem_unitCube`,
  `monotoneOn_toyComp1`, `strictAntiOn_toyComp2`, `strictConvexOn_toyComp2`,
  `strictAntiOn_toyComp5`, `strictConvexOn_toyComp5`, `toyComp3_rebound`, `toyComp4_rebound`.

## Formalization Notes

1. In `author.tex`, `\label{sec:milling}` (line 323), the anisotropic polynomial with per-axis
   degree bounds `(3, 2, 3)` (and total degree at most `3`) has `19` basis monomials
   (`card_millingMonomials`), whereas the text writes `W = [-10^5, 10^5]^{20}`, matching the
   isotropic degree-`3` count `20` (`card_isotropicDegreeThreeMonomials`); the single excluded
   monomial is `(0, 3, 0)` (`sdiff_isotropic_millingMonomials`).
2. In `author.tex`, `\label{sec:artificialexample}` (lines 380--382), the displayed formulas for
   `f_4^{\mathrm{toy}}(x_4)` and `f_5^{\mathrm{toy}}(x_5)` contain subscript typos referencing
   `x_3` and `x_4` (`f_4^{\mathrm{toy}}(x_4) = 0.02(x_4 - 0.6)^2(x_3 - 2.4)^2` and
   `f_5^{\mathrm{toy}}(x_5) = 0.02(x_4 - 1.1)^2(x_3 - 3)^2`). Under the literally printed sum
   (`toyFuncPrinted`), the resulting function is neither additively separable on `[0, 1]^5`
   (`not_isAdditivelySeparableOn_toyFuncPrinted`) nor dependent on the fifth coordinate
   (`toyFuncPrinted_indep_coord4`). Both `toyFuncPrinted` and the coordinate-consistent additively
   separable benchmark `toyFunc` are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2409_17084

/-! ### Unit-cube domains, parameter boxes, min–max scaling, and equidistant grids -/

section BoxesAndGrids

/-- The standard `d`-dimensional unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (d : ℕ) : unitCube d = {x | ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- An axis-aligned box `[lo, hi]^ι` in the parameter space `EuclideanSpace ℝ ι`. -/
def paramBox (ι : Type*) (lo hi : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {w | ∀ i : ι, w i ∈ Set.Icc lo hi}

/-- Definitional unfolding of `paramBox`. -/
theorem paramBox_def (ι : Type*) (lo hi : ℝ) :
    paramBox ι lo hi = {w | ∀ i : ι, w i ∈ Set.Icc lo hi} := rfl

@[simp, grind =]
theorem mem_paramBox_iff {ι : Type*} {lo hi : ℝ} {w : EuclideanSpace ℝ ι} :
    w ∈ paramBox ι lo hi ↔ ∀ i : ι, w i ∈ Set.Icc lo hi := Iff.rfl

/-- A symmetric parameter box `[-B, B]^ι` in `EuclideanSpace ℝ ι`. -/
def symmParamBox (ι : Type*) (B : ℝ) : Set (EuclideanSpace ℝ ι) := paramBox ι (-B) B

/-- Definitional unfolding of `symmParamBox`. -/
theorem symmParamBox_def (ι : Type*) (B : ℝ) : symmParamBox ι B = paramBox ι (-B) B := rfl

@[simp, grind =]
theorem mem_symmParamBox_iff {ι : Type*} {B : ℝ} {w : EuclideanSpace ℝ ι} :
    w ∈ symmParamBox ι B ↔ ∀ i : ι, w i ∈ Set.Icc (-B) B := Iff.rfl

/-- An axis-aligned physical input box `∏ j, [lo j, hi j]` in `EuclideanSpace ℝ (Fin d)`. -/
def inputBox {d : ℕ} (lo hi : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ Set.Icc (lo j) (hi j)}

/-- Definitional unfolding of `inputBox`. -/
theorem inputBox_def {d : ℕ} (lo hi : Fin d → ℝ) :
    inputBox lo hi = {x | ∀ j : Fin d, x j ∈ Set.Icc (lo j) (hi j)} := rfl

@[simp, grind =]
theorem mem_inputBox_iff {d : ℕ} {lo hi : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ inputBox lo hi ↔ ∀ j : Fin d, x j ∈ Set.Icc (lo j) (hi j) := Iff.rfl

/-- Every parameter box `[lo, hi]^ι` is compact. -/
theorem isCompact_paramBox (ι : Type*) (lo hi : ℝ) : IsCompact (paramBox ι lo hi) := by
  have heq : paramBox ι lo hi =
      (EuclideanSpace.equiv ι ℝ).symm '' Set.pi Set.univ (fun _ : ι ↦ Set.Icc lo hi) := by
    ext w
    exact ⟨fun hw ↦ ⟨w.ofLp, fun i _ ↦ hw i, rfl⟩, fun ⟨f, hf, h⟩ i ↦ h ▸ hf i (Set.mem_univ i)⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (EuclideanSpace.equiv ι ℝ).symm.continuous

/-- Every parameter box `[lo, hi]^ι` is convex. -/
theorem convex_paramBox (ι : Type*) (lo hi : ℝ) : Convex ℝ (paramBox ι lo hi) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc lo hi (hx i) (hy i) ha hb hab

/-- A parameter box `[lo, hi]^ι` is nonempty whenever `lo ≤ hi`. -/
theorem nonempty_paramBox (ι : Type*) {lo hi : ℝ} (h : lo ≤ hi) : (paramBox ι lo hi).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : ι ↦ lo), fun _ ↦ ⟨le_rfl, h⟩⟩

/-- Every symmetric parameter box `[-B, B]^ι` is compact. -/
theorem isCompact_symmParamBox (ι : Type*) (B : ℝ) : IsCompact (symmParamBox ι B) :=
  isCompact_paramBox ι (-B) B

/-- Every symmetric parameter box `[-B, B]^ι` is convex. -/
theorem convex_symmParamBox (ι : Type*) (B : ℝ) : Convex ℝ (symmParamBox ι B) :=
  convex_paramBox ι (-B) B

/-- The zero parameter vector lies in `[-B, B]^ι` whenever `0 ≤ B`. -/
theorem zero_mem_symmParamBox (ι : Type*) {B : ℝ} (hB : 0 ≤ B) :
    (0 : EuclideanSpace ℝ ι) ∈ symmParamBox ι B :=
  fun _ ↦ ⟨by simpa using neg_nonpos.mpr hB, by simpa using hB⟩

/-- A symmetric parameter box `[-B, B]^ι` is nonempty whenever `0 ≤ B`. -/
theorem nonempty_symmParamBox (ι : Type*) {B : ℝ} (hB : 0 ≤ B) : (symmParamBox ι B).Nonempty :=
  ⟨0, zero_mem_symmParamBox ι hB⟩

/-- Every physical input box `∏ j, [lo j, hi j]` in `EuclideanSpace ℝ (Fin d)` is compact. -/
theorem isCompact_inputBox {d : ℕ} (lo hi : Fin d → ℝ) : IsCompact (inputBox lo hi) := by
  have heq : inputBox lo hi =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        Set.pi Set.univ (fun j : Fin d ↦ Set.Icc (lo j) (hi j)) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun j _ ↦ hx j, rfl⟩, fun ⟨f, hf, h⟩ j ↦ h ▸ hf j (Set.mem_univ j)⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

/-- Every physical input box `∏ j, [lo j, hi j]` is convex. -/
theorem convex_inputBox {d : ℕ} (lo hi : Fin d → ℝ) : Convex ℝ (inputBox lo hi) :=
  fun _ hx _ hy _ _ ha hb hab j ↦ convex_Icc (lo j) (hi j) (hx j) (hy j) ha hb hab

/-- A physical input box `∏ j, [lo j, hi j]` is nonempty whenever `∀ j, lo j ≤ hi j`. -/
theorem nonempty_inputBox {d : ℕ} {lo hi : Fin d → ℝ} (h : ∀ j : Fin d, lo j ≤ hi j) :
    (inputBox lo hi).Nonempty :=
  ⟨WithLp.toLp 2 lo, fun j ↦ ⟨le_rfl, h j⟩⟩

/-- The unit cube `[0, 1]^d` is compact. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := isCompact_paramBox (Fin d) 0 1

/-- The unit cube `[0, 1]^d` is convex. -/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := convex_paramBox (Fin d) 0 1

/-- The origin belongs to the unit cube `[0, 1]^d`. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The unit cube `[0, 1]^d` is nonempty. -/
theorem nonempty_unitCube (d : ℕ) : (unitCube d).Nonempty := ⟨0, zero_mem_unitCube d⟩

/-- The geometric center `(1 / 2, …, 1 / 2)` of the unit cube `[0, 1]^d`. -/
noncomputable def unitCubeCenter (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))

@[simp, grind =]
theorem unitCubeCenter_apply {d : ℕ} (j : Fin d) : unitCubeCenter d j = (1 / 2 : ℝ) := rfl

/-- The center `(1 / 2, …, 1 / 2)` lies in the topological interior of `[0, 1]^d`. -/
theorem unitCubeCenter_mem_interior (d : ℕ) :
    unitCubeCenter d ∈ interior (unitCube d) := by
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j) ⁻¹' Set.Ioo (0 : ℝ) 1
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun j ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hU_sub : U ⊆ unitCube d := by
    intro x hx j
    exact Set.Ioo_subset_Icc_self (Set.mem_iInter.mp hx j)
  have hc : unitCubeCenter d ∈ U := by
    refine Set.mem_iInter.mpr fun j ↦ ?_
    change (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    norm_num
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, hc⟩

/-- The unit cube `[0, 1]^d` has nonempty topological interior for every dimension `d`. -/
theorem interior_unitCube_nonempty (d : ℕ) : (interior (unitCube d)).Nonempty :=
  ⟨unitCubeCenter d, unitCubeCenter_mem_interior d⟩

/-- Coordinatewise affine min–max scaling from `∏ j, [lo j, hi j]` to the unit cube `[0, 1]^d`. -/
noncomputable def scaleToUnitCube {d : ℕ} (lo hi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ (x j - lo j) / (hi j - lo j))

/-- Definitional unfolding of `scaleToUnitCube`. -/
theorem scaleToUnitCube_def {d : ℕ} (lo hi : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    scaleToUnitCube lo hi x = WithLp.toLp 2 (fun j ↦ (x j - lo j) / (hi j - lo j)) :=
  rfl

@[simp, grind =]
theorem scaleToUnitCube_apply {d : ℕ} (lo hi : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    scaleToUnitCube lo hi x j = (x j - lo j) / (hi j - lo j) :=
  rfl

/-- Inverse affine scaling from the unit cube `[0, 1]^d` back to `∏ j, [lo j, hi j]`. -/
noncomputable def scaleFromUnitCube {d : ℕ} (lo hi : Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ lo j + (hi j - lo j) * u j)

/-- Definitional unfolding of `scaleFromUnitCube`. -/
theorem scaleFromUnitCube_def {d : ℕ} (lo hi : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    scaleFromUnitCube lo hi u = WithLp.toLp 2 (fun j ↦ lo j + (hi j - lo j) * u j) :=
  rfl

@[simp, grind =]
theorem scaleFromUnitCube_apply {d : ℕ} (lo hi : Fin d → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    scaleFromUnitCube lo hi u j = lo j + (hi j - lo j) * u j :=
  rfl

/-- `scaleFromUnitCube` is a left inverse to `scaleToUnitCube` when `∀ j, lo j < hi j`. -/
theorem scaleFromUnitCube_scaleToUnitCube {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ j : Fin d, lo j < hi j) (x : EuclideanSpace ℝ (Fin d)) :
    scaleFromUnitCube lo hi (scaleToUnitCube lo hi x) = x := by
  ext j
  have hne : hi j - lo j ≠ 0 := sub_ne_zero.mpr (h j).ne'
  simp only [scaleFromUnitCube_apply, scaleToUnitCube_apply, mul_div_cancel₀ _ hne,
    add_sub_cancel]

/-- `scaleFromUnitCube` is a right inverse to `scaleToUnitCube` when `∀ j, lo j < hi j`. -/
theorem scaleToUnitCube_scaleFromUnitCube {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ j : Fin d, lo j < hi j) (u : EuclideanSpace ℝ (Fin d)) :
    scaleToUnitCube lo hi (scaleFromUnitCube lo hi u) = u := by
  ext j
  have hne : hi j - lo j ≠ 0 := sub_ne_zero.mpr (h j).ne'
  simp [mul_div_cancel_left₀ _ hne]

/-- Min–max scaling maps `inputBox lo hi` into `unitCube d` when `∀ j, lo j < hi j`. -/
theorem mapsTo_scaleToUnitCube {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ j : Fin d, lo j < hi j) :
    Set.MapsTo (scaleToUnitCube lo hi) (inputBox lo hi) (unitCube d) := by
  intro x hx j
  have hpos : 0 < hi j - lo j := sub_pos.mpr (h j)
  rcases hx j with ⟨hlo, hhi⟩
  refine ⟨div_nonneg (sub_nonneg.mpr hlo) hpos.le, ?_⟩
  exact (div_le_one hpos).mpr (by linarith)

/-- Inverse min–max scaling maps `unitCube d` into `inputBox lo hi` when `∀ j, lo j ≤ hi j`. -/
theorem mapsTo_scaleFromUnitCube {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ j : Fin d, lo j ≤ hi j) :
    Set.MapsTo (scaleFromUnitCube lo hi) (unitCube d) (inputBox lo hi) := by
  intro u hu j
  have hnonneg : 0 ≤ hi j - lo j := sub_nonneg.mpr (h j)
  rcases hu j with ⟨hu0, hu1⟩
  refine ⟨?_, ?_⟩
  · have hmul : 0 ≤ (hi j - lo j) * u j := mul_nonneg hnonneg hu0
    simp only [scaleFromUnitCube_apply]
    linarith
  · have hmul : (hi j - lo j) * u j ≤ (hi j - lo j) * 1 :=
      mul_le_mul_of_nonneg_left hu1 hnonneg
    simp only [scaleFromUnitCube_apply]
    linarith

/-- Min–max scaling restricts to a bijection from `inputBox lo hi` onto `unitCube d` whenever
all box widths are strictly positive (`∀ j, lo j < hi j`). -/
theorem bijOn_scaleToUnitCube {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ j : Fin d, lo j < hi j) :
    Set.BijOn (scaleToUnitCube lo hi) (inputBox lo hi) (unitCube d) := by
  refine ⟨mapsTo_scaleToUnitCube h, ?_, ?_⟩
  · intro x _ y _ hxy
    calc
      x = scaleFromUnitCube lo hi (scaleToUnitCube lo hi x) :=
        (scaleFromUnitCube_scaleToUnitCube h x).symm
      _ = scaleFromUnitCube lo hi (scaleToUnitCube lo hi y) := by rw [hxy]
      _ = y := scaleFromUnitCube_scaleToUnitCube h y
  · intro u hu
    exact ⟨scaleFromUnitCube lo hi u,
      mapsTo_scaleFromUnitCube (fun j ↦ (h j).le) hu,
      scaleToUnitCube_scaleFromUnitCube h u⟩

/-- Lower physical bounds `(0.07, 100, 0.025)` for the milling parameters `(μ, v_c, f_z)`. -/
noncomputable def millingLo : Fin 3 → ℝ :=
  ![7 / 100, 100, 25 / 1000]

theorem millingLo_def : millingLo = ![7 / 100, 100, 25 / 1000] := rfl

/-- Upper physical bounds `(0.5, 1000, 0.25)` for the milling parameters `(μ, v_c, f_z)`. -/
noncomputable def millingHi : Fin 3 → ℝ :=
  ![1 / 2, 1000, 1 / 4]

theorem millingHi_def : millingHi = ![1 / 2, 1000, 1 / 4] := rfl

/-- Physical input domain `[0.07, 0.5] × [100, 1000] × [0.025, 0.25]` for the milling task. -/
noncomputable def millingInputBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  inputBox millingLo millingHi

theorem millingInputBox_def : millingInputBox = inputBox millingLo millingHi := rfl

/-- Every coordinate of the milling physical box has strictly positive width. -/
theorem millingLo_lt_millingHi : ∀ j : Fin 3, millingLo j < millingHi j := by
  intro j
  match j with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => norm_num [millingLo, millingHi]

/-- Affine min–max scaling maps the physical milling box `[0.07, 0.5] × [100, 1000] × [0.025, 0.25]`
bijectively onto the three-dimensional unit cube `[0, 1]^3`. -/
theorem bijOn_millingScaleToUnitCube :
    Set.BijOn (scaleToUnitCube millingLo millingHi) millingInputBox (unitCube 3) :=
  bijOn_scaleToUnitCube millingLo_lt_millingHi

/-- The `N` equidistant one-dimensional grid points `{k / (N - 1) : 0 ≤ k < N}` on `[0, 1]`. -/
noncomputable def equidistantAxisPoints (N : ℕ) : Finset ℝ :=
  (Finset.range N).image (fun k : ℕ ↦ (k : ℝ) / ((N - 1 : ℕ) : ℝ))

/-- Definitional unfolding of `equidistantAxisPoints`. -/
theorem equidistantAxisPoints_def (N : ℕ) :
    equidistantAxisPoints N =
      (Finset.range N).image (fun k : ℕ ↦ (k : ℝ) / ((N - 1 : ℕ) : ℝ)) :=
  rfl

@[simp, grind =]
theorem mem_equidistantAxisPoints_iff {N : ℕ} {t : ℝ} :
    t ∈ equidistantAxisPoints N ↔
      ∃ k < N, (k : ℝ) / ((N - 1 : ℕ) : ℝ) = t := by
  simp [equidistantAxisPoints]

/-- For `2 ≤ N`, the left endpoint `0` belongs to `equidistantAxisPoints N`. -/
theorem zero_mem_equidistantAxisPoints {N : ℕ} (hN : 2 ≤ N) :
    (0 : ℝ) ∈ equidistantAxisPoints N := by
  rw [mem_equidistantAxisPoints_iff]
  exact ⟨0, by omega, by simp⟩

/-- For `2 ≤ N`, the right endpoint `1` belongs to `equidistantAxisPoints N`. -/
theorem one_mem_equidistantAxisPoints {N : ℕ} (hN : 2 ≤ N) :
    (1 : ℝ) ∈ equidistantAxisPoints N := by
  rw [mem_equidistantAxisPoints_iff]
  refine ⟨N - 1, by omega, ?_⟩
  have hpos : ((N - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show N - 1 ≠ 0 by omega)
  exact div_self hpos

/-- For `2 ≤ N`, every point of `equidistantAxisPoints N` lies in `[0, 1]`. -/
theorem equidistantAxisPoints_subset_Icc {N : ℕ} (hN : 2 ≤ N) :
    (equidistantAxisPoints N : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
  intro t ht
  rcases mem_equidistantAxisPoints_iff.mp ht with ⟨k, hk, rfl⟩
  have hden : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < N - 1 by omega)
  have hkle : (k : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ N - 1 by omega)
  exact ⟨div_nonneg (Nat.cast_nonneg k) hden.le, (div_le_one hden).mpr hkle⟩

/-- For `2 ≤ N`, `equidistantAxisPoints N` has exact cardinality `N`. -/
theorem card_equidistantAxisPoints {N : ℕ} (hN : 2 ≤ N) :
    (equidistantAxisPoints N).card = N := by
  rw [equidistantAxisPoints, Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  have hden : ((N - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show N - 1 ≠ 0 by omega)
  have hab' : (a : ℝ) = (b : ℝ) := (div_left_inj₀ hden).mp hab
  exact Nat.cast_injective hab'

/-- The tensor-product equidistant reference grid in `EuclideanSpace ℝ (Fin d)` with `N` points
along each coordinate axis. -/
def equidistantGrid (d N : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, x j ∈ (equidistantAxisPoints N : Set ℝ)}

/-- Definitional unfolding of `equidistantGrid`. -/
theorem equidistantGrid_def (d N : ℕ) :
    equidistantGrid d N = {x | ∀ j : Fin d, x j ∈ (equidistantAxisPoints N : Set ℝ)} :=
  rfl

@[simp, grind =]
theorem mem_equidistantGrid_iff {d N : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ equidistantGrid d N ↔ ∀ j : Fin d, x j ∈ equidistantAxisPoints N :=
  Iff.rfl

/-- For `2 ≤ N`, the equidistant reference grid `equidistantGrid d N` is contained in `[0, 1]^d`. -/
theorem equidistantGrid_subset_unitCube (d : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    equidistantGrid d N ⊆ unitCube d :=
  fun _ hx j ↦ equidistantAxisPoints_subset_Icc hN (hx j)

/-- The equidistant reference grid `equidistantGrid d N` is a finite set. -/
theorem finite_equidistantGrid (d N : ℕ) : (equidistantGrid d N).Finite := by
  let G : Finset (Fin d → ℝ) := Fintype.piFinset (fun _ : Fin d ↦ equidistantAxisPoints N)
  have heq : equidistantGrid d N = (WithLp.toLp 2) '' (G : Set (Fin d → ℝ)) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.ofLp, Fintype.mem_piFinset.mpr hx, rfl⟩
    · rintro ⟨f, hf, rfl⟩ j
      exact Fintype.mem_piFinset.mp hf j
  rw [heq]
  exact G.finite_toSet.image (WithLp.toLp 2)

end BoxesAndGrids

/-! ### Anisotropic polynomial multi-indices, smooth feature maps, and exact dimensions -/

section AnisotropicFeatures

/-- Anisotropic polynomial multi-indices on `Fin d` with coordinatewise degree bounds `deg j`
and total degree bounded by `max_j deg j` (`Finset.univ.sup deg`). -/
def anisotropicMonomials {d : ℕ} (deg : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun j ↦ Finset.range (deg j + 1)).filter
    (fun α ↦ (∑ j, α j) ≤ Finset.univ.sup deg)

/-- Definitional unfolding of `anisotropicMonomials`. -/
theorem anisotropicMonomials_def {d : ℕ} (deg : Fin d → ℕ) :
    anisotropicMonomials deg =
      (Fintype.piFinset fun j ↦ Finset.range (deg j + 1)).filter
        (fun α ↦ (∑ j, α j) ≤ Finset.univ.sup deg) :=
  rfl

@[simp, grind =]
theorem mem_anisotropicMonomials_iff {d : ℕ} {deg : Fin d → ℕ} {α : Fin d → ℕ} :
    α ∈ anisotropicMonomials deg ↔
      (∀ j : Fin d, α j ≤ deg j) ∧ (∑ j : Fin d, α j) ≤ Finset.univ.sup deg := by
  simp only [anisotropicMonomials, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff]

/-- The constant multi-index `0` belongs to `anisotropicMonomials deg` for every degree vector. -/
theorem zero_mem_anisotropicMonomials {d : ℕ} (deg : Fin d → ℕ) :
    (0 : Fin d → ℕ) ∈ anisotropicMonomials deg := by
  rw [mem_anisotropicMonomials_iff]
  exact ⟨fun _ ↦ Nat.zero_le _, by simp⟩

/-- A pure univariate multi-index `Pi.single j m` belongs to `anisotropicMonomials deg` whenever
`m ≤ deg j`. -/
theorem single_mem_anisotropicMonomials_of_le {d : ℕ} {deg : Fin d → ℕ} {j : Fin d} {m : ℕ}
    (hm : m ≤ deg j) :
    Pi.single j m ∈ anisotropicMonomials deg := by
  rw [mem_anisotropicMonomials_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · by_cases hkj : k = j
    · subst hkj; simpa using hm
    · simp [Pi.single_eq_of_ne hkj]
  · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j))), Pi.single_eq_same]
    exact hm.trans (Finset.le_sup (Finset.mem_univ j))

/-- The linear multi-index `Pi.single j 1` belongs to `anisotropicMonomials deg` when
`1 ≤ deg j`. -/
theorem single_mem_anisotropicMonomials {d : ℕ} {deg : Fin d → ℕ} {j : Fin d}
    (hj : 1 ≤ deg j) :
    Pi.single j 1 ∈ anisotropicMonomials deg :=
  single_mem_anisotropicMonomials_of_le hj

/-- The quadratic multi-index `Pi.single j 2` belongs to `anisotropicMonomials deg` when
`2 ≤ deg j`. -/
theorem two_single_mem_anisotropicMonomials {d : ℕ} {deg : Fin d → ℕ} {j : Fin d}
    (hj : 2 ≤ deg j) :
    Pi.single j 2 ∈ anisotropicMonomials deg :=
  single_mem_anisotropicMonomials_of_le hj

/-- Evaluation of the monomial `x^α = ∏ j, (x j)^(α j)` on `EuclideanSpace ℝ (Fin d)`. -/
def evalMonomial {d : ℕ} (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, (x j) ^ (α j)

/-- Definitional unfolding of `evalMonomial`. -/
theorem evalMonomial_def {d : ℕ} (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    evalMonomial α x = ∏ j : Fin d, (x j) ^ (α j) :=
  rfl

@[simp, grind =]
theorem evalMonomial_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    evalMonomial 0 x = 1 := by
  simp [evalMonomial]

@[simp, grind =]
theorem evalMonomial_single {d : ℕ} (k : Fin d) (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    evalMonomial (Pi.single k m) x = (x k) ^ m := by
  rw [evalMonomial, Finset.prod_eq_single k]
  · simp
  · intro j _ hjk
    simp [Pi.single_eq_of_ne hjk]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- Evaluation of the linear monomial `evalMonomial (Pi.single k 1)` extracts coordinate `k`. -/
theorem evalMonomial_single_one {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    evalMonomial (Pi.single k 1) x = x k := by
  simp

/-- Evaluation of the pure quadratic monomial `evalMonomial (Pi.single k 2)` yields `(x k)^2`. -/
theorem evalMonomial_single_two {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    evalMonomial (Pi.single k 2) x = (x k) ^ 2 :=
  evalMonomial_single k 2 x

/-- Every monomial takes nonnegative values on the unit cube `[0, 1]^d`. -/
theorem evalMonomial_nonneg_of_mem_unitCube {d : ℕ} (α : Fin d → ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) :
    0 ≤ evalMonomial α x :=
  Finset.prod_nonneg fun j _ ↦ pow_nonneg (hx j).1 (α j)

/-- Every monomial is bounded above by `1` on the unit cube `[0, 1]^d`. -/
theorem evalMonomial_le_one_of_mem_unitCube {d : ℕ} (α : Fin d → ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) :
    evalMonomial α x ≤ 1 := by
  refine (Finset.prod_induction _ (fun y : ℝ ↦ 0 ≤ y ∧ y ≤ 1)
    (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩)
    ⟨zero_le_one, le_rfl⟩ ?_).2
  intro j _
  exact ⟨pow_nonneg (hx j).1 (α j), pow_le_one₀ (hx j).1 (hx j).2⟩

/-- Multivariate polynomial feature map sending `x ∈ EuclideanSpace ℝ (Fin d)` to the vector of
monomial evaluations `(x^α)_{α ∈ S}` in `EuclideanSpace ℝ ↥S`. -/
noncomputable def monomialFeatureMap {d : ℕ} (S : Finset (Fin d → ℕ))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ ↥S :=
  ∑ α : ↥S, evalMonomial α.1 x • EuclideanSpace.single α (1 : ℝ)

/-- Definitional unfolding of `monomialFeatureMap`. -/
theorem monomialFeatureMap_def {d : ℕ} (S : Finset (Fin d → ℕ))
    (x : EuclideanSpace ℝ (Fin d)) :
    monomialFeatureMap S x = ∑ α : ↥S, evalMonomial α.1 x • EuclideanSpace.single α (1 : ℝ) := rfl

@[simp, grind =]
theorem monomialFeatureMap_apply {d : ℕ} (S : Finset (Fin d → ℕ))
    (x : EuclideanSpace ℝ (Fin d)) (α : ↥S) :
    monomialFeatureMap S x α = evalMonomial α.1 x := by
  change (EuclideanSpace.proj (𝕜 := ℝ) α) (monomialFeatureMap S x) = evalMonomial α.1 x
  rw [monomialFeatureMap, map_sum]
  simp [PiLp.single_apply]

/-- Anisotropic polynomial feature map induced by the per-axis degree bounds `deg`. -/
noncomputable def anisotropicFeatureMap {d : ℕ} (deg : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ ↥(anisotropicMonomials deg) :=
  monomialFeatureMap (anisotropicMonomials deg) x

/-- Definitional unfolding of `anisotropicFeatureMap`. -/
theorem anisotropicFeatureMap_def {d : ℕ} (deg : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    anisotropicFeatureMap deg x = monomialFeatureMap (anisotropicMonomials deg) x := rfl

@[simp, grind =]
theorem anisotropicFeatureMap_apply {d : ℕ} (deg : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (α : ↥(anisotropicMonomials deg)) :
    anisotropicFeatureMap deg x α = evalMonomial α.1 x :=
  monomialFeatureMap_apply (anisotropicMonomials deg) x α

/-- Every monomial `evalMonomial α` is `C^∞`-smooth on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_evalMonomial {d : ℕ} (α : Fin d → ℕ) : ContDiff ℝ ⊤ (evalMonomial α) := by
  have heq : evalMonomial α =
      ∏ j ∈ Finset.univ, fun x : EuclideanSpace ℝ (Fin d) ↦
        (EuclideanSpace.proj (𝕜 := ℝ) j x) ^ (α j) := by
    ext x; simp [evalMonomial]
  rw [heq]
  exact Finset.prod_induction _ (fun g ↦ ContDiff ℝ ⊤ g)
    (fun _ _ hf hg ↦ hf.mul hg) contDiff_const
    (fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.pow (α j))

/-- Every monomial feature map `monomialFeatureMap S` is `C^∞`-smooth. -/
theorem contDiff_monomialFeatureMap {d : ℕ} (S : Finset (Fin d → ℕ)) :
    ContDiff ℝ ⊤ (monomialFeatureMap S) := by
  unfold monomialFeatureMap
  exact ContDiff.sum fun α _ ↦ (contDiff_evalMonomial α.1).smul contDiff_const

/-- The anisotropic polynomial feature map `anisotropicFeatureMap deg` is `C^∞`-smooth. -/
theorem contDiff_anisotropicFeatureMap {d : ℕ} (deg : Fin d → ℕ) :
    ContDiff ℝ ⊤ (anisotropicFeatureMap deg) :=
  contDiff_monomialFeatureMap (anisotropicMonomials deg)

private lemma hasDerivAt_coordLine {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j 1) t := by
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x

private lemma evalMonomial_coordLine {d : ℕ} (α : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) :
    evalMonomial α (x + t • EuclideanSpace.single j (1 : ℝ)) =
      (x j + t) ^ (α j) * ∏ k ∈ Finset.univ.erase j, (x k) ^ (α k) := by
  rw [evalMonomial, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    simp [Finset.ne_of_mem_erase hk]

/-- Exact coordinate Fréchet derivative of a monomial `evalMonomial α` along the `j`-th standard
basis vector `EuclideanSpace.single j 1`. -/
theorem fderiv_evalMonomial_single {d : ℕ} (α : Fin d → ℕ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (evalMonomial α) x (EuclideanSpace.single j 1) =
      if α j = 0 then 0
      else (α j : ℝ) * (x j) ^ (α j - 1) * ∏ k ∈ Finset.univ.erase j, (x k) ^ (α k) := by
  have hdiff : DifferentiableAt ℝ (evalMonomial α) x :=
    (contDiff_evalMonomial α).differentiable (by simp) x
  have hdiff0 : HasFDerivAt (evalMonomial α) (fderiv ℝ (evalMonomial α) x)
      (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
    simpa using hdiff.hasFDerivAt
  have hchain : HasDerivAt (evalMonomial α ∘ fun t : ℝ ↦ x + t • EuclideanSpace.single j 1)
      (fderiv ℝ (evalMonomial α) x (EuclideanSpace.single j 1)) 0 :=
    hdiff0.comp_hasDerivAt 0 (hasDerivAt_coordLine x j 0)
  let C : ℝ := ∏ k ∈ Finset.univ.erase j, (x k) ^ (α k)
  let u : ℝ := x.ofLp j
  have hfun : (evalMonomial α ∘ fun t : ℝ ↦ x + t • EuclideanSpace.single j 1) =
      (fun t : ℝ ↦ (t + u) ^ (α j) * C) := by
    ext t; simpa [u, add_comm] using evalMonomial_coordLine α x j t
  rw [hfun] at hchain
  by_cases h0 : α j = 0
  · simp only [h0, ite_true, pow_zero, one_mul] at hchain ⊢
    exact hchain.unique (hasDerivAt_const 0 C)
  · simp only [h0, ite_false]
    have hpow : HasDerivAt (fun t : ℝ ↦ (t + u) ^ (α j))
        ((α j : ℝ) * ((0 : ℝ) + u) ^ (α j - 1) * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).add_const u).pow (α j)
    have hmul := hpow.mul_const C
    rw [hchain.unique hmul]
    simp [u, C]

/-- On the unit cube `[0, 1]^d`, every monomial has nonnegative first coordinate derivative along
every axis `j`. -/
theorem fderiv_evalMonomial_single_nonneg_of_mem_unitCube {d : ℕ} (α : Fin d → ℕ) (j : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) :
    0 ≤ fderiv ℝ (evalMonomial α) x (EuclideanSpace.single j 1) := by
  rw [fderiv_evalMonomial_single]
  split_ifs with h0
  · exact le_rfl
  · refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hx j).1 _)) ?_
    exact Finset.prod_nonneg fun k _ ↦ pow_nonneg (hx k).1 _

/-- First coordinate derivative of the constant monomial `evalMonomial 0` vanishes. -/
@[simp]
theorem fderiv_evalMonomial_zero_single {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (evalMonomial 0) x (EuclideanSpace.single j 1) = 0 := by
  simp [fderiv_evalMonomial_single]

/-- Second coordinate derivative of the constant monomial `evalMonomial 0` vanishes. -/
theorem second_fderiv_evalMonomial_zero_single {d : ℕ} (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (evalMonomial 0) y (EuclideanSpace.single j 1))
      x (EuclideanSpace.single j 1) = 0 := by
  simp

/-- First coordinate derivative of the linear monomial `evalMonomial (Pi.single k 1)` along
axis `j`. -/
@[simp]
theorem fderiv_evalMonomial_single_one_single {d : ℕ} (k j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (evalMonomial (Pi.single k 1)) x (EuclideanSpace.single j 1) =
      if k = j then 1 else 0 := by
  have heq : evalMonomial (Pi.single k 1) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) k) := by
    ext y; simp
  rw [heq, (EuclideanSpace.proj (𝕜 := ℝ) k).fderiv]
  simp [PiLp.single_apply]

/-- Second coordinate derivative of the linear monomial `evalMonomial (Pi.single k 1)` along
axis `j` vanishes identically. -/
theorem second_fderiv_evalMonomial_single_one_single {d : ℕ} (k j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (evalMonomial (Pi.single k 1)) y (EuclideanSpace.single j 1))
      x (EuclideanSpace.single j 1) = 0 := by
  simp

/-- First coordinate derivative of the pure quadratic monomial `evalMonomial (Pi.single k 2)`
along axis `j`. -/
@[simp]
theorem fderiv_evalMonomial_single_two_single {d : ℕ} (k j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (evalMonomial (Pi.single k 2)) x (EuclideanSpace.single j 1) =
      if k = j then 2 * x j else 0 := by
  rw [fderiv_evalMonomial_single]
  by_cases hkj : k = j
  · subst hkj
    have hprod : (∏ i ∈ Finset.univ.erase k, (x i) ^ (Pi.single k 2 i)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), pow_zero]
    simp [hprod]
  · simp [hkj]

/-- Second coordinate derivative of the pure quadratic monomial `evalMonomial (Pi.single k 2)`
along axis `j`: equals `2` when `k = j` and `0` otherwise. -/
theorem second_fderiv_evalMonomial_single_two_single {d : ℕ} (k j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (evalMonomial (Pi.single k 2)) y (EuclideanSpace.single j 1))
      x (EuclideanSpace.single j 1) = if k = j then 2 else 0 := by
  simp only [fderiv_evalMonomial_single_two_single]
  by_cases hkj : k = j
  · subst hkj
    simp only [ite_true]
    change fderiv ℝ (⇑((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) k)) x
      (EuclideanSpace.single k 1) = 2
    rw [ContinuousLinearMap.fderiv]
    simp
  · simp [hkj]

/-- Coordinatewise evaluation of the Fréchet derivative of `monomialFeatureMap S`. -/
@[simp]
theorem fderiv_monomialFeatureMap_apply {d : ℕ} (S : Finset (Fin d → ℕ))
    (x v : EuclideanSpace ℝ (Fin d)) (α : ↥S) :
    fderiv ℝ (monomialFeatureMap S) x v α = fderiv ℝ (evalMonomial α.1) x v := by
  have hdiff : DifferentiableAt ℝ (monomialFeatureMap S) x :=
    (contDiff_monomialFeatureMap S).differentiable (by simp) x
  have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp x hdiff.hasFDerivAt
  have heq : (EuclideanSpace.proj (𝕜 := ℝ) α ∘ monomialFeatureMap S) = evalMonomial α.1 := by
    ext y; simp
  rw [heq] at hcomp
  exact (hcomp.fderiv ▸ rfl)

/-- Coordinatewise evaluation of the second directional Fréchet derivative of
`monomialFeatureMap S`. -/
@[simp]
theorem second_fderiv_monomialFeatureMap_apply {d : ℕ} (S : Finset (Fin d → ℕ))
    (x v w : EuclideanSpace ℝ (Fin d)) (α : ↥S) :
    fderiv ℝ (fun y ↦ fderiv ℝ (monomialFeatureMap S) y v) x w α =
      fderiv ℝ (fun y ↦ fderiv ℝ (evalMonomial α.1) y v) x w := by
  have hfun : ContDiff ℝ ⊤ (fun y ↦ fderiv ℝ (monomialFeatureMap S) y v) := by
    have hf : ContDiff ℝ ⊤ (fderiv ℝ (monomialFeatureMap S)) :=
      (contDiff_monomialFeatureMap S).fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ↥S) v).contDiff.comp hf
  have hdiff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (monomialFeatureMap S) y v) x :=
    hfun.differentiable (by simp) x
  have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) α).hasFDerivAt.comp x hdiff.hasFDerivAt
  have heq : (EuclideanSpace.proj (𝕜 := ℝ) α ∘
      fun y ↦ fderiv ℝ (monomialFeatureMap S) y v) =
      fun y ↦ fderiv ℝ (evalMonomial α.1) y v := by
    ext y; simp
  rw [heq] at hcomp
  exact (hcomp.fderiv ▸ rfl)

@[simp]
theorem fderiv_anisotropicFeatureMap_apply {d : ℕ} (deg : Fin d → ℕ)
    (x v : EuclideanSpace ℝ (Fin d)) (α : ↥(anisotropicMonomials deg)) :
    fderiv ℝ (anisotropicFeatureMap deg) x v α = fderiv ℝ (evalMonomial α.1) x v :=
  fderiv_monomialFeatureMap_apply (anisotropicMonomials deg) x v α

@[simp]
theorem second_fderiv_anisotropicFeatureMap_apply {d : ℕ} (deg : Fin d → ℕ)
    (x v w : EuclideanSpace ℝ (Fin d)) (α : ↥(anisotropicMonomials deg)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (anisotropicFeatureMap deg) y v) x w α =
      fderiv ℝ (fun y ↦ fderiv ℝ (evalMonomial α.1) y v) x w :=
  second_fderiv_monomialFeatureMap_apply (anisotropicMonomials deg) x v w α

/-- Auxiliary multi-index family with coordinate bounds `deg j` and explicit total-degree cap `M`,
used to evaluate anisotropic basis dimensions recursively without large finite enumerations. -/
private def boundedDegreeMonomials {d : ℕ} (deg : Fin d → ℕ) (M : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun j ↦ Finset.range (deg j + 1)).filter (fun α ↦ (∑ j, α j) ≤ M)

private lemma anisotropicMonomials_eq_boundedDegreeMonomials {d : ℕ} (deg : Fin d → ℕ) :
    anisotropicMonomials deg = boundedDegreeMonomials deg (Finset.univ.sup deg) :=
  rfl

private lemma mem_boundedDegreeMonomials_iff {d : ℕ} {deg : Fin d → ℕ} {M : ℕ} {α : Fin d → ℕ} :
    α ∈ boundedDegreeMonomials deg M ↔
      (∀ j : Fin d, α j ≤ deg j) ∧ (∑ j : Fin d, α j) ≤ M := by
  simp only [boundedDegreeMonomials, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff]

private lemma card_boundedDegreeMonomials_zero (deg : Fin 0 → ℕ) (M : ℕ) :
    (boundedDegreeMonomials deg M).card = 1 := by
  have huniv : boundedDegreeMonomials deg M = Finset.univ := by
    ext α
    simp only [mem_boundedDegreeMonomials_iff, Finset.mem_univ, iff_true]
    exact ⟨fun j ↦ Fin.elim0 j, by simp⟩
  rw [huniv, Finset.card_univ]
  simp

private lemma card_boundedDegreeMonomials_succ {d : ℕ} (deg : Fin (d + 1) → ℕ) (M : ℕ) :
    (boundedDegreeMonomials deg M).card =
      ∑ k ∈ Finset.range (min (deg 0) M + 1),
        (boundedDegreeMonomials (Fin.tail deg) (M - k)).card := by
  let slice : ℕ → Finset (Fin (d + 1) → ℕ) := fun k ↦
    (boundedDegreeMonomials (Fin.tail deg) (M - k)).map
      ⟨Fin.cons k, Fin.cons_right_injective (α := fun _ : Fin (d + 1) ↦ ℕ) k⟩
  have hpart : boundedDegreeMonomials deg M =
      (Finset.range (min (deg 0) M + 1)).biUnion slice := by
    ext α
    simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff, le_min_iff, slice,
      Finset.mem_map, Function.Embedding.coeFn_mk, mem_boundedDegreeMonomials_iff]
    constructor
    · intro ⟨hdeg, hsum⟩
      rw [Fin.sum_univ_succ] at hsum
      refine ⟨α 0, ⟨hdeg 0, by omega⟩, Fin.tail α, ⟨fun i ↦ hdeg i.succ, ?_⟩,
        Fin.cons_self_tail α⟩
      change (∑ i : Fin d, α i.succ) ≤ M - α 0
      omega
    · rintro ⟨k, ⟨hkdeg, hkM⟩, β, ⟨hβdeg, hβsum⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · intro j
        refine Fin.cases ?_ ?_ j
        · simpa using hkdeg
        · intro i
          simpa [Fin.tail] using hβdeg i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [slice]
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun α h₁ h₂ ↦ hne ?_
    rcases Finset.mem_map.mp h₁ with ⟨β₁, _, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨β₂, _, hcons⟩
    have h0 := congrArg (fun f : Fin (d + 1) → ℕ ↦ f 0) hcons
    simpa using h0.symm

/-- The press-hardening anisotropic polynomial basis with degree bounds `(4, 1, 3, 4)` has exact
dimension `54`. -/
theorem card_pressHardeningMonomials :
    (anisotropicMonomials ![4, 1, 3, 4]).card = 54 := by
  have hsup : (Finset.univ : Finset (Fin 4)).sup ![4, 1, 3, 4] = 4 := by decide
  rw [anisotropicMonomials_eq_boundedDegreeMonomials, hsup]
  simp only [card_boundedDegreeMonomials_succ, card_boundedDegreeMonomials_zero,
    Matrix.cons_val_zero]
  decide

/-- The brushing and artificial-example anisotropic polynomial basis with degree bounds
`(1, 5, 2, 2, 2)` has exact dimension `136`. -/
theorem card_brushingMonomials :
    (anisotropicMonomials ![1, 5, 2, 2, 2]).card = 136 := by
  have hsup : (Finset.univ : Finset (Fin 5)).sup ![1, 5, 2, 2, 2] = 5 := by decide
  rw [anisotropicMonomials_eq_boundedDegreeMonomials, hsup]
  simp only [card_boundedDegreeMonomials_succ, card_boundedDegreeMonomials_zero,
    Matrix.cons_val_zero]
  decide

/-- The milling anisotropic polynomial basis with degree bounds `(3, 2, 3)` has exact dimension
`19`. -/
theorem card_millingMonomials :
    (anisotropicMonomials ![3, 2, 3]).card = 19 := by
  have hsup : (Finset.univ : Finset (Fin 3)).sup ![3, 2, 3] = 3 := by decide
  rw [anisotropicMonomials_eq_boundedDegreeMonomials, hsup]
  simp only [card_boundedDegreeMonomials_succ, card_boundedDegreeMonomials_zero,
    Matrix.cons_val_zero]
  decide

/-- The isotropic three-variable degree-`3` polynomial basis `(3, 3, 3)` has exact dimension
`20`. -/
theorem card_isotropicDegreeThreeMonomials :
    (anisotropicMonomials ![3, 3, 3]).card = 20 := by
  have hsup : (Finset.univ : Finset (Fin 3)).sup ![3, 3, 3] = 3 := by decide
  rw [anisotropicMonomials_eq_boundedDegreeMonomials, hsup]
  simp only [card_boundedDegreeMonomials_succ, card_boundedDegreeMonomials_zero,
    Matrix.cons_val_zero]
  decide

/-- The isotropic degree-`3` multi-index set `anisotropicMonomials ![3, 3, 3]` differs from the
anisotropic milling multi-index set `anisotropicMonomials ![3, 2, 3]` by the single pure-cubic
multi-index `![0, 3, 0]`. -/
theorem sdiff_isotropic_millingMonomials :
    anisotropicMonomials ![3, 3, 3] \ anisotropicMonomials ![3, 2, 3] = {![0, 3, 0]} := by
  have hsup₁ : (Finset.univ : Finset (Fin 3)).sup ![3, 3, 3] = 3 := by decide
  have hsup₂ : (Finset.univ : Finset (Fin 3)).sup ![3, 2, 3] = 3 := by decide
  ext α
  simp only [Finset.mem_sdiff, mem_anisotropicMonomials_iff, hsup₁, hsup₂,
    Finset.mem_singleton, Fin.sum_univ_three]
  constructor
  · rintro ⟨⟨hdeg, hsum⟩, hnot⟩
    have h0 : α 0 ≤ 3 := hdeg 0
    have h1 : α 1 ≤ 3 := hdeg 1
    have h2 : α 2 ≤ 3 := hdeg 2
    have hnot' : ¬ (α 1 ≤ 2) := by
      intro h1le2
      refine hnot ⟨fun j ↦ ?_, hsum⟩
      match j with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1le2
      | ⟨2, _⟩ => exact h2
    have hα : α 0 = 0 ∧ α 1 = 3 ∧ α 2 = 0 := by omega
    ext j
    match j with
    | ⟨0, _⟩ => exact hα.1
    | ⟨1, _⟩ => exact hα.2.1
    | ⟨2, _⟩ => exact hα.2.2
  · rintro rfl
    refine ⟨⟨fun j ↦ ?_, by decide⟩, fun ⟨hdeg, _⟩ ↦ ?_⟩
    · match j with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => norm_num
    · have h1 : (![0, 3, 0] : Fin 3 → ℕ) 1 ≤ 2 := hdeg 1
      norm_num at h1

end AnisotropicFeatures

/-! ### Artificial benchmark ground-truth function `f^toy` and shape analysis -/

section ArtificialBenchmark

/-- First univariate component `f_1^{\mathrm{toy}}(t) = 0.12 (t - 0.5)^3` of the artificial
benchmark function. -/
noncomputable def toyComp1 (t : ℝ) : ℝ :=
  (12 / 100) * (t - 1 / 2) ^ 3

theorem toyComp1_def (t : ℝ) : toyComp1 t = (12 / 100) * (t - 1 / 2) ^ 3 := rfl

/-- Second univariate component `f_2^{\mathrm{toy}}(t) = 0.002 / (t + 0.1)^2` of the artificial
benchmark function. -/
noncomputable def toyComp2 (t : ℝ) : ℝ :=
  (2 / 1000) / (t + 1 / 10) ^ 2

theorem toyComp2_def (t : ℝ) : toyComp2 t = (2 / 1000) / (t + 1 / 10) ^ 2 := rfl

/-- Third univariate component `f_3^{\mathrm{toy}}(t) = 0.1 (t - 0.6)^2 (t - 2.4)^2` of the
artificial benchmark function. -/
noncomputable def toyComp3 (t : ℝ) : ℝ :=
  (1 / 10) * (t - 6 / 10) ^ 2 * (t - 24 / 10) ^ 2

theorem toyComp3_def (t : ℝ) :
    toyComp3 t = (1 / 10) * (t - 6 / 10) ^ 2 * (t - 24 / 10) ^ 2 := rfl

/-- Fourth univariate component `f_4^{\mathrm{toy}}(t) = 0.02 (t - 0.6)^2 (t - 2.4)^2` of the
coordinate-consistent artificial benchmark function. -/
noncomputable def toyComp4 (t : ℝ) : ℝ :=
  (2 / 100) * (t - 6 / 10) ^ 2 * (t - 24 / 10) ^ 2

theorem toyComp4_def (t : ℝ) :
    toyComp4 t = (2 / 100) * (t - 6 / 10) ^ 2 * (t - 24 / 10) ^ 2 := rfl

/-- Fifth univariate component `f_5^{\mathrm{toy}}(t) = 0.02 (t - 1.1)^2 (t - 3)^2` of the
coordinate-consistent artificial benchmark function. -/
noncomputable def toyComp5 (t : ℝ) : ℝ :=
  (2 / 100) * (t - 11 / 10) ^ 2 * (t - 3) ^ 2

theorem toyComp5_def (t : ℝ) :
    toyComp5 t = (2 / 100) * (t - 11 / 10) ^ 2 * (t - 3) ^ 2 := rfl

/-- The coordinate-consistent additively separable ground-truth benchmark `f^{\mathrm{toy}}`
on `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def toyFunc (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  toyComp1 (x 0) + toyComp2 (x 1) + toyComp3 (x 2) + toyComp4 (x 3) + toyComp5 (x 4) + 1 / 10

/-- Definitional unfolding of `toyFunc`. -/
theorem toyFunc_def (x : EuclideanSpace ℝ (Fin 5)) :
    toyFunc x =
      toyComp1 (x 0) + toyComp2 (x 1) + toyComp3 (x 2) +
        toyComp4 (x 3) + toyComp5 (x 4) + 1 / 10 :=
  rfl

/-- The literally printed formula for `f^{\mathrm{toy}}`, retaining the mixed-coordinate factors
`(x_4 - 0.6)^2 (x_3 - 2.4)^2` and `(x_4 - 1.1)^2 (x_3 - 3)^2` (in `0`-based indexing, `x 3` and
`x 2`). -/
noncomputable def toyFuncPrinted (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  toyComp1 (x 0) + toyComp2 (x 1) + toyComp3 (x 2) +
    (2 / 100) * (x 3 - 6 / 10) ^ 2 * (x 2 - 24 / 10) ^ 2 +
    (2 / 100) * (x 3 - 11 / 10) ^ 2 * (x 2 - 3) ^ 2 + 1 / 10

/-- Definitional unfolding of `toyFuncPrinted`. -/
theorem toyFuncPrinted_def (x : EuclideanSpace ℝ (Fin 5)) :
    toyFuncPrinted x =
      toyComp1 (x 0) + toyComp2 (x 1) + toyComp3 (x 2) +
        (2 / 100) * (x 3 - 6 / 10) ^ 2 * (x 2 - 24 / 10) ^ 2 +
        (2 / 100) * (x 3 - 11 / 10) ^ 2 * (x 2 - 3) ^ 2 + 1 / 10 :=
  rfl

/-- A function `F : EuclideanSpace ℝ (Fin d) → ℝ` is additively separable on a set `S` if it can
be written on `S` as `∑ i, g i (x i) + c` for univariate component functions `g i : ℝ → ℝ` and a
constant `c : ℝ`. -/
def IsAdditivelySeparableOn {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (g : Fin d → ℝ → ℝ) (c : ℝ), ∀ x ∈ S, F x = (∑ i : Fin d, g i (x i)) + c

/-- Definitional unfolding of `IsAdditivelySeparableOn`. -/
theorem isAdditivelySeparableOn_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsAdditivelySeparableOn F S ↔
      ∃ (g : Fin d → ℝ → ℝ) (c : ℝ), ∀ x ∈ S, F x = (∑ i : Fin d, g i (x i)) + c :=
  Iff.rfl

/-- The coordinate-consistent benchmark `toyFunc` is additively separable on `[0, 1]^5`. -/
theorem isAdditivelySeparableOn_toyFunc :
    IsAdditivelySeparableOn toyFunc (unitCube 5) := by
  refine ⟨![toyComp1, toyComp2, toyComp3, toyComp4, toyComp5], 1 / 10, fun x _ ↦ ?_⟩
  rw [Fin.sum_univ_five]
  simp only [toyFunc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]

/-- The literally printed formula `toyFuncPrinted` is completely independent of the fifth
coordinate `x 4`. -/
theorem toyFuncPrinted_indep_coord4 {x y : EuclideanSpace ℝ (Fin 5)}
    (h : ∀ j : Fin 5, j ≠ 4 → x j = y j) :
    toyFuncPrinted x = toyFuncPrinted y := by
  have h0 : x 0 = y 0 := h 0 (by decide)
  have h1 : x 1 = y 1 := h 1 (by decide)
  have h2 : x 2 = y 2 := h 2 (by decide)
  have h3 : x 3 = y 3 := h 3 (by decide)
  simp [toyFuncPrinted, h0, h1, h2, h3]

private lemma toLp_mem_unitCube_five {v : Fin 5 → ℝ}
    (h0 : v 0 ∈ Set.Icc (0 : ℝ) 1) (h1 : v 1 ∈ Set.Icc (0 : ℝ) 1)
    (h2 : v 2 ∈ Set.Icc (0 : ℝ) 1) (h3 : v 3 ∈ Set.Icc (0 : ℝ) 1)
    (h4 : v 4 ∈ Set.Icc (0 : ℝ) 1) :
    WithLp.toLp 2 v ∈ unitCube 5 := by
  intro j
  match j with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4

/-- The literally printed formula `toyFuncPrinted` is not additively separable on the unit cube
`[0, 1]^5`, witnessed by a nonzero rectangular cross-difference in coordinates `2` and `3`. -/
theorem not_isAdditivelySeparableOn_toyFuncPrinted :
    ¬ IsAdditivelySeparableOn toyFuncPrinted (unitCube 5) := by
  rintro ⟨g, c, hsep⟩
  let p00 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 0, 0, 0]
  let p10 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 1, 0, 0]
  let p01 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 0, 1, 0]
  let p11 : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 1, 1, 0]
  have hp00 : p00 ∈ unitCube 5 :=
    toLp_mem_unitCube_five (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp10 : p10 ∈ unitCube 5 :=
    toLp_mem_unitCube_five (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp01 : p01 ∈ unitCube 5 :=
    toLp_mem_unitCube_five (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp11 : p11 ∈ unitCube 5 :=
    toLp_mem_unitCube_five (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrect_zero :
      (toyFuncPrinted p00 + toyFuncPrinted p11) -
        (toyFuncPrinted p10 + toyFuncPrinted p01) = 0 := by
    rw [hsep p00 hp00, hsep p11 hp11, hsep p10 hp10, hsep p01 hp01]
    simp only [Fin.sum_univ_five, p00, p10, p01, p11, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hrect_val :
      (toyFuncPrinted p00 + toyFuncPrinted p11) -
        (toyFuncPrinted p10 + toyFuncPrinted p01) = 169 / 1250 := by
    norm_num [toyFuncPrinted, toyComp1, toyComp2, toyComp3, p00, p10, p01, p11]
  linarith

/-- The first component `toyComp1` is represented everywhere on `ℝ` by a univariate polynomial. -/
theorem exists_polynomial_toyComp1 : ∃ P : Polynomial ℝ, ∀ t : ℝ, toyComp1 t = P.eval t :=
  ⟨Polynomial.C (12 / 100) * (Polynomial.X - Polynomial.C (1 / 2)) ^ 3,
    fun t ↦ by simp [toyComp1]⟩

/-- The third component `toyComp3` is represented everywhere on `ℝ` by a univariate polynomial. -/
theorem exists_polynomial_toyComp3 : ∃ P : Polynomial ℝ, ∀ t : ℝ, toyComp3 t = P.eval t :=
  ⟨Polynomial.C (1 / 10) * (Polynomial.X - Polynomial.C (6 / 10)) ^ 2 *
      (Polynomial.X - Polynomial.C (24 / 10)) ^ 2,
    fun t ↦ by simp [toyComp3]⟩

/-- The fourth component `toyComp4` is represented everywhere on `ℝ` by a univariate polynomial. -/
theorem exists_polynomial_toyComp4 : ∃ P : Polynomial ℝ, ∀ t : ℝ, toyComp4 t = P.eval t :=
  ⟨Polynomial.C (2 / 100) * (Polynomial.X - Polynomial.C (6 / 10)) ^ 2 *
      (Polynomial.X - Polynomial.C (24 / 10)) ^ 2,
    fun t ↦ by simp [toyComp4]⟩

/-- The fifth component `toyComp5` is represented everywhere on `ℝ` by a univariate polynomial. -/
theorem exists_polynomial_toyComp5 : ∃ P : Polynomial ℝ, ∀ t : ℝ, toyComp5 t = P.eval t :=
  ⟨Polynomial.C (2 / 100) * (Polynomial.X - Polynomial.C (11 / 10)) ^ 2 *
      (Polynomial.X - Polynomial.C 3) ^ 2,
    fun t ↦ by simp [toyComp5]⟩

/-- The second component `toyComp2 t = 0.002 / (t + 0.1)^2` does not agree with any polynomial on
the interval `[0, 1]`. -/
theorem not_exists_polynomial_eqOn_toyComp2 :
    ¬ ∃ P : Polynomial ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, toyComp2 t = P.eval t := by
  rintro ⟨P, hP⟩
  let Q : Polynomial ℝ :=
    (Polynomial.X + Polynomial.C (1 / 10)) ^ 2 * P - Polynomial.C (2 / 1000)
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hseq_inj : Function.Injective seq := by
    intro m n hmn
    have hm : ((m : ℝ) + 2) ≠ 0 := by positivity
    have hn : ((n : ℝ) + 2) ≠ 0 := by positivity
    have heq := (div_eq_div_iff hm hn).mp hmn
    have hcast : (m : ℝ) = (n : ℝ) := by linarith
    exact Nat.cast_injective hcast
  have hinf : (Set.range seq).Infinite := Set.infinite_range_of_injective hseq_inj
  have hsub_roots : Set.range seq ⊆ {t : ℝ | Q.IsRoot t} := by
    rintro _ ⟨n, rfl⟩
    have hn_mem : seq n ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden : (seq n + 1 / 10) ^ 2 ≠ 0 := by
      have hpos : 0 < seq n + 1 / 10 := by linarith [hn_mem.1]
      exact pow_ne_zero 2 hpos.ne'
    change Q.eval (seq n) = 0
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, ← hP (seq n) hn_mem, toyComp2]
    rw [mul_div_cancel₀ _ hden, sub_self]
  have hQ0 : Q = 0 := Q.eq_zero_of_infinite_isRoot (hinf.mono hsub_roots)
  have hval := congrArg (Polynomial.eval (-1 / 10 : ℝ)) hQ0
  simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at hval
  norm_num at hval

/-- The ground-truth benchmark `toyFunc` is `C^∞`-smooth on the unit cube `[0, 1]^5`. -/
theorem contDiffOn_toyFunc : ContDiffOn ℝ ⊤ toyFunc (unitCube 5) := by
  have hc0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 5) ↦ toyComp1 (x 0)) := by
    unfold toyComp1
    exact contDiff_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).contDiff.sub contDiff_const).pow 3)
  have hc2 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 5) ↦ toyComp3 (x 2)) := by
    unfold toyComp3
    exact (contDiff_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).contDiff.sub contDiff_const).pow 2)).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).contDiff.sub contDiff_const).pow 2)
  have hc3 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 5) ↦ toyComp4 (x 3)) := by
    unfold toyComp4
    exact (contDiff_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).contDiff.sub contDiff_const).pow 2)).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).contDiff.sub contDiff_const).pow 2)
  have hc4 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 5) ↦ toyComp5 (x 4)) := by
    unfold toyComp5
    exact (contDiff_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).contDiff.sub contDiff_const).pow 2)).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).contDiff.sub contDiff_const).pow 2)
  have hc1 : ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 5) ↦ toyComp2 (x 1)) (unitCube 5) := by
    unfold toyComp2
    refine contDiffOn_const.div
      ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).contDiff.add
        contDiff_const).pow 2).contDiffOn) (fun x hx ↦ ?_)
    have hpos : 0 < x 1 + 1 / 10 := by linarith [(hx 1).1]
    exact pow_ne_zero 2 hpos.ne'
  exact (((((hc0.contDiffOn.add hc1).add hc2.contDiffOn).add hc3.contDiffOn).add
    hc4.contDiffOn).add contDiffOn_const)

/-- Exact first derivative of `toyComp1`. -/
theorem deriv_toyComp1 (t : ℝ) :
    deriv toyComp1 t = (9 / 25) * (t - 1 / 2) ^ 2 := by
  have h : HasDerivAt toyComp1 ((12 / 100) * (3 * (t - 1 / 2) ^ 2 * 1)) t := by
    unfold toyComp1
    exact (((hasDerivAt_id t).sub_const (1 / 2)).pow 3).const_mul (12 / 100)
  rw [h.deriv]
  ring

/-- The derivative of `toyComp1` is nonnegative everywhere on `ℝ`. -/
theorem deriv_toyComp1_nonneg (t : ℝ) : 0 ≤ deriv toyComp1 t := by
  rw [deriv_toyComp1]
  positivity

/-- The first component `toyComp1` is monotonically increasing on `[0, 1]`. -/
theorem monotoneOn_toyComp1 : MonotoneOn toyComp1 (Set.Icc 0 1) := by
  intro a _ b _ hab
  unfold toyComp1
  have hsub : a - 1 / 2 ≤ b - 1 / 2 := by linarith
  have hpow : (a - 1 / 2) ^ 3 ≤ (b - 1 / 2) ^ 3 :=
    (Odd.strictMono_pow (by decide : Odd 3)).monotone hsub
  linarith

private lemma hasDerivAt_toyComp2 {t : ℝ} (ht : -1 / 10 < t) :
    HasDerivAt toyComp2 (-(1 / 250) / (t + 1 / 10) ^ 3) t := by
  have hpos : 0 < t + 1 / 10 := by linarith
  have hsq : (t + 1 / 10) ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ (s + 1 / 10) ^ 2) (2 * (t + 1 / 10) ^ 1 * 1) t :=
    ((hasDerivAt_id t).add_const (1 / 10)).pow 2
  have h2 : HasDerivAt (fun s : ℝ ↦ (2 / 1000) * ((s + 1 / 10) ^ 2)⁻¹)
      ((2 / 1000) * (-(2 * (t + 1 / 10) ^ 1 * 1) / ((t + 1 / 10) ^ 2) ^ 2)) t :=
    (h1.inv hsq).const_mul (2 / 1000)
  have heq : toyComp2 = fun s : ℝ ↦ (2 / 1000) * ((s + 1 / 10) ^ 2)⁻¹ := by
    ext s; simp [toyComp2, div_eq_mul_inv]
  rw [heq]
  refine h2.congr_deriv ?_
  field_simp [hpos.ne']
  ring

/-- Exact first derivative of `toyComp2` for all `t > -1 / 10` (in particular on `[0, 1]`). -/
theorem deriv_toyComp2 {t : ℝ} (ht : -1 / 10 < t) :
    deriv toyComp2 t = -(1 / 250) / (t + 1 / 10) ^ 3 :=
  (hasDerivAt_toyComp2 ht).deriv

/-- Exact second derivative of `toyComp2` for all `t > -1 / 10` (in particular on `[0, 1]`). -/
theorem deriv_deriv_toyComp2 {t : ℝ} (ht : -1 / 10 < t) :
    deriv (deriv toyComp2) t = (3 / 250) / (t + 1 / 10) ^ 4 := by
  have hpos : 0 < t + 1 / 10 := by linarith
  have hcube : (t + 1 / 10) ^ 3 ≠ 0 := pow_ne_zero 3 hpos.ne'
  have hev : deriv toyComp2 =ᶠ[nhds t] fun s : ℝ ↦ -(1 / 250) * ((s + 1 / 10) ^ 3)⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [deriv_toyComp2 hs, div_eq_mul_inv]
  have h1 : HasDerivAt (fun s : ℝ ↦ (s + 1 / 10) ^ 3) (3 * (t + 1 / 10) ^ 2 * 1) t :=
    ((hasDerivAt_id t).add_const (1 / 10)).pow 3
  have h2 : HasDerivAt (fun s : ℝ ↦ -(1 / 250) * ((s + 1 / 10) ^ 3)⁻¹)
      (-(1 / 250) * (-(3 * (t + 1 / 10) ^ 2 * 1) / ((t + 1 / 10) ^ 3) ^ 2)) t :=
    (h1.inv hcube).const_mul (-(1 / 250))
  have h3 : HasDerivAt (deriv toyComp2) ((3 / 250) / (t + 1 / 10) ^ 4) t := by
    refine (h2.congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [hpos.ne']
  exact h3.deriv

/-- On `[0, 1]`, the first derivative of `toyComp2` is strictly negative. -/
theorem deriv_toyComp2_neg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    deriv toyComp2 t < 0 := by
  have ht' : -1 / 10 < t := by linarith [ht.1]
  rw [deriv_toyComp2 ht']
  have hden : 0 < (t + 1 / 10) ^ 3 := pow_pos (by linarith [ht.1]) 3
  exact div_neg_of_neg_of_pos (by norm_num) hden

/-- On `[0, 1]`, the second derivative of `toyComp2` is strictly positive. -/
theorem deriv_deriv_toyComp2_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < deriv (deriv toyComp2) t := by
  have ht' : -1 / 10 < t := by linarith [ht.1]
  rw [deriv_deriv_toyComp2 ht']
  have hden : 0 < (t + 1 / 10) ^ 4 := pow_pos (by linarith [ht.1]) 4
  exact div_pos (by norm_num) hden

/-- The second component `toyComp2` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_toyComp2 : StrictAntiOn toyComp2 (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold toyComp2
  have ha_pos : 0 < a + 1 / 10 := by linarith [ha.1]
  have hsq : (a + 1 / 10) ^ 2 < (b + 1 / 10) ^ 2 := by nlinarith [ha.1, hb.1]
  exact div_lt_div_of_pos_left (by norm_num) (pow_pos ha_pos 2) hsq

/-- The second component `toyComp2` is strictly convex on `[0, 1]`. -/
theorem strictConvexOn_toyComp2 : StrictConvexOn ℝ (Set.Icc 0 1) toyComp2 := by
  have hcont : ContinuousOn toyComp2 (Set.Icc 0 1) := by
    intro t ht
    exact (hasDerivAt_toyComp2 (by linarith [ht.1])).continuousAt.continuousWithinAt
  exact strictConvexOn_of_deriv2_pos' (convex_Icc 0 1) hcont
    (fun t ht ↦ deriv_deriv_toyComp2_pos ht)

private lemma hasDerivAt_toyComp5 (t : ℝ) :
    HasDerivAt toyComp5 ((1 / 25) * (t - 11 / 10) * (t - 3) * (2 * t - 41 / 10)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - 11 / 10) ^ 2) (2 * (t - 11 / 10) ^ 1 * 1) t :=
    ((hasDerivAt_id t).sub_const (11 / 10)).pow 2
  have h2 : HasDerivAt (fun s : ℝ ↦ (s - 3) ^ 2) (2 * (t - 3) ^ 1 * 1) t :=
    ((hasDerivAt_id t).sub_const 3).pow 2
  have h3 := (h1.const_mul (2 / 100)).mul h2
  refine h3.congr_deriv ?_
  ring

/-- Exact first derivative of `toyComp5`. -/
theorem deriv_toyComp5 (t : ℝ) :
    deriv toyComp5 t = (1 / 25) * (t - 11 / 10) * (t - 3) * (2 * t - 41 / 10) :=
  (hasDerivAt_toyComp5 t).deriv

/-- Exact second derivative of `toyComp5`. -/
theorem deriv_deriv_toyComp5 (t : ℝ) :
    deriv (deriv toyComp5) t =
      (1 / 25) * ((2 * t - 41 / 10) ^ 2 + 2 * (t - 11 / 10) * (t - 3)) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - 11 / 10) 1 t := (hasDerivAt_id t).sub_const (11 / 10)
  have h2 : HasDerivAt (fun s : ℝ ↦ s - 3) 1 t := (hasDerivAt_id t).sub_const 3
  have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s - 41 / 10) (2 * 1) t :=
    ((hasDerivAt_id t).const_mul 2).sub_const (41 / 10)
  have hd : HasDerivAt (fun s : ℝ ↦ (1 / 25) * (s - 11 / 10) * (s - 3) * (2 * s - 41 / 10))
      (((1 / 25 * 1) * (t - 3) + (1 / 25 * (t - 11 / 10)) * 1) * (2 * t - 41 / 10) +
        (1 / 25 * (t - 11 / 10) * (t - 3)) * (2 * 1)) t :=
    ((h1.const_mul (1 / 25)).mul h2).mul h3
  rw [funext deriv_toyComp5, hd.deriv]
  ring

/-- On `[0, 1]`, the first derivative of `toyComp5` is strictly negative. -/
theorem deriv_toyComp5_neg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    deriv toyComp5 t < 0 := by
  rw [deriv_toyComp5]
  have h1 : t - 11 / 10 < 0 := by linarith [ht.2]
  have h2 : t - 3 < 0 := by linarith [ht.2]
  have h3 : 2 * t - 41 / 10 < 0 := by linarith [ht.2]
  have h12 : 0 < (1 / 25) * (t - 11 / 10) * (t - 3) := by nlinarith
  exact mul_neg_of_pos_of_neg h12 h3

/-- On `[0, 1]`, the second derivative of `toyComp5` is strictly positive. -/
theorem deriv_deriv_toyComp5_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < deriv (deriv toyComp5) t := by
  rw [deriv_deriv_toyComp5]
  have h1 : 0 < (11 / 10 - t) * (3 - t) := mul_pos (by linarith [ht.2]) (by linarith [ht.2])
  have h2 : 0 ≤ (2 * t - 41 / 10) ^ 2 := sq_nonneg _
  nlinarith

/-- The fifth component `toyComp5` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_toyComp5 : StrictAntiOn toyComp5 (Set.Icc 0 1) := by
  intro a ha b hb hab
  unfold toyComp5
  have hqa : 0 < (11 / 10 - b) * (3 - b) := mul_pos (by linarith [hb.2]) (by linarith [hb.2])
  have hqb : (11 / 10 - b) * (3 - b) < (11 / 10 - a) * (3 - a) := by
    nlinarith [ha.1, hb.2, hab]
  have hsq : ((11 / 10 - b) * (3 - b)) ^ 2 < ((11 / 10 - a) * (3 - a)) ^ 2 := by
    nlinarith
  nlinarith

/-- The fifth component `toyComp5` is strictly convex on `[0, 1]`. -/
theorem strictConvexOn_toyComp5 : StrictConvexOn ℝ (Set.Icc 0 1) toyComp5 := by
  have hcont : ContinuousOn toyComp5 (Set.Icc 0 1) :=
    fun t _ ↦ (hasDerivAt_toyComp5 t).continuousAt.continuousWithinAt
  exact strictConvexOn_of_deriv2_pos' (convex_Icc 0 1) hcont
    (fun t ht ↦ deriv_deriv_toyComp5_pos ht)

/-- Constant-ratio relation `toyComp4 t = (1 / 5) * toyComp3 t`. -/
theorem toyComp4_eq_one_fifth_toyComp3 (t : ℝ) :
    toyComp4 t = (1 / 5) * toyComp3 t := by
  unfold toyComp4 toyComp3
  ring

/-- `toyComp3` is nonnegative everywhere and vanishes at `t = 3 / 5`. -/
theorem toyComp3_nonneg (t : ℝ) : 0 ≤ toyComp3 t := by
  unfold toyComp3
  positivity

/-- `toyComp3` attains its global minimum value `0` at `t = 3 / 5`. -/
theorem toyComp3_three_fifths : toyComp3 (3 / 5) = 0 := by
  norm_num [toyComp3]

/-- `toyComp4` attains its global minimum value `0` at `t = 3 / 5`. -/
theorem toyComp4_three_fifths : toyComp4 (3 / 5) = 0 := by
  norm_num [toyComp4]

/-- `toyComp3` is strictly decreasing on `[0, 3 / 5]`. -/
theorem strictAntiOn_toyComp3_Icc_zero_three_fifths :
    StrictAntiOn toyComp3 (Set.Icc 0 (3 / 5)) := by
  intro a ha b hb hab
  have hpb : 0 ≤ (3 / 5 - b) * (12 / 5 - b) :=
    mul_nonneg (by linarith [hb.2]) (by linarith [hb.2])
  have hdiff : (3 / 5 - b) * (12 / 5 - b) < (3 / 5 - a) * (12 / 5 - a) := by
    nlinarith [ha.1, hb.2, hab]
  have hsq : ((3 / 5 - b) * (12 / 5 - b)) ^ 2 < ((3 / 5 - a) * (12 / 5 - a)) ^ 2 := by
    nlinarith
  unfold toyComp3
  nlinarith

/-- `toyComp3` is strictly increasing on `[3 / 5, 1]`. -/
theorem strictMonoOn_toyComp3_Icc_three_fifths_one :
    StrictMonoOn toyComp3 (Set.Icc (3 / 5) 1) := by
  intro a ha b hb hab
  have hpa : 0 ≤ (a - 3 / 5) * (12 / 5 - a) :=
    mul_nonneg (by linarith [ha.1]) (by linarith [ha.2])
  have hdiff : (a - 3 / 5) * (12 / 5 - a) < (b - 3 / 5) * (12 / 5 - b) := by
    nlinarith [ha.1, hb.2, hab]
  have hsq : ((a - 3 / 5) * (12 / 5 - a)) ^ 2 < ((b - 3 / 5) * (12 / 5 - b)) ^ 2 := by
    nlinarith
  unfold toyComp3
  nlinarith

/-- `toyComp4` is strictly decreasing on `[0, 3 / 5]`. -/
theorem strictAntiOn_toyComp4_Icc_zero_three_fifths :
    StrictAntiOn toyComp4 (Set.Icc 0 (3 / 5)) := by
  intro a ha b hb hab
  rw [toyComp4_eq_one_fifth_toyComp3, toyComp4_eq_one_fifth_toyComp3]
  linarith [strictAntiOn_toyComp3_Icc_zero_three_fifths ha hb hab]

/-- `toyComp4` is strictly increasing on `[3 / 5, 1]`. -/
theorem strictMonoOn_toyComp4_Icc_three_fifths_one :
    StrictMonoOn toyComp4 (Set.Icc (3 / 5) 1) := by
  intro a ha b hb hab
  rw [toyComp4_eq_one_fifth_toyComp3, toyComp4_eq_one_fifth_toyComp3]
  linarith [strictMonoOn_toyComp3_Icc_three_fifths_one ha hb hab]

private lemma toyComp3_le_zero_eval {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    toyComp3 t ≤ toyComp3 0 := by
  have hp_diff : 0 ≤ 36 / 25 - (t - 6 / 10) * (t - 24 / 10) := by
    have : 36 / 25 - (t - 6 / 10) * (t - 24 / 10) = t * (3 - t) := by ring
    rw [this]
    exact mul_nonneg ht.1 (by linarith [ht.2])
  have hp_sum : 0 ≤ 36 / 25 + (t - 6 / 10) * (t - 24 / 10) := by
    have : 36 / 25 + (t - 6 / 10) * (t - 24 / 10) = (3 / 2 - t) ^ 2 + 63 / 100 := by ring
    rw [this]
    positivity
  have hprod : 0 ≤ (36 / 25 - (t - 6 / 10) * (t - 24 / 10)) *
      (36 / 25 + (t - 6 / 10) * (t - 24 / 10)) :=
    mul_nonneg hp_diff hp_sum
  unfold toyComp3
  nlinarith

/-- Sharp rebound bound for `toyComp3` on `[0, 1]`: for all `0 ≤ a ≤ b ≤ 1`,
`toyComp3 b - toyComp3 a ≤ (49 / 324) * (toyComp3 0 - toyComp3 a)`. -/
theorem toyComp3_rebound {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    toyComp3 b - toyComp3 a ≤ (49 / 324) * (toyComp3 0 - toyComp3 a) := by
  by_cases hb35 : b ≤ 3 / 5
  · have hanti : toyComp3 b ≤ toyComp3 a :=
      strictAntiOn_toyComp3_Icc_zero_three_fifths.antitoneOn
        ⟨ha.1, hab.trans hb35⟩ ⟨hb.1, hb35⟩ hab
    have hle0 : toyComp3 a ≤ toyComp3 0 := toyComp3_le_zero_eval ha
    linarith
  · push Not at hb35
    have hmono : toyComp3 b ≤ toyComp3 1 :=
      strictMonoOn_toyComp3_Icc_three_fifths_one.monotoneOn
        ⟨hb35.le, hb.2⟩ ⟨by norm_num, le_rfl⟩ hb.2
    have hnonneg : 0 ≤ toyComp3 a := toyComp3_nonneg a
    have hval1 : toyComp3 1 = 98 / 3125 := by norm_num [toyComp3]
    have hval0 : toyComp3 0 = 648 / 3125 := by norm_num [toyComp3]
    linarith

/-- Sharp rebound bound for `toyComp4` on `[0, 1]`: for all `0 ≤ a ≤ b ≤ 1`,
`toyComp4 b - toyComp4 a ≤ (49 / 324) * (toyComp4 0 - toyComp4 a)`. -/
theorem toyComp4_rebound {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    toyComp4 b - toyComp4 a ≤ (49 / 324) * (toyComp4 0 - toyComp4 a) := by
  simp only [toyComp4_eq_one_fifth_toyComp3]
  linarith [toyComp3_rebound ha hb hab]

/-- Global range bounds for `toyFunc` on the unit cube `[0, 1]^5`: every `x ∈ unitCube 5`
satisfies `87 / 1000 ≤ toyFunc x` and `toyFunc x ≤ 4 / 5`. -/
theorem toyFunc_bounds_of_mem_unitCube {x : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ unitCube 5) :
    (87 / 1000 : ℝ) ≤ toyFunc x ∧ toyFunc x ≤ 4 / 5 := by
  have h0 : toyComp1 0 ≤ toyComp1 (x 0) ∧ toyComp1 (x 0) ≤ toyComp1 1 :=
    ⟨monotoneOn_toyComp1 ⟨le_rfl, zero_le_one⟩ (hx 0) (hx 0).1,
     monotoneOn_toyComp1 (hx 0) ⟨zero_le_one, le_rfl⟩ (hx 0).2⟩
  have h1 : toyComp2 1 ≤ toyComp2 (x 1) ∧ toyComp2 (x 1) ≤ toyComp2 0 :=
    ⟨strictAntiOn_toyComp2.antitoneOn (hx 1) ⟨zero_le_one, le_rfl⟩ (hx 1).2,
     strictAntiOn_toyComp2.antitoneOn ⟨le_rfl, zero_le_one⟩ (hx 1) (hx 1).1⟩
  have h2 : 0 ≤ toyComp3 (x 2) ∧ toyComp3 (x 2) ≤ toyComp3 0 :=
    ⟨toyComp3_nonneg (x 2), toyComp3_le_zero_eval (hx 2)⟩
  have h3 : 0 ≤ toyComp4 (x 3) ∧ toyComp4 (x 3) ≤ toyComp4 0 := by
    simp only [toyComp4_eq_one_fifth_toyComp3]
    exact ⟨by linarith [toyComp3_nonneg (x 3)], by linarith [toyComp3_le_zero_eval (hx 3)]⟩
  have h4 : toyComp5 1 ≤ toyComp5 (x 4) ∧ toyComp5 (x 4) ≤ toyComp5 0 :=
    ⟨strictAntiOn_toyComp5.antitoneOn (hx 4) ⟨zero_le_one, le_rfl⟩ (hx 4).2,
     strictAntiOn_toyComp5.antitoneOn ⟨le_rfl, zero_le_one⟩ (hx 4) (hx 4).1⟩
  have hv10 : toyComp1 0 = -3 / 200 := by norm_num [toyComp1]
  have hv11 : toyComp1 1 = 3 / 200 := by norm_num [toyComp1]
  have hv21 : toyComp2 1 = 1 / 605 := by norm_num [toyComp2]
  have hv20 : toyComp2 0 = 1 / 5 := by norm_num [toyComp2]
  have hv30 : toyComp3 0 = 648 / 3125 := by norm_num [toyComp3]
  have hv40 : toyComp4 0 = 648 / 15625 := by norm_num [toyComp4]
  have hv51 : toyComp5 1 = 1 / 1250 := by norm_num [toyComp5]
  have hv50 : toyComp5 0 = 1089 / 5000 := by norm_num [toyComp5]
  rw [toyFunc_def]
  exact ⟨by linarith, by linarith⟩

/-- On the unit cube `[0, 1]^5`, `toyFunc` is strictly positive everywhere. -/
theorem toyFunc_pos_of_mem_unitCube {x : EuclideanSpace ℝ (Fin 5)}
    (hx : x ∈ unitCube 5) :
    0 < toyFunc x :=
  lt_of_lt_of_le (by norm_num) (toyFunc_bounds_of_mem_unitCube hx).1

end ArtificialBenchmark

end Papers.arxiv_2409_17084
