module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shaoqin Zheng, Min Tang, Qiang Zhang, Tao Xiong,
"High order conservative LDG-IMEX methods for the degenerate nonlinear non-equilibrium radiation
diffusion problems", arXiv:2401.15941 (arXiv:2401.15941v1, 2024-01-29),
https://arxiv.org/abs/2401.15941v1. Original paper copyright © 2024 Shaoqin Zheng, Min Tang, Qiang
Zhang, Tao Xiong, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (CC BY 4.0 Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# LDG Interface Fluxes and Local Orthogonal Polynomial Basis

Formalization under standard Lean axioms of the interface jump/average operators, alternating and
nonlinear numerical fluxes, and 1D/2D local orthogonal polynomial basis on uniform rectangular
cells from Sections 3.1–3.2 of Zheng, Tang, Zhang, and Xiong (`arXiv:2401.15941v1`, 2024-01-29).

## Main declarations

- Interface jumps, averages, and numerical fluxes:
  `edgeJump`, `edgeAvg`, `edgeNormalJump`, `edgeNormalAvg`, `neg_inner_add_smul_eq_edgeJump`,
  `neg_half_inner_sub_smul_eq_edgeAvg`, `neg_add_inner_mul_inner_eq_edgeNormalJump`,
  `neg_half_sub_inner_mul_inner_eq_edgeNormalAvg`, `altScalarFlux`, `altVectorNormalFlux`,
  `centralDiffusionFlux`, `conductionFluxAux`, `conductionFluxAux_eq_rpow_mem_Ioo`,
  `conductionFluxAux_pos`, `materialDiffusionFlux`, `materialDiffusionFlux_eq_rpow_mem_Ioo`,
  `materialDiffusionFlux_pos`, `witness_conductionFluxAux_one_four`.
- Local 1D and 2D Legendre-type orthogonal polynomial basis and exact `L²` inner products:
  `cellBasis1D`, `cellNormSq1D`, `integral_cellBasis1D_mul`, `integral_cellBasis1D_mul_eq_zero`,
  `integral_cellBasis1D_sq_zero`, `integral_cellBasis1D_sq_one`, `integral_cellBasis1D_sq_two`,
  `cellBasis2D`, `integral_cellBasis2D_mul`, `integral_cellBasis2D_mul_eq_zero`,
  `integral_cellBasis2D_sq`.

## Source correspondence

- `main.tex` (`arXiv:2401.15941v1`, 2024-01-29):
  - Section 3.1 (, ,
    , lines 416–456): jumps, averages, and `cellBasis1D`/`cellBasis2D`.
  - Section 3.2 (lines 527–540): alternating fluxes `altScalarFlux`, `altVectorNormalFlux`,
    central flux `centralDiffusionFlux`, and mean-value nonlinear fluxes `conductionFluxAux`
    and `materialDiffusionFlux`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15941

open scoped BigOperators RealInnerProductSpace

/-! ### Interface Jumps, Averages, and Numerical Fluxes -/

section InterfaceFluxes

/-- Scalar jump across an interior cell interface: `[[u]] = u^+ - u^-`. -/
def edgeJump (uPlus uMinus : ℝ) : ℝ := uPlus - uMinus

@[simp, grind =]
theorem edgeJump_apply (uPlus uMinus : ℝ) : edgeJump uPlus uMinus = uPlus - uMinus := by rfl

/-- Scalar jump of equal traces vanishes. -/
theorem edgeJump_self (u : ℝ) : edgeJump u u = 0 := by
  rw [edgeJump_apply, sub_self]

/-- Reversing orientation negates the scalar jump. -/
theorem edgeJump_symm (uPlus uMinus : ℝ) : edgeJump uMinus uPlus = -edgeJump uPlus uMinus := by
  simp only [edgeJump_apply]
  ring

/-- Scalar average across an interior cell interface: `{{u}} = (u^+ + u^-) / 2`. -/
noncomputable def edgeAvg (uPlus uMinus : ℝ) : ℝ := (uPlus + uMinus) / 2

@[simp, grind =]
theorem edgeAvg_apply (uPlus uMinus : ℝ) : edgeAvg uPlus uMinus = (uPlus + uMinus) / 2 := by rfl

/-- Average of equal traces equals the common value. -/
theorem edgeAvg_self (u : ℝ) : edgeAvg u u = u := by
  simp only [edgeAvg_apply]
  ring

/-- Symmetry of the scalar interface average. -/
theorem edgeAvg_symm (uPlus uMinus : ℝ) : edgeAvg uMinus uPlus = edgeAvg uPlus uMinus := by
  simp only [edgeAvg_apply]
  ring

/-- Normal vector jump across an interior interface: `[[v · n]] = -(v^+ - v^-) · n^-`. -/
def edgeNormalJump {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (vPlus vMinus nMinus : E) : ℝ := -⟪vPlus - vMinus, nMinus⟫

@[simp, grind =]
theorem edgeNormalJump_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (vPlus vMinus nMinus : E) :
    edgeNormalJump vPlus vMinus nMinus = -⟪vPlus - vMinus, nMinus⟫ := by rfl

/-- Normal vector jump of equal traces vanishes. -/
theorem edgeNormalJump_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v nMinus : E) : edgeNormalJump v v nMinus = 0 := by
  simp only [edgeNormalJump_apply, sub_self, inner_zero_left, neg_zero]

/-- Swapping traces negates `edgeNormalJump`. -/
theorem edgeNormalJump_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (vPlus vMinus nMinus : E) :
    edgeNormalJump vMinus vPlus nMinus = -edgeNormalJump vPlus vMinus nMinus := by
  simp only [edgeNormalJump_apply, ← inner_neg_left, neg_sub]

/-- Normal vector average across an interior interface: `{{v · n}} = -(1/2)(v^+ + v^-) · n^-`. -/
noncomputable def edgeNormalAvg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (vPlus vMinus nMinus : E) : ℝ := -(1 / 2 : ℝ) * ⟪vPlus + vMinus, nMinus⟫

@[simp, grind =]
theorem edgeNormalAvg_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (vPlus vMinus nMinus : E) :
    edgeNormalAvg vPlus vMinus nMinus = -(1 / 2 : ℝ) * ⟪vPlus + vMinus, nMinus⟫ := by rfl

/-- Symmetry of `edgeNormalAvg` under swapping traces. -/
theorem edgeNormalAvg_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (vPlus vMinus nMinus : E) :
    edgeNormalAvg vMinus vPlus nMinus = edgeNormalAvg vPlus vMinus nMinus := by
  simp only [edgeNormalAvg_apply, add_comm]

/-- Reduction of `-(u^+ n^+ + u^- n^-) · n^e` to `edgeJump` when `n^e = n^-`, `n^+ = -n^-`,
and `‖n^-‖ = 1`. -/
theorem neg_inner_add_smul_eq_edgeJump {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (uPlus uMinus : ℝ) {nPlus nMinus ne : E}
    (hne : ne = nMinus) (hn : nPlus = -nMinus) (hnorm : ‖nMinus‖ = 1) :
    -⟪uPlus • nPlus + uMinus • nMinus, ne⟫ = edgeJump uPlus uMinus := by
  rw [hne, hn, inner_add_left, inner_smul_left, inner_smul_left, inner_neg_left,
    show ⟪nMinus, nMinus⟫ = 1 by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]]
  simp only [edgeJump_apply, starRingEnd_apply, star_trivial]
  ring

/-- Reduction of `-(1 / 2)(u^+ n^+ - u^- n^-) · n^e` to `edgeAvg` when `n^e = n^-`,
`n^+ = -n^-`, and `‖n^-‖ = 1`. -/
theorem neg_half_inner_sub_smul_eq_edgeAvg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (uPlus uMinus : ℝ) {nPlus nMinus ne : E}
    (hne : ne = nMinus) (hn : nPlus = -nMinus) (hnorm : ‖nMinus‖ = 1) :
    -(1 / 2 : ℝ) * ⟪uPlus • nPlus - uMinus • nMinus, ne⟫ = edgeAvg uPlus uMinus := by
  rw [hne, hn, inner_sub_left, inner_smul_left, inner_smul_left, inner_neg_left,
    show ⟪nMinus, nMinus⟫ = 1 by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]]
  simp only [edgeAvg_apply, starRingEnd_apply, star_trivial]
  ring

/-- Reduction of `-(v^+ · n^+ + v^- · n^-)(n^e · n^+)` to `edgeNormalJump` when `n^e = n^-`,
`n^+ = -n^-`, and `‖n^-‖ = 1`. -/
theorem neg_add_inner_mul_inner_eq_edgeNormalJump {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (vPlus vMinus : E) {nPlus nMinus ne : E}
    (hne : ne = nMinus) (hn : nPlus = -nMinus) (hnorm : ‖nMinus‖ = 1) :
    -(⟪vPlus, nPlus⟫ + ⟪vMinus, nMinus⟫) * ⟪ne, nPlus⟫ = edgeNormalJump vPlus vMinus nMinus := by
  rw [hne, hn, inner_neg_right, inner_neg_right,
    show ⟪nMinus, nMinus⟫ = 1 by rw [real_inner_self_eq_norm_sq, hnorm, one_pow],
    edgeNormalJump_apply, inner_sub_left]
  ring

/-- Reduction of `-(1 / 2)(v^+ · n^+ - v^- · n^-)(n^e · n^+)` to `edgeNormalAvg` when `n^e = n^-`,
`n^+ = -n^-`, and `‖n^-‖ = 1`. -/
theorem neg_half_sub_inner_mul_inner_eq_edgeNormalAvg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (vPlus vMinus : E) {nPlus nMinus ne : E}
    (hne : ne = nMinus) (hn : nPlus = -nMinus) (hnorm : ‖nMinus‖ = 1) :
    -(1 / 2 : ℝ) * (⟪vPlus, nPlus⟫ - ⟪vMinus, nMinus⟫) * ⟪ne, nPlus⟫ =
      edgeNormalAvg vPlus vMinus nMinus := by
  rw [hne, hn, inner_neg_right, inner_neg_right,
    show ⟪nMinus, nMinus⟫ = 1 by rw [real_inner_self_eq_norm_sq, hnorm, one_pow],
    edgeNormalAvg_apply, inner_add_left]
  ring

/-- Alternating left-right numerical flux for scalar variables: `û = u^-`. -/
def altScalarFlux (_uPlus uMinus : ℝ) : ℝ := uMinus

@[simp, grind =]
theorem altScalarFlux_apply (uPlus uMinus : ℝ) : altScalarFlux uPlus uMinus = uMinus := by rfl

/-- Alternating left-right normal flux for auxiliary vector variables: `n^e · v̂ = n^- · v^+`. -/
def altVectorNormalFlux (vPlusDotNMinus _vMinusDotNMinus : ℝ) : ℝ := vPlusDotNMinus

@[simp, grind =]
theorem altVectorNormalFlux_apply (vPlusDotNMinus vMinusDotNMinus : ℝ) :
    altVectorNormalFlux vPlusDotNMinus vMinusDotNMinus = vPlusDotNMinus := by rfl

/-- Central numerical flux for the radiation diffusion coefficient: `D̂_r = {{D_r}}`. -/
noncomputable def centralDiffusionFlux (dPlus dMinus : ℝ) : ℝ := edgeAvg dPlus dMinus

@[simp, grind =]
theorem centralDiffusionFlux_apply (dPlus dMinus : ℝ) :
    centralDiffusionFlux dPlus dMinus = (dPlus + dMinus) / 2 := by rfl

/-- Symmetry of `centralDiffusionFlux`. -/
theorem centralDiffusionFlux_symm (dPlus dMinus : ℝ) :
    centralDiffusionFlux dMinus dPlus = centralDiffusionFlux dPlus dMinus :=
  edgeAvg_symm dPlus dMinus

/-- Consistency of `centralDiffusionFlux` on continuous traces. -/
theorem centralDiffusionFlux_consistent (d : ℝ) : centralDiffusionFlux d d = d := edgeAvg_self d

/-- Strict positivity of `centralDiffusionFlux` for positive traces. -/
theorem centralDiffusionFlux_pos {dPlus dMinus : ℝ} (hp : 0 < dPlus) (hm : 0 < dMinus) :
    0 < centralDiffusionFlux dPlus dMinus := by
  rw [centralDiffusionFlux_apply]
  linarith

private lemma rpow_div_diff_eq_exists_mem_Ioo {q : ℝ} (hq : 0 ≤ q) {a b : ℝ} (hab : a < b) :
    ∃ ξ ∈ Set.Ioo a b, ((1 / (q + 1)) * (b ^ (q + 1) - a ^ (q + 1))) / (b - a) = ξ ^ q := by
  have h1 : 1 ≤ q + 1 := by linarith
  let f : ℝ → ℝ := fun t ↦ (1 / (q + 1)) * t ^ (q + 1)
  have hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt f (t ^ q) t := fun t _ ↦ by
    convert (Real.hasDerivAt_rpow_const (x := t) (p := q + 1) (Or.inr h1)).const_mul
      (1 / (q + 1)) using 1
    simp only [add_sub_cancel_right]
    field_simp [(by linarith : q + 1 ≠ 0)]
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ t ^ q) hab
    ((continuous_const.mul (Real.continuous_rpow_const (by linarith))).continuousOn) hderiv
  exact ⟨ξ, hξ, by rw [hslope]; simp only [f, ← mul_sub]⟩

private lemma rpow_mean_mem_Ioo {q : ℝ} (hq : 0 ≤ q) (c : ℝ) {TPlus TMinus : ℝ}
    (hne : TPlus ≠ TMinus) : ∃ ξ ∈ Set.Ioo (min TPlus TMinus) (max TPlus TMinus),
      c * ((1 / (q + 1)) * (TPlus ^ (q + 1) - TMinus ^ (q + 1))) / (TPlus - TMinus) =
        c * ξ ^ q := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    obtain ⟨ξ, hξ, heq⟩ := rpow_div_diff_eq_exists_mem_Ioo hq hlt
    refine ⟨ξ, hξ, ?_⟩
    rw [← heq]
    field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hlt.ne']
    ring
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]
    obtain ⟨ξ, hξ, heq⟩ := rpow_div_diff_eq_exists_mem_Ioo hq hgt
    exact ⟨ξ, hξ, by rw [mul_div_assoc, heq]⟩

/-- Mean-value numerical flux `d̂_h` approximating `T^{11/2}` via `(2/13) T^{13/2}`. -/
noncomputable def conductionFluxAux (TPlus TMinus : ℝ) : ℝ :=
  if TPlus - TMinus ≠ 0 then
    ((2 / 13 : ℝ) * (TPlus ^ ((13 : ℝ) / 2) - TMinus ^ ((13 : ℝ) / 2))) / (TPlus - TMinus)
  else TMinus ^ ((11 : ℝ) / 2)

/-- Definitional unfolding of `conductionFluxAux`. -/
theorem conductionFluxAux_def (TPlus TMinus : ℝ) :
    conductionFluxAux TPlus TMinus = if TPlus - TMinus ≠ 0 then
      ((2 / 13 : ℝ) * (TPlus ^ ((13 : ℝ) / 2) - TMinus ^ ((13 : ℝ) / 2))) / (TPlus - TMinus)
    else TMinus ^ ((11 : ℝ) / 2) := by rfl

/-- Evaluation of `conductionFluxAux` when `TPlus ≠ TMinus`. -/
theorem conductionFluxAux_of_ne {TPlus TMinus : ℝ} (hne : TPlus ≠ TMinus) :
    conductionFluxAux TPlus TMinus =
      ((2 / 13 : ℝ) * (TPlus ^ ((13 : ℝ) / 2) - TMinus ^ ((13 : ℝ) / 2))) / (TPlus - TMinus) := by
  simp only [conductionFluxAux_def, ne_eq, sub_eq_zero, hne, not_false_eq_true, ↓reduceIte]

/-- Consistency of `conductionFluxAux` on continuous traces: `d̂_h(T, T) = T^{11/2}`. -/
@[simp]
theorem conductionFluxAux_self (T : ℝ) : conductionFluxAux T T = T ^ ((11 : ℝ) / 2) := by
  simp [conductionFluxAux_def]

/-- Symmetry of `conductionFluxAux` across an interface. -/
theorem conductionFluxAux_symm (TPlus TMinus : ℝ) :
    conductionFluxAux TMinus TPlus = conductionFluxAux TPlus TMinus := by
  rcases eq_or_ne TPlus TMinus with rfl | hne
  · rfl
  · rw [conductionFluxAux_of_ne hne.symm, conductionFluxAux_of_ne hne,
      show (2 / 13 : ℝ) * (TMinus ^ ((13 : ℝ) / 2) - TPlus ^ ((13 : ℝ) / 2)) =
        -((2 / 13 : ℝ) * (TPlus ^ ((13 : ℝ) / 2) - TMinus ^ ((13 : ℝ) / 2))) by ring,
      show TMinus - TPlus = -(TPlus - TMinus) by ring, neg_div_neg_eq]

/-- Mean-value theorem localization for `conductionFluxAux`: whenever `0 < TPlus`, `0 < TMinus`,
and `TPlus ≠ TMinus`, there exists `ξ ∈ (min TPlus TMinus, max TPlus TMinus)` with `0 < ξ` such
that `conductionFluxAux TPlus TMinus = ξ ^ (11 / 2)`. -/
theorem conductionFluxAux_eq_rpow_mem_Ioo {TPlus TMinus : ℝ} (hp : 0 < TPlus) (hm : 0 < TMinus)
    (hne : TPlus ≠ TMinus) : ∃ ξ ∈ Set.Ioo (min TPlus TMinus) (max TPlus TMinus),
      0 < ξ ∧ conductionFluxAux TPlus TMinus = ξ ^ ((11 : ℝ) / 2) := by
  obtain ⟨ξ, hξ, heq⟩ := rpow_mean_mem_Ioo (q := (11 : ℝ) / 2) (by norm_num) 1 hne
  rw [conductionFluxAux_of_ne hne]
  refine ⟨ξ, hξ, (lt_min hp hm).trans hξ.1, ?_⟩
  simpa [show (11 : ℝ) / 2 + 1 = 13 / 2 by norm_num,
    show (1 : ℝ) / ((11 : ℝ) / 2 + 1) = 2 / 13 by norm_num] using heq

/-- Strict positivity of `conductionFluxAux` for positive interface temperatures. -/
theorem conductionFluxAux_pos {TPlus TMinus : ℝ} (hp : 0 < TPlus) (hm : 0 < TMinus) :
    0 < conductionFluxAux TPlus TMinus := by
  rcases eq_or_ne TPlus TMinus with rfl | hne
  · rw [conductionFluxAux_self]
    exact Real.rpow_pos_of_pos hp _
  · obtain ⟨ξ, _, hξpos, heq⟩ := conductionFluxAux_eq_rpow_mem_Ioo hp hm hne
    rw [heq]
    exact Real.rpow_pos_of_pos hξpos _

/-- Nonnegativity of `conductionFluxAux` for positive interface temperatures. -/
theorem conductionFluxAux_nonneg {TPlus TMinus : ℝ} (hp : 0 < TPlus) (hm : 0 < TMinus) :
    0 ≤ conductionFluxAux TPlus TMinus := (conductionFluxAux_pos hp hm).le

/-- Mean-value numerical flux `D̂_{t,h}` approximating `κ T^{5/2}` via `(2/7) κ T^{7/2}`. -/
noncomputable def materialDiffusionFlux (κ TPlus TMinus : ℝ) : ℝ :=
  if TPlus - TMinus ≠ 0 then
    κ * ((2 / 7 : ℝ) * (TPlus ^ ((7 : ℝ) / 2) - TMinus ^ ((7 : ℝ) / 2))) / (TPlus - TMinus)
  else κ * TMinus ^ ((5 : ℝ) / 2)

/-- Definitional unfolding of `materialDiffusionFlux`. -/
theorem materialDiffusionFlux_def (κ TPlus TMinus : ℝ) :
    materialDiffusionFlux κ TPlus TMinus = if TPlus - TMinus ≠ 0 then
      κ * ((2 / 7 : ℝ) * (TPlus ^ ((7 : ℝ) / 2) - TMinus ^ ((7 : ℝ) / 2))) / (TPlus - TMinus)
    else κ * TMinus ^ ((5 : ℝ) / 2) := by rfl

/-- Evaluation of `materialDiffusionFlux` when `TPlus ≠ TMinus`. -/
theorem materialDiffusionFlux_of_ne (κ : ℝ) {TPlus TMinus : ℝ} (hne : TPlus ≠ TMinus) :
    materialDiffusionFlux κ TPlus TMinus =
      κ * ((2 / 7 : ℝ) * (TPlus ^ ((7 : ℝ) / 2) - TMinus ^ ((7 : ℝ) / 2))) / (TPlus - TMinus) := by
  simp only [materialDiffusionFlux_def, ne_eq, sub_eq_zero, hne, not_false_eq_true, ↓reduceIte]

/-- Consistency of `materialDiffusionFlux` on continuous traces: `D̂_{t,h}(κ, T, T) = κ T^{5/2}`.
-/
@[simp]
theorem materialDiffusionFlux_self (κ T : ℝ) :
    materialDiffusionFlux κ T T = κ * T ^ ((5 : ℝ) / 2) := by
  simp [materialDiffusionFlux_def]

/-- Symmetry of `materialDiffusionFlux` across an interface. -/
theorem materialDiffusionFlux_symm (κ TPlus TMinus : ℝ) :
    materialDiffusionFlux κ TMinus TPlus = materialDiffusionFlux κ TPlus TMinus := by
  rcases eq_or_ne TPlus TMinus with rfl | hne
  · rfl
  · rw [materialDiffusionFlux_of_ne κ hne.symm, materialDiffusionFlux_of_ne κ hne,
      show κ * ((2 / 7 : ℝ) * (TMinus ^ ((7 : ℝ) / 2) - TPlus ^ ((7 : ℝ) / 2))) =
        -(κ * ((2 / 7 : ℝ) * (TPlus ^ ((7 : ℝ) / 2) - TMinus ^ ((7 : ℝ) / 2)))) by ring,
      show TMinus - TPlus = -(TPlus - TMinus) by ring, neg_div_neg_eq]

/-- Mean-value theorem localization for `materialDiffusionFlux`: whenever `0 < TPlus`, `0 < TMinus`,
and `TPlus ≠ TMinus`, there exists `ξ ∈ (min TPlus TMinus, max TPlus TMinus)` with `0 < ξ` such
that `materialDiffusionFlux κ TPlus TMinus = κ * ξ ^ (5 / 2)`. -/
theorem materialDiffusionFlux_eq_rpow_mem_Ioo (κ : ℝ) {TPlus TMinus : ℝ} (hp : 0 < TPlus)
    (hm : 0 < TMinus) (hne : TPlus ≠ TMinus) :
    ∃ ξ ∈ Set.Ioo (min TPlus TMinus) (max TPlus TMinus),
      0 < ξ ∧ materialDiffusionFlux κ TPlus TMinus = κ * ξ ^ ((5 : ℝ) / 2) := by
  obtain ⟨ξ, hξ, heq⟩ := rpow_mean_mem_Ioo (q := (5 : ℝ) / 2) (by norm_num) κ hne
  rw [materialDiffusionFlux_of_ne κ hne]
  refine ⟨ξ, hξ, (lt_min hp hm).trans hξ.1, ?_⟩
  simpa [show (5 : ℝ) / 2 + 1 = 7 / 2 by norm_num,
    show (1 : ℝ) / ((5 : ℝ) / 2 + 1) = 2 / 7 by norm_num] using heq

/-- Strict positivity of `materialDiffusionFlux` for positive conductivity and temperatures. -/
theorem materialDiffusionFlux_pos {κ TPlus TMinus : ℝ} (hκ : 0 < κ) (hp : 0 < TPlus)
    (hm : 0 < TMinus) : 0 < materialDiffusionFlux κ TPlus TMinus := by
  rcases eq_or_ne TPlus TMinus with rfl | hne
  · rw [materialDiffusionFlux_self]
    exact mul_pos hκ (Real.rpow_pos_of_pos hp _)
  · obtain ⟨ξ, _, hξpos, heq⟩ := materialDiffusionFlux_eq_rpow_mem_Ioo κ hp hm hne
    rw [heq]
    exact mul_pos hκ (Real.rpow_pos_of_pos hξpos _)

/-- Nonnegativity of `materialDiffusionFlux` for nonnegative conductivity and positive temperatures.
-/
theorem materialDiffusionFlux_nonneg {κ TPlus TMinus : ℝ} (hκ : 0 ≤ κ) (hp : 0 < TPlus)
    (hm : 0 < TMinus) : 0 ≤ materialDiffusionFlux κ TPlus TMinus := by
  rcases eq_or_ne TPlus TMinus with rfl | hne
  · rw [materialDiffusionFlux_self]
    exact mul_nonneg hκ (Real.rpow_pos_of_pos hp _).le
  · obtain ⟨ξ, _, hξpos, heq⟩ := materialDiffusionFlux_eq_rpow_mem_Ioo κ hp hm hne
    rw [heq]
    exact mul_nonneg hκ (Real.rpow_pos_of_pos hξpos _).le

/-- Concrete numerical witness for `conductionFluxAux`: for `TPlus = 1` and `TMinus = 4`,
`conductionFluxAux 1 4 = 16382 / 39 > 0`. -/
theorem witness_conductionFluxAux_one_four :
    conductionFluxAux 1 4 = 16382 / 39 ∧ 0 < conductionFluxAux 1 4 := by
  have h4_13 : (4 : ℝ) ^ ((13 : ℝ) / 2) = 8192 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul zero_le_two]
    norm_num
  have hval : conductionFluxAux 1 4 = 16382 / 39 := by
    rw [conductionFluxAux_of_ne (by norm_num), Real.one_rpow, h4_13]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end InterfaceFluxes

/-! ### Local Orthogonal Polynomial Basis on Uniform Cells -/

section LocalBasis

/-- One-dimensional local orthogonal polynomial basis up to quadratic degree on a uniform cell
centered at `x_c` of width `h`: `0 ↦ 1`, `1 ↦ (x - x_c) / h`, `2 ↦ ((x - x_c) / h)^2 - 1/12`. -/
noncomputable def cellBasis1D (x_c h : ℝ) : Fin 3 → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun x ↦ (x - x_c) / h
  | 2 => fun x ↦ ((x - x_c) / h) ^ 2 - 1 / 12

@[simp, grind =]
theorem cellBasis1D_zero (x_c h x : ℝ) : cellBasis1D x_c h 0 x = 1 := by rfl

@[simp, grind =]
theorem cellBasis1D_one (x_c h x : ℝ) : cellBasis1D x_c h 1 x = (x - x_c) / h := by rfl

@[simp, grind =]
theorem cellBasis1D_two (x_c h x : ℝ) :
    cellBasis1D x_c h 2 x = ((x - x_c) / h) ^ 2 - 1 / 12 := by rfl

/-- Exact 1D `L^2` squared norms of `cellBasis1D` on a cell of width `h`: `h`, `h / 12`, `h / 180`.
-/
noncomputable def cellNormSq1D (h : ℝ) : Fin 3 → ℝ
  | 0 => h
  | 1 => h / 12
  | 2 => h / 180

@[simp, grind =]
theorem cellNormSq1D_zero (h : ℝ) : cellNormSq1D h 0 = h := by rfl

@[simp, grind =]
theorem cellNormSq1D_one (h : ℝ) : cellNormSq1D h 1 = h / 12 := by rfl

@[simp, grind =]
theorem cellNormSq1D_two (h : ℝ) : cellNormSq1D h 2 = h / 180 := by rfl

private lemma integral_cellBasis1D_poly (x_c : ℝ) {h : ℝ} (hh : h ≠ 0) (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ∫ x in (x_c - h / 2)..(x_c + h / 2),
      (c₀ + c₁ * ((x - x_c) / h) + c₂ * ((x - x_c) / h) ^ 2 +
       c₃ * ((x - x_c) / h) ^ 3 + c₄ * ((x - x_c) / h) ^ 4) =
      h * (c₀ + c₂ / 12 + c₄ / 80) := by
  let u : ℝ → ℝ := fun x ↦ (x - x_c) / h
  let f : ℝ → ℝ := fun x ↦ c₀ + c₁ * u x + c₂ * u x ^ 2 + c₃ * u x ^ 3 + c₄ * u x ^ 4
  have hF : ∀ x ∈ Set.uIcc (x_c - h / 2) (x_c + h / 2),
      HasDerivAt (fun y ↦ h * (c₀ * u y + (c₁ / 2) * u y ^ 2 + (c₂ / 3) * u y ^ 3 +
        (c₃ / 4) * u y ^ 4 + (c₄ / 5) * u y ^ 5)) (f x) x := fun x _ ↦ by
    have hu : HasDerivAt u (1 / h) x := by
      simpa [u] using ((hasDerivAt_id x).sub_const x_c).div_const h
    have hsum := (((((hu.const_mul c₀).add ((hu.pow 2).const_mul (c₁ / 2))).add
      ((hu.pow 3).const_mul (c₂ / 3))).add ((hu.pow 4).const_mul (c₃ / 4))).add
      ((hu.pow 5).const_mul (c₄ / 5))).const_mul h
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.pow_apply]
    · dsimp only [f]
      simp only [Nat.cast_ofNat]
      field_simp [hh]
      ring
  have hu : Continuous u := (continuous_id.sub continuous_const).div_const h
  have hcf : Continuous f := (((continuous_const.add (continuous_const.mul hu)).add
    (continuous_const.mul (hu.pow 2))).add (continuous_const.mul (hu.pow 3))).add
    (continuous_const.mul (hu.pow 4))
  have huR : u (x_c + h / 2) = 1 / 2 := by dsimp [u]; field_simp [hh]; ring
  have huL : u (x_c - h / 2) = -(1 / 2) := by dsimp [u]; field_simp [hh]; ring
  change ∫ x in (x_c - h / 2)..(x_c + h / 2), f x = h * (c₀ + c₂ / 12 + c₄ / 80)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcf.intervalIntegrable _ _), huR, huL]
  ring

private lemma integral_cellBasis1D_eq_poly (x_c : ℝ) {h : ℝ} (hh : h ≠ 0) (f : ℝ → ℝ)
    (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hf : ∀ x, f x = c₀ + c₁ * ((x - x_c) / h) + c₂ * ((x - x_c) / h) ^ 2 +
      c₃ * ((x - x_c) / h) ^ 3 + c₄ * ((x - x_c) / h) ^ 4) :
    ∫ x in (x_c - h / 2)..(x_c + h / 2), f x = h * (c₀ + c₂ / 12 + c₄ / 80) := by
  rw [show f = _ from funext hf]
  exact integral_cellBasis1D_poly x_c hh c₀ c₁ c₂ c₃ c₄

/-- Complete 1D `L^2` inner product table for `cellBasis1D` on `[x_c - h / 2, x_c + h / 2]`
when `0 < h`. -/
theorem integral_cellBasis1D_mul (x_c : ℝ) {h : ℝ} (hh : 0 < h) (m n : Fin 3) :
    ∫ x in (x_c - h / 2)..(x_c + h / 2), cellBasis1D x_c h m x * cellBasis1D x_c h n x =
      if m = n then cellNormSq1D h m else 0 := by
  have hne : h ≠ 0 := hh.ne'
  fin_cases m <;> fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceEq, ↓reduceIte, cellNormSq1D_zero, cellNormSq1D_one, cellNormSq1D_two]
  · rw [integral_cellBasis1D_eq_poly x_c hne _ 1 0 0 0 0 fun _ ↦ by simp]; ring
  · rw [integral_cellBasis1D_eq_poly x_c hne _ 0 1 0 0 0 fun _ ↦ by simp]; ring
  · rw [integral_cellBasis1D_eq_poly x_c hne _ (-1 / 12) 0 1 0 0 fun _ ↦ by simp; ring]; ring
  · rw [integral_cellBasis1D_eq_poly x_c hne _ 0 1 0 0 0 fun _ ↦ by simp]; ring
  · rw [integral_cellBasis1D_eq_poly x_c hne _ 0 0 1 0 0 fun _ ↦ by simp; ring]; ring
  · rw [integral_cellBasis1D_eq_poly x_c hne _ 0 (-1 / 12) 0 1 0 fun _ ↦ by simp; ring]; ring
  · rw [integral_cellBasis1D_eq_poly x_c hne _ (-1 / 12) 0 1 0 0 fun _ ↦ by simp; ring]; ring
  · rw [integral_cellBasis1D_eq_poly x_c hne _ 0 (-1 / 12) 0 1 0 fun _ ↦ by simp; ring]; ring
  · rw [integral_cellBasis1D_eq_poly x_c hne _ (1 / 144) 0 (-1 / 6) 0 1 fun _ ↦ by simp; ring]
    ring

/-- Exact `L^2` orthogonality of distinct 1D cell basis polynomials for `0 < h`. -/
theorem integral_cellBasis1D_mul_eq_zero (x_c : ℝ) {h : ℝ} (hh : 0 < h) {m n : Fin 3}
    (hmn : m ≠ n) :
    ∫ x in (x_c - h / 2)..(x_c + h / 2), cellBasis1D x_c h m x * cellBasis1D x_c h n x = 0 := by
  rw [integral_cellBasis1D_mul x_c hh m n, ite_eq_right hmn]

/-- Exact 1D `L^2` squared norm of `cellBasis1D x_c h 0` is `h`. -/
theorem integral_cellBasis1D_sq_zero (x_c : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ x in (x_c - h / 2)..(x_c + h / 2), cellBasis1D x_c h 0 x ^ 2 = h := by
  simp_rw [sq]
  rw [integral_cellBasis1D_mul x_c hh 0 0]
  simp

/-- Exact 1D `L^2` squared norm of `cellBasis1D x_c h 1` is `h / 12`. -/
theorem integral_cellBasis1D_sq_one (x_c : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ x in (x_c - h / 2)..(x_c + h / 2), cellBasis1D x_c h 1 x ^ 2 = h / 12 := by
  simp_rw [sq]
  rw [integral_cellBasis1D_mul x_c hh 1 1]
  simp

/-- Exact 1D `L^2` squared norm of `cellBasis1D x_c h 2` is `h / 180`. -/
theorem integral_cellBasis1D_sq_two (x_c : ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ x in (x_c - h / 2)..(x_c + h / 2), cellBasis1D x_c h 2 x ^ 2 = h / 180 := by
  simp_rw [sq]
  rw [integral_cellBasis1D_mul x_c hh 2 2]
  simp

/-- Two-dimensional tensor-product local orthogonal polynomial basis on a rectangular cell
centered at `(x_c, y_c)` with side lengths `(hx, hy)`. -/
noncomputable def cellBasis2D (x_c y_c hx hy : ℝ) (m n : Fin 3) (p : ℝ × ℝ) : ℝ :=
  cellBasis1D x_c hx m p.1 * cellBasis1D y_c hy n p.2

/-- Definitional unfolding of `cellBasis2D`. -/
theorem cellBasis2D_def (x_c y_c hx hy : ℝ) (m n : Fin 3) : cellBasis2D x_c y_c hx hy m n =
    fun p ↦ cellBasis1D x_c hx m p.1 * cellBasis1D y_c hy n p.2 := by rfl

@[simp, grind =]
theorem cellBasis2D_apply (x_c y_c hx hy : ℝ) (m n : Fin 3) (p : ℝ × ℝ) :
    cellBasis2D x_c y_c hx hy m n p = cellBasis1D x_c hx m p.1 * cellBasis1D y_c hy n p.2 := by
  rfl

/-- Complete 2D `L^2` inner product table for `cellBasis2D` over the cell rectangle
`[x_c - hx / 2, x_c + hx / 2] × [y_c - hy / 2, y_c + hy / 2]` when `0 < hx` and `0 < hy`. -/
theorem integral_cellBasis2D_mul (x_c y_c : ℝ) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (m₁ n₁ m₂ n₂ : Fin 3) :
    ∫ p in Set.Icc (x_c - hx / 2) (x_c + hx / 2) ×ˢ Set.Icc (y_c - hy / 2) (y_c + hy / 2),
      cellBasis2D x_c y_c hx hy m₁ n₁ p * cellBasis2D x_c y_c hx hy m₂ n₂ p =
      if (m₁, n₁) = (m₂, n₂) then cellNormSq1D hx m₁ * cellNormSq1D hy n₁ else 0 := by
  let fx : ℝ → ℝ := fun x ↦ cellBasis1D x_c hx m₁ x * cellBasis1D x_c hx m₂ x
  let fy : ℝ → ℝ := fun y ↦ cellBasis1D y_c hy n₁ y * cellBasis1D y_c hy n₂ y
  have hprod : (fun p : ℝ × ℝ ↦
      cellBasis2D x_c y_c hx hy m₁ n₁ p * cellBasis2D x_c y_c hx hy m₂ n₂ p) =
      fun p : ℝ × ℝ ↦ fx p.1 * fy p.2 := by
    ext p
    simp only [cellBasis2D_apply, fx, fy]
    ring
  rw [hprod, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul fx fy,
    MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_of_le (by linarith),
    integral_cellBasis1D_mul x_c hhx m₁ m₂, integral_cellBasis1D_mul y_c hhy n₁ n₂]
  by_cases hm : m₁ = m₂ <;> by_cases hn : n₁ = n₂ <;> simp [hm, hn]

/-- Exact 2D `L^2` orthogonality of distinct tensor-product basis functions for `0 < hx, 0 < hy`.
-/
theorem integral_cellBasis2D_mul_eq_zero (x_c y_c : ℝ) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {m₁ n₁ m₂ n₂ : Fin 3} (hne : (m₁, n₁) ≠ (m₂, n₂)) :
    ∫ p in Set.Icc (x_c - hx / 2) (x_c + hx / 2) ×ˢ Set.Icc (y_c - hy / 2) (y_c + hy / 2),
      cellBasis2D x_c y_c hx hy m₁ n₁ p * cellBasis2D x_c y_c hx hy m₂ n₂ p = 0 := by
  rw [integral_cellBasis2D_mul x_c y_c hhx hhy m₁ n₁ m₂ n₂, ite_eq_right hne]

/-- Exact 2D `L^2` squared norm of `cellBasis2D x_c y_c hx hy m n` for `0 < hx, 0 < hy`. -/
theorem integral_cellBasis2D_sq (x_c y_c : ℝ) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (m n : Fin 3) :
    ∫ p in Set.Icc (x_c - hx / 2) (x_c + hx / 2) ×ˢ Set.Icc (y_c - hy / 2) (y_c + hy / 2),
      cellBasis2D x_c y_c hx hy m n p ^ 2 = cellNormSq1D hx m * cellNormSq1D hy n := by
  simp_rw [sq]
  rw [integral_cellBasis2D_mul x_c y_c hhx hhy m n m n, ite_eq_left rfl]

end LocalBasis

end Papers.arxiv_2401_15941
