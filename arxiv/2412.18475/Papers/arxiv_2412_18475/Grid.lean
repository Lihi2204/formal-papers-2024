module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikhil Manoj, G. D. Veerappa Gowda, and Sudarshan Kumar K., "A positivity-preserving second-order
scheme for multi-dimensional systems of non-local conservation laws", arXiv:2412.18475v1
(2024-12-24), https://arxiv.org/abs/2412.18475v1. Original paper copyright (c) 2024 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Two-Dimensional Cartesian Grid, Cell Averages, and $L^1$/$L^\infty$ Discrete Norms

Grid geometry, initial datum cell-average discretization, and piecewise-constant space-time
approximations $\boldsymbol{\rho}_\Delta$ on $\mathbb{R}_+ \times \mathbb{R}^2$ for the
second-order finite-volume scheme of `arXiv:2412.18475v1`.

## Main declarations

- `Papers.arxiv_2412_18475.xHalf`, `Papers.arxiv_2412_18475.yHalf`,
  `Papers.arxiv_2412_18475.cellBox`: uniform 2D Cartesian cell interfaces and
  half-open control volumes $[x_{i-1/2}, x_{i+1/2}) \times [y_{j-1/2}, y_{j+1/2})$.
- `Papers.arxiv_2412_18475.InitialDensityReg`, `Papers.arxiv_2412_18475.densityVecL1Norm`,
  `Papers.arxiv_2412_18475.densityLInftyNorm`, `Papers.arxiv_2412_18475.densityVecLInftyNorm`:
  genuine $L^1 \cap L^\infty$ regularity and vector norms on $\mathbb{R}^2 \to \mathbb{R}^N$.
- `Papers.arxiv_2412_18475.initCellAvg`: initial cell averages
  $\rho_{ij}^{k,0} = \frac{1}{\Delta x \Delta y} \int_{x_{i-1/2}}^{x_{i+1/2}}
  \int_{y_{j-1/2}}^{y_{j+1/2}} \rho_0^k(x, y)\,dx\,dy$ with nonnegativity, $L^\infty$ bound,
  and $\ell^1(\mathbb{Z}^2)$ mass identity.
- `Papers.arxiv_2412_18475.piecewiseConstSlice`,
  `Papers.arxiv_2412_18475.piecewiseConstApprox`: piecewise-constant space-time
  approximate solutions $\rho_\Delta^k(t, x, y)$ with exact $L^1$ and $L^\infty$ norm
  characterizations.

## Source correspondence

- `final.tex` (`arXiv:2412.18475v1`):
  - Section 2.1 (Notations, line 342): `densityVecL1Norm`, `densityLInftyNorm`,
    `densityVecLInftyNorm`.
  - Section 3 (lines 370–378, 412–415) and Section 4 (lines 490–493): `xHalf`, `yHalf`,
    `cellBox`, `initCellAvg`, `piecewiseConstSlice`, `piecewiseConstApprox`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2412_18475

open MeasureTheory Set NumericalAnalysis.FiniteVolume

/-! ### 1. Two-Dimensional Uniform Cartesian Cells -/

section Grid2D

/-- Right $x$-interface $x_{i+1/2} = (i + 1/2)\,\Delta x$. -/
def xHalf (dx : ℝ) (i : ℤ) : ℝ :=
  cellRightEdge dx i

/-- Top $y$-interface $y_{j+1/2} = (j + 1/2)\,\Delta y$. -/
def yHalf (dy : ℝ) (j : ℤ) : ℝ :=
  cellRightEdge dy j

theorem xHalf_def (dx : ℝ) (i : ℤ) : xHalf dx i = cellRightEdge dx i := rfl

theorem yHalf_def (dy : ℝ) (j : ℤ) : yHalf dy j = cellRightEdge dy j := rfl

/-- The left $x$-interface of cell $i$ coincides with $x_{(i - 1) + 1/2}$. -/
theorem xHalf_sub_one_eq_cellLeftEdge (dx : ℝ) (i : ℤ) :
    xHalf dx (i - 1) = cellLeftEdge dx i := by
  rw [xHalf_def, cellRightEdge_eq_succ_cellLeftEdge, sub_add_cancel]

/-- The bottom $y$-interface of cell $j$ coincides with $y_{(j - 1) + 1/2}$. -/
theorem yHalf_sub_one_eq_cellLeftEdge (dy : ℝ) (j : ℤ) :
    yHalf dy (j - 1) = cellLeftEdge dy j := by
  rw [yHalf_def, cellRightEdge_eq_succ_cellLeftEdge, sub_add_cancel]

/-- Spacing between adjacent $x$-interfaces $x_{i+1/2} - x_{i-1/2} = \Delta x$. -/
@[simp, grind =]
theorem xHalf_sub_prev (dx : ℝ) (i : ℤ) : xHalf dx i - xHalf dx (i - 1) = dx := by
  rw [xHalf_sub_one_eq_cellLeftEdge, xHalf_def, cellRightEdge_sub_cellLeftEdge]

/-- Spacing between adjacent $y$-interfaces $y_{j+1/2} - y_{j-1/2} = \Delta y$. -/
@[simp, grind =]
theorem yHalf_sub_prev (dy : ℝ) (j : ℤ) : yHalf dy j - yHalf dy (j - 1) = dy := by
  rw [yHalf_sub_one_eq_cellLeftEdge, yHalf_def, cellRightEdge_sub_cellLeftEdge]

/-- Difference between adjacent $x$-midpoints $(x_{i+1/2} - x_l) - (x_{i-1/2} - x_l) = \Delta x$. -/
theorem xHalf_sub_cellCenter_sub_prev (dx : ℝ) (i l : ℤ) :
    (xHalf dx i - cellCenter dx l) - (xHalf dx (i - 1) - cellCenter dx l) = dx := by
  rw [sub_sub_sub_cancel_right, xHalf_sub_prev]

/-- Difference between adjacent $y$-midpoints $(y_{j+1/2} - y_p) - (y_{j-1/2} - y_p) = \Delta y$. -/
theorem yHalf_sub_cellCenter_sub_prev (dy : ℝ) (j p : ℤ) :
    (yHalf dy j - cellCenter dy p) - (yHalf dy (j - 1) - cellCenter dy p) = dy := by
  rw [sub_sub_sub_cancel_right, yHalf_sub_prev]

/-- Half-open 2D Cartesian control volume
$[x_{i-1/2}, x_{i+1/2}) \times [y_{j-1/2}, y_{j+1/2})$. -/
def cellBox (dx dy : ℝ) (i j : ℤ) : Set (ℝ × ℝ) :=
  Ico (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ Ico (cellLeftEdge dy j) (cellRightEdge dy j)

theorem cellBox_def (dx dy : ℝ) (i j : ℤ) :
    cellBox dx dy i j =
      Ico (cellLeftEdge dx i) (cellRightEdge dx i) ×ˢ
        Ico (cellLeftEdge dy j) (cellRightEdge dy j) := rfl

@[simp, grind =]
theorem mem_cellBox_iff (dx dy : ℝ) (i j : ℤ) (z : ℝ × ℝ) :
    z ∈ cellBox dx dy i j ↔ IsCellIndex dx z.1 i ∧ IsCellIndex dy z.2 j :=
  Iff.rfl

theorem measurableSet_cellBox (dx dy : ℝ) (i j : ℤ) : MeasurableSet (cellBox dx dy i j) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- Two-dimensional cell area: `volume (cellBox dx dy i j) = ENNReal.ofReal (dx * dy)` for
$\Delta x \ge 0$. -/
theorem volume_cellBox {dx : ℝ} (hdx : 0 ≤ dx) (dy : ℝ) (i j : ℤ) :
    volume (cellBox dx dy i j) = ENNReal.ofReal (dx * dy) := by
  rw [cellBox_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    cellRightEdge_sub_cellLeftEdge, cellRightEdge_sub_cellLeftEdge, ← ENNReal.ofReal_mul hdx]

/-- Membership of `z` in `cellBox dx dy (cellIndex dx z.1) (cellIndex dy z.2)` for positive mesh
sizes $\Delta x, \Delta y > 0$. -/
theorem mem_cellBox_cellIndex {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (z : ℝ × ℝ) :
    z ∈ cellBox dx dy (cellIndex dx z.1) (cellIndex dy z.2) :=
  ⟨isCellIndex_cellIndex hdx z.1, isCellIndex_cellIndex hdy z.2⟩

/-- Uniqueness of the containing 2D cell index pair for $\Delta x, \Delta y > 0$. -/
theorem cellBox_eq_of_mem {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) {i j : ℤ} {z : ℝ × ℝ}
    (hz : z ∈ cellBox dx dy i j) : i = cellIndex dx z.1 ∧ j = cellIndex dy z.2 :=
  ⟨eq_cellIndex_of_isCellIndex hdx hz.1, eq_cellIndex_of_isCellIndex hdy hz.2⟩

/-- Pairwise disjointness of the 2D control volumes `cellBox dx dy p.1 p.2` for
$\Delta x, \Delta y > 0$. -/
theorem pairwise_disjoint_cellBox {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) :
    Pairwise (fun p q : ℤ × ℤ ↦ Disjoint (cellBox dx dy p.1 p.2) (cellBox dx dy q.1 q.2)) := by
  intro p q hpq
  rw [Set.disjoint_left]
  intro z hzp hzq
  have hp := cellBox_eq_of_mem hdx hdy hzp
  have hq := cellBox_eq_of_mem hdx hdy hzq
  exact hpq (Prod.ext (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm))

/-- Full-plane partition: the union of all `cellBox dx dy p.1 p.2` covers $\mathbb{R}^2$ whenever
$\Delta x, \Delta y > 0$. -/
theorem iUnion_cellBox_eq_univ {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) :
    (⋃ p : ℤ × ℤ, cellBox dx dy p.1 p.2) = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨⟨cellIndex dx z.1, cellIndex dy z.2⟩, mem_cellBox_cellIndex hdx hdy z⟩

end Grid2D

/-! ### 2. $L^1 \cap L^\infty(\mathbb{R}^2; \mathbb{R}_+^N)$ Regularity and Norms -/

section InitialDataAndNorms

/-- Regularity predicate for nonnegative initial data
$\boldsymbol{\rho}_0 \in L^1 \cap L^\infty(\mathbb{R}^2; \mathbb{R}_+^N)$. -/
def InitialDensityReg {N : ℕ} (ρ₀ : Fin N → ℝ × ℝ → ℝ) : Prop :=
  ∀ k : Fin N, Integrable (ρ₀ k) volume ∧ MemLp (ρ₀ k) ⊤ volume ∧ (∀ᵐ z ∂volume, 0 ≤ ρ₀ k z)

theorem initialDensityReg_def {N : ℕ} (ρ₀ : Fin N → ℝ × ℝ → ℝ) :
    InitialDensityReg ρ₀ ↔
      ∀ k : Fin N, Integrable (ρ₀ k) volume ∧ MemLp (ρ₀ k) ⊤ volume ∧
        (∀ᵐ z ∂volume, 0 ≤ ρ₀ k z) := Iff.rfl

@[simp, grind =]
theorem initialDensityReg_iff {N : ℕ} (ρ₀ : Fin N → ℝ × ℝ → ℝ) :
    InitialDensityReg ρ₀ ↔
      ∀ k : Fin N, Integrable (ρ₀ k) volume ∧ MemLp (ρ₀ k) ⊤ volume ∧
        (∀ᵐ z ∂volume, 0 ≤ ρ₀ k z) := Iff.rfl

theorem InitialDensityReg.integrable {N : ℕ} {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (h : InitialDensityReg ρ₀) (k : Fin N) : Integrable (ρ₀ k) volume :=
  (h k).1

theorem InitialDensityReg.memLp_top {N : ℕ} {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (h : InitialDensityReg ρ₀) (k : Fin N) : MemLp (ρ₀ k) ⊤ volume :=
  (h k).2.1

theorem InitialDensityReg.ae_nonneg {N : ℕ} {ρ₀ : Fin N → ℝ × ℝ → ℝ}
    (h : InitialDensityReg ρ₀) (k : Fin N) : ∀ᵐ z ∂volume, 0 ≤ ρ₀ k z :=
  (h k).2.2

/-- Total vector $L^1$ norm $\|\boldsymbol{\rho}\|_{L^1} := \sum_{k=1}^N \|\rho^k\|_{L^1}$. -/
def densityVecL1Norm {N : ℕ} (ρ : Fin N → ℝ × ℝ → ℝ) : ℝ :=
  ∑ k : Fin N, ∫ z : ℝ × ℝ, |ρ k z|

theorem densityVecL1Norm_def {N : ℕ} (ρ : Fin N → ℝ × ℝ → ℝ) :
    densityVecL1Norm ρ = ∑ k : Fin N, ∫ z : ℝ × ℝ, |ρ k z| := rfl

theorem densityVecL1Norm_nonneg {N : ℕ} (ρ : Fin N → ℝ × ℝ → ℝ) : 0 ≤ densityVecL1Norm ρ :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _

/-- Scalar $L^\infty$ norm $\|u\|_{L^\infty}$ on $\mathbb{R}^2$. -/
def densityLInftyNorm (u : ℝ × ℝ → ℝ) : ℝ :=
  (eLpNorm u ⊤ volume).toReal

theorem densityLInftyNorm_def (u : ℝ × ℝ → ℝ) :
    densityLInftyNorm u = (eLpNorm u ⊤ volume).toReal := rfl

theorem densityLInftyNorm_nonneg (u : ℝ × ℝ → ℝ) : 0 ≤ densityLInftyNorm u :=
  ENNReal.toReal_nonneg

/-- Vector $L^\infty$ norm
$\|\boldsymbol{\rho}\| := \max_{k \in \{1,\dots,N\}} \|\rho^k\|_{L^\infty}$. -/
def densityVecLInftyNorm {N : ℕ} [NeZero N] (ρ : Fin N → ℝ × ℝ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k ↦ densityLInftyNorm (ρ k))

theorem densityVecLInftyNorm_def {N : ℕ} [NeZero N] (ρ : Fin N → ℝ × ℝ → ℝ) :
    densityVecLInftyNorm ρ =
      Finset.univ.sup' Finset.univ_nonempty (fun k ↦ densityLInftyNorm (ρ k)) :=
  rfl

theorem densityLInftyNorm_le_densityVecLInftyNorm {N : ℕ} [NeZero N]
    (ρ : Fin N → ℝ × ℝ → ℝ) (k : Fin N) :
    densityLInftyNorm (ρ k) ≤ densityVecLInftyNorm ρ :=
  Finset.le_sup' (fun j ↦ densityLInftyNorm (ρ j)) (Finset.mem_univ k)

theorem densityVecLInftyNorm_le_iff {N : ℕ} [NeZero N] {ρ : Fin N → ℝ × ℝ → ℝ} {B : ℝ} :
    densityVecLInftyNorm ρ ≤ B ↔ ∀ k : Fin N, densityLInftyNorm (ρ k) ≤ B :=
  ⟨fun h k ↦ (densityLInftyNorm_le_densityVecLInftyNorm ρ k).trans h,
    fun h ↦ Finset.sup'_le _ _ fun k _ ↦ h k⟩

theorem densityVecLInftyNorm_nonneg {N : ℕ} [NeZero N] (ρ : Fin N → ℝ × ℝ → ℝ) :
    0 ≤ densityVecLInftyNorm ρ :=
  (densityLInftyNorm_nonneg (ρ 0)).trans (densityLInftyNorm_le_densityVecLInftyNorm ρ 0)

/-- Cell-average discretization of the initial datum $\boldsymbol{\rho}_0$:
$\rho_{ij}^{k,0} = \frac{1}{\Delta x \Delta y} \int_{x_{i-1/2}}^{x_{i+1/2}}
\int_{y_{j-1/2}}^{y_{j+1/2}} \rho_0^k(x, y)\,dx\,dy$. -/
def initCellAvg {N : ℕ} (dx dy : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) (k : Fin N) (i j : ℤ) : ℝ :=
  (dx * dy)⁻¹ * ∫ z in cellBox dx dy i j, ρ₀ k z

theorem initCellAvg_def {N : ℕ} (dx dy : ℝ) (ρ₀ : Fin N → ℝ × ℝ → ℝ) (k : Fin N) (i j : ℤ) :
    initCellAvg dx dy ρ₀ k i j = (dx * dy)⁻¹ * ∫ z in cellBox dx dy i j, ρ₀ k z := rfl

/-- Iterated interval integral formula for `initCellAvg` when
$\rho_0^k \in L^1(\mathbb{R}^2)$ and $\Delta x, \Delta y > 0$. -/
theorem initCellAvg_eq_iterated_intervalIntegral {N : ℕ} {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {ρ₀ : Fin N → ℝ × ℝ → ℝ} {k : Fin N} (hInt : Integrable (ρ₀ k) volume) (i j : ℤ) :
    initCellAvg dx dy ρ₀ k i j = (dx * dy)⁻¹ *
      ∫ x in cellLeftEdge dx i..cellRightEdge dx i,
        ∫ y in cellLeftEdge dy j..cellRightEdge dy j, ρ₀ k (x, y) := by
  have hxle : cellLeftEdge dx i ≤ cellRightEdge dx i := (cellLeftEdge_lt_cellRightEdge hdx i).le
  have hyle : cellLeftEdge dy j ≤ cellRightEdge dy j := (cellLeftEdge_lt_cellRightEdge hdy j).le
  have hIco_x : (volume : Measure ℝ).restrict (Ico (cellLeftEdge dx i) (cellRightEdge dx i)) =
      volume.restrict (Ioc (cellLeftEdge dx i) (cellRightEdge dx i)) :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc
  have hIco_y : (volume : Measure ℝ).restrict (Ico (cellLeftEdge dy j) (cellRightEdge dy j)) =
      volume.restrict (Ioc (cellLeftEdge dy j) (cellRightEdge dy j)) :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc
  rw [initCellAvg_def, cellBox_def, Measure.volume_eq_prod, setIntegral_prod _ hInt.integrableOn]
  simp only [hIco_x, hIco_y]
  congr 1
  rw [intervalIntegral.integral_of_le hxle]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  rw [intervalIntegral.integral_of_le hyle]

/-- Nonnegativity of `initCellAvg` from a.e. nonnegativity of $\rho_0^k$ and
$\Delta x, \Delta y > 0$. -/
theorem initCellAvg_nonneg {N : ℕ} {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {ρ₀ : Fin N → ℝ × ℝ → ℝ} {k : Fin N} (hnn : ∀ᵐ z ∂volume, 0 ≤ ρ₀ k z) (i j : ℤ) :
    0 ≤ initCellAvg dx dy ρ₀ k i j := by
  rw [initCellAvg_def]
  exact mul_nonneg (inv_nonneg.mpr (mul_pos hdx hdy).le)
    (setIntegral_nonneg_ae (measurableSet_cellBox dx dy i j) (hnn.mono fun z hz _ ↦ hz))

/-- $L^\infty$ bound on initial cell averages:
$0 \le \rho_{ij}^{k,0} \le \|\rho_0^k\|_{L^\infty}$. -/
theorem initCellAvg_le_linfty {N : ℕ} {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {ρ₀ : Fin N → ℝ × ℝ → ℝ} {k : Fin N} (hInt : Integrable (ρ₀ k) volume)
    (hMem : MemLp (ρ₀ k) ⊤ volume) (i j : ℤ) :
    initCellAvg dx dy ρ₀ k i j ≤ densityLInftyNorm (ρ₀ k) := by
  have hae : ∀ᵐ z ∂volume, ρ₀ k z ≤ densityLInftyNorm (ρ₀ k) := by
    have h1 := ae_le_eLpNormEssSup (f := ρ₀ k) (μ := volume)
    have htop : eLpNormEssSup (ρ₀ k) volume = eLpNorm (ρ₀ k) ⊤ volume :=
      (eLpNorm_exponent_top hMem.aestronglyMeasurable).symm
    filter_upwards [h1] with z hz
    have hle : ENNReal.ofReal ‖ρ₀ k z‖ ≤ eLpNorm (ρ₀ k) ⊤ volume := by
      simpa [Real.eNorm_eq_ofReal_abs, ← htop] using hz
    have hto := ENNReal.toReal_mono hMem.eLpNorm_ne_top hle
    rw [ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs] at hto
    exact (le_abs_self _).trans hto
  have hle_int : ∫ z in cellBox dx dy i j, ρ₀ k z ≤
      ∫ _ in cellBox dx dy i j, densityLInftyNorm (ρ₀ k) := by
    refine setIntegral_mono_ae_restrict hInt.integrableOn ?_ ?_
    · exact integrableOn_const (by rw [volume_cellBox hdx.le dy]; exact ENNReal.ofReal_ne_top)
    · exact ae_restrict_of_ae hae
  have hconst : ∫ _ in cellBox dx dy i j, densityLInftyNorm (ρ₀ k) =
      (dx * dy) * densityLInftyNorm (ρ₀ k) := by
    rw [setIntegral_const, Measure.real_def, volume_cellBox hdx.le dy,
      ENNReal.toReal_ofReal (mul_pos hdx hdy).le, smul_eq_mul]
  rw [initCellAvg_def]
  have harea : 0 < dx * dy := mul_pos hdx hdy
  calc (dx * dy)⁻¹ * ∫ z in cellBox dx dy i j, ρ₀ k z
      ≤ (dx * dy)⁻¹ * ((dx * dy) * densityLInftyNorm (ρ₀ k)) :=
        mul_le_mul_of_nonneg_left (hle_int.trans_eq hconst) (inv_nonneg.mpr harea.le)
    _ = densityLInftyNorm (ρ₀ k) := inv_mul_cancel_left₀ harea.ne' _

/-- Summability of initial cell integrals and averages over $\mathbb{Z} \times \mathbb{Z}$. -/
theorem summable_initCellAvg {N : ℕ} {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {ρ₀ : Fin N → ℝ × ℝ → ℝ} {k : Fin N} (hInt : Integrable (ρ₀ k) volume) :
    Summable (fun p : ℤ × ℤ ↦ initCellAvg dx dy ρ₀ k p.1 p.2) := by
  have hhas : HasSum (fun p : ℤ × ℤ ↦ ∫ z in cellBox dx dy p.1 p.2, ρ₀ k z)
      (∫ z in ⋃ p : ℤ × ℤ, cellBox dx dy p.1 p.2, ρ₀ k z) :=
    hasSum_integral_iUnion (fun p ↦ measurableSet_cellBox dx dy p.1 p.2)
      (pairwise_disjoint_cellBox hdx hdy) hInt.integrableOn
  simpa [initCellAvg_def] using hhas.summable.mul_left (dx * dy)⁻¹

/-- Exact $\ell^1(\mathbb{Z}^2)$ mass identity for initial cell averages:
$\Delta x \Delta y \sum_{i,j \in \mathbb{Z}} \rho_{ij}^{k,0} = \int_{\mathbb{R}^2} \rho_0^k$. -/
theorem dx_dy_mul_tsum_initCellAvg {N : ℕ} {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {ρ₀ : Fin N → ℝ × ℝ → ℝ} {k : Fin N} (hInt : Integrable (ρ₀ k) volume) :
    (dx * dy) * ∑' p : ℤ × ℤ, initCellAvg dx dy ρ₀ k p.1 p.2 = ∫ z : ℝ × ℝ, ρ₀ k z := by
  have hsum := integral_iUnion (fun p : ℤ × ℤ ↦ measurableSet_cellBox dx dy p.1 p.2)
    (pairwise_disjoint_cellBox hdx hdy) hInt.integrableOn
  rw [iUnion_cellBox_eq_univ hdx hdy, Measure.restrict_univ] at hsum
  simp_rw [initCellAvg_def]
  rw [tsum_mul_left, ← mul_assoc, mul_inv_cancel₀ (mul_pos hdx hdy).ne', one_mul, ← hsum]

/-- For a.e.-nonnegative $\rho_0^k \in L^1(\mathbb{R}^2)$,
$\Delta x \Delta y \sum_{i,j \in \mathbb{Z}} |\rho_{ij}^{k,0}| = \|\rho_0^k\|_{L^1}$. -/
theorem dx_dy_mul_tsum_abs_initCellAvg {N : ℕ} {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {ρ₀ : Fin N → ℝ × ℝ → ℝ} {k : Fin N} (hInt : Integrable (ρ₀ k) volume)
    (hnn : ∀ᵐ z ∂volume, 0 ≤ ρ₀ k z) :
    (dx * dy) * ∑' p : ℤ × ℤ, |initCellAvg dx dy ρ₀ k p.1 p.2| = ∫ z : ℝ × ℝ, |ρ₀ k z| := by
  have habs_cell : (fun p : ℤ × ℤ ↦ |initCellAvg dx dy ρ₀ k p.1 p.2|) =
      fun p : ℤ × ℤ ↦ initCellAvg dx dy ρ₀ k p.1 p.2 :=
    funext fun p ↦ abs_of_nonneg (initCellAvg_nonneg hdx hdy hnn p.1 p.2)
  rw [habs_cell, dx_dy_mul_tsum_initCellAvg hdx hdy hInt]
  exact integral_congr_ae (hnn.mono fun z hz ↦ (abs_of_nonneg hz).symm)

end InitialDataAndNorms

/-! ### 3. Piecewise-Constant Space-Time Approximations $\boldsymbol{\rho}_\Delta$ -/

section PiecewiseConstApprox

/-- Spatial piecewise-constant slice on the uniform Cartesian grid: equals $u_{ij}$ on
$[x_{i-1/2}, x_{i+1/2}) \times [y_{j-1/2}, y_{j+1/2})$. -/
def piecewiseConstSlice (dx dy : ℝ) (u : ℤ → ℤ → ℝ) (z : ℝ × ℝ) : ℝ :=
  u (cellIndex dx z.1) (cellIndex dy z.2)

theorem piecewiseConstSlice_def (dx dy : ℝ) (u : ℤ → ℤ → ℝ) (z : ℝ × ℝ) :
    piecewiseConstSlice dx dy u z = u (cellIndex dx z.1) (cellIndex dy z.2) := rfl

/-- Evaluation of `piecewiseConstSlice` inside `cellBox dx dy i j`. -/
theorem piecewiseConstSlice_of_mem_cellBox {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (u : ℤ → ℤ → ℝ) {i j : ℤ} {z : ℝ × ℝ} (hz : z ∈ cellBox dx dy i j) :
    piecewiseConstSlice dx dy u z = u i j := by
  obtain ⟨hi, hj⟩ := cellBox_eq_of_mem hdx hdy hz
  rw [piecewiseConstSlice_def, hi, hj]

private lemma measurable_cellIndex (dx : ℝ) : Measurable (cellIndex dx) := by
  have h1 : Measurable (fun x : ℝ ↦ x / dx + 1 / 2) :=
    (measurable_id.div_const dx).add_const (1 / 2)
  exact Int.measurable_floor.comp h1

/-- Measurability of `piecewiseConstSlice` for any grid values `u : ℤ → ℤ → ℝ`. -/
theorem measurable_piecewiseConstSlice (dx dy : ℝ) (u : ℤ → ℤ → ℝ) :
    Measurable (piecewiseConstSlice dx dy u) := by
  have hidx : Measurable (fun z : ℝ × ℝ ↦ (cellIndex dx z.1, cellIndex dy z.2)) :=
    (measurable_cellIndex dx).comp measurable_fst |>.prodMk
      ((measurable_cellIndex dy).comp measurable_snd)
  exact (Measurable.of_discrete (f := fun p : ℤ × ℤ ↦ u p.1 p.2)).comp hidx

/-- Full space-time piecewise-constant function $\rho_\Delta^k(t, x, y) = \rho_{ij}^{k,n}$ for
$(t, x, y) \in [t^n, t^{n+1}) \times [x_{i-1/2}, x_{i+1/2}) \times [y_{j-1/2}, y_{j+1/2})$
(with $t \ge 0$). -/
def piecewiseConstApprox {N : ℕ} (dx dy dt : ℝ) (u : ℕ → Fin N → ℤ → ℤ → ℝ)
    (k : Fin N) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  if 0 ≤ t then piecewiseConstSlice dx dy (u ⌊t / dt⌋₊ k) z else 0

theorem piecewiseConstApprox_def {N : ℕ} (dx dy dt : ℝ) (u : ℕ → Fin N → ℤ → ℤ → ℝ)
    (k : Fin N) (t : ℝ) (z : ℝ × ℝ) :
    piecewiseConstApprox dx dy dt u k t z =
      if 0 ≤ t then piecewiseConstSlice dx dy (u ⌊t / dt⌋₊ k) z else 0 := rfl

/-- On $t \ge 0$, `piecewiseConstApprox dx dy dt u k t` equals the spatial slice at step
$\lfloor t / \Delta t \rfloor$. -/
theorem piecewiseConstApprox_eq_slice {N : ℕ} (dx dy dt : ℝ) (u : ℕ → Fin N → ℤ → ℤ → ℝ)
    (k : Fin N) {t : ℝ} (ht : 0 ≤ t) :
    piecewiseConstApprox dx dy dt u k t = piecewiseConstSlice dx dy (u ⌊t / dt⌋₊ k) := by
  ext z
  simp [piecewiseConstApprox_def, ht]

/-- At $t = 0$, `piecewiseConstApprox dx dy dt u k 0` equals the initial spatial slice
`piecewiseConstSlice dx dy (u 0 k)`. -/
@[simp, grind =]
theorem piecewiseConstApprox_zero_time {N : ℕ} (dx dy dt : ℝ) (u : ℕ → Fin N → ℤ → ℤ → ℝ)
    (k : Fin N) :
    piecewiseConstApprox dx dy dt u k 0 = piecewiseConstSlice dx dy (u 0 k) := by
  ext z
  simp [piecewiseConstApprox_def]

/-- Exact evaluation of `piecewiseConstApprox` on the space-time cell
$[t^n, t^{n+1}) \times [x_{i-1/2}, x_{i+1/2}) \times [y_{j-1/2}, y_{j+1/2})$. -/
theorem piecewiseConstApprox_of_mem {N : ℕ} {dx dy dt : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hdt : 0 < dt) (u : ℕ → Fin N → ℤ → ℤ → ℝ) (k : Fin N) {n : ℕ} {t : ℝ}
    (ht : t ∈ Ico (timePoint dt n) (timePoint dt (n + 1))) {i j : ℤ} {z : ℝ × ℝ}
    (hz : z ∈ cellBox dx dy i j) :
    piecewiseConstApprox dx dy dt u k t z = u n k i j := by
  have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg n) hdt.le).trans ht.1
  have hfloor : ⌊t / dt⌋₊ = n := by
    rw [Nat.floor_eq_iff (div_nonneg ht0 hdt.le)]
    refine ⟨(le_div_iff₀ hdt).mpr ht.1, ?_⟩
    rw [div_lt_iff₀ hdt]
    have hlt : t < ((n : ℝ) + 1) * dt := by
      have ht2 := ht.2
      rw [timePoint_def, Nat.cast_add, Nat.cast_one] at ht2
      exact ht2
    exact hlt
  rw [piecewiseConstApprox_def, ite_eq_left ht0, hfloor,
    piecewiseConstSlice_of_mem_cellBox hdx hdy _ hz]

/-- Every $t \ge 0$ lies in $[t^{\lfloor t / \Delta t \rfloor},
t^{\lfloor t / \Delta t \rfloor + 1})$ when $\Delta t > 0$. -/
theorem timePoint_floor_le_and_lt {dt : ℝ} (hdt : 0 < dt) {t : ℝ} (ht : 0 ≤ t) :
    timePoint dt ⌊t / dt⌋₊ ≤ t ∧ t < timePoint dt (⌊t / dt⌋₊ + 1) := by
  rw [timePoint_def, timePoint_def]
  constructor
  · exact (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg ht hdt.le))
  · push_cast
    exact (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (t / dt))

/-- Positivity equivalence between the discrete sequence `u n k i j` and the piecewise-constant
space-time approximation `piecewiseConstApprox dx dy dt u k t z` for $t \ge 0$. -/
theorem piecewiseConstApprox_nonneg_iff {N : ℕ} {dx dy dt : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hdt : 0 < dt) (u : ℕ → Fin N → ℤ → ℤ → ℝ) :
    (∀ k : Fin N, ∀ t : ℝ, 0 ≤ t → ∀ z : ℝ × ℝ, 0 ≤ piecewiseConstApprox dx dy dt u k t z) ↔
      (∀ n : ℕ, ∀ k : Fin N, ∀ i j : ℤ, 0 ≤ u n k i j) := by
  refine ⟨fun h n k i j ↦ ?_, fun h k t ht z ↦ ?_⟩
  · have htmem : timePoint dt n ∈ Ico (timePoint dt n) (timePoint dt (n + 1)) := by
      refine ⟨le_rfl, ?_⟩
      rw [timePoint_succ]
      linarith
    have hzmem : (cellCenter dx i, cellCenter dy j) ∈ cellBox dx dy i j :=
      ⟨isCellIndex_cellCenter hdx i, isCellIndex_cellCenter hdy j⟩
    have ht0 : 0 ≤ timePoint dt n := mul_nonneg (Nat.cast_nonneg n) hdt.le
    rw [← piecewiseConstApprox_of_mem hdx hdy hdt u k htmem hzmem]
    exact h k (timePoint dt n) ht0 (cellCenter dx i, cellCenter dy j)
  · rw [piecewiseConstApprox_eq_slice dx dy dt u k ht, piecewiseConstSlice_def]
    exact h ⌊t / dt⌋₊ k (cellIndex dx z.1) (cellIndex dy z.2)

/-- Countable-partition `lintegral` evaluation of `‖piecewiseConstSlice dx dy u ·‖ₑ`. -/
private lemma lintegral_enorm_piecewiseConstSlice {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (u : ℤ → ℤ → ℝ) :
    ∫⁻ z : ℝ × ℝ, ‖piecewiseConstSlice dx dy u z‖ₑ ∂volume =
      ENNReal.ofReal (dx * dy) * ∑' p : ℤ × ℤ, ENNReal.ofReal |u p.1 p.2| := by
  have hpart : (⋃ p : ℤ × ℤ, cellBox dx dy p.1 p.2) = Set.univ := iUnion_cellBox_eq_univ hdx hdy
  calc ∫⁻ z : ℝ × ℝ, ‖piecewiseConstSlice dx dy u z‖ₑ ∂volume
      = ∫⁻ z in ⋃ p : ℤ × ℤ, cellBox dx dy p.1 p.2,
          ‖piecewiseConstSlice dx dy u z‖ₑ ∂volume := by
        rw [hpart, Measure.restrict_univ]
    _ = ∑' p : ℤ × ℤ, ∫⁻ z in cellBox dx dy p.1 p.2,
          ‖piecewiseConstSlice dx dy u z‖ₑ ∂volume :=
        lintegral_iUnion (s := fun p : ℤ × ℤ ↦ cellBox dx dy p.1 p.2)
          (fun p ↦ measurableSet_cellBox dx dy p.1 p.2)
          (fun _ _ hpq ↦ pairwise_disjoint_cellBox hdx hdy hpq) _
    _ = ∑' p : ℤ × ℤ, ENNReal.ofReal (dx * dy) * ENNReal.ofReal |u p.1 p.2| := by
        refine tsum_congr fun p ↦ ?_
        have hcon : Set.EqOn (fun z ↦ ‖piecewiseConstSlice dx dy u z‖ₑ)
            (fun _ ↦ ENNReal.ofReal |u p.1 p.2|) (cellBox dx dy p.1 p.2) := fun z hz ↦ by
          dsimp only
          rw [piecewiseConstSlice_of_mem_cellBox hdx hdy u hz, Real.eNorm_eq_ofReal_abs]
        rw [setLIntegral_congr_fun (measurableSet_cellBox dx dy p.1 p.2) hcon,
          setLIntegral_const, volume_cellBox hdx.le dy, mul_comm]
    _ = ENNReal.ofReal (dx * dy) * ∑' p : ℤ × ℤ, ENNReal.ofReal |u p.1 p.2| :=
        ENNReal.tsum_mul_left

/-- Any $\ell^1(\mathbb{Z}^2)$ grid profile defines an integrable `piecewiseConstSlice` on
$\mathbb{R}^2$. -/
theorem integrable_piecewiseConstSlice {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {u : ℤ → ℤ → ℝ} (hsum : Summable fun p : ℤ × ℤ ↦ |u p.1 p.2|) :
    Integrable (piecewiseConstSlice dx dy u) volume := by
  refine ⟨(measurable_piecewiseConstSlice dx dy u).aestronglyMeasurable, ?_⟩
  have htsum := ENNReal.ofReal_tsum_of_nonneg (fun p : ℤ × ℤ ↦ abs_nonneg (u p.1 p.2)) hsum
  rw [HasFiniteIntegral, lintegral_enorm_piecewiseConstSlice hdx hdy u, ← htsum]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Exact $L^1$ integral identity for `piecewiseConstSlice`:
$\int_{\mathbb{R}^2} |u_\Delta(x,y)|\,dx\,dy = \Delta x \Delta y \sum_{i,j} |u_{ij}|$. -/
theorem integral_abs_piecewiseConstSlice {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {u : ℤ → ℤ → ℝ} (hsum : Summable fun p : ℤ × ℤ ↦ |u p.1 p.2|) :
    ∫ z : ℝ × ℝ, |piecewiseConstSlice dx dy u z| =
      (dx * dy) * ∑' p : ℤ × ℤ, |u p.1 p.2| := by
  have hint := integrable_piecewiseConstSlice hdx hdy hsum
  have htsum := ENNReal.ofReal_tsum_of_nonneg (fun p : ℤ × ℤ ↦ abs_nonneg (u p.1 p.2)) hsum
  have hofReal : ENNReal.ofReal (∫ z : ℝ × ℝ, |piecewiseConstSlice dx dy u z|) =
      ENNReal.ofReal ((dx * dy) * ∑' p : ℤ × ℤ, |u p.1 p.2|) := by
    calc ENNReal.ofReal (∫ z : ℝ × ℝ, |piecewiseConstSlice dx dy u z|)
        = ∫⁻ z : ℝ × ℝ, ‖piecewiseConstSlice dx dy u z‖ₑ ∂volume :=
          ofReal_integral_norm_eq_lintegral_eNorm hint
      _ = ENNReal.ofReal (dx * dy) * ∑' p : ℤ × ℤ, ENNReal.ofReal |u p.1 p.2| :=
          lintegral_enorm_piecewiseConstSlice hdx hdy u
      _ = ENNReal.ofReal (dx * dy) * ENNReal.ofReal (∑' p : ℤ × ℤ, |u p.1 p.2|) := by
          rw [← htsum]
      _ = ENNReal.ofReal ((dx * dy) * ∑' p : ℤ × ℤ, |u p.1 p.2|) :=
          (ENNReal.ofReal_mul (mul_pos hdx hdy).le).symm
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)
    (mul_nonneg (mul_pos hdx hdy).le (tsum_nonneg fun _ ↦ abs_nonneg _))).mp hofReal

/-- Exact `eLpNorm ... 1` identity for `piecewiseConstSlice`. -/
theorem eLpNorm_one_piecewiseConstSlice {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {u : ℤ → ℤ → ℝ} (hsum : Summable fun p : ℤ × ℤ ↦ |u p.1 p.2|) :
    (eLpNorm (piecewiseConstSlice dx dy u) 1 volume).toReal =
      (dx * dy) * ∑' p : ℤ × ℤ, |u p.1 p.2| := by
  have hint := integrable_piecewiseConstSlice hdx hdy hsum
  rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  · simpa only [Real.norm_eq_abs] using integral_abs_piecewiseConstSlice hdx hdy hsum
  · exact hint.aestronglyMeasurable

/-- Any bounded grid profile gives a `MemLp ... ⊤` piecewise-constant slice with $L^\infty$ norm
bounded by `B`. -/
theorem memLp_top_piecewiseConstSlice_of_bound (dx dy : ℝ) {u : ℤ → ℤ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hbdd : ∀ i j : ℤ, |u i j| ≤ B) :
    MemLp (piecewiseConstSlice dx dy u) ⊤ volume ∧
      densityLInftyNorm (piecewiseConstSlice dx dy u) ≤ B := by
  have hm : AEStronglyMeasurable (piecewiseConstSlice dx dy u) volume :=
    (measurable_piecewiseConstSlice dx dy u).aestronglyMeasurable
  have hle : eLpNorm (piecewiseConstSlice dx dy u) ⊤ volume ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top hm]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, piecewiseConstSlice_def]
      exact hbdd _ _)
  have hmem : MemLp (piecewiseConstSlice dx dy u) ⊤ volume :=
    hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem, ?_⟩
  rw [densityLInftyNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hB)

/-- Every cell value $|u_{ij}|$ is bounded by the $L^\infty$ norm of `piecewiseConstSlice`. -/
theorem abs_le_densityLInftyNorm_piecewiseConstSlice {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {u : ℤ → ℤ → ℝ} (hMem : MemLp (piecewiseConstSlice dx dy u) ⊤ volume) (i j : ℤ) :
    |u i j| ≤ densityLInftyNorm (piecewiseConstSlice dx dy u) := by
  have hbox_pos : 0 < volume (cellBox dx dy i j) := by
    rw [volume_cellBox hdx.le dy, ENNReal.ofReal_pos]
    exact mul_pos hdx hdy
  have hae : ∀ᵐ z ∂volume, ‖piecewiseConstSlice dx dy u z‖ₑ ≤
      eLpNorm (piecewiseConstSlice dx dy u) ⊤ volume := by
    rw [eLpNorm_exponent_top hMem.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  by_contra! hlt
  have hsub : cellBox dx dy i j ⊆
      {z : ℝ × ℝ | ¬ ‖piecewiseConstSlice dx dy u z‖ₑ ≤
        eLpNorm (piecewiseConstSlice dx dy u) ⊤ volume} := by
    intro z hz
    rw [Set.mem_ofPred_eq, not_le, piecewiseConstSlice_of_mem_cellBox hdx hdy u hz,
      Real.eNorm_eq_ofReal_abs,
      ← ENNReal.toReal_lt_toReal hMem.eLpNorm_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    exact hlt
  have hnull : volume (cellBox dx dy i j) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  exact hbox_pos.ne' hnull

end PiecewiseConstApprox

end Papers.arxiv_2412_18475
