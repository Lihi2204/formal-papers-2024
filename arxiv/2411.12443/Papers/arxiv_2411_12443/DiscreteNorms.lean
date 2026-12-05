module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Yu, Tailong Jin, Yanfeng Shen, Lei
   Zhang, "Local interaction simulation approach for the acoustic wave equation with perfectly
   matched layer", arXiv:2411.12443, https://arxiv.org/abs/2411.12443. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Discrete Grid Norms and Empirical Convergence Order (`arXiv:2411.12443`)

Formalization of the discrete $L^2$ and $L^\infty$ grid norms, relative error ratios, norm
equivalence inequalities, and empirical convergence-rate formula from Section 4 (lines 402–415,
eq. (404)) of `main.tex` (`arXiv:2411.12443`):

1. **Discrete $L^2$ grid norm and relative error**: `gridL2Norm` (bridged directly to
   `NumericalAnalysis.l2GridNorm` via `gridL2Norm_eq_sqrt_mul_l2GridNorm`) and `gridL2RelError`
   (proved identically equal to `NumericalAnalysis.relativeL2Error` when `0 < hx, 0 < hy`).
2. **Discrete $L^\infty$ grid norm and norm equivalence**: `gridLInfNorm`, `gridLInfRelError`,
   and the sharp discrete $L^\infty$–$L^2$ bounds `sqrt_mul_gridLInfNorm_le_gridL2Norm` and
   `gridL2Norm_le_sqrt_card_mul_gridLInfNorm`.
3. **Empirical convergence order**: `convergenceOrder` (`log(e_{2h} / e_h) / log 2`), exact
   power-law identity `convergenceOrder_power_law`, and first- and second-order specializations
   `convergenceOrder_order_one` and `convergenceOrder_order_two`.

## Main declarations

* `Papers.arxiv_2411_12443.gridL2Norm`,
  `Papers.arxiv_2411_12443.gridL2Norm_def`,
  `Papers.arxiv_2411_12443.gridL2Norm_eq_sqrt_mul_l2GridNorm`,
  `Papers.arxiv_2411_12443.gridL2Norm_nonneg`,
  `Papers.arxiv_2411_12443.gridL2Norm_sq`,
  `Papers.arxiv_2411_12443.gridL2Norm_eq_zero_iff`,
  `Papers.arxiv_2411_12443.gridL2RelError`,
  `Papers.arxiv_2411_12443.gridL2RelError_def`,
  `Papers.arxiv_2411_12443.gridL2RelError_eq_relativeL2Error`.
* `Papers.arxiv_2411_12443.gridLInfNorm`,
  `Papers.arxiv_2411_12443.gridLInfNorm_def`,
  `Papers.arxiv_2411_12443.abs_apply_le_gridLInfNorm`,
  `Papers.arxiv_2411_12443.gridLInfNorm_le_iff`,
  `Papers.arxiv_2411_12443.gridLInfNorm_nonneg`,
  `Papers.arxiv_2411_12443.gridLInfNorm_eq_zero_iff`,
  `Papers.arxiv_2411_12443.gridLInfNorm_add_le`,
  `Papers.arxiv_2411_12443.gridLInfRelError`,
  `Papers.arxiv_2411_12443.gridLInfRelError_def`,
  `Papers.arxiv_2411_12443.sqrt_mul_gridLInfNorm_le_gridL2Norm`,
  `Papers.arxiv_2411_12443.gridL2Norm_le_sqrt_card_mul_gridLInfNorm`.
* `Papers.arxiv_2411_12443.convergenceOrder`,
  `Papers.arxiv_2411_12443.convergenceOrder_def`,
  `Papers.arxiv_2411_12443.convergenceOrder_power_law`,
  `Papers.arxiv_2411_12443.convergenceOrder_order_two`,
  `Papers.arxiv_2411_12443.convergenceOrder_order_one`.

## Source correspondence

* `main.tex` (`arXiv:2411.12443`), Section 4 (lines 402–415,
  eq. (404)): `gridL2Norm`, `gridL2RelError`, `gridLInfNorm`, `gridLInfRelError`,
  `convergenceOrder`, `convergenceOrder_power_law`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_12443

open NumericalAnalysis

noncomputable section

section DiscreteNorms

/-- Discrete $L^2$ norm `√(hx * hy * ∑_{i,j} |u_{i,j}|²)` on an `(nx + 1) × (ny + 1)` grid from
Section 4 (line 409). -/
def gridL2Norm (hx hy : ℝ) (nx ny : ℕ) (u : Fin (nx + 1) × Fin (ny + 1) → ℝ) : ℝ :=
  Real.sqrt (hx * hy * ∑ ij : Fin (nx + 1) × Fin (ny + 1), (u ij) ^ 2)

/-- Definitional unfolding of `gridL2Norm`. -/
theorem gridL2Norm_def (hx hy : ℝ) (nx ny : ℕ) (u : Fin (nx + 1) × Fin (ny + 1) → ℝ) :
    gridL2Norm hx hy nx ny u =
      Real.sqrt (hx * hy * ∑ ij : Fin (nx + 1) × Fin (ny + 1), (u ij) ^ 2) := rfl

/-- Bridge to `PaperLib.NumericalAnalysis.Approximation.RelativeL2Error.l2GridNorm`:
`gridL2Norm hx hy nx ny u = √(hx * hy) * l2GridNorm u` whenever `0 ≤ hx * hy`. -/
theorem gridL2Norm_eq_sqrt_mul_l2GridNorm {hx hy : ℝ} (hxy : 0 ≤ hx * hy) (nx ny : ℕ)
    (u : Fin (nx + 1) × Fin (ny + 1) → ℝ) :
    gridL2Norm hx hy nx ny u = Real.sqrt (hx * hy) * l2GridNorm u := by
  rw [gridL2Norm_def, l2GridNorm_def, Real.sqrt_mul hxy]

/-- Nonnegativity of `gridL2Norm`. -/
theorem gridL2Norm_nonneg (hx hy : ℝ) (nx ny : ℕ) (u : Fin (nx + 1) × Fin (ny + 1) → ℝ) :
    0 ≤ gridL2Norm hx hy nx ny u :=
  Real.sqrt_nonneg _

/-- Exact squared identity for `gridL2Norm` when `0 ≤ hx * hy`. -/
theorem gridL2Norm_sq {hx hy : ℝ} (hxy : 0 ≤ hx * hy) (nx ny : ℕ)
    (u : Fin (nx + 1) × Fin (ny + 1) → ℝ) :
    gridL2Norm hx hy nx ny u ^ 2 =
      hx * hy * ∑ ij : Fin (nx + 1) × Fin (ny + 1), (u ij) ^ 2 := by
  rw [gridL2Norm_def]
  exact Real.sq_sqrt (mul_nonneg hxy (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Definiteness of `gridL2Norm` for positive mesh spacings `0 < hx, 0 < hy`. -/
theorem gridL2Norm_eq_zero_iff {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy) (nx ny : ℕ)
    (u : Fin (nx + 1) × Fin (ny + 1) → ℝ) :
    gridL2Norm hx hy nx ny u = 0 ↔ u = 0 := by
  have hxy : 0 < hx * hy := mul_pos hx0 hy0
  rw [gridL2Norm_eq_sqrt_mul_l2GridNorm hxy.le, mul_eq_zero,
    or_iff_right (Real.sqrt_pos.mpr hxy).ne', l2GridNorm_eq_zero_iff]

/-- Relative discrete $L^2$ error `gridL2Norm (uNum - uRef) / gridL2Norm uRef` from Section 4
(line 402). -/
def gridL2RelError (hx hy : ℝ) (nx ny : ℕ)
    (uRef uNum : Fin (nx + 1) × Fin (ny + 1) → ℝ) : ℝ :=
  gridL2Norm hx hy nx ny (uNum - uRef) / gridL2Norm hx hy nx ny uRef

/-- Definitional unfolding of `gridL2RelError`. -/
theorem gridL2RelError_def (hx hy : ℝ) (nx ny : ℕ)
    (uRef uNum : Fin (nx + 1) × Fin (ny + 1) → ℝ) :
    gridL2RelError hx hy nx ny uRef uNum =
      gridL2Norm hx hy nx ny (uNum - uRef) / gridL2Norm hx hy nx ny uRef := rfl

/-- Exact mesh-scaling cancellation bridging `gridL2RelError` to `relativeL2Error`
when `0 < hx` and `0 < hy`. -/
theorem gridL2RelError_eq_relativeL2Error {hx hy : ℝ} (hx0 : 0 < hx) (hy0 : 0 < hy)
    (nx ny : ℕ) (uRef uNum : Fin (nx + 1) × Fin (ny + 1) → ℝ) :
    gridL2RelError hx hy nx ny uRef uNum = relativeL2Error uRef uNum := by
  have hxy : 0 < hx * hy := mul_pos hx0 hy0
  have hsqrt : Real.sqrt (hx * hy) ≠ 0 := (Real.sqrt_pos.mpr hxy).ne'
  rw [gridL2RelError_def, gridL2Norm_eq_sqrt_mul_l2GridNorm hxy.le,
    gridL2Norm_eq_sqrt_mul_l2GridNorm hxy.le, l2GridNorm_sub_comm uNum uRef,
    mul_div_mul_left _ _ hsqrt, relativeL2Error_def]

/-- Discrete $L^\infty$ norm `max_{i,j} |u_{i,j}|` on an `(nx + 1) × (ny + 1)` grid from Section 4
(line 413). -/
def gridLInfNorm (nx ny : ℕ) (u : Fin (nx + 1) × Fin (ny + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun ij ↦ |u ij|

/-- Definitional unfolding of `gridLInfNorm`. -/
theorem gridLInfNorm_def (nx ny : ℕ) (u : Fin (nx + 1) × Fin (ny + 1) → ℝ) :
    gridLInfNorm nx ny u = Finset.univ.sup' Finset.univ_nonempty fun ij ↦ |u ij| := rfl

/-- Entrywise bound `|u ij| ≤ gridLInfNorm nx ny u`. -/
theorem abs_apply_le_gridLInfNorm (nx ny : ℕ) (u : Fin (nx + 1) × Fin (ny + 1) → ℝ)
    (ij : Fin (nx + 1) × Fin (ny + 1)) :
    |u ij| ≤ gridLInfNorm nx ny u :=
  Finset.le_sup' (fun k ↦ |u k|) (Finset.mem_univ ij)

/-- Characterization `gridLInfNorm nx ny u ≤ M ↔ ∀ ij, |u ij| ≤ M`. -/
theorem gridLInfNorm_le_iff {nx ny : ℕ} {u : Fin (nx + 1) × Fin (ny + 1) → ℝ} {M : ℝ} :
    gridLInfNorm nx ny u ≤ M ↔ ∀ ij, |u ij| ≤ M := by
  rw [gridLInfNorm_def, Finset.sup'_le_iff]
  exact ⟨fun h ij ↦ h ij (Finset.mem_univ ij), fun h ij _ ↦ h ij⟩

/-- Nonnegativity of `gridLInfNorm`. -/
theorem gridLInfNorm_nonneg (nx ny : ℕ) (u : Fin (nx + 1) × Fin (ny + 1) → ℝ) :
    0 ≤ gridLInfNorm nx ny u :=
  (abs_nonneg (u (0, 0))).trans (abs_apply_le_gridLInfNorm nx ny u (0, 0))

/-- Definiteness of `gridLInfNorm`. -/
theorem gridLInfNorm_eq_zero_iff (nx ny : ℕ) (u : Fin (nx + 1) × Fin (ny + 1) → ℝ) :
    gridLInfNorm nx ny u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext ij
    have hij : |u ij| ≤ 0 := h ▸ abs_apply_le_gridLInfNorm nx ny u ij
    exact abs_nonpos_iff.mp hij
  · intro h
    subst h
    refine le_antisymm (gridLInfNorm_le_iff.mpr fun _ ↦ by simp)
      (gridLInfNorm_nonneg nx ny 0)

/-- Triangle inequality for `gridLInfNorm`. -/
theorem gridLInfNorm_add_le (nx ny : ℕ) (u v : Fin (nx + 1) × Fin (ny + 1) → ℝ) :
    gridLInfNorm nx ny (u + v) ≤ gridLInfNorm nx ny u + gridLInfNorm nx ny v := by
  refine gridLInfNorm_le_iff.mpr fun ij ↦ ?_
  calc |(u + v) ij| = |u ij + v ij| := rfl
    _ ≤ |u ij| + |v ij| := abs_add_le _ _
    _ ≤ gridLInfNorm nx ny u + gridLInfNorm nx ny v :=
        add_le_add (abs_apply_le_gridLInfNorm nx ny u ij) (abs_apply_le_gridLInfNorm nx ny v ij)

/-- Relative discrete $L^\infty$ error `gridLInfNorm (uNum - uRef) / gridLInfNorm uRef` from
Section 4 (line 402). -/
def gridLInfRelError (nx ny : ℕ) (uRef uNum : Fin (nx + 1) × Fin (ny + 1) → ℝ) : ℝ :=
  gridLInfNorm nx ny (uNum - uRef) / gridLInfNorm nx ny uRef

/-- Definitional unfolding of `gridLInfRelError`. -/
theorem gridLInfRelError_def (nx ny : ℕ) (uRef uNum : Fin (nx + 1) × Fin (ny + 1) → ℝ) :
    gridLInfRelError nx ny uRef uNum =
      gridLInfNorm nx ny (uNum - uRef) / gridLInfNorm nx ny uRef := rfl

/-- Discrete norm equivalence lower bound:
`√(hx * hy) * ‖u‖_{L^∞} ≤ ‖u‖_{L^2}` whenever `0 ≤ hx * hy`. -/
theorem sqrt_mul_gridLInfNorm_le_gridL2Norm {hx hy : ℝ} (hxy : 0 ≤ hx * hy) (nx ny : ℕ)
    (u : Fin (nx + 1) × Fin (ny + 1) → ℝ) :
    Real.sqrt (hx * hy) * gridLInfNorm nx ny u ≤ gridL2Norm hx hy nx ny u := by
  rw [gridL2Norm_eq_sqrt_mul_l2GridNorm hxy]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  obtain ⟨ij, _, hij⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ |u k|)
  rw [gridLInfNorm_def, hij, l2GridNorm_def]
  have hsingle : (u ij) ^ 2 ≤ ∑ k : Fin (nx + 1) × Fin (ny + 1), (u k) ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (u k)) (Finset.mem_univ ij)
  calc |u ij| = Real.sqrt ((u ij) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (∑ k : Fin (nx + 1) × Fin (ny + 1), (u k) ^ 2) := Real.sqrt_le_sqrt hsingle

/-- Discrete norm equivalence upper bound:
`‖u‖_{L^2} ≤ √(hx * hy * ((nx + 1) * (ny + 1))) * ‖u‖_{L^∞}` whenever `0 ≤ hx * hy`. -/
theorem gridL2Norm_le_sqrt_card_mul_gridLInfNorm {hx hy : ℝ} (hxy : 0 ≤ hx * hy) (nx ny : ℕ)
    (u : Fin (nx + 1) × Fin (ny + 1) → ℝ) :
    gridL2Norm hx hy nx ny u ≤
      Real.sqrt (hx * hy * ((nx + 1 : ℝ) * (ny + 1 : ℝ))) * gridLInfNorm nx ny u := by
  have hcard : (Fintype.card (Fin (nx + 1) × Fin (ny + 1)) : ℝ) =
      (nx + 1 : ℝ) * (ny + 1 : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hsum : ∑ ij : Fin (nx + 1) × Fin (ny + 1), (u ij) ^ 2 ≤
      ((nx + 1 : ℝ) * (ny + 1 : ℝ)) * (gridLInfNorm nx ny u) ^ 2 := by
    calc ∑ ij : Fin (nx + 1) × Fin (ny + 1), (u ij) ^ 2
        ≤ ∑ _ij : Fin (nx + 1) × Fin (ny + 1), (gridLInfNorm nx ny u) ^ 2 := by
          refine Finset.sum_le_sum fun ij _ ↦ ?_
          rw [← sq_abs (u ij)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_gridLInfNorm nx ny u ij) 2
      _ = (Fintype.card (Fin (nx + 1) × Fin (ny + 1)) : ℝ) * (gridLInfNorm nx ny u) ^ 2 := by
          simp
      _ = ((nx + 1 : ℝ) * (ny + 1 : ℝ)) * (gridLInfNorm nx ny u) ^ 2 := by rw [hcard]
  rw [gridL2Norm_def]
  calc Real.sqrt (hx * hy * ∑ ij, (u ij) ^ 2)
      ≤ Real.sqrt (hx * hy * (((nx + 1 : ℝ) * (ny + 1 : ℝ)) * (gridLInfNorm nx ny u) ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum hxy)
    _ = Real.sqrt ((hx * hy * ((nx + 1 : ℝ) * (ny + 1 : ℝ))) * (gridLInfNorm nx ny u) ^ 2) := by
        ring_nf
    _ = Real.sqrt (hx * hy * ((nx + 1 : ℝ) * (ny + 1 : ℝ))) *
          Real.sqrt ((gridLInfNorm nx ny u) ^ 2) :=
        Real.sqrt_mul (mul_nonneg hxy (by positivity)) _
    _ = Real.sqrt (hx * hy * ((nx + 1 : ℝ) * (ny + 1 : ℝ))) * gridLInfNorm nx ny u := by
        rw [Real.sqrt_sq (gridLInfNorm_nonneg nx ny u)]

/-- Empirical convergence rate `log(e_{2h} / e_h) / log 2` from Section 4 (eq. (404)). -/
def convergenceOrder (eCoarse eFine : ℝ) : ℝ :=
  Real.log (eCoarse / eFine) / Real.log 2

/-- Definitional unfolding of `convergenceOrder`. -/
theorem convergenceOrder_def (eCoarse eFine : ℝ) :
    convergenceOrder eCoarse eFine = Real.log (eCoarse / eFine) / Real.log 2 := rfl

/-- Exact convergence rate theorem: for any power-law error `C * h ^ p` (`0 < C`, `0 < h`),
`convergenceOrder (C * (2 * h) ^ p) (C * h ^ p) = p`. -/
theorem convergenceOrder_power_law {C h : ℝ} (hC : 0 < C) (hh : 0 < h) (p : ℝ) :
    convergenceOrder (C * (2 * h) ^ p) (C * h ^ p) = p := by
  have hhp : h ^ p ≠ 0 := (Real.rpow_pos_of_pos hh p).ne'
  rw [convergenceOrder_def, Real.mul_rpow (by positivity) hh.le]
  have hfrac : C * ((2 : ℝ) ^ p * h ^ p) / (C * h ^ p) = (2 : ℝ) ^ p := by
    field_simp [hC.ne', hhp]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [hfrac, Real.log_rpow zero_lt_two p]
  field_simp [hlog2]

/-- Order-2 convergence specialization (`C * h²`, matching Example 1 / Table 1). -/
theorem convergenceOrder_order_two {C h : ℝ} (hC : 0 < C) (hh : 0 < h) :
    convergenceOrder (C * (2 * h) ^ 2) (C * h ^ 2) = 2 := by
  have hp := convergenceOrder_power_law hC hh ((2 : ℕ) : ℝ)
  rwa [Real.rpow_natCast, Real.rpow_natCast] at hp

/-- Order-1 convergence specialization (`C * h`, matching Example 2 / Table 3). -/
theorem convergenceOrder_order_one {C h : ℝ} (hC : 0 < C) (hh : 0 < h) :
    convergenceOrder (C * (2 * h)) (C * h) = 1 := by
  simpa only [Real.rpow_one, Nat.cast_one] using convergenceOrder_power_law hC hh 1

end DiscreteNorms

end

end Papers.arxiv_2411_12443
