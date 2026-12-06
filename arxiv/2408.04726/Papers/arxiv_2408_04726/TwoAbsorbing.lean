module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Menon, Celia Anteneodo, "Random search
   with resetting in heterogeneous environments", arXiv:2408.04726 (v1),
   https://arxiv.org/abs/2408.04726v1, DOI: https://doi.org/10.1103/PhysRevE.110.054111. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04726.Defs
public import Papers.arxiv_2408_04726.LinearProfile
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2408_04726.Uniqueness

/-!
# Exact Mean First-Passage Time with Two Absorbing Boundaries

Analytical theory of the backward Fokker-Planck mean first-passage time (MFPT) boundary value
problem on `[0, L]` with absorbing targets at both endpoints `x = 0` and `x = L` under stochastic
resetting at rate `r` to reset position `x_r`.

## Main declarations

- `Papers.arxiv_2408_04726.besselWronskianW_pos_of_lt`,
  `Papers.arxiv_2408_04726.besselWronskianW_neg_of_gt`,
  `Papers.arxiv_2408_04726.besselWronskianW_ne_zero_of_ne`,
  `Papers.arxiv_2408_04726.besselWronskianW_one`: strict sign and Stratonovich `A = 1`
  hyperbolic sine reduction of the modified Bessel determinant kernel `besselWronskianW`.
- `Papers.arxiv_2408_04726.linearTwoAbsorbingMFPT`,
  `Papers.arxiv_2408_04726.linearTwoAbsorbingMFPT_def`,
  `Papers.arxiv_2408_04726.linearTwoAbsorbingMFPT_zero`,
  `Papers.arxiv_2408_04726.linearTwoAbsorbingMFPT_right`,
  `Papers.arxiv_2408_04726.linearTwoAbsorbingMFPT_symm`: closed-form MFPT for linear
  diffusivity with two absorbing boundaries, endpoint evaluations, and space-inversion symmetry.
- `Papers.arxiv_2408_04726.isTwoAbsorbingMFPT_linearTwoAbsorbingMFPT`,
  `Papers.arxiv_2408_04726.eq_linearTwoAbsorbingMFPT_of_isTwoAbsorbingMFPT`,
  `Papers.arxiv_2408_04726.linearTwoAbsorbingMFPT_one`: boundary value problem verification,
  uniqueness characterization, and Stratonovich (`A = 1`) travel-time reduction under standard
  Lean axioms.
- `Papers.arxiv_2408_04726.homoTwoAbsorbingMFPT`,
  `Papers.arxiv_2408_04726.homoTwoAbsorbingMFPT_def`,
  `Papers.arxiv_2408_04726.homoTwoAbsorbingMFPT_zero`,
  `Papers.arxiv_2408_04726.homoTwoAbsorbingMFPT_right`,
  `Papers.arxiv_2408_04726.isTwoAbsorbingMFPT_homoTwoAbsorbingMFPT`,
  `Papers.arxiv_2408_04726.eq_homoTwoAbsorbingMFPT_of_isTwoAbsorbingMFPT`,
  `Papers.arxiv_2408_04726.tendsto_linearTwoAbsorbingMFPT_zero`: homogeneous two-absorbing MFPT,
  verification and uniqueness for arbitrary noise prescription `A`, and the punctured limit
  `α → 0` under standard Lean axioms.

## Source correspondence

- `MAIN.tex` (`arXiv:2408.04726v1`):
  Section `sec:absorbing`, lines 472-526, and Appendix `ap:two_abs`, lines 843-861.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2408_04726

open Real Set Filter
open scoped Topology

public section

/-! ### Modified Bessel Determinant Kernel `W_A` -/

private lemma besselI_strictMonoOn_Ioi {ν : ℝ} (hν : 0 ≤ ν) :
    StrictMonoOn (Real.besselI ν) (Ioi 0) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (Real.besselI ν) (Real.besselI (ν + 1) x + ν / x * Real.besselI ν x) x :=
    fun x (hx : 0 < x) ↦ Real.hasDerivAt_besselI ν hx.ne'
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hd x hx).deriv]
  have hI1 := Real.besselI_pos (by linarith : -1 < ν + 1) hx
  have hI0 := Real.besselI_pos (by linarith : -1 < ν) hx
  linarith [mul_nonneg (div_nonneg hν hx.le) hI0.le]

/-- Strict positivity `0 < besselWronskianW A u v` for `0 ≤ A` and `0 < u < v`. -/
theorem besselWronskianW_pos_of_lt {A u v : ℝ} (hA : 0 ≤ A) (hu : 0 < u) (huv : u < v) :
    0 < besselWronskianW A u v := by
  have hv : 0 < v := hu.trans huv
  rw [besselWronskianW_def]
  have hKv := Real.besselK_pos (A / 2) hv
  have hIu := Real.besselI_pos (by linarith : -1 < A / 2) hu
  have hK_le := Real.besselK_anti_right (A / 2) hu huv.le
  have hI_lt := besselI_strictMonoOn_Ioi (by positivity : 0 ≤ A / 2) hu hv huv
  refine mul_pos (rpow_pos_of_pos (mul_pos hu hv) _) ?_
  linarith [mul_lt_mul_of_pos_right hI_lt hKv,
    mul_le_mul_of_nonneg_left hK_le (hIu.trans hI_lt).le]

/-- Strict negativity `besselWronskianW A u v < 0` for `0 ≤ A` and `0 < v < u`. -/
theorem besselWronskianW_neg_of_gt {A u v : ℝ} (hA : 0 ≤ A) (hv : 0 < v) (hvu : v < u) :
    besselWronskianW A u v < 0 := by
  rw [besselWronskianW_swap]
  exact neg_lt_zero.mpr (besselWronskianW_pos_of_lt hA hv hvu)

/-- Nonvanishing `besselWronskianW A u v ≠ 0` for `0 ≤ A`, `0 < u`, `0 < v`, and `u ≠ v`. -/
theorem besselWronskianW_ne_zero_of_ne {A u v : ℝ} (hA : 0 ≤ A) (hu : 0 < u) (hv : 0 < v)
    (huv : u ≠ v) : besselWronskianW A u v ≠ 0 :=
  (lt_or_gt_of_ne huv).elim (fun h ↦ (besselWronskianW_pos_of_lt hA hu h).ne')
    (fun h ↦ (besselWronskianW_neg_of_gt hA hv h).ne)

/-- Closed-form identity `besselWronskianW 1 u v = Real.sinh (v - u)` at `A = 1` for positive
arguments `0 < u` and `0 < v`. -/
theorem besselWronskianW_one {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    besselWronskianW 1 u v = Real.sinh (v - u) := by
  rw [besselWronskianW_def, ← Real.sqrt_eq_rpow, Real.besselK_one_half hu,
    Real.besselI_one_half hv, Real.besselI_one_half hu, Real.besselK_one_half hv]
  have hsq : ∀ a b : ℝ, 0 < a → 0 < b →
      Real.sqrt (Real.pi / (2 * a)) * Real.sqrt (2 / (Real.pi * b)) = (Real.sqrt (a * b))⁻¹ :=
    fun a b ha hb ↦ by
      rw [← Real.sqrt_mul (by positivity),
        show Real.pi / (2 * a) * (2 / (Real.pi * b)) = (a * b)⁻¹ by
          field_simp [Real.pi_ne_zero, ha.ne', hb.ne'], Real.sqrt_inv]
  have h1 := hsq u v hu hv; have h2 := hsq v u hv hu; rw [mul_comm v u] at h2
  have hprod := mul_inv_cancel₀ (Real.sqrt_pos.mpr (mul_pos hu hv)).ne'
  have he1 : Real.exp (-u) * Real.exp v = Real.exp (v - u) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp u * Real.exp (-v) = Real.exp (-(v - u)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.sqrt (u * v) * (Real.sqrt (Real.pi / (2 * u)) * Real.exp (-u) *
          (Real.sqrt (2 / (Real.pi * v)) * Real.sinh v) -
          Real.sqrt (2 / (Real.pi * u)) * Real.sinh u *
            (Real.sqrt (Real.pi / (2 * v)) * Real.exp (-v)))
      = (Real.sqrt (u * v) * (Real.sqrt (u * v))⁻¹) *
          (Real.exp (-u) * Real.sinh v - Real.sinh u * Real.exp (-v)) := by
        calc _ = Real.sqrt (u * v) *
              ((Real.sqrt (Real.pi / (2 * u)) * Real.sqrt (2 / (Real.pi * v))) *
                (Real.exp (-u) * Real.sinh v) -
              (Real.sqrt (Real.pi / (2 * v)) * Real.sqrt (2 / (Real.pi * u))) *
                (Real.sinh u * Real.exp (-v))) := by ring
          _ = _ := by rw [h1, h2]; ring
    _ = Real.sinh (v - u) := by
        rw [hprod, one_mul, Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, ← he1, ← he2]; ring

/-! ### Exact Linear-Profile MFPT with Two Absorbing Boundaries -/

/-- Exact closed-form MFPT for the linear diffusivity profile `D(x) = D₀ + α * (x - L / 2)` on
`[0, L]` with absorbing boundaries at both `x = 0` and `x = L`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearTwoAbsorbingMFPT (D₀ α A r L x_r x₀ : ℝ) : ℝ :=
  (besselWronskianW A (linearBesselArg D₀ α r L x₀) (linearBesselArg D₀ α r L 0) -
      besselWronskianW A (linearBesselArg D₀ α r L x₀) (linearBesselArg D₀ α r L L) +
      besselWronskianW A (linearBesselArg D₀ α r L 0) (linearBesselArg D₀ α r L L)) /
    (r * (besselWronskianW A (linearBesselArg D₀ α r L x_r) (linearBesselArg D₀ α r L L) -
      besselWronskianW A (linearBesselArg D₀ α r L x_r) (linearBesselArg D₀ α r L 0)))

/-- Unfolding lemma for `linearTwoAbsorbingMFPT`. -/
theorem linearTwoAbsorbingMFPT_def (D₀ α A r L x_r x₀ : ℝ) :
    linearTwoAbsorbingMFPT D₀ α A r L x_r x₀ =
      (besselWronskianW A (linearBesselArg D₀ α r L x₀) (linearBesselArg D₀ α r L 0) -
          besselWronskianW A (linearBesselArg D₀ α r L x₀) (linearBesselArg D₀ α r L L) +
          besselWronskianW A (linearBesselArg D₀ α r L 0) (linearBesselArg D₀ α r L L)) /
        (r * (besselWronskianW A (linearBesselArg D₀ α r L x_r) (linearBesselArg D₀ α r L L) -
          besselWronskianW A (linearBesselArg D₀ α r L x_r) (linearBesselArg D₀ α r L 0))) :=
  rfl

/-- Left absorbing boundary evaluation `linearTwoAbsorbingMFPT D₀ α A r L x_r 0 = 0`. -/
@[simp]
theorem linearTwoAbsorbingMFPT_zero (D₀ α A r L x_r : ℝ) :
    linearTwoAbsorbingMFPT D₀ α A r L x_r 0 = 0 := by
  simp [linearTwoAbsorbingMFPT_def]

/-- Right absorbing boundary evaluation `linearTwoAbsorbingMFPT D₀ α A r L x_r L = 0`. -/
@[simp]
theorem linearTwoAbsorbingMFPT_right (D₀ α A r L x_r : ℝ) :
    linearTwoAbsorbingMFPT D₀ α A r L x_r L = 0 := by
  rw [linearTwoAbsorbingMFPT_def, besselWronskianW_self,
    besselWronskianW_swap A (linearBesselArg D₀ α r L L) (linearBesselArg D₀ α r L 0)]
  simp

/-- Space-inversion symmetry `(α, x_r, x₀) ↔ (-α, L - x_r, L - x₀)` of `linearTwoAbsorbingMFPT`
across the symmetric absorbing borders `0` and `L`. -/
theorem linearTwoAbsorbingMFPT_symm (D₀ α A r L x_r x₀ : ℝ) :
    linearTwoAbsorbingMFPT D₀ (-α) A r L (L - x_r) (L - x₀) =
      linearTwoAbsorbingMFPT D₀ α A r L x_r x₀ := by
  have hz_symm : ∀ x : ℝ,
      linearBesselArg D₀ (-α) r L (L - x) = linearBesselArg D₀ α r L x := fun x ↦ by
    rw [linearBesselArg_def, linearBesselArg_def, abs_neg,
      linearDiffusivity_def, linearDiffusivity_def]
    ring_nf
  rw [linearTwoAbsorbingMFPT_def, linearTwoAbsorbingMFPT_def, hz_symm x₀, hz_symm x_r,
    show linearBesselArg D₀ (-α) r L 0 = linearBesselArg D₀ α r L L by simpa using hz_symm L,
    show linearBesselArg D₀ (-α) r L L = linearBesselArg D₀ α r L 0 by simpa using hz_symm 0,
    besselWronskianW_swap A (linearBesselArg D₀ α r L L) (linearBesselArg D₀ α r L 0)]
  set w₀ := besselWronskianW A (linearBesselArg D₀ α r L x₀) (linearBesselArg D₀ α r L 0)
  set wL := besselWronskianW A (linearBesselArg D₀ α r L x₀) (linearBesselArg D₀ α r L L)
  set w₀L := besselWronskianW A (linearBesselArg D₀ α r L 0) (linearBesselArg D₀ α r L L)
  set wrL := besselWronskianW A (linearBesselArg D₀ α r L x_r) (linearBesselArg D₀ α r L L)
  set wr₀ := besselWronskianW A (linearBesselArg D₀ α r L x_r) (linearBesselArg D₀ α r L 0)
  rw [show wL - w₀ + -w₀L = -(w₀ - wL + w₀L) by ring,
    show r * (wr₀ - wrL) = -(r * (wrL - wr₀)) by ring, neg_div_neg_eq]

private lemma besselWronskianW_ordered_sub_pos {A a b z : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (hab : a < b) (hz : z ∈ Icc a b) :
    0 < besselWronskianW A z b - besselWronskianW A z a := by
  have hz_pos : 0 < z := ha.trans_le hz.1
  rcases eq_or_lt_of_le hz.1 with rfl | haz
  · simpa using besselWronskianW_pos_of_lt hA ha hab
  · have h2 : besselWronskianW A z a < 0 := besselWronskianW_neg_of_gt hA ha haz
    rcases eq_or_lt_of_le hz.2 with rfl | hzb
    · simp [h2]
    · linarith [besselWronskianW_pos_of_lt hA hz_pos hzb]

private lemma besselWronskianW_combo_ne_zero {D₀ α A r L x_r : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hα : |α| < 2 * D₀ / L) (hα_ne : α ≠ 0) (hA : 0 ≤ A) (hx_r : x_r ∈ Icc 0 L) :
    besselWronskianW A (linearBesselArg D₀ α r L x_r) (linearBesselArg D₀ α r L L) -
      besselWronskianW A (linearBesselArg D₀ α r L x_r) (linearBesselArg D₀ α r L 0) ≠ 0 := by
  let ζ := linearBesselArg D₀ α r L
  have hD0 := linearDiffusivity_pos hL hα (left_mem_Icc.mpr hL.le)
  have hDr := linearDiffusivity_pos hL hα hx_r
  have hDL := linearDiffusivity_pos hL hα (right_mem_Icc.mpr hL.le)
  have hc : 0 < 2 * Real.sqrt r / |α| := div_pos (by positivity) (abs_pos.mpr hα_ne)
  rcases lt_or_gt_of_ne hα_ne with hneg | hpos
  · have hDLr : linearDiffusivity D₀ α L L ≤ linearDiffusivity D₀ α L x_r := by
      rw [linearDiffusivity_def, linearDiffusivity_def]; nlinarith [hx_r.2]
    have hDr0 : linearDiffusivity D₀ α L x_r ≤ linearDiffusivity D₀ α L 0 := by
      rw [linearDiffusivity_def, linearDiffusivity_def]; nlinarith [hx_r.1]
    have hDL0 : linearDiffusivity D₀ α L L < linearDiffusivity D₀ α L 0 := by
      rw [linearDiffusivity_def, linearDiffusivity_def]; nlinarith
    have hpos_flip := besselWronskianW_ordered_sub_pos hA
      (linearBesselArg_pos hr hα_ne hDL)
      (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hDL.le hDL0) hc)
      ⟨mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDLr) hc.le,
       mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDr0) hc.le⟩
    intro heq
    rw [linearBesselArg_def] at hpos_flip
    rw [linearBesselArg_def, linearBesselArg_def, linearBesselArg_def] at heq
    linarith
  · have hD0r : linearDiffusivity D₀ α L 0 ≤ linearDiffusivity D₀ α L x_r := by
      rw [linearDiffusivity_def, linearDiffusivity_def]; nlinarith [hx_r.1]
    have hDrL : linearDiffusivity D₀ α L x_r ≤ linearDiffusivity D₀ α L L := by
      rw [linearDiffusivity_def, linearDiffusivity_def]; nlinarith [hx_r.2]
    have hD0L : linearDiffusivity D₀ α L 0 < linearDiffusivity D₀ α L L := by
      rw [linearDiffusivity_def, linearDiffusivity_def]; nlinarith
    exact (besselWronskianW_ordered_sub_pos hA
      (linearBesselArg_pos hr hα_ne hD0)
      (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hD0.le hD0L) hc)
      ⟨mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD0r) hc.le,
       mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDrL) hc.le⟩).ne'

/-- Verification that `linearTwoAbsorbingMFPT D₀ α A r L x_r` solves `IsTwoAbsorbingMFPT` on
`[0, L]` for `0 < L`, `0 < r`, `|α| < 2 * D₀ / L`, `α ≠ 0`, `0 ≤ A`, and `x_r ∈ [0, L]`,
proved under standard Lean axioms. -/
theorem isTwoAbsorbingMFPT_linearTwoAbsorbingMFPT {D₀ α A r L x_r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hα : |α| < 2 * D₀ / L) (hα_ne : α ≠ 0)
    (hA : 0 ≤ A) (hx_r : x_r ∈ Icc 0 L) :
    IsTwoAbsorbingMFPT (linearDiffusivity D₀ α L) A r L x_r
      (linearTwoAbsorbingMFPT D₀ α A r L x_r) := by
  let ζ := linearBesselArg D₀ α r L; let z₀ := ζ 0; let zr := ζ x_r; let zL := ζ L
  let den := r * (besselWronskianW A zr zL - besselWronskianW A zr z₀)
  have hrden_ne : den ≠ 0 :=
    mul_ne_zero hr.ne' (besselWronskianW_combo_ne_zero hL hr hα hα_ne hA hx_r)
  let cK := zL ^ (A / 2) * Real.besselI (A / 2) zL - z₀ ^ (A / 2) * Real.besselI (A / 2) z₀
  let cI := -(zL ^ (A / 2) * Real.besselK (A / 2) zL - z₀ ^ (A / 2) * Real.besselK (A / 2) z₀)
  let g : ℝ → ℝ := fun z ↦
    cK * (z ^ (A / 2) * Real.besselK (A / 2) z) + cI * (z ^ (A / 2) * Real.besselI (A / 2) z)
  let g' : ℝ → ℝ := fun z ↦
    cK * (-(z ^ (A / 2) * Real.besselK ((A - 2) / 2) z)) +
      cI * (z ^ (A / 2) * Real.besselI ((A - 2) / 2) z)
  let g'' : ℝ → ℝ := fun z ↦
    cK * (z ^ (A / 2) * Real.besselK (A / 2) z +
      ((1 - A) / z) * (z ^ (A / 2) * Real.besselK ((A - 2) / 2) z)) +
    cI * (z ^ (A / 2) * Real.besselI (A / 2) z -
      ((1 - A) / z) * (z ^ (A / 2) * Real.besselI ((A - 2) / 2) z))
  have hg_diff : ∀ x : ℝ,
      besselWronskianW A (ζ x) z₀ - besselWronskianW A (ζ x) zL = -g (ζ x) := fun x ↦ by
    rw [besselWronskianW_def, besselWronskianW_def,
      mul_rpow (linearBesselArg_nonneg D₀ α r L x) (linearBesselArg_nonneg D₀ α r L 0),
      mul_rpow (linearBesselArg_nonneg D₀ α r L x) (linearBesselArg_nonneg D₀ α r L L)]
    dsimp only [g, cK, cI, z₀, zL, ζ]; ring
  have hspec := mfpt_bessel_ansatz_spec (D₀ := D₀) (α := α) (A := A) (r := r) (L := L)
    (x_r := x_r) (C₁ := besselWronskianW A z₀ zL / den) (C₂ := 1 / den)
    (g := g) (g' := g') (g'' := g'') hL hr hα hα_ne
    (fun z hz ↦ ((hasDerivAt_rpow_mul_besselK A hz).const_mul cK).add
      ((hasDerivAt_rpow_mul_besselI A hz).const_mul cI))
    (fun z hz ↦ ((hasDerivAt_rpow_mul_besselK_deriv A hz).const_mul cK).add
      ((hasDerivAt_rpow_mul_besselI_deriv A hz).const_mul cI))
    (fun z _ ↦ by dsimp only [g, g', g'']; ring)
    (linearTwoAbsorbingMFPT D₀ α A r L x_r)
    (fun x ↦ by
      rw [linearTwoAbsorbingMFPT_def]
      change (besselWronskianW A (ζ x) z₀ - besselWronskianW A (ζ x) zL +
          besselWronskianW A z₀ zL) / den = _
      rw [hg_diff x]; ring)
    (by
      rw [linearTwoAbsorbingMFPT_def]
      change 1 + r * ((besselWronskianW A zr z₀ - besselWronskianW A zr zL +
          besselWronskianW A z₀ zL) / den) = r * (besselWronskianW A z₀ zL / den)
      rw [← mul_div_assoc, ← mul_div_assoc, one_add_div hrden_ne]
      congr 1; dsimp only [den]; ring)
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1,
    linearTwoAbsorbingMFPT_zero D₀ α A r L x_r,
    linearTwoAbsorbingMFPT_right D₀ α A r L x_r⟩

/-- Uniqueness characterization: every solution `T` of `IsTwoAbsorbingMFPT` for the linear
diffusivity profile coincides with `linearTwoAbsorbingMFPT` on `[0, L]`. -/
theorem eq_linearTwoAbsorbingMFPT_of_isTwoAbsorbingMFPT {D₀ α A r L x_r : ℝ} {T : ℝ → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hα : |α| < 2 * D₀ / L) (hα_ne : α ≠ 0)
    (hA : 0 ≤ A) (hx_r : x_r ∈ Icc 0 L)
    (hT : IsTwoAbsorbingMFPT (linearDiffusivity D₀ α L) A r L x_r T) :
    ∀ x ∈ Icc 0 L, T x = linearTwoAbsorbingMFPT D₀ α A r L x_r x :=
  eq_of_isTwoAbsorbingMFPT hL hr hx_r
    (differentiable_linearDiffusivity D₀ α L).differentiableOn
    (fun _ hx ↦ linearDiffusivity_pos hL hα hx)
    hT (isTwoAbsorbingMFPT_linearTwoAbsorbingMFPT hL hr hα hα_ne hA hx_r)

/-! ### Stratonovich (`A = 1`) Specialization and Hyperbolic Reduction -/

private lemma sinh_three_term_num (a b x : ℝ) :
    Real.sinh (a - x) - Real.sinh (b - x) + Real.sinh (b - a) =
      4 * Real.sinh ((b - a) / 2) * Real.sinh ((b - x) / 2) * Real.sinh ((x - a) / 2) := by
  rw [show b - a = ((b - a) / 2) + ((b - a) / 2) by ring,
    show b - x = ((b - a) / 2) + ((b + a - 2 * x) / 2) by ring,
    show a - x = -(((b - a) / 2) - ((b + a - 2 * x) / 2)) by ring,
    Real.sinh_neg, Real.sinh_add, Real.sinh_add, Real.sinh_sub]
  have hstep :
      -(Real.sinh ((b - a) / 2) * Real.cosh ((b + a - 2 * x) / 2) -
          Real.cosh ((b - a) / 2) * Real.sinh ((b + a - 2 * x) / 2)) -
        (Real.sinh ((b - a) / 2) * Real.cosh ((b + a - 2 * x) / 2) +
          Real.cosh ((b - a) / 2) * Real.sinh ((b + a - 2 * x) / 2)) +
        (Real.sinh ((b - a) / 2) * Real.cosh ((b - a) / 2) +
          Real.cosh ((b - a) / 2) * Real.sinh ((b - a) / 2)) =
      2 * Real.sinh ((b - a) / 2) *
        (Real.cosh ((b - a) / 2) - Real.cosh ((b + a - 2 * x) / 2)) := by ring
  rw [hstep,
    show Real.cosh ((b - a) / 2) - Real.cosh ((b + a - 2 * x) / 2) =
      Real.cosh (((b - x) / 2) + ((x - a) / 2)) -
        Real.cosh (((b - x) / 2) - ((x - a) / 2)) by congr 2 <;> ring,
    Real.cosh_add, Real.cosh_sub]
  ring

private lemma sinh_two_term_den (a b z : ℝ) :
    Real.sinh (b - z) - Real.sinh (a - z) =
      2 * Real.sinh ((b - a) / 2) * Real.cosh ((b + a - 2 * z) / 2) := by
  rw [show b - z = ((b - a) / 2) + ((b + a - 2 * z) / 2) by ring,
    show a - z = -(((b - a) / 2) - ((b + a - 2 * z) / 2)) by ring,
    Real.sinh_neg, Real.sinh_add, Real.sinh_sub]
  ring

private lemma sinh_quotient_reduce {a b x z r : ℝ} (hab : a ≠ b) :
    (Real.sinh (a - x) - Real.sinh (b - x) + Real.sinh (b - a)) /
        (r * (Real.sinh (b - z) - Real.sinh (a - z))) =
      (2 * Real.sinh ((b - x) / 2) * Real.sinh ((x - a) / 2)) /
        (r * Real.cosh ((b + a - 2 * z) / 2)) := by
  rw [sinh_three_term_num, sinh_two_term_den]
  have hs_ne : 2 * Real.sinh ((b - a) / 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sinh_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr hab.symm)
      two_ne_zero))
  rw [show 4 * Real.sinh ((b - a) / 2) * Real.sinh ((b - x) / 2) * Real.sinh ((x - a) / 2) =
        (2 * Real.sinh ((b - a) / 2)) *
          (2 * Real.sinh ((b - x) / 2) * Real.sinh ((x - a) / 2)) by ring,
    show r * (2 * Real.sinh ((b - a) / 2) * Real.cosh ((b + a - 2 * z) / 2)) =
        (2 * Real.sinh ((b - a) / 2)) * (r * Real.cosh ((b + a - 2 * z) / 2)) by ring,
    mul_div_mul_left _ _ hs_ne]

/-- Specialization of `linearTwoAbsorbingMFPT` at `A = 1` (Stratonovich interpretation) to the
closed-form hyperbolic expression in terms of the Lamperti travel-time coordinate `travelTime D`.
-/
theorem linearTwoAbsorbingMFPT_one {D₀ α r L x_r x₀ : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hα : |α| < 2 * D₀ / L) (hα_ne : α ≠ 0)
    (hx_r : x_r ∈ Icc 0 L) (hx₀ : x₀ ∈ Icc 0 L) :
    linearTwoAbsorbingMFPT D₀ α 1 r L x_r x₀ =
      (2 * Real.sinh (Real.sqrt r / 2 *
            (travelTime (linearDiffusivity D₀ α L) L -
              travelTime (linearDiffusivity D₀ α L) x₀)) *
          Real.sinh (Real.sqrt r / 2 * travelTime (linearDiffusivity D₀ α L) x₀)) /
        (r * Real.cosh (Real.sqrt r / 2 *
          (travelTime (linearDiffusivity D₀ α L) L -
            2 * travelTime (linearDiffusivity D₀ α L) x_r))) := by
  let D := linearDiffusivity D₀ α L; let y := travelTime D; let ζ := linearBesselArg D₀ α r L
  have h0_mem : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  have hL_mem : L ∈ Icc 0 L := right_mem_Icc.mpr hL.le
  have hz0 := linearBesselArg_pos hr hα_ne (linearDiffusivity_pos hL hα h0_mem)
  have hzr := linearBesselArg_pos hr hα_ne (linearDiffusivity_pos hL hα hx_r)
  have hzx₀ := linearBesselArg_pos hr hα_ne (linearDiffusivity_pos hL hα hx₀)
  have hzL := linearBesselArg_pos hr hα_ne (linearDiffusivity_pos hL hα hL_mem)
  have hζ_sub : ∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L,
      ζ u - ζ v = (α / |α|) * (Real.sqrt r * (y u - y v)) := fun u hu v hv ↦ by
    dsimp only [ζ, y]
    rw [linearBesselArg_def, linearBesselArg_def,
      travelTime_linearDiffusivity hL hα hα_ne hu,
      travelTime_linearDiffusivity hL hα hα_ne hv]
    conv_rhs => rw [show α = (α / |α|) * |α| by field_simp [abs_ne_zero.mpr hα_ne]]
    field_simp [hα_ne, abs_ne_zero.mpr hα_ne]; ring
  have hy0 : y 0 = 0 := travelTime_zero D
  have hyL_pos : 0 < y L :=
    travelTime_pos (differentiable_linearDiffusivity D₀ α L).continuous.continuousOn
      (fun _ hu ↦ linearDiffusivity_pos hL hα hu) ⟨hL, le_rfl⟩
  have hζ0L : ζ 0 ≠ ζ L := fun heq ↦ by
    have h0 := hζ_sub L hL_mem 0 h0_mem
    rw [heq, sub_self, hy0, sub_zero] at h0
    exact mul_ne_zero (div_ne_zero hα_ne (abs_ne_zero.mpr hα_ne))
      (mul_pos (Real.sqrt_pos.mpr hr) hyL_pos).ne' h0.symm
  rw [linearTwoAbsorbingMFPT_def,
    besselWronskianW_one hzx₀ hz0, besselWronskianW_one hzx₀ hzL,
    besselWronskianW_one hz0 hzL, besselWronskianW_one hzr hzL,
    besselWronskianW_one hzr hz0, sinh_quotient_reduce hζ0L]
  have harg1 : (ζ L - ζ x₀) / 2 = (α / |α|) * (Real.sqrt r / 2 * (y L - y x₀)) := by
    rw [hζ_sub L hL_mem x₀ hx₀]; ring
  have harg2 : (ζ x₀ - ζ 0) / 2 = (α / |α|) * (Real.sqrt r / 2 * y x₀) := by
    rw [hζ_sub x₀ hx₀ 0 h0_mem, hy0, sub_zero]; ring
  have harg3 : (ζ L + ζ 0 - 2 * ζ x_r) / 2 =
      (α / |α|) * (Real.sqrt r / 2 * (y L - 2 * y x_r)) := by
    rw [show ζ L + ζ 0 - 2 * ζ x_r = (ζ L - ζ x_r) - (ζ x_r - ζ 0) by ring,
      hζ_sub L hL_mem x_r hx_r, hζ_sub x_r hx_r 0 h0_mem, hy0]; ring
  rw [harg1, harg2, harg3]
  rcases lt_or_gt_of_ne hα_ne with hneg | hpos
  · rw [abs_of_neg hneg, show α / -α = -1 by field_simp [hneg.ne]]
    simp only [neg_one_mul, Real.sinh_neg, Real.cosh_neg]; ring
  · rw [abs_of_pos hpos, div_self hpos.ne', one_mul, one_mul, one_mul]

/-! ### Homogeneous Two-Absorbing MFPT and Punctured Limit `α → 0` -/

/-- Exact mean first-passage time in a homogeneous medium with constant diffusivity `D₀` and two
absorbing boundaries at `x = 0` and `x = L`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def homoTwoAbsorbingMFPT (D₀ r L x_r x₀ : ℝ) : ℝ :=
  (2 * Real.sinh (Real.sqrt (r / (4 * D₀)) * (L - x₀)) *
      Real.sinh (Real.sqrt (r / (4 * D₀)) * x₀)) /
    (r * Real.cosh (Real.sqrt (r / (4 * D₀)) * (L - 2 * x_r)))

/-- Unfolding lemma for `homoTwoAbsorbingMFPT`. -/
theorem homoTwoAbsorbingMFPT_def (D₀ r L x_r x₀ : ℝ) :
    homoTwoAbsorbingMFPT D₀ r L x_r x₀ =
      (2 * Real.sinh (Real.sqrt (r / (4 * D₀)) * (L - x₀)) *
          Real.sinh (Real.sqrt (r / (4 * D₀)) * x₀)) /
        (r * Real.cosh (Real.sqrt (r / (4 * D₀)) * (L - 2 * x_r))) :=
  rfl

/-- Left absorbing boundary evaluation `homoTwoAbsorbingMFPT D₀ r L x_r 0 = 0`. -/
@[simp]
theorem homoTwoAbsorbingMFPT_zero (D₀ r L x_r : ℝ) :
    homoTwoAbsorbingMFPT D₀ r L x_r 0 = 0 := by
  simp [homoTwoAbsorbingMFPT_def]

/-- Right absorbing boundary evaluation `homoTwoAbsorbingMFPT D₀ r L x_r L = 0`. -/
@[simp]
theorem homoTwoAbsorbingMFPT_right (D₀ r L x_r : ℝ) :
    homoTwoAbsorbingMFPT D₀ r L x_r L = 0 := by
  simp [homoTwoAbsorbingMFPT_def]

private lemma homoTwoAbsorbingMFPT_eq_cosh_sub (D₀ r L x_r x₀ : ℝ) :
    homoTwoAbsorbingMFPT D₀ r L x_r x₀ =
      (Real.cosh (Real.sqrt (r / (4 * D₀)) * L) -
          Real.cosh (Real.sqrt (r / (4 * D₀)) * (L - 2 * x₀))) /
        (r * Real.cosh (Real.sqrt (r / (4 * D₀)) * (L - 2 * x_r))) := by
  rw [homoTwoAbsorbingMFPT_def]; congr 1
  set κ := Real.sqrt (r / (4 * D₀))
  rw [show κ * L = (κ * (L - x₀)) + (κ * x₀) by ring,
    show κ * (L - 2 * x₀) = (κ * (L - x₀)) - (κ * x₀) by ring,
    Real.cosh_add, Real.cosh_sub]
  ring

private lemma hasDerivAt_homoTwoAbsorbingMFPT (D₀ r L x_r x : ℝ) :
    HasDerivAt (homoTwoAbsorbingMFPT D₀ r L x_r)
      (2 * Real.sqrt (r / (4 * D₀)) *
        Real.sinh (Real.sqrt (r / (4 * D₀)) * (L - 2 * x)) /
          (r * Real.cosh (Real.sqrt (r / (4 * D₀)) * (L - 2 * x_r)))) x := by
  rw [funext (homoTwoAbsorbingMFPT_eq_cosh_sub D₀ r L x_r)]
  let κ := Real.sqrt (r / (4 * D₀))
  have hlin : HasDerivAt (fun u ↦ κ * (L - 2 * u)) (-2 * κ) x :=
    (((hasDerivAt_const x L).sub ((hasDerivAt_id x).const_mul 2)).const_mul κ).congr_deriv (by ring)
  exact (((Real.hasDerivAt_cosh _).comp x hlin).const_sub (Real.cosh (κ * L))
    |>.div_const (r * Real.cosh (κ * (L - 2 * x_r)))).congr_deriv (by ring)

private lemma hasDerivAt_deriv_homoTwoAbsorbingMFPT (D₀ r L x_r x : ℝ) :
    HasDerivAt (deriv (homoTwoAbsorbingMFPT D₀ r L x_r))
      (-4 * Real.sqrt (r / (4 * D₀)) ^ 2 *
        Real.cosh (Real.sqrt (r / (4 * D₀)) * (L - 2 * x)) /
          (r * Real.cosh (Real.sqrt (r / (4 * D₀)) * (L - 2 * x_r)))) x := by
  rw [funext fun u ↦ (hasDerivAt_homoTwoAbsorbingMFPT D₀ r L x_r u).deriv]
  let κ := Real.sqrt (r / (4 * D₀))
  have hlin : HasDerivAt (fun u ↦ κ * (L - 2 * u)) (-2 * κ) x :=
    (((hasDerivAt_const x L).sub ((hasDerivAt_id x).const_mul 2)).const_mul κ).congr_deriv (by ring)
  exact ((((Real.hasDerivAt_sinh _).comp x hlin).const_mul (2 * κ)).div_const
    (r * Real.cosh (κ * (L - 2 * x_r)))).congr_deriv (by ring)

/-- Verification that `homoTwoAbsorbingMFPT D₀ r L x_r` solves `IsTwoAbsorbingMFPT (fun _ ↦ D₀) A`
on `[0, L]` for `0 < r` and `0 < D₀`, valid for arbitrary noise prescription `A : ℝ` under
standard Lean axioms. -/
theorem isTwoAbsorbingMFPT_homoTwoAbsorbingMFPT {D₀ A r L x_r : ℝ}
    (hr : 0 < r) (hD₀ : 0 < D₀) :
    IsTwoAbsorbingMFPT (fun _ ↦ D₀) A r L x_r (homoTwoAbsorbingMFPT D₀ r L x_r) := by
  rw [isTwoAbsorbingMFPT_iff]
  refine ⟨fun x _ ↦ (hasDerivAt_homoTwoAbsorbingMFPT D₀ r L x_r x).differentiableAt
      |>.differentiableWithinAt,
    fun x _ ↦ (hasDerivAt_deriv_homoTwoAbsorbingMFPT D₀ r L x_r x).differentiableAt
      |>.differentiableWithinAt,
    ?_, homoTwoAbsorbingMFPT_zero D₀ r L x_r, homoTwoAbsorbingMFPT_right D₀ r L x_r⟩
  intro x _
  rw [mfptSpatialOp_def,
    ((hasDerivAt_deriv_homoTwoAbsorbingMFPT D₀ r L x_r x).const_mul (D₀ ^ (1 - A / 2))).deriv,
    Real.sq_sqrt (by positivity : 0 ≤ r / (4 * D₀))]
  have hpow : D₀ ^ (A / 2) * D₀ ^ (1 - A / 2) = D₀ := by
    rw [← rpow_add hD₀, show A / 2 + (1 - A / 2) = 1 by ring, rpow_one]
  have hop : D₀ ^ (A / 2) * (D₀ ^ (1 - A / 2) * (-4 * (r / (4 * D₀)) *
      Real.cosh (Real.sqrt (r / (4 * D₀)) * (L - 2 * x)) /
        (r * Real.cosh (Real.sqrt (r / (4 * D₀)) * (L - 2 * x_r))))) =
      -r * Real.cosh (Real.sqrt (r / (4 * D₀)) * (L - 2 * x)) /
        (r * Real.cosh (Real.sqrt (r / (4 * D₀)) * (L - 2 * x_r))) := by
    calc _ = (D₀ ^ (A / 2) * D₀ ^ (1 - A / 2)) * (-4 * (r / (4 * D₀))) *
            Real.cosh (Real.sqrt (r / (4 * D₀)) * (L - 2 * x)) /
              (r * Real.cosh (Real.sqrt (r / (4 * D₀)) * (L - 2 * x_r))) := by ring
      _ = _ := by rw [hpow, show D₀ * (-4 * (r / (4 * D₀))) = -r by field_simp [hD₀.ne']]
  rw [hop, homoTwoAbsorbingMFPT_eq_cosh_sub D₀ r L x_r x_r,
    homoTwoAbsorbingMFPT_eq_cosh_sub D₀ r L x_r x]
  field_simp [mul_ne_zero hr.ne' (Real.cosh_pos _).ne']
  ring

/-- Uniqueness characterization in a homogeneous medium: every solution `T` of
`IsTwoAbsorbingMFPT (fun _ ↦ D₀) A r L x_r T` equals `homoTwoAbsorbingMFPT D₀ r L x_r` on `[0, L]`.
-/
theorem eq_homoTwoAbsorbingMFPT_of_isTwoAbsorbingMFPT {D₀ A r L x_r : ℝ} {T : ℝ → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hD₀ : 0 < D₀) (hx_r : x_r ∈ Icc 0 L)
    (hT : IsTwoAbsorbingMFPT (fun _ ↦ D₀) A r L x_r T) :
    ∀ x ∈ Icc 0 L, T x = homoTwoAbsorbingMFPT D₀ r L x_r x :=
  eq_of_isTwoAbsorbingMFPT hL hr hx_r (differentiableOn_const D₀) (fun _ _ ↦ hD₀)
    hT (isTwoAbsorbingMFPT_homoTwoAbsorbingMFPT hr hD₀)

private lemma tendsto_linearBesselArg_sub_signed {D₀ r L x y : ℝ}
    (hD₀ : 0 < D₀) (hr : 0 < r) :
    (Tendsto (fun α : ℝ ↦ linearBesselArg D₀ α r L x - linearBesselArg D₀ α r L y)
        (𝓝[>] 0) (𝓝 (Real.sqrt (r / D₀) * (x - y)))) ∧
      (Tendsto (fun α : ℝ ↦ linearBesselArg D₀ α r L x - linearBesselArg D₀ α r L y)
        (𝓝[<] 0) (𝓝 (-(Real.sqrt (r / D₀) * (x - y))))) := by
  have hsqrt : ∀ z : ℝ, Tendsto (fun α : ℝ ↦ Real.sqrt (linearDiffusivity D₀ α L z))
      (𝓝 0) (𝓝 (Real.sqrt D₀)) := fun z ↦ by
    simpa [linearDiffusivity_def] using
      (by fun_prop : Continuous (fun α : ℝ ↦ Real.sqrt (D₀ + α * (z - L / 2)))).tendsto 0
  have hq : Tendsto (fun α : ℝ ↦ 2 * Real.sqrt r * (x - y) /
      (Real.sqrt (linearDiffusivity D₀ α L x) + Real.sqrt (linearDiffusivity D₀ α L y)))
      (𝓝 0) (𝓝 (Real.sqrt (r / D₀) * (x - y))) := by
    have hsum : Tendsto (fun α : ℝ ↦
        Real.sqrt (linearDiffusivity D₀ α L x) + Real.sqrt (linearDiffusivity D₀ α L y))
        (𝓝 0) (𝓝 (2 * Real.sqrt D₀)) := by simpa [two_mul] using (hsqrt x).add (hsqrt y)
    convert (tendsto_const_nhds (x := 2 * Real.sqrt r * (x - y))).div hsum
      (by positivity : 2 * Real.sqrt D₀ ≠ 0) using 2
    rw [Real.sqrt_div hr.le]; field_simp [(Real.sqrt_pos.mpr hD₀).ne']
  have hmem : ∀ z : ℝ, {α : ℝ | 0 < linearDiffusivity D₀ α L z} ∈ 𝓝 (0 : ℝ) := fun z ↦
    ((by fun_prop : Continuous (fun α : ℝ ↦ D₀ + α * (z - L / 2))).tendsto 0).eventually
      (by simpa using lt_mem_nhds hD₀)
  have hdiff_id : ∀ {α : ℝ}, 0 < linearDiffusivity D₀ α L x → 0 < linearDiffusivity D₀ α L y →
      Real.sqrt (linearDiffusivity D₀ α L x) - Real.sqrt (linearDiffusivity D₀ α L y) =
        α * (x - y) /
          (Real.sqrt (linearDiffusivity D₀ α L x) + Real.sqrt (linearDiffusivity D₀ α L y)) :=
    fun {α} hDx hDy ↦ by
      rw [eq_div_iff (add_pos (Real.sqrt_pos.mpr hDx) (Real.sqrt_pos.mpr hDy)).ne']
      nlinarith [Real.sq_sqrt hDx.le, Real.sq_sqrt hDy.le,
        linearDiffusivity_def D₀ α L x, linearDiffusivity_def D₀ α L y]
  refine ⟨(hq.mono_left nhdsWithin_le_nhds).congr' ?_,
    (hq.neg.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hmem x),
      nhdsWithin_le_nhds (hmem y)] with α (hα_pos : 0 < α) hDx hDy
    rw [linearBesselArg_def, linearBesselArg_def, ← mul_sub, hdiff_id hDx hDy, abs_of_pos hα_pos]
    field_simp [hα_pos.ne']
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hmem x),
      nhdsWithin_le_nhds (hmem y)] with α (hα_neg : α < 0) hDx hDy
    rw [linearBesselArg_def, linearBesselArg_def, ← mul_sub, hdiff_id hDx hDy, abs_of_neg hα_neg]
    field_simp [hα_neg.ne]

private lemma tendsto_scaled_besselWronskianW_one_sided {D₀ A r L u v z_ref sgn : ℝ}
    {l : Filter ℝ} (hl : l ≤ 𝓝[≠] 0) (hD₀ : 0 < D₀) (hr : 0 < r)
    (hdiff : Tendsto (fun α : ℝ ↦ linearBesselArg D₀ α r L v - linearBesselArg D₀ α r L u)
      l (𝓝 (sgn * (Real.sqrt (r / D₀) * (v - u)))))
    (hsgn : sgn = 1 ∨ sgn = -1) :
    Tendsto (fun α : ℝ ↦
        linearBesselArg D₀ α r L z_ref ^ (1 - A) *
          besselWronskianW A (linearBesselArg D₀ α r L u) (linearBesselArg D₀ α r L v))
      l (𝓝 (sgn * Real.sinh (Real.sqrt (r / D₀) * (v - u)))) := by
  let ζ : ℝ → ℝ → ℝ := fun α x ↦ linearBesselArg D₀ α r L x
  have hatTop : ∀ z : ℝ, Tendsto (fun α : ℝ ↦ ζ α z) l atTop := fun z ↦
    (tendsto_linearBesselArg_atTop hD₀ hr).mono_left hl
  have hdiv : ∀ x y : ℝ, Tendsto (fun α : ℝ ↦ ζ α x / ζ α y) l (𝓝 1) := fun x y ↦
    (tendsto_linearBesselArg_div hD₀ hr).mono_left hl
  have hcombo := tendsto_sqrt_mul_bessel_combo (μ := A / 2) (ν := A / 2) (σ := -1)
    (hatTop u) (hatTop v) hdiff
  rw [show (Real.exp (sgn * (Real.sqrt (r / D₀) * (v - u))) +
        -1 * Real.exp (-(sgn * (Real.sqrt (r / D₀) * (v - u))))) / 2 =
      sgn * Real.sinh (Real.sqrt (r / D₀) * (v - u)) by
    rcases hsgn with rfl | rfl <;> [simp [Real.sinh_eq]; simp [Real.sinh_eq]] <;> ring] at hcombo
  have hp1 : Tendsto (fun α : ℝ ↦ (ζ α u / ζ α z_ref) ^ ((A - 1) / 2)) l (𝓝 1) := by
    simpa using (hdiv u z_ref).rpow_const (Or.inl one_ne_zero)
  have hp2 : Tendsto (fun α : ℝ ↦ (ζ α v / ζ α z_ref) ^ ((A - 1) / 2)) l (𝓝 1) := by
    simpa using (hdiv v z_ref).rpow_const (Or.inl one_ne_zero)
  have hprod_lim : Tendsto (fun α : ℝ ↦
      ((ζ α u / ζ α z_ref) ^ ((A - 1) / 2) * (ζ α v / ζ α z_ref) ^ ((A - 1) / 2)) *
        (Real.sqrt (ζ α u * ζ α v) *
          (Real.besselK (A / 2) (ζ α u) * Real.besselI (A / 2) (ζ α v) +
            -1 * Real.besselI (A / 2) (ζ α u) * Real.besselK (A / 2) (ζ α v))))
      l (𝓝 (sgn * Real.sinh (Real.sqrt (r / D₀) * (v - u)))) := by
    simpa using (hp1.mul hp2).mul hcombo
  refine hprod_lim.congr' ?_
  filter_upwards [(hatTop u).eventually (eventually_gt_atTop 0),
    (hatTop v).eventually (eventually_gt_atTop 0),
    (hatTop z_ref).eventually (eventually_gt_atTop 0)] with α hu hv hz
  dsimp only [ζ] at hu hv hz ⊢
  rw [besselWronskianW_def, Real.sqrt_eq_rpow,
    div_rpow hu.le hz.le, div_rpow hv.le hz.le, mul_rpow hu.le hv.le, mul_rpow hu.le hv.le]
  have hzu : linearBesselArg D₀ α r L u ^ ((A - 1) / 2) *
      linearBesselArg D₀ α r L u ^ (1 / 2 : ℝ) = linearBesselArg D₀ α r L u ^ (A / 2) := by
    rw [← rpow_add hu, show (A - 1) / 2 + 1 / 2 = A / 2 by ring]
  have hzv : linearBesselArg D₀ α r L v ^ ((A - 1) / 2) *
      linearBesselArg D₀ α r L v ^ (1 / 2 : ℝ) = linearBesselArg D₀ α r L v ^ (A / 2) := by
    rw [← rpow_add hv, show (A - 1) / 2 + 1 / 2 = A / 2 by ring]
  have hzr : linearBesselArg D₀ α r L z_ref ^ ((A - 1) / 2) *
      linearBesselArg D₀ α r L z_ref ^ ((A - 1) / 2) =
      (linearBesselArg D₀ α r L z_ref ^ (1 - A))⁻¹ := by
    rw [← rpow_add hz, show (A - 1) / 2 + (A - 1) / 2 = -(1 - A) by ring, rpow_neg hz.le]
  have hpow_eq :
      (linearBesselArg D₀ α r L u ^ ((A - 1) / 2) /
          linearBesselArg D₀ α r L z_ref ^ ((A - 1) / 2)) *
        (linearBesselArg D₀ α r L v ^ ((A - 1) / 2) /
          linearBesselArg D₀ α r L z_ref ^ ((A - 1) / 2)) *
        (linearBesselArg D₀ α r L u ^ (1 / 2 : ℝ) *
          linearBesselArg D₀ α r L v ^ (1 / 2 : ℝ)) =
      linearBesselArg D₀ α r L z_ref ^ (1 - A) *
        (linearBesselArg D₀ α r L u ^ (A / 2) * linearBesselArg D₀ α r L v ^ (A / 2)) := by
    calc _ = ((linearBesselArg D₀ α r L u ^ ((A - 1) / 2) *
                linearBesselArg D₀ α r L u ^ (1 / 2 : ℝ)) *
              (linearBesselArg D₀ α r L v ^ ((A - 1) / 2) *
                linearBesselArg D₀ α r L v ^ (1 / 2 : ℝ))) /
            (linearBesselArg D₀ α r L z_ref ^ ((A - 1) / 2) *
              linearBesselArg D₀ α r L z_ref ^ ((A - 1) / 2)) := by ring
      _ = _ := by rw [hzu, hzv, hzr, div_inv_eq_mul, mul_comm]
  linear_combination (Real.besselK (A / 2) (linearBesselArg D₀ α r L u) *
      Real.besselI (A / 2) (linearBesselArg D₀ α r L v) -
    Real.besselI (A / 2) (linearBesselArg D₀ α r L u) *
      Real.besselK (A / 2) (linearBesselArg D₀ α r L v)) * hpow_eq

private lemma homo_sinh_quotient_eq {D₀ r L x_r x₀ sgn : ℝ}
    (hD₀ : 0 < D₀) (hr : 0 < r) (hL : 0 < L) (hsgn : sgn ≠ 0) :
    (sgn * Real.sinh (Real.sqrt (r / D₀) * (0 - x₀)) -
        sgn * Real.sinh (Real.sqrt (r / D₀) * (L - x₀)) +
        sgn * Real.sinh (Real.sqrt (r / D₀) * (L - 0))) /
      (r * (sgn * Real.sinh (Real.sqrt (r / D₀) * (L - x_r)) -
        sgn * Real.sinh (Real.sqrt (r / D₀) * (0 - x_r)))) =
      homoTwoAbsorbingMFPT D₀ r L x_r x₀ := by
  let k := Real.sqrt (r / D₀)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (div_pos hr hD₀)
  have hk_half : k / 2 = Real.sqrt (r / (4 * D₀)) := by
    rw [show r / (4 * D₀) = (r / D₀) / 2 ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two]
  rw [show Real.sqrt (r / D₀) * (0 - x₀) = k * 0 - k * x₀ by dsimp [k]; ring,
    show Real.sqrt (r / D₀) * (L - x₀) = k * L - k * x₀ by dsimp [k]; ring,
    show Real.sqrt (r / D₀) * (L - 0) = k * L - k * 0 by dsimp [k]; ring,
    show Real.sqrt (r / D₀) * (L - x_r) = k * L - k * x_r by dsimp [k]; ring,
    show Real.sqrt (r / D₀) * (0 - x_r) = k * 0 - k * x_r by dsimp [k]; ring,
    show sgn * Real.sinh (k * 0 - k * x₀) - sgn * Real.sinh (k * L - k * x₀) +
        sgn * Real.sinh (k * L - k * 0) =
      sgn * (Real.sinh (k * 0 - k * x₀) - Real.sinh (k * L - k * x₀) +
        Real.sinh (k * L - k * 0)) by ring,
    show r * (sgn * Real.sinh (k * L - k * x_r) - sgn * Real.sinh (k * 0 - k * x_r)) =
      sgn * (r * (Real.sinh (k * L - k * x_r) - Real.sinh (k * 0 - k * x_r))) by ring,
    mul_div_mul_left _ _ hsgn,
    sinh_quotient_reduce (by linarith [mul_pos hk_pos hL] : k * 0 ≠ k * L),
    homoTwoAbsorbingMFPT_def,
    show (k * L - k * x₀) / 2 = (k / 2) * (L - x₀) by ring,
    show (k * x₀ - k * 0) / 2 = (k / 2) * x₀ by ring,
    show (k * L + k * 0 - 2 * (k * x_r)) / 2 = (k / 2) * (L - 2 * x_r) by ring, hk_half]

/-- Homogeneous limit `α → 0` (`α ≠ 0`) of `linearTwoAbsorbingMFPT`, recovering
`homoTwoAbsorbingMFPT` for every noise prescription `A : ℝ` under standard Lean axioms. -/
theorem tendsto_linearTwoAbsorbingMFPT_zero {D₀ A r L x_r x₀ : ℝ}
    (hD₀ : 0 < D₀) (hr : 0 < r) (hL : 0 < L) :
    Tendsto (fun α : ℝ ↦ linearTwoAbsorbingMFPT D₀ α A r L x_r x₀) (𝓝[≠] 0)
      (𝓝 (homoTwoAbsorbingMFPT D₀ r L x_r x₀)) := by
  have h_one_sided : ∀ (l : Filter ℝ) (sgn : ℝ),
      l ≤ 𝓝[≠] 0 → (sgn = 1 ∨ sgn = -1) →
      (∀ u v : ℝ, Tendsto (fun α : ℝ ↦
        linearBesselArg D₀ α r L v - linearBesselArg D₀ α r L u) l
          (𝓝 (sgn * (Real.sqrt (r / D₀) * (v - u))))) →
      Tendsto (fun α : ℝ ↦ linearTwoAbsorbingMFPT D₀ α A r L x_r x₀) l
        (𝓝 (homoTwoAbsorbingMFPT D₀ r L x_r x₀)) := by
    intro l sgn hl hsgn hdiff
    have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
    have hW := fun u v ↦ tendsto_scaled_besselWronskianW_one_sided (A := A) (z_ref := 0)
      hl hD₀ hr (hdiff u v) hsgn
    have hnum_lim := ((hW x₀ 0).sub (hW x₀ L)).add (hW 0 L)
    have hden_lim := ((hW x_r L).sub (hW x_r 0)).const_mul r
    have hden_val_ne :
        r * (sgn * Real.sinh (Real.sqrt (r / D₀) * (L - x_r)) -
          sgn * Real.sinh (Real.sqrt (r / D₀) * (0 - x_r))) ≠ 0 := by
      let k := Real.sqrt (r / D₀)
      have hk_pos : 0 < k := Real.sqrt_pos.mpr (div_pos hr hD₀)
      have hd := sinh_two_term_den (k * 0) (k * L) (k * x_r)
      rw [show r * (sgn * Real.sinh (Real.sqrt (r / D₀) * (L - x_r)) -
              sgn * Real.sinh (Real.sqrt (r / D₀) * (0 - x_r))) =
            r * sgn * (2 * Real.sinh ((k * L - k * 0) / 2) *
              Real.cosh ((k * L + k * 0 - 2 * (k * x_r)) / 2)) by
          rw [show Real.sqrt (r / D₀) * (L - x_r) = k * L - k * x_r by dsimp [k]; ring,
            show Real.sqrt (r / D₀) * (0 - x_r) = k * 0 - k * x_r by dsimp [k]; ring]
          linear_combination r * sgn * hd]
      exact mul_ne_zero (mul_ne_zero hr.ne' hsgn_ne)
        (mul_ne_zero (mul_ne_zero two_ne_zero
          (Real.sinh_ne_zero.mpr (by linarith [mul_pos hk_pos hL]))) (Real.cosh_pos _).ne')
    have hquot := hnum_lim.div hden_lim hden_val_ne
    rw [homo_sinh_quotient_eq hD₀ hr hL hsgn_ne] at hquot
    refine hquot.congr' ?_
    filter_upwards [((tendsto_linearBesselArg_atTop (D₀ := D₀) (r := r) (L := L) (x := 0) hD₀ hr
      ).mono_left hl).eventually (eventually_gt_atTop 0)] with α hz0
    rw [Pi.div_apply, linearTwoAbsorbingMFPT_def]
    set s := linearBesselArg D₀ α r L 0 ^ (1 - A)
    rw [show s * besselWronskianW A (linearBesselArg D₀ α r L x₀) (linearBesselArg D₀ α r L 0) -
            s * besselWronskianW A (linearBesselArg D₀ α r L x₀) (linearBesselArg D₀ α r L L) +
            s * besselWronskianW A (linearBesselArg D₀ α r L 0) (linearBesselArg D₀ α r L L) =
          s * (besselWronskianW A (linearBesselArg D₀ α r L x₀) (linearBesselArg D₀ α r L 0) -
            besselWronskianW A (linearBesselArg D₀ α r L x₀) (linearBesselArg D₀ α r L L) +
            besselWronskianW A (linearBesselArg D₀ α r L 0) (linearBesselArg D₀ α r L L)) by ring,
      show r * (s * besselWronskianW A (linearBesselArg D₀ α r L x_r)
              (linearBesselArg D₀ α r L L) -
            s * besselWronskianW A (linearBesselArg D₀ α r L x_r)
              (linearBesselArg D₀ α r L 0)) =
          s * (r * (besselWronskianW A (linearBesselArg D₀ α r L x_r)
              (linearBesselArg D₀ α r L L) -
            besselWronskianW A (linearBesselArg D₀ α r L x_r)
              (linearBesselArg D₀ α r L 0))) by ring,
      mul_div_mul_left _ _ (rpow_pos_of_pos hz0 _).ne']
  have hgt : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne'
  have hlt : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ (hx : _ < 0) ↦ hx.ne
  have hpos_lim := h_one_sided (𝓝[>] 0) 1 hgt (Or.inl rfl) fun u v ↦ by
    simpa [one_mul] using (tendsto_linearBesselArg_sub_signed (x := v) (y := u) hD₀ hr).1
  have hneg_lim := h_one_sided (𝓝[<] 0) (-1) hlt (Or.inr rfl) fun u v ↦ by
    simpa [neg_one_mul] using (tendsto_linearBesselArg_sub_signed (x := v) (y := u) hD₀ hr).2
  have hunion : ({0}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 :=
    Set.ext fun _ ↦ ⟨fun hx ↦ lt_or_gt_of_ne hx,
      fun hx ↦ hx.elim (fun h ↦ h.ne) (fun h ↦ h.ne')⟩
  have hsup : 𝓝[≠] (0 : ℝ) = 𝓝[<] 0 ⊔ 𝓝[>] 0 := by rw [hunion, nhdsWithin_union]
  rw [hsup, tendsto_sup]
  exact ⟨hneg_lim, hpos_lim⟩

end

end Papers.arxiv_2408_04726
