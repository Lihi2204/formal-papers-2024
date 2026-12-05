module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Openness of the frame set
   on the hyperbolas", arXiv:2404.00585v1, https://arxiv.org/abs/2404.00585v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.Basic

import PaperLib.Analysis.Gabor.MatrixLowerBound
import PaperLib.Analysis.Gabor.RonShen
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Fourier–Ron–Shen Bidiagonal Reduction for the Two-Pole Rational Window

Fourier transform computation and Ron–Shen pre-Gramian second-order shift reduction for the
two-pole rational window `g(x) = 1 / (x + i) + 1 / (x + i + 1)` (`main.tex:238-241`) from
Aleksei Kulikov, *Openness of the frame set on the hyperbolas* (`arXiv:2404.00585v1`).

By Fourier duality (`Gabor.isGaborFrame_fourier_iff`), `(α, β) ∈ ℱ_g` is equivalent to the Gabor
frame property of the one-sided exponentially decaying window
`H₋(ξ) = (1 + e^{-2πiξ}) e^{2πξ} 1_{(-∞, 0)}(ξ)` at lattice `(β, α)`. Applying the invertible
second-order difference operator `(I - q₁ S)(I - q₂ S)` on `ℓ²(ℤ)` (`q₁ = e^{-2π/α}`,
`q₂ = q₁ e^{-2πi/α}`) reduces every row of the Ron–Shen pre-Gramian to at most two adjacent
entries `(twoPoleColIndex α β ξ j, twoPoleColIndex α β ξ j + 1)`.

## Main declarations

- `Papers.arxiv_2404_00585.twoPoleWindow`: the two-pole window
  `g(x) = 1 / (x + i) + 1 / (x + i + 1)` (`main.tex:238`).
- `Papers.arxiv_2404_00585.twoPoleColIndex`, `Papers.arxiv_2404_00585.twoPoleTau`,
  `Papers.arxiv_2404_00585.twoPoleCoeffA`, `Papers.arxiv_2404_00585.twoPoleCoeffB`: row
  support threshold, normalized offset `τ_j ∈ (0, 1/α]`, and bidiagonal row coefficients after
  second-order shift cancellation.
- `Papers.arxiv_2404_00585.not_mem_gaborFrameSet_twoPoleWindow_of_nat_beta`: integer frequency
  obstruction `β ∈ ℕ → (α, β) ∉ ℱ_g` (`main.tex:240`).
- `Papers.arxiv_2404_00585.mem_gaborFrameSet_twoPoleWindow_of_bidiag_lowerBound`: sufficient
  bidiagonal `ℓ²(ℤ)` coercivity criterion for `(α, β) ∈ ℱ_g`.
- `Papers.arxiv_2404_00585.not_mem_gaborFrameSet_twoPoleWindow_of_inv_alpha_nat_small` and
  `Papers.arxiv_2404_00585.not_mem_gaborFrameSet_twoPoleWindow_of_bidiag_small`: necessary
  fibered Parseval obstructions for `1 / α ∈ ℕ` and finite bidiagonal chains.

## Source correspondence

From `main.tex`:
- Two-pole window definition (`main.tex:238`): `twoPoleWindow`.
- Theorem 1.4 Fourier and Ron–Shen reduction (`main.tex:239-241`):
  `not_mem_gaborFrameSet_twoPoleWindow_of_nat_beta`,
  `mem_gaborFrameSet_twoPoleWindow_of_bidiag_lowerBound`,
  `not_mem_gaborFrameSet_twoPoleWindow_of_inv_alpha_nat_small`,
  `not_mem_gaborFrameSet_twoPoleWindow_of_bidiag_small`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2404_00585

/-! ### Two-Pole Window and Bidiagonal Reduction Data -/

/-- The two-pole rational window `g(x) = 1 / (x + i) + 1 / (x + i + 1)` (`main.tex:238`). -/
def twoPoleWindow (x : ℝ) : ℂ :=
  1 / ((x : ℂ) + Complex.I) + 1 / ((x : ℂ) + Complex.I + 1)

/-- Definitional equation for `twoPoleWindow`. -/
theorem twoPoleWindow_def (x : ℝ) :
    twoPoleWindow x = 1 / ((x : ℂ) + Complex.I) + 1 / ((x : ℂ) + Complex.I + 1) := by
  rfl

/-- Evaluation formula for `twoPoleWindow`. -/
@[simp, grind =]
theorem twoPoleWindow_apply (x : ℝ) :
    twoPoleWindow x = 1 / ((x : ℂ) + Complex.I) + 1 / ((x : ℂ) + Complex.I + 1) := by
  rfl

/-- First active column index `k₀(j) = ⌊α β j - ξ⌋ + 1` in row `j` of the Ron–Shen pre-Gramian. -/
def twoPoleColIndex (α β ξ : ℝ) (j : ℤ) : ℤ :=
  ⌊α * β * (j : ℝ) - ξ⌋ + 1

/-- Definitional equation for `twoPoleColIndex`. -/
theorem twoPoleColIndex_def (α β ξ : ℝ) (j : ℤ) :
    twoPoleColIndex α β ξ j = ⌊α * β * (j : ℝ) - ξ⌋ + 1 := by
  rfl

/-- Evaluation formula for `twoPoleColIndex`. -/
@[simp, grind =]
theorem twoPoleColIndex_apply (α β ξ : ℝ) (j : ℤ) :
    twoPoleColIndex α β ξ j = ⌊α * β * (j : ℝ) - ξ⌋ + 1 := by
  rfl

/-- Normalized positive offset `τ_j(ξ) = (ξ + k₀(j) - α β j) / α ∈ (0, 1 / α]`. -/
def twoPoleTau (α β ξ : ℝ) (j : ℤ) : ℝ :=
  (ξ + (twoPoleColIndex α β ξ j : ℝ) - α * β * (j : ℝ)) / α

/-- Definitional equation for `twoPoleTau`. -/
theorem twoPoleTau_def (α β ξ : ℝ) (j : ℤ) :
    twoPoleTau α β ξ j = (ξ + (twoPoleColIndex α β ξ j : ℝ) - α * β * (j : ℝ)) / α := by
  rfl

/-- Leading bidiagonal row coefficient `a(τ) = 1 + exp(-2π i τ)`. -/
def twoPoleCoeffA (τ : ℝ) : ℂ :=
  1 + Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ)))

/-- Definitional equation for `twoPoleCoeffA`. -/
theorem twoPoleCoeffA_def (τ : ℝ) :
    twoPoleCoeffA τ = 1 + Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ))) := by
  rfl

/-- Subleading bidiagonal row coefficient
`b(α, τ) = -exp(-2π / α) * (exp(-2π i / α) + exp(-2π i τ))`. -/
def twoPoleCoeffB (α τ : ℝ) : ℂ :=
  -(Real.exp (-2 * Real.pi / α) : ℂ) *
    (Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ))) +
      Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ))))

/-- Definitional equation for `twoPoleCoeffB`. -/
theorem twoPoleCoeffB_def (α τ : ℝ) :
    twoPoleCoeffB α τ =
      -(Real.exp (-2 * Real.pi / α) : ℂ) *
        (Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ))) +
          Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ)))) := by
  rfl

/-- For `α > 0`, `twoPoleTau α β ξ j` lies in `(0, 1 / α]`. -/
theorem twoPoleTau_mem_Ioc {α : ℝ} (hα : 0 < α) (β ξ : ℝ) (j : ℤ) :
    twoPoleTau α β ξ j ∈ Ioc (0 : ℝ) (1 / α) := by
  rw [mem_Ioc, twoPoleTau_def, div_pos_iff_of_pos_right hα, div_le_div_iff_of_pos_right hα]
  have h1 := Int.lt_floor_add_one (α * β * (j : ℝ) - ξ)
  have h2 := Int.floor_le (α * β * (j : ℝ) - ξ)
  rw [twoPoleColIndex_def, Int.cast_add, Int.cast_one]
  exact ⟨by linarith, by linarith⟩

/-! ### Dual One-Sided Exponential Windows and Fourier Transform -/

private def expMinusBase (y : ℝ) : ℂ :=
  Set.indicator (Iio (0 : ℝ)) (fun t : ℝ ↦ (Real.exp (2 * Real.pi * t) : ℂ)) y

private def twoPoleDualMinus (y : ℝ) : ℂ :=
  Set.indicator (Iio (0 : ℝ))
    (fun t : ℝ ↦ (1 + Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ)))) *
      (Real.exp (2 * Real.pi * t) : ℂ)) y

private def twoPoleDualPlus (y : ℝ) : ℂ :=
  Set.indicator (Ioi (0 : ℝ))
    (fun t : ℝ ↦ (1 + Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ)))) *
      (Real.exp (-2 * Real.pi * t) : ℂ)) y

private lemma norm_exp_neg_two_pi_I_mul_real (r : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * (r : ℂ)))‖ = 1 := by
  rw [show -(2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)) =
    ((-2 * Real.pi * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_one_add_exp_le_two (r : ℝ) :
    ‖(1 : ℂ) + Complex.exp (-(2 * Real.pi * Complex.I * (r : ℂ)))‖ ≤ 2 := by
  calc ‖(1 : ℂ) + Complex.exp (-(2 * Real.pi * Complex.I * (r : ℂ)))‖
      ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(2 * Real.pi * Complex.I * (r : ℂ)))‖ := norm_add_le _ _
    _ = 2 := by rw [norm_one, norm_exp_neg_two_pi_I_mul_real]; norm_num

private lemma norm_exp_ofReal_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg x), sq_abs, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
    Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, sub_zero]
  have htrig : (Real.cos x - 1) * (Real.cos x - 1) + Real.sin x * Real.sin x =
      4 * Real.sin (x / 2) ^ 2 := by
    have h2c := Real.cos_two_mul (x / 2)
    have h2s := Real.sin_two_mul (x / 2)
    have hcs := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h2c h2s
    have hs2 : Real.sin x * Real.sin x = 4 * Real.sin (x / 2) ^ 2 * Real.cos (x / 2) ^ 2 := by
      rw [h2s]; ring
    have hc2 : Real.cos (x / 2) ^ 2 = 1 - Real.sin (x / 2) ^ 2 := by linarith [hcs]
    rw [h2c, hs2, hc2]
    ring
  rw [htrig]
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x / 2)) 2
  linarith

private lemma lp2_norm_sq_eq_integral (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ y : ℝ, ‖(f : ℝ → ℂ) y‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have h := (RCLike.reCLM (K := ℂ)).integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f f)
  simp only [RCLike.reCLM_apply] at h
  rw [← h]
  exact integral_congr_ae (.of_forall fun y ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) ((f : ℝ → ℂ) y)).symm)

private lemma memWienerShiftSpace_expMinusBase : Gabor.MemWienerShiftSpace expMinusBase := by
  have hmeas : AEStronglyMeasurable expMinusBase volume :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable).indicator measurableSet_Iio
  let r : ℝ := Real.exp (-2 * Real.pi)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  let w : ℤ → ℝ := fun k ↦ if k < 0 then r ^ (-k - 1).toNat else 0
  have hw0 : ∀ k : ℤ, 0 ≤ w k := fun k ↦ by
    dsimp only [w]; split_ifs <;> positivity
  have hw_neg : Summable (fun n : ℕ ↦ w (-((n : ℤ) + 1))) := by
    refine (summable_geometric_of_lt_one hr0 hr1).congr fun n ↦ ?_
    have hlt : -((n : ℤ) + 1) < 0 := by omega
    have hnat : (- -((n : ℤ) + 1) - 1).toNat = n := by omega
    simp only [w, hlt, ↓reduceIte, hnat]
  have hw_pos : Summable (fun n : ℕ ↦ w ((n : ℤ) + 1)) := by
    refine summable_zero.congr fun n ↦ ?_
    have hnot : ¬ ((n : ℤ) + 1 < 0) := by omega
    simp [w, hnot]
  have hwsum : Summable w := Summable.of_add_one_of_neg_add_one hw_pos hw_neg
  refine Gabor.memWienerShiftSpace_iff.mpr ⟨hmeas, w, hw0, hwsum, fun k x hx ↦ ?_⟩
  dsimp only [expMinusBase, w]
  by_cases hk : k < 0
  · simp only [hk, ↓reduceIte]
    by_cases hneg : x + (k : ℝ) < 0
    · rw [Set.indicator_of_mem hneg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hknat : ((-k - 1).toNat : ℝ) = -(k : ℝ) - 1 := by
        have h1 : 0 ≤ -k - 1 := by omega
        exact_mod_cast Int.toNat_of_nonneg h1
      rw [← Real.exp_nat_mul, hknat]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hx.2])
    · rw [Set.indicator_of_notMem hneg, norm_zero]
      positivity
  · simp only [hk, ↓reduceIte]
    have hnot : x + (k : ℝ) ∉ Iio (0 : ℝ) := by
      rw [mem_Iio, not_lt]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 0 ≤ k)
      linarith [hx.1]
    rw [Set.indicator_of_notMem hnot, norm_zero]

private lemma memWienerShiftSpace_twoPoleDualMinus :
    Gabor.MemWienerShiftSpace twoPoleDualMinus := by
  obtain ⟨_, w, hw0, hwsum, hbound⟩ :=
    Gabor.memWienerShiftSpace_iff.mp memWienerShiftSpace_expMinusBase
  have hmeas : AEStronglyMeasurable twoPoleDualMinus volume :=
    (((by fun_prop : Continuous fun t : ℝ ↦
      (1 + Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ)))) *
        (Real.exp (2 * Real.pi * t) : ℂ))).aestronglyMeasurable).indicator measurableSet_Iio
  refine Gabor.memWienerShiftSpace_iff.mpr
    ⟨hmeas, fun k ↦ 2 * w k, fun k ↦ mul_nonneg zero_le_two (hw0 k), hwsum.mul_left 2,
      fun k x hx ↦ ?_⟩
  have hb := hbound k x hx
  dsimp only [twoPoleDualMinus, expMinusBase] at hb ⊢
  by_cases hlt : x + (k : ℝ) < 0
  · rw [Set.indicator_of_mem hlt] at hb ⊢
    rw [norm_mul]
    exact mul_le_mul (norm_one_add_exp_le_two _) hb (norm_nonneg _) zero_le_two
  · rw [Set.indicator_of_notMem hlt, norm_zero]
    exact mul_nonneg zero_le_two (hw0 k)

private lemma star_twoPoleDualMinus_eq_twoPoleDualPlus_neg (y : ℝ) :
    star (twoPoleDualMinus y) = twoPoleDualPlus (-y) := by
  dsimp only [twoPoleDualMinus, twoPoleDualPlus]
  by_cases hy : y < 0
  · have hny : 0 < -y := neg_pos.mpr hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hny]
    simp only [Complex.star_def, map_mul, map_add, map_one, ← Complex.exp_conj,
      Complex.conj_ofReal, map_neg, Complex.conj_I, map_ofNat]
    congr 1
    · congr 2
      push_cast
      ring
    · congr 2
      ring
  · have hny : ¬ (0 < -y) := fun h ↦ hy (neg_pos.mp h)
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hny, star_zero]

private lemma fourier_twoPoleDualMinus (x : ℝ) :
    𝓕 twoPoleDualMinus x = (Complex.I / (2 * Real.pi)) * twoPoleWindow x := by
  rw [Real.fourier_eq']
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  let a₁ : ℂ := (2 * Real.pi : ℂ) - 2 * Real.pi * Complex.I * (x : ℂ)
  let a₂ : ℂ := (2 * Real.pi : ℂ) - 2 * Real.pi * Complex.I * ((x : ℂ) + 1)
  have ha₁_re : 0 < a₁.re := by
    dsimp only [a₁]
    simpa using mul_pos two_pos Real.pi_pos
  have ha₂_re : 0 < a₂.re := by
    dsimp only [a₂]
    simpa using mul_pos two_pos Real.pi_pos
  have hind : (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * (x * t)) * Complex.I) *
      twoPoleDualMinus t) =
      Set.indicator (Iio (0 : ℝ)) (fun t : ℝ ↦ Complex.exp (a₁ * (t : ℂ)) +
        Complex.exp (a₂ * (t : ℂ))) := by
    funext t
    dsimp only [twoPoleDualMinus]
    by_cases ht : t < 0
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Complex.ofReal_exp, add_mul, one_mul,
        mul_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · congr 1; dsimp only [a₁]; push_cast; ring
      · congr 1; dsimp only [a₂]; push_cast; ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, mul_zero]
  rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_congr_set Iio_ae_eq_Iic,
    integral_add (integrableOn_exp_mul_complex_Iic ha₁_re 0)
      (integrableOn_exp_mul_complex_Iic ha₂_re 0),
    integral_exp_mul_complex_Iic ha₁_re 0, integral_exp_mul_complex_Iic ha₂_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hx1 : (x : ℂ) + Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hx2 : (x : ℂ) + Complex.I + 1 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h1 : 1 / a₁ = (Complex.I / (2 * Real.pi)) * (1 / ((x : ℂ) + Complex.I)) := by
    have ha₁_eq : a₁ = (-2 * (Real.pi : ℂ) * Complex.I) * ((x : ℂ) + Complex.I) := by
      dsimp only [a₁]; ring_nf; simp [Complex.I_sq]; ring
    rw [ha₁_eq]
    field_simp [hpi, Complex.I_ne_zero, hx1]
    ring_nf
    simp [Complex.I_sq]
  have h2 : 1 / a₂ = (Complex.I / (2 * Real.pi)) * (1 / ((x : ℂ) + Complex.I + 1)) := by
    have ha₂_eq : a₂ = (-2 * (Real.pi : ℂ) * Complex.I) * ((x : ℂ) + Complex.I + 1) := by
      dsimp only [a₂]; ring_nf; simp [Complex.I_sq]; ring
    rw [ha₂_eq]
    field_simp [hpi, Complex.I_ne_zero, hx2]
    ring_nf
    simp [Complex.I_sq]
  rw [h1, h2, ← mul_add, twoPoleWindow_def]

private def ronShenWindow (α : ℝ) (t : ℝ) : ℂ :=
  twoPoleDualPlus (-t / α)

private lemma ronShenWindow_eq_star_div (α t : ℝ) :
    ronShenWindow α t = star (twoPoleDualMinus (t / α)) := by
  rw [ronShenWindow, star_twoPoleDualMinus_eq_twoPoleDualPlus_neg, neg_div]

private lemma memWienerShiftSpace_ronShenWindow {α : ℝ} (hα : 0 < α) :
    Gabor.MemWienerShiftSpace (ronShenWindow α) := by
  have h := (memWienerShiftSpace_twoPoleDualMinus.comp_div hα.ne').comp_star
  rwa [show (fun t : ℝ ↦ star (twoPoleDualMinus (t / α))) = ronShenWindow α from
    funext fun t ↦ (ronShenWindow_eq_star_div α t).symm] at h

private lemma isGaborFrame_twoPoleWindow_iff_dualMinus {α β : ℝ} :
    Gabor.IsGaborFrame twoPoleWindow α β ↔ Gabor.IsGaborFrame twoPoleDualMinus β α := by
  have hc : (Complex.I / (2 * (Real.pi : ℂ))) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [Gabor.isGaborFrame_fourier_iff memWienerShiftSpace_twoPoleDualMinus.integrable
    memWienerShiftSpace_twoPoleDualMinus.memLp_two β α,
    show 𝓕 twoPoleDualMinus = fun x ↦ (Complex.I / (2 * Real.pi)) * twoPoleWindow x from
      funext fourier_twoPoleDualMinus,
    Gabor.isGaborFrame_const_mul_iff hc]

private lemma isGaborFrame_twoPoleWindow_iff_ronShenWindow {α β : ℝ} (hα : 0 < α) :
    Gabor.IsGaborFrame twoPoleWindow α β ↔ Gabor.IsGaborFrame (ronShenWindow α) (α * β) 1 := by
  rw [isGaborFrame_twoPoleWindow_iff_dualMinus, Gabor.isGaborFrame_comp_div_iff hα,
    mul_comm β α, ← Gabor.isGaborFrame_star_iff]
  exact Iff.of_eq (congrArg (fun f ↦ Gabor.IsGaborFrame f (α * β) 1)
    (funext fun t ↦ (ronShenWindow_eq_star_div α t).symm))

/-! ### Case 1 Obstruction: Integer Frequency `β ∈ ℕ` (`main.tex:240`) -/

/-- When `β = k` for a positive integer `k ≥ 1`, `(α, β)` does not belong to the Gabor frame set
of `twoPoleWindow` (`main.tex:240`). -/
theorem not_mem_gaborFrameSet_twoPoleWindow_of_nat_beta {α β : ℝ} (k : ℕ) (hk : 1 ≤ k)
    (hβ : β = (k : ℝ)) :
    (α, β) ∉ Gabor.gaborFrameSet twoPoleWindow := by
  intro hmem
  obtain ⟨hα, _, hframe⟩ := Gabor.mem_gaborFrameSet_iff.mp hmem
  have hβ0 : 0 < β := by rw [hβ]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hdual := isGaborFrame_twoPoleWindow_iff_dualMinus.mp hframe
  obtain ⟨hd_lp, hframe_lp⟩ := Gabor.isGaborFrame_iff.mp hdual
  obtain ⟨A, _, hframe_d⟩ := Gabor.isGaborFrameLp_iff.mp hframe_lp
  obtain ⟨hA0, _, hframe_prop⟩ := InnerProductSpace.isHilbertFrame_iff.mp hframe_d
  obtain ⟨B₀, hBessel⟩ :=
    memWienerShiftSpace_expMinusBase.isBesselFamily_gaborSystemLp hβ0 hα
  have hB₀_nn : 0 ≤ B₀ := hBessel.nonneg
  let B₁ : ℝ := B₀ + 1
  have hB₁_pos : 0 < B₁ := by dsimp only [B₁]; linarith
  let ε : ℝ := min (1 / 4) (Real.sqrt (A / (2 * B₁)) / (2 * Real.pi))
  have hε_pos : 0 < ε := by
    refine lt_min (by norm_num) ?_
    exact div_pos (Real.sqrt_pos.mpr (div_pos hA0 (by positivity)))
      (mul_pos two_pos Real.pi_pos)
  have hε_lt : ε ≤ 1 / 4 := min_le_left _ _
  let Iε : Set ℝ := Ioo (-(1 / 2 : ℝ) - ε) (-(1 / 2 : ℝ) + ε)
  have hIε_fin : volume Iε ≠ ⊤ := by simp [Iε, Real.volume_Ioo]
  have hf_lp : MemLp (Set.indicator Iε (fun _ : ℝ ↦ (1 : ℂ))) 2 volume :=
    memLp_indicator_const (μ := volume) 2 measurableSet_Ioo.nullMeasurableSet (1 : ℂ)
      (Or.inr hIε_fin)
  let f : Lp ℂ 2 (volume : Measure ℝ) := hf_lp.toLp (Set.indicator Iε (fun _ : ℝ ↦ (1 : ℂ)))
  let mult : ℝ → ℂ := fun y ↦ 1 + Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))
  have hmult_bound : ∀ y ∈ Iε, ‖mult y‖ ≤ 2 * Real.pi * ε := by
    intro y hy
    have hexp_half : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    have hrew : mult y = Complex.exp (-(Real.pi * Complex.I)) *
        (Complex.exp (2 * Real.pi * Complex.I * ((y + 1 / 2 : ℝ) : ℂ)) - 1) := by
      dsimp only [mult]
      rw [mul_sub, mul_one, ← Complex.exp_add, hexp_half]
      have harg : -(Real.pi * Complex.I) + 2 * (Real.pi : ℂ) * Complex.I * ((y + 1 / 2 : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (y : ℂ) := by
        push_cast; ring
      rw [harg]
      ring
    rw [hrew, norm_mul, show -(Real.pi * Complex.I) = ((-Real.pi : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hnorm := norm_exp_ofReal_mul_I_sub_one_le (2 * Real.pi * (y + 1 / 2))
    have harg2 : ((2 * Real.pi * (y + 1 / 2) : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * ((y + 1 / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [← harg2]
    refine hnorm.trans ?_
    rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
    have habs : |y + 1 / 2| ≤ ε := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact mul_le_mul_of_nonneg_left habs (mul_pos two_pos Real.pi_pos).le
  have hgf_lp : MemLp (Set.indicator Iε mult) 2 volume := by
    refine hf_lp.norm.const_mul (2 * Real.pi * ε) |>.mono'
      (((by fun_prop : Continuous mult).aestronglyMeasurable).indicator measurableSet_Ioo)
      (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Iε
    · simp only [hy, Set.indicator_of_mem, norm_one, mul_one]
      exact hmult_bound y hy
    · simp [hy]
  let gf : Lp ℂ 2 (volume : Measure ℝ) := hgf_lp.toLp (Set.indicator Iε mult)
  have hf_norm_sq : ‖f‖ ^ 2 = 2 * ε := by
    rw [lp2_norm_sq_eq_integral f]
    have hae : (fun y : ℝ ↦ ‖(f : ℝ → ℂ) y‖ ^ 2) =ᵐ[volume]
        Set.indicator Iε (fun _ : ℝ ↦ (1 : ℝ)) := by
      filter_upwards [hf_lp.coeFn_toLp] with y hy
      rw [hy]; by_cases h1 : y ∈ Iε <;> simp [h1]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo, setIntegral_const,
      smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      show -(1 / 2 : ℝ) + ε - (-(1 / 2 : ℝ) - ε) = 2 * ε by ring,
      ENNReal.toReal_ofReal (by positivity)]
  have hgf_norm_sq : ‖gf‖ ^ 2 ≤ (2 * Real.pi * ε) ^ 2 * ‖f‖ ^ 2 := by
    rw [lp2_norm_sq_eq_integral gf, hf_norm_sq]
    have hae : ∀ᵐ y ∂volume, ‖(gf : ℝ → ℂ) y‖ ^ 2 ≤
        Set.indicator Iε (fun _ : ℝ ↦ (2 * Real.pi * ε) ^ 2) y := by
      filter_upwards [hgf_lp.coeFn_toLp] with y hy
      rw [hy]
      by_cases h2 : y ∈ Iε
      · simp only [h2, Set.indicator_of_mem]
        exact pow_le_pow_left₀ (norm_nonneg _) (hmult_bound y h2) 2
      · simp [h2]
    refine (integral_mono_ae (Lp.memLp gf).norm.integrable_sq
      ((integrableOn_const hIε_fin).integrable_indicator measurableSet_Ioo) hae).trans ?_
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioo,
      show -(1 / 2 : ℝ) + ε - (-(1 / 2 : ℝ) - ε) = 2 * ε by ring,
      ENNReal.toReal_ofReal (by positivity), mul_comm]
  have hper2 : ∀ (y : ℝ) (n : ℤ),
      1 + Complex.exp (2 * Real.pi * Complex.I * ((y - β * (n : ℝ) : ℝ) : ℂ)) =
        mult y := fun y n ↦ by
    rw [hβ]; dsimp only [mult]; congr 1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((y - (k : ℝ) * (n : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * (y : ℂ) +
          (-(k : ℤ) * n : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hinner_eq : ∀ nm : ℤ × ℤ,
      ⟪Gabor.gaborSystemLp (hd_lp.toLp twoPoleDualMinus) β α nm, f⟫_ℂ =
        ⟪Gabor.gaborSystemLp (memWienerShiftSpace_expMinusBase.memLp_two.toLp expMinusBase)
          β α nm, gf⟫_ℂ := fun ⟨n, m⟩ ↦ by
    rw [Gabor.gaborSystemLp_apply, Gabor.gaborSystemLp_apply, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Gabor.coeFn_timeFreqShiftLp_toLp (β * (n : ℝ)) (α * (m : ℝ)) hd_lp,
      Gabor.coeFn_timeFreqShiftLp_toLp (β * (n : ℝ)) (α * (m : ℝ))
        memWienerShiftSpace_expMinusBase.memLp_two,
      hf_lp.coeFn_toLp, hgf_lp.coeFn_toLp] with y h1 h2 h3 h4
    rw [RCLike.inner_apply, RCLike.inner_apply, h1, h2, h3, h4]
    simp only [Gabor.timeFreqShiftFun_apply, twoPoleDualMinus, expMinusBase]
    by_cases hyI : y ∈ Iε
    · simp only [hyI, Set.indicator_of_mem]
      by_cases hylt : y - β * (n : ℝ) < 0
      · simp only [mem_Iio.mpr hylt, Set.indicator_of_mem]
        simp only [map_mul, map_add, map_one, ← Complex.exp_conj, map_neg,
          Complex.conj_ofReal, Complex.conj_I, map_ofNat]
        have hp := hper2 y n
        have harg : 2 * (Real.pi : ℂ) * -Complex.I * ((y - β * (n : ℝ) : ℝ) : ℂ) =
            -(2 * Real.pi * Complex.I * ((y - β * (n : ℝ) : ℝ) : ℂ)) := by ring
        rw [harg, neg_neg, show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(y - β * ↑n) =
          2 * Real.pi * Complex.I * ((y - β * (n : ℝ) : ℝ) : ℂ) by rfl, hp]
        ring
      · rw [Set.indicator_of_notMem hylt, Set.indicator_of_notMem hylt]
        simp
    · simp [hyI]
  have hlo := (hframe_prop f).2.1
  simp_rw [hinner_eq] at hlo
  have hhi := (hBessel.tsum_le gf).trans
    (mul_le_mul_of_nonneg_left hgf_norm_sq hB₀_nn)
  have hε_bound : (2 * Real.pi * ε) ^ 2 ≤ A / (2 * B₁) := by
    have hle : 2 * Real.pi * ε ≤ Real.sqrt (A / (2 * B₁)) := by
      have hmin : ε ≤ Real.sqrt (A / (2 * B₁)) / (2 * Real.pi) := min_le_right _ _
      rwa [le_div_iff₀ (mul_pos two_pos Real.pi_pos), mul_comm] at hmin
    calc (2 * Real.pi * ε) ^ 2 ≤ (Real.sqrt (A / (2 * B₁))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle 2
      _ = A / (2 * B₁) := Real.sq_sqrt (div_nonneg hA0.le (by positivity))
  have hB₀_le : B₀ * (2 * Real.pi * ε) ^ 2 ≤ A / 2 := by
    calc B₀ * (2 * Real.pi * ε) ^ 2 ≤ B₁ * (A / (2 * B₁)) :=
          mul_le_mul (by dsimp only [B₁]; linarith) hε_bound (sq_nonneg _) hB₁_pos.le
      _ = A / 2 := by field_simp [hB₁_pos.ne']
  have hfn_pos : 0 < ‖f‖ ^ 2 := by rw [hf_norm_sq]; positivity
  nlinarith

/-! ### Algebraic Second-Order Shift Identity on Each Row -/

private def rowKernel (α β ξ : ℝ) (j k : ℤ) : ℂ :=
  twoPoleDualPlus ((ξ + (k : ℝ) - α * β * (j : ℝ)) / α)

private lemma rowKernel_eq_zero_of_lt {α : ℝ} (hα : 0 < α) {β ξ : ℝ} {j k : ℤ}
    (hk : k < twoPoleColIndex α β ξ j) :
    rowKernel α β ξ j k = 0 := by
  rw [rowKernel, twoPoleDualPlus, Set.indicator_of_notMem]
  rw [mem_Ioi, not_lt]
  refine div_nonpos_of_nonpos_of_nonneg ?_ hα.le
  rw [twoPoleColIndex_def] at hk
  have hle : k ≤ ⌊α * β * (j : ℝ) - ξ⌋ := by omega
  have hleR : (k : ℝ) ≤ α * β * (j : ℝ) - ξ :=
    (Int.cast_le.mpr hle).trans (Int.floor_le _)
  linarith

private lemma rowKernel_eq_of_ge {α : ℝ} (hα : 0 < α) {β ξ : ℝ} (j : ℤ) {k : ℤ}
    (hk : twoPoleColIndex α β ξ j ≤ k) :
    let q₁ : ℂ := (Real.exp (-2 * Real.pi / α) : ℂ)
    let q₂ : ℂ := q₁ * Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ)))
    let τ : ℝ := twoPoleTau α β ξ j
    rowKernel α β ξ j k =
      (Real.exp (-2 * Real.pi * τ) : ℂ) *
        (q₁ ^ (k - twoPoleColIndex α β ξ j).toNat +
          Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ))) *
            q₂ ^ (k - twoPoleColIndex α β ξ j).toNat) := by
  intro q₁ q₂ τ
  have hpos : 0 < (ξ + (k : ℝ) - α * β * (j : ℝ)) / α := by
    rw [div_pos_iff_of_pos_right hα]
    rw [twoPoleColIndex_def] at hk
    have hgt : α * β * (j : ℝ) - ξ < (⌊α * β * (j : ℝ) - ξ⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hkR : (⌊α * β * (j : ℝ) - ξ⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [rowKernel, twoPoleDualPlus, Set.indicator_of_mem (mem_Ioi.mpr hpos)]
  let r : ℕ := (k - twoPoleColIndex α β ξ j).toNat
  have hr : (r : ℝ) = (k : ℝ) - (twoPoleColIndex α β ξ j : ℝ) := by
    have hnn : 0 ≤ k - twoPoleColIndex α β ξ j := sub_nonneg.mpr hk
    exact_mod_cast Int.toNat_of_nonneg hnn
  have harg : (ξ + (k : ℝ) - α * β * (j : ℝ)) / α = τ + (r : ℝ) * (1 / α) := by
    dsimp only [τ, twoPoleTau]
    rw [hr]
    field_simp [hα.ne']
    ring
  rw [harg]
  have h1 : (Real.exp (-2 * Real.pi * (τ + (r : ℝ) * (1 / α))) : ℂ) =
      Complex.exp ((-2 * Real.pi * τ : ℝ)) *
        Complex.exp ((r : ℂ) * ((-2 * Real.pi / α : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : Complex.exp (-(2 * Real.pi * Complex.I * ((τ + (r : ℝ) * (1 / α) : ℝ) : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ))) *
        Complex.exp ((r : ℂ) * (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ)))) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hq1_r : q₁ ^ r = Complex.exp ((r : ℂ) * ((-2 * Real.pi / α : ℝ) : ℂ)) := by
    dsimp only [q₁]; rw [Complex.ofReal_exp, ← Complex.exp_nat_mul]
  have hq2_r : q₂ ^ r = q₁ ^ r *
      Complex.exp ((r : ℂ) * (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ)))) := by
    dsimp only [q₂]; rw [mul_pow, ← Complex.exp_nat_mul]
  rw [h1, h2, hq2_r, hq1_r, ← Complex.ofReal_exp]
  change _ = (Real.exp (-2 * Real.pi * τ) : ℂ) *
    (Complex.exp ((r : ℂ) * ((-2 * Real.pi / α : ℝ) : ℂ)) +
      Complex.exp (-(2 * Real.pi * Complex.I * (τ : ℂ))) *
        (Complex.exp ((r : ℂ) * ((-2 * Real.pi / α : ℝ) : ℂ)) *
          Complex.exp ((r : ℂ) * (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ))))))
  ring

private lemma summable_rowKernel_norm {α : ℝ} (hα : 0 < α) (β ξ : ℝ) (j : ℤ) :
    Summable (fun k : ℤ ↦ ‖rowKernel α β ξ j k‖) := by
  let k₀ : ℤ := twoPoleColIndex α β ξ j
  let q : ℝ := Real.exp (-2 * Real.pi / α)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hα)
  rw [← (Equiv.addRight k₀).summable_iff]
  have hpos : Summable (fun n : ℕ ↦ ‖rowKernel α β ξ j (((n : ℤ) + 1) + k₀)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one hq0 hq1).comp_injective Nat.succ_injective |>.mul_left 2)
    have hge : k₀ ≤ ((n : ℤ) + 1) + k₀ := by omega
    rw [rowKernel_eq_of_ge hα j hge]
    have hsub : (((n : ℤ) + 1) + k₀ - k₀).toNat = n + 1 := by omega
    rw [hsub]
    have hτ := (twoPoleTau_mem_Ioc hα β ξ j).1
    have hexp_le : ‖(Real.exp (-2 * Real.pi * twoPoleTau α β ξ j) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hq1_norm : ‖(Real.exp (-2 * Real.pi / α) : ℂ)‖ = q := by
      rw [Complex.norm_real, Real.norm_of_nonneg hq0]
    have hq2_norm : ‖(Real.exp (-2 * Real.pi / α) : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ)))‖ = q := by
      rw [norm_mul, hq1_norm, norm_exp_neg_two_pi_I_mul_real, mul_one]
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hexp_le).trans ?_
    calc _ ≤ ‖(Real.exp (-2 * Real.pi / α) : ℂ) ^ (n + 1)‖ +
          ‖Complex.exp (-(2 * Real.pi * Complex.I * (twoPoleTau α β ξ j : ℂ))) *
            ((Real.exp (-2 * Real.pi / α) : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ)))) ^ (n + 1)‖ :=
          norm_add_le _ _
      _ = 2 * q ^ (n + 1) := by
          rw [norm_mul, norm_pow, norm_pow, hq1_norm, hq2_norm,
            norm_exp_neg_two_pi_I_mul_real, one_mul]
          ring
  have hneg : Summable (fun n : ℕ ↦ ‖rowKernel α β ξ j (-((n : ℤ) + 1) + k₀)‖) := by
    refine summable_zero.congr fun n ↦ ?_
    rw [rowKernel_eq_zero_of_lt hα (by omega : -((n : ℤ) + 1) + k₀ < k₀), norm_zero]
  exact Summable.of_add_one_of_neg_add_one hpos hneg

private lemma summable_rowKernel_mul_of_l2 {α : ℝ} (hα : 0 < α) (β ξ : ℝ) (j : ℤ)
    {v : ℤ → ℂ} (hv : Summable (fun k : ℤ ↦ ‖v k‖ ^ 2)) :
    Summable (fun k : ℤ ↦ rowKernel α β ξ j k * v k) := by
  have hrow := summable_rowKernel_norm hα β ξ j
  have hprod : Summable (fun k : ℤ ↦ ‖rowKernel α β ξ j k‖ * ‖v k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun k ↦ by
        have h1 : ‖v k‖ ≤ 1 + ‖v k‖ ^ 2 := by nlinarith [sq_nonneg (‖v k‖ - 1), norm_nonneg (v k)]
        have hr : ‖rowKernel α β ξ j k‖ ≤ 2 := by
          by_cases hk : k < twoPoleColIndex α β ξ j
          · rw [rowKernel_eq_zero_of_lt hα hk, norm_zero]; norm_num
          · dsimp only [rowKernel, twoPoleDualPlus]
            by_cases hm : 0 < (ξ + (k : ℝ) - α * β * (j : ℝ)) / α
            · rw [Set.indicator_of_mem (mem_Ioi.mpr hm), norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_nonneg _)]
              have hexp : Real.exp (-2 * Real.pi * ((ξ + (k : ℝ) - α * β * (j : ℝ)) / α)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
              exact (mul_le_of_le_one_right (norm_nonneg _) hexp).trans (norm_one_add_exp_le_two _)
            · rw [Set.indicator_of_notMem hm, norm_zero]; norm_num
        nlinarith [norm_nonneg (rowKernel α β ξ j k)])
      (hrow.add (hv.mul_left 2))
  exact Summable.of_norm (by simpa only [norm_mul] using hprod)

private lemma tsum_rowKernel_first_diff {α : ℝ} (hα : 0 < α) (β ξ : ℝ) (j : ℤ)
    {u : ℤ → ℂ} (hu : Summable (fun k : ℤ ↦ ‖u k‖ ^ 2)) :
    let q₁ : ℂ := (Real.exp (-2 * Real.pi / α) : ℂ)
    let q₂ : ℂ := q₁ * Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ)))
    let k₀ : ℤ := twoPoleColIndex α β ξ j
    let τ : ℝ := twoPoleTau α β ξ j
    ∑' k : ℤ, rowKernel α β ξ j k * (u k - q₂ * u (k + 1)) =
      (Real.exp (-2 * Real.pi * τ) : ℂ) * twoPoleCoeffA τ * u k₀ +
        ∑' k : ℤ, (if k₀ + 1 ≤ k then
          (Real.exp (-2 * Real.pi * τ) : ℂ) * (q₁ - q₂) * q₁ ^ (k - 1 - k₀).toNat * u k
        else 0) := by
  intro q₁ q₂ k₀ τ
  have hu_shift : Summable (fun k : ℤ ↦ ‖u (k + 1)‖ ^ 2) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hu
  have hs1 := summable_rowKernel_mul_of_l2 hα β ξ j hu
  have hs2 : Summable (fun k : ℤ ↦ rowKernel α β ξ j k * (q₂ * u (k + 1))) := by
    simpa only [← mul_assoc, mul_comm (rowKernel α β ξ j _) q₂] using
      (summable_rowKernel_mul_of_l2 hα β ξ j hu_shift).mul_left q₂
  have hlhs : (fun k : ℤ ↦ rowKernel α β ξ j k * (u k - q₂ * u (k + 1))) =
      fun k : ℤ ↦ rowKernel α β ξ j k * u k - rowKernel α β ξ j k * (q₂ * u (k + 1)) :=
    funext fun _ ↦ mul_sub _ _ _
  rw [hlhs, hs1.tsum_sub hs2]
  have hs2_reidx : ∑' k : ℤ, rowKernel α β ξ j k * (q₂ * u (k + 1)) =
      ∑' k : ℤ, (q₂ * rowKernel α β ξ j (k - 1)) * u k := by
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.subRight_apply, sub_add_cancel]
    ring
  have hs2' : Summable (fun k : ℤ ↦ (q₂ * rowKernel α β ξ j (k - 1)) * u k) := by
    refine ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hs2).congr fun k ↦ ?_
    simp only [Function.comp_apply, Equiv.subRight_apply, sub_add_cancel]
    ring
  rw [hs2_reidx, ← hs1.tsum_sub hs2']
  simp_rw [← sub_mul]
  have hterm : ∀ k : ℤ, (rowKernel α β ξ j k - q₂ * rowKernel α β ξ j (k - 1)) * u k =
      (if k = k₀ then (Real.exp (-2 * Real.pi * τ) : ℂ) * twoPoleCoeffA τ * u k else 0) +
        (if k₀ + 1 ≤ k then
          (Real.exp (-2 * Real.pi * τ) : ℂ) * (q₁ - q₂) * q₁ ^ (k - 1 - k₀).toNat * u k
        else 0) := fun k ↦ by
    rcases lt_trichotomy k k₀ with hlt | rfl | hgt
    · have h1 : ¬ (k = k₀) := hlt.ne
      have h2 : ¬ (k₀ + 1 ≤ k) := by omega
      simp only [h1, h2, ↓reduceIte, add_zero]
      rw [rowKernel_eq_zero_of_lt hα hlt,
        rowKernel_eq_zero_of_lt hα (by omega : k - 1 < k₀), mul_zero, sub_self, zero_mul]
    · have h2 : ¬ (k₀ + 1 ≤ k₀) := by omega
      simp only [↓reduceIte, h2, add_zero]
      rw [rowKernel_eq_zero_of_lt hα (by omega : k₀ - 1 < k₀), mul_zero, sub_zero,
        rowKernel_eq_of_ge hα j (le_rfl : k₀ ≤ k₀)]
      dsimp only [k₀, τ, q₁, q₂, twoPoleCoeffA]
      simp
    · have h1 : k ≠ k₀ := hgt.ne'
      have h2 : k₀ + 1 ≤ k := by omega
      simp only [h1, h2, ↓reduceIte, zero_add]
      rw [rowKernel_eq_of_ge hα j (by omega : k₀ ≤ k),
        rowKernel_eq_of_ge hα j (by omega : k₀ ≤ k - 1)]
      have hn1 : (k - k₀).toNat = (k - 1 - k₀).toNat + 1 := by omega
      dsimp only [k₀, q₁, q₂, τ] at hn1 ⊢
      rw [hn1, pow_succ, pow_succ]
      ring
  simp_rw [hterm]
  have hs_single : Summable (fun k : ℤ ↦
      if k = k₀ then (Real.exp (-2 * Real.pi * τ) : ℂ) * twoPoleCoeffA τ * u k else 0) :=
    summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ by
      rw [Finset.mem_singleton] at hk; simp [hk]
  have hs_comb := hs1.sub hs2'
  simp_rw [← sub_mul, hterm] at hs_comb
  have hs_tail : Summable (fun k : ℤ ↦
      if k₀ + 1 ≤ k then
        (Real.exp (-2 * Real.pi * τ) : ℂ) * (q₁ - q₂) * q₁ ^ (k - 1 - k₀).toNat * u k
      else 0) := by
    simpa using hs_comb.sub hs_single
  rw [hs_single.tsum_add hs_tail, tsum_eq_single k₀ (fun k hk ↦ ite_eq_right hk),
    ite_eq_left rfl]

private lemma tsum_rowKernel_second_diff {α : ℝ} (hα : 0 < α) (β ξ : ℝ) (j : ℤ)
    {w : ℤ → ℂ} (hw : Summable (fun k : ℤ ↦ ‖w k‖ ^ 2)) :
    let q₁ : ℂ := (Real.exp (-2 * Real.pi / α) : ℂ)
    let q₂ : ℂ := q₁ * Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ)))
    let u : ℤ → ℂ := fun k ↦ w k - q₁ * w (k + 1)
    let k₀ : ℤ := twoPoleColIndex α β ξ j
    let τ : ℝ := twoPoleTau α β ξ j
    Summable (fun k : ℤ ↦ ‖u k‖ ^ 2) ∧
      ∑' k : ℤ, rowKernel α β ξ j k * (u k - q₂ * u (k + 1)) =
        (Real.exp (-2 * Real.pi * τ) : ℂ) *
          (twoPoleCoeffA τ * w k₀ + twoPoleCoeffB α τ * w (k₀ + 1)) := by
  intro q₁ q₂ u k₀ τ
  have hw_shift : Summable (fun k : ℤ ↦ ‖w (k + 1)‖ ^ 2) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hw
  have hu_sum : Summable (fun k : ℤ ↦ ‖u k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      dsimp only [u]
      have htri := norm_sub_le (w k) (q₁ * w (k + 1))
      rw [norm_mul] at htri
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖w k‖ - ‖q₁‖ * ‖w (k + 1)‖)])
      ((hw.mul_left 2).add (hw_shift.mul_left (2 * ‖q₁‖ ^ 2)))
  refine ⟨hu_sum, ?_⟩
  rw [tsum_rowKernel_first_diff hα β ξ j hu_sum]
  let c₀ : ℂ := (Real.exp (-2 * Real.pi * τ) : ℂ) * (q₁ - q₂)
  let g : ℤ → ℂ := fun k ↦ if k₀ + 1 ≤ k then c₀ * q₁ ^ (k - 1 - k₀).toNat else 0
  have hq : Real.exp (-2 * Real.pi / α) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hα)
  have hq1n : ‖q₁‖ = Real.exp (-2 * Real.pi / α) := by
    dsimp only [q₁]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hg_norm : Summable (fun k : ℤ ↦ ‖g k‖) := by
    rw [← (Equiv.addRight (k₀ + 1)).summable_iff]
    have hp : Summable (fun n : ℕ ↦ ‖g (((n : ℤ) + 1) + (k₀ + 1))‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (Real.exp_nonneg _) hq).comp_injective
          Nat.succ_injective |>.mul_left ‖c₀‖)
      have hge : k₀ + 1 ≤ ((n : ℤ) + 1) + (k₀ + 1) := by omega
      have hnat : (((n : ℤ) + 1) + (k₀ + 1) - 1 - k₀).toNat = n + 1 := by omega
      change ‖if k₀ + 1 ≤ ((n : ℤ) + 1) + (k₀ + 1) then
        c₀ * q₁ ^ (((n : ℤ) + 1) + (k₀ + 1) - 1 - k₀).toNat else 0‖ ≤ _
      rw [ite_eq_left hge, hnat, norm_mul, norm_pow, hq1n]
      exact le_rfl
    have hn : Summable (fun n : ℕ ↦ ‖g (-((n : ℤ) + 1) + (k₀ + 1))‖) :=
      summable_zero.congr fun n ↦ by
        have hnot : ¬ (k₀ + 1 ≤ -((n : ℤ) + 1) + (k₀ + 1)) := by omega
        change (0 : ℝ) = ‖if k₀ + 1 ≤ -((n : ℤ) + 1) + (k₀ + 1) then _ else 0‖
        rw [ite_eq_right hnot, norm_zero]
    exact Summable.of_add_one_of_neg_add_one hp hn
  have hg_w : ∀ {v : ℤ → ℂ}, Summable (fun k : ℤ ↦ ‖v k‖ ^ 2) →
      Summable (fun k : ℤ ↦ g k * v k) := fun {v} hv ↦ by
    have hgb : ∀ k : ℤ, ‖g k‖ ≤ ‖c₀‖ := fun k ↦ by
      dsimp only [g]
      split_ifs
      · rw [norm_mul, norm_pow]
        have hq1_le : ‖q₁‖ ≤ 1 := hq1n.trans_le hq.le
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq1_le)
      · rw [norm_zero]; exact norm_nonneg _
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        rw [norm_mul]
        have h1 : ‖v k‖ ≤ 1 + ‖v k‖ ^ 2 := by nlinarith [sq_nonneg (‖v k‖ - 1), norm_nonneg (v k)]
        nlinarith [hgb k, norm_nonneg (g k)])
      (hg_norm.add (hv.mul_left ‖c₀‖))
  have hrew_g : (fun k : ℤ ↦
      if k₀ + 1 ≤ k then
        (Real.exp (-2 * Real.pi * τ) : ℂ) * (q₁ - q₂) * q₁ ^ (k - 1 - k₀).toNat * u k
      else 0) = fun k : ℤ ↦ g k * (w k - q₁ * w (k + 1)) := by
    funext k
    dsimp only [g, c₀, u]
    by_cases hk : k₀ + 1 ≤ k
    · rw [ite_eq_left hk, ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_right hk, zero_mul]
  rw [hrew_g]
  have hs_gw := hg_w hw
  have hs_gw1 : Summable (fun k : ℤ ↦ g k * (q₁ * w (k + 1))) := by
    simpa only [← mul_assoc, mul_comm (g _) q₁] using (hg_w hw_shift).mul_left q₁
  simp_rw [mul_sub]
  rw [hs_gw.tsum_sub hs_gw1]
  have hs_gw1_reidx : ∑' k : ℤ, g k * (q₁ * w (k + 1)) =
      ∑' k : ℤ, (q₁ * g (k - 1)) * w k := by
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
    exact tsum_congr fun k ↦ by simp only [Equiv.subRight_apply, sub_add_cancel]; ring
  have hs_gw1' : Summable (fun k : ℤ ↦ (q₁ * g (k - 1)) * w k) := by
    refine ((Equiv.subRight (1 : ℤ)).summable_iff.mpr hs_gw1).congr fun k ↦ ?_
    simp only [Function.comp_apply, Equiv.subRight_apply, sub_add_cancel]; ring
  rw [hs_gw1_reidx, ← hs_gw.tsum_sub hs_gw1']
  simp_rw [← sub_mul]
  have hg_diff : ∀ k : ℤ, (g k - q₁ * g (k - 1)) * w k =
      if k = k₀ + 1 then c₀ * w k else 0 := fun k ↦ by
    dsimp only [g]
    rcases lt_trichotomy k (k₀ + 1) with hlt | rfl | hgt
    · have hne : k ≠ k₀ + 1 := hlt.ne
      have h1 : ¬ (k₀ + 1 ≤ k) := by omega
      have h2 : ¬ (k₀ + 1 ≤ k - 1) := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hne]
      ring
    · have h1 : k₀ + 1 ≤ k₀ + 1 := le_rfl
      have h2 : ¬ (k₀ + 1 ≤ k₀ + 1 - 1) := by omega
      have hnat : (k₀ + 1 - 1 - k₀).toNat = 0 := by omega
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left rfl, hnat, pow_zero]
      ring
    · have hne : k ≠ k₀ + 1 := hgt.ne'
      have h1 : k₀ + 1 ≤ k := by omega
      have h2 : k₀ + 1 ≤ k - 1 := by omega
      have hn : (k - 1 - k₀).toNat = (k - 1 - 1 - k₀).toNat + 1 := by omega
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right hne, hn, pow_succ]
      ring
  simp_rw [hg_diff]
  rw [tsum_eq_single (k₀ + 1) (fun k hk ↦ ite_eq_right hk), ite_eq_left rfl]
  dsimp only [c₀, u, twoPoleCoeffA, twoPoleCoeffB, q₁, q₂, k₀, τ]
  ring

/-! ### Sufficient Bidiagonal Coercivity Bridge -/

/-- Sufficient Ron–Shen bidiagonal coercivity criterion for `(α, β) ∈ ℱ_{twoPoleWindow}`: if
uniform `ℓ²(ℤ)` lower bounds hold for the two-diagonal row system `(twoPoleCoeffA, twoPoleCoeffB)`
across all `ξ ∈ ℝ`, then `(α, β)` belongs to the Gabor frame set of `twoPoleWindow`. -/
theorem mem_gaborFrameSet_twoPoleWindow_of_bidiag_lowerBound {α β C : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C)
    (hlow : ∀ (ξ : ℝ) (w : ℤ → ℂ), Summable (fun k : ℤ ↦ ‖w k‖ ^ 2) →
      C * (∑' k : ℤ, ‖w k‖ ^ 2) ≤
        ∑' j : ℤ, ‖twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
          twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1)‖ ^ 2) :
    (α, β) ∈ Gabor.gaborFrameSet twoPoleWindow := by
  refine Gabor.mem_gaborFrameSet_iff.mpr ⟨hα, hβ, ?_⟩
  rw [isGaborFrame_twoPoleWindow_iff_ronShenWindow hα]
  let q : ℝ := Real.exp (-2 * Real.pi / α)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hα)
  let q₁ : ℂ := (q : ℂ)
  let q₂ : ℂ := q₁ * Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ)))
  have hq₁_norm : ‖q₁‖ = q := by
    dsimp only [q₁]; rw [Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
  have hq₂_norm : ‖q₂‖ = q := by
    dsimp only [q₂]; rw [norm_mul, hq₁_norm, norm_exp_neg_two_pi_I_mul_real, mul_one]
  let C' : ℝ := C * q ^ 2 / (1 + q) ^ 4
  have hC'_pos : 0 < C' := by dsimp only [C']; positivity
  refine Gabor.isGaborFrame_one_of_ronShen_lowerBound (memWienerShiftSpace_ronShenWindow hα)
    (mul_pos hα hβ) hC'_pos fun ξ c ↦ ?_
  have hc_sum : Summable (fun k : ℤ ↦ ‖(c : ℤ → ℂ) k‖ ^ 2) :=
    summable_of_ne_finset_zero (s := c.support) fun k hk ↦ by
      simp [Finsupp.notMem_support_iff.mp hk]
  have hc_tsum : ∑' k : ℤ, ‖(c : ℤ → ℂ) k‖ ^ 2 = ∑ k ∈ c.support, ‖c k‖ ^ 2 :=
    tsum_eq_sum fun k hk ↦ by simp [Finsupp.notMem_support_iff.mp hk]
  obtain ⟨u, hu_sum, hu_eq, hu_norm⟩ :=
    Gabor.exists_shift_sub_eq_of_summable_sq (q := q₂) (by rw [hq₂_norm]; exact hq_lt) hc_sum
  obtain ⟨w, hw_sum, hw_eq, hw_norm⟩ :=
    Gabor.exists_shift_sub_eq_of_summable_sq (q := q₁) (by rw [hq₁_norm]; exact hq_lt) hu_sum
  rw [hq₂_norm] at hu_norm
  rw [hq₁_norm] at hw_norm
  have hcw_le : ∑ k ∈ c.support, ‖c k‖ ^ 2 ≤ (1 + q) ^ 4 * ∑' k : ℤ, ‖w k‖ ^ 2 := by
    rw [← hc_tsum]
    calc ∑' k : ℤ, ‖(c : ℤ → ℂ) k‖ ^ 2
        ≤ (1 + q) ^ 2 * ∑' k : ℤ, ‖u k‖ ^ 2 := hu_norm
      _ ≤ (1 + q) ^ 2 * ((1 + q) ^ 2 * ∑' k : ℤ, ‖w k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hw_norm (sq_nonneg _)
      _ = (1 + q) ^ 4 * ∑' k : ℤ, ‖w k‖ ^ 2 := by ring
  have hrow_eq : ∀ j : ℤ,
      ∑ k ∈ c.support, ronShenWindow α (ξ + α * β * (j : ℝ) - (k : ℝ)) * c k =
        (Real.exp (-2 * Real.pi * twoPoleTau α β (-ξ) j) : ℂ) *
          (twoPoleCoeffA (twoPoleTau α β (-ξ) j) * w (twoPoleColIndex α β (-ξ) j) +
            twoPoleCoeffB α (twoPoleTau α β (-ξ) j) * w (twoPoleColIndex α β (-ξ) j + 1)) := by
    intro j
    have hfin : ∑ k ∈ c.support, ronShenWindow α (ξ + α * β * (j : ℝ) - (k : ℝ)) * c k =
        ∑' k : ℤ, rowKernel α β (-ξ) j k * (c : ℤ → ℂ) k := by
      rw [tsum_eq_sum (s := c.support) fun k hk ↦ by simp [Finsupp.notMem_support_iff.mp hk]]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      dsimp only [ronShenWindow, rowKernel]
      congr 1
      field_simp [hα.ne']
      ring
    rw [hfin]
    have hc_u : (fun k : ℤ ↦ rowKernel α β (-ξ) j k * (c : ℤ → ℂ) k) =
        fun k : ℤ ↦ rowKernel α β (-ξ) j k *
          ((w k - q₁ * w (k + 1)) - q₂ * (w (k + 1) - q₁ * w (k + 1 + 1))) := by
      funext k
      rw [← hu_eq k, ← hw_eq k, ← hw_eq (k + 1)]
    rw [hc_u]
    exact (tsum_rowKernel_second_diff hα β (-ξ) j hw_sum).2
  obtain ⟨_, _, hRS_sum⟩ :=
    (memWienerShiftSpace_ronShenWindow hα).summable_ronShenPreGramian_sq (mul_pos hα hβ)
  have houter_sum : Summable (fun j : ℤ ↦
      ‖∑ k ∈ c.support, ronShenWindow α (ξ + α * β * (j : ℝ) - (k : ℝ)) * c k‖ ^ 2) := by
    simpa only [Gabor.ronShenPreGramian_finsupp] using (hRS_sum ξ c hc_sum).2.1
  have hterm_low : ∀ j : ℤ,
      q ^ 2 * ‖twoPoleCoeffA (twoPoleTau α β (-ξ) j) * w (twoPoleColIndex α β (-ξ) j) +
        twoPoleCoeffB α (twoPoleTau α β (-ξ) j) * w (twoPoleColIndex α β (-ξ) j + 1)‖ ^ 2 ≤
      ‖∑ k ∈ c.support, ronShenWindow α (ξ + α * β * (j : ℝ) - (k : ℝ)) * c k‖ ^ 2 := by
    intro j
    rw [hrow_eq j, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hτ_le := (twoPoleTau_mem_Ioc hα β (-ξ) j).2
    have hq_le : q ≤ Real.exp (-2 * Real.pi * twoPoleTau α β (-ξ) j) := by
      dsimp only [q]
      refine Real.exp_le_exp.mpr ?_
      have h1 : 2 * Real.pi * twoPoleTau α β (-ξ) j ≤ 2 * Real.pi * (1 / α) :=
        mul_le_mul_of_nonneg_left hτ_le (mul_pos two_pos Real.pi_pos).le
      rw [mul_one_div] at h1
      have hneg1 : -(2 * Real.pi / α) ≤ -(2 * Real.pi * twoPoleTau α β (-ξ) j) :=
        neg_le_neg h1
      simpa only [neg_div, neg_mul] using hneg1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq_pos.le hq_le 2) (sq_nonneg _)
  have hbidiag_sum : Summable (fun j : ℤ ↦
      ‖twoPoleCoeffA (twoPoleTau α β (-ξ) j) * w (twoPoleColIndex α β (-ξ) j) +
        twoPoleCoeffB α (twoPoleTau α β (-ξ) j) * w (twoPoleColIndex α β (-ξ) j + 1)‖ ^ 2) := by
    have h1 := Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      hterm_low houter_sum
    exact (summable_mul_left_iff (pow_pos hq_pos 2).ne').mp h1
  calc C' * ∑ k ∈ c.support, ‖c k‖ ^ 2
      ≤ C' * ((1 + q) ^ 4 * ∑' k : ℤ, ‖w k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcw_le hC'_pos.le
    _ = q ^ 2 * (C * ∑' k : ℤ, ‖w k‖ ^ 2) := by
        dsimp only [C']
        field_simp [(by positivity : (1 + q) ^ 4 ≠ 0)]
    _ ≤ q ^ 2 * ∑' j : ℤ,
          ‖twoPoleCoeffA (twoPoleTau α β (-ξ) j) * w (twoPoleColIndex α β (-ξ) j) +
            twoPoleCoeffB α (twoPoleTau α β (-ξ) j) * w (twoPoleColIndex α β (-ξ) j + 1)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hlow (-ξ) w hw_sum) (sq_nonneg _)
    _ ≤ ∑' j : ℤ,
          ‖∑ k ∈ c.support, ronShenWindow α (ξ + α * β * (j : ℝ) - (k : ℝ)) * c k‖ ^ 2 := by
        rw [← tsum_mul_left]
        exact (hbidiag_sum.mul_left (q ^ 2)).tsum_le_tsum hterm_low houter_sum

/-! ### Necessary Fibered Parseval Obstructions -/

private lemma not_mem_gaborFrameSet_twoPoleWindow_of_ronShen_small {α β : ℝ} (hα : 0 < α)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ (ξ₀ η : ℝ) (N : ℕ) (c : ℤ → ℂ),
      0 < η ∧ Ioo (ξ₀ - η) (ξ₀ + η) ⊆ Ioo (0 : ℝ) 1 ∧
      (∀ k : ℤ, k ∉ Finset.Icc (-2 : ℤ) N → c k = 0) ∧
      0 < (∑ k ∈ Finset.Icc (-2 : ℤ) N, ‖c k‖ ^ 2) ∧
      (∀ ξ ∈ Ioo (ξ₀ - η) (ξ₀ + η), ∀ j : ℤ, j ∉ Finset.Icc (0 : ℤ) N →
        ∑ k ∈ Finset.Icc (-2 : ℤ) N, rowKernel α β ξ j k * c k = 0) ∧
      (∀ ξ ∈ Ioo (ξ₀ - η) (ξ₀ + η),
        ∑ j ∈ Finset.Icc (0 : ℤ) N,
          ‖∑ k ∈ Finset.Icc (-2 : ℤ) N, rowKernel α β ξ j k * c k‖ ^ 2 ≤
          ε * ∑ k ∈ Finset.Icc (-2 : ℤ) N, ‖c k‖ ^ 2)) :
    (α, β) ∉ Gabor.gaborFrameSet twoPoleWindow := by
  intro hmem
  obtain ⟨_, _, hframe_tp⟩ := Gabor.mem_gaborFrameSet_iff.mp hmem
  have hframe_rs := (isGaborFrame_twoPoleWindow_iff_ronShenWindow hα).mp hframe_tp
  let gα : ℝ → ℂ := fun t ↦ star (ronShenWindow α (-t))
  have hgα_frame : Gabor.IsGaborFrame gα (α * β) 1 := by
    have h1 := (Gabor.isGaborFrame_comp_neg_iff (ronShenWindow α) (α * β) 1).mpr hframe_rs
    exact (Gabor.isGaborFrame_star_iff (fun t ↦ ronShenWindow α (-t)) (α * β) 1).mpr h1
  obtain ⟨hgα_lp, hgα_flp⟩ := Gabor.isGaborFrame_iff.mp hgα_frame
  obtain ⟨A, _, hframe⟩ := Gabor.isGaborFrameLp_iff.mp hgα_flp
  obtain ⟨hA0, _, hframe_prop⟩ := InnerProductSpace.isHilbertFrame_iff.mp hframe
  obtain ⟨ξ₀, η, N, c, hη0, hsub, hc_supp, hc_pos, hrow_zero, hrow_small⟩ :=
    hsmall (A / 2) (half_pos hA0)
  let S : Finset ℤ := Finset.Icc (-2 : ℤ) N
  let J : Set ℝ := Ioo (ξ₀ - η) (ξ₀ + η)
  let Jk : ℤ → Set ℝ := fun k ↦ Ioo (ξ₀ - η + (k : ℝ)) (ξ₀ + η + (k : ℝ))
  have hJk_fin : ∀ k : ℤ, volume (Jk k) ≠ ⊤ := fun k ↦ by simp [Jk, Real.volume_Ioo]
  have hJk_disj : ∀ k₁ k₂ : ℤ, k₁ ≠ k₂ → Disjoint (Jk k₁) (Jk k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    dsimp only [Jk] at hx1 hx2
    have h1 : x - (k₁ : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      hsub ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
    have h2 : x - (k₂ : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      hsub ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
    have hd1 : (-1 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by push_cast; linarith [h1.1, h1.2, h2.1, h2.2]
    have hd2 : ((k₁ - k₂ : ℤ) : ℝ) < 1 := by push_cast; linarith [h1.1, h1.2, h2.1, h2.2]
    have hd1' : (-1 : ℤ) < k₁ - k₂ := by exact_mod_cast hd1
    have hd2' : k₁ - k₂ < 1 := by exact_mod_cast hd2
    omega
  let f_fun : ℝ → ℂ := fun x ↦ ∑ k ∈ S, Set.indicator (Jk k) (fun _ : ℝ ↦ c k) x
  have hf_lp : MemLp f_fun 2 volume :=
    memLp_finsetSum S fun k _ ↦
      memLp_indicator_const (μ := volume) 2 measurableSet_Ioo.nullMeasurableSet (c k)
        (Or.inr (hJk_fin k))
  let f : Lp ℂ 2 (volume : Measure ℝ) := hf_lp.toLp f_fun
  have hf_norm_sq : ‖f‖ ^ 2 = (2 * η) * ∑ k ∈ S, ‖c k‖ ^ 2 := by
    rw [lp2_norm_sq_eq_integral f]
    have hpt : ∀ x : ℝ, ‖f_fun x‖ ^ 2 =
        ∑ k ∈ S, Set.indicator (Jk k) (fun _ : ℝ ↦ ‖c k‖ ^ 2) x := fun x ↦ by
      by_cases hex : ∃ k₀ ∈ S, x ∈ Jk k₀
      · obtain ⟨k₀, hk₀S, hxk₀⟩ := hex
        have hother : ∀ k ∈ S, k ≠ k₀ → x ∉ Jk k := fun k _ hne hxk ↦
          Set.disjoint_left.mp (hJk_disj k k₀ hne) hxk hxk₀
        rw [show f_fun x = c k₀ by
            dsimp only [f_fun]
            rw [Finset.sum_eq_single k₀
              (fun k hkS hne ↦ Set.indicator_of_notMem (hother k hkS hne) _)
              (fun hnot ↦ absurd hk₀S hnot), Set.indicator_of_mem hxk₀],
          Finset.sum_eq_single k₀
            (fun k hkS hne ↦ Set.indicator_of_notMem (hother k hkS hne) _)
            (fun hnot ↦ absurd hk₀S hnot), Set.indicator_of_mem hxk₀]
      · push Not at hex
        have h0 : f_fun x = 0 := Finset.sum_eq_zero fun k hkS ↦
          Set.indicator_of_notMem (hex k hkS) _
        rw [h0, norm_zero, sq, mul_zero, Finset.sum_eq_zero fun k hkS ↦
          Set.indicator_of_notMem (hex k hkS) _]
    have hae : (fun x : ℝ ↦ ‖(f : ℝ → ℂ) x‖ ^ 2) =ᵐ[volume]
        fun x : ℝ ↦ ∑ k ∈ S, Set.indicator (Jk k) (fun _ : ℝ ↦ ‖c k‖ ^ 2) x := by
      filter_upwards [hf_lp.coeFn_toLp] with x hx; rw [hx, hpt x]
    rw [integral_congr_ae hae, integral_finsetSum S fun k _ ↦
      (integrableOn_const (hJk_fin k)).integrable_indicator measurableSet_Ioo, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioo,
      show ξ₀ + η + (k : ℝ) - (ξ₀ - η + (k : ℝ)) = 2 * η by ring,
      ENNReal.toReal_ofReal (by positivity)]
  let Φ : ℤ → ℝ → ℂ := fun j ξ ↦
    Set.indicator J (fun y : ℝ ↦ ∑ k ∈ S, rowKernel α β y j k * c k) ξ
  have hinner_eq : ∀ (j m : ℤ),
      ⟪Gabor.gaborSystemLp (hgα_lp.toLp gα) (α * β) 1 (j, m), f⟫_ℂ =
        fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (Φ j) m := by
    intro j m
    rw [Gabor.gaborSystemLp_apply, one_mul, L2.inner_def, fourierCoeffOn_eq_integral]
    simp only [sub_zero, one_div_one, one_smul]
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hae_int : ∫ x : ℝ,
        ⟪(Gabor.timeFreqShiftLp (α * β * (j : ℝ)) (m : ℝ) (hgα_lp.toLp gα) : ℝ → ℂ) x,
          (f : ℝ → ℂ) x⟫_ℂ ∂volume =
        ∑ k ∈ S, ∫ x : ℝ, Set.indicator (Jk k) (fun y : ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))) *
            rowKernel α β (y - k) j k * c k) x ∂volume := by
      have hint_term : ∀ k ∈ S, Integrable (fun x : ℝ ↦ Set.indicator (Jk k) (fun y : ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))) *
            rowKernel α β (y - k) j k * c k) x) volume := fun k _ ↦ by
        refine ((integrableOn_const (hJk_fin k) (C := 2 * ‖c k‖)).integrable_indicator
          measurableSet_Ioo).mono' ?_ (.of_forall fun x ↦ ?_)
        · refine ((((by fun_prop : Continuous fun y : ℝ ↦
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))))).aestronglyMeasurable.mul
            ((((by fun_prop : Continuous fun t : ℝ ↦
              (1 + Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ)))) *
                (Real.exp (-2 * Real.pi * t) : ℂ))).aestronglyMeasurable.indicator
                measurableSet_Ioi).comp_quasiMeasurePreserving
              ((Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hα.ne')).comp
                (measurePreserving_sub_right volume
                  (α * β * (j : ℝ))).quasiMeasurePreserving) |>.congr
              (.of_forall fun y ↦ by
                dsimp only [rowKernel, twoPoleDualPlus, Function.comp_apply, smul_eq_mul]
                congr 1; ring))).mul aestronglyMeasurable_const).indicator measurableSet_Ioo
        · by_cases hx : x ∈ Jk k
          · simp only [hx, Set.indicator_of_mem]
            rw [norm_mul, norm_mul,
              show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) =
              ((-2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            dsimp only [rowKernel, twoPoleDualPlus]
            by_cases hp : 0 < (x - (k : ℝ) + (k : ℝ) - α * β * (j : ℝ)) / α
            · rw [Set.indicator_of_mem (mem_Ioi.mpr hp), norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_nonneg _)]
              exact (mul_le_of_le_one_right (norm_nonneg _)
                (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos]))).trans
                (norm_one_add_exp_le_two _)
            · rw [Set.indicator_of_notMem hp, norm_zero]; norm_num
          · simp [hx]
      rw [← integral_finsetSum S hint_term]
      refine integral_congr_ae ?_
      filter_upwards [Gabor.coeFn_timeFreqShiftLp_toLp (α * β * (j : ℝ)) (m : ℝ) hgα_lp,
        hf_lp.coeFn_toLp] with x hx1 hx2
      rw [RCLike.inner_apply, hx1, hx2]
      dsimp only [Gabor.timeFreqShiftFun_apply, f_fun]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hxk : x ∈ Jk k
      · simp only [hxk, Set.indicator_of_mem, gα, ronShenWindow, neg_neg,
          Gabor.timeFreqShiftFun_apply]
        rw [map_mul, ← Complex.exp_conj, show (starRingEnd ℂ)
          (star (twoPoleDualPlus ((x - α * β * (j : ℝ)) / α))) =
          twoPoleDualPlus ((x - α * β * (j : ℝ)) / α) from star_star _]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
        dsimp only [rowKernel]
        have hexp : Complex.exp (2 * (Real.pi : ℂ) * -Complex.I * ((m : ℝ) : ℂ) * (x : ℂ)) =
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) := by
          congr 1; push_cast; ring
        have harg : (x - α * β * (j : ℝ)) / α =
            (x - (k : ℝ) + (k : ℝ) - α * β * (j : ℝ)) / α := by
          ring
        rw [hexp, harg]
        ring
      · simp [hxk]
    rw [hae_int]
    have hshift_term : ∀ k ∈ S,
        ∫ x : ℝ, Set.indicator (Jk k) (fun y : ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (y : ℂ))) *
            rowKernel α β (y - k) j k * c k) x ∂volume =
        ∫ ξ in Ioc (0 : ℝ) 1, Set.indicator J (fun y : ℝ ↦
          fourier (-m) (y : AddCircle (1 : ℝ)) • (rowKernel α β y j k * c k)) ξ ∂volume := by
      intro k _
      have htr := integral_add_right_eq_self (μ := volume) (fun y : ℝ ↦
        Set.indicator (Jk k) (fun z : ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (z : ℂ))) *
            rowKernel α β (z - k) j k * c k) y) (k : ℝ)
      rw [← htr]
      have hJ_sub : J ⊆ Ioc (0 : ℝ) 1 := fun y hy ↦ ⟨(hsub hy).1, (hsub hy).2.le⟩
      have hind_eq : (fun ξ : ℝ ↦ Set.indicator (Jk k) (fun z : ℝ ↦
          Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (z : ℂ))) *
            rowKernel α β (z - k) j k * c k) (ξ + k)) =
          Set.indicator (Ioc (0 : ℝ) 1) (Set.indicator J (fun y : ℝ ↦
            fourier (-m) (y : AddCircle (1 : ℝ)) • (rowKernel α β y j k * c k))) := by
        funext ξ
        by_cases hξJ : ξ ∈ J
        · have hξJk : ξ + (k : ℝ) ∈ Jk k :=
            ⟨by linarith [hξJ.1], by linarith [hξJ.2]⟩
          simp only [hξJk, hξJ, hJ_sub hξJ, Set.indicator_of_mem, add_sub_cancel_right,
            fourier_coe_apply, Complex.ofReal_one, div_one, smul_eq_mul]
          have hexp_per : Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) *
              ((ξ + (k : ℝ) : ℝ) : ℂ))) =
              Complex.exp (2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (ξ : ℂ)) := by
            rw [show -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
                ((ξ + (k : ℝ) : ℝ) : ℂ)) =
              2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (ξ : ℂ) +
                (-(m * k) : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
              Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
          rw [hexp_per]
          ring
        · have hξJk : ξ + (k : ℝ) ∉ Jk k := fun h ↦
            hξJ ⟨by linarith [h.1], by linarith [h.2]⟩
          by_cases hξIoc : ξ ∈ Ioc (0 : ℝ) 1 <;> simp [hξJk, hξJ, hξIoc]
      rw [hind_eq, integral_indicator measurableSet_Ioc]
    rw [Finset.sum_congr rfl hshift_term]
    have hint_k : ∀ k ∈ S, IntegrableOn (Set.indicator J (fun y : ℝ ↦
        fourier (-m) (y : AddCircle (1 : ℝ)) • (rowKernel α β y j k * c k)))
        (Ioc (0 : ℝ) 1) volume := fun k _ ↦ by
      refine (integrableOn_const (by simp [Real.volume_Ioc] : volume (Ioc (0 : ℝ) 1) ≠ ⊤)
        (C := 2 * ‖c k‖)).mono' ?_ (.of_forall fun ξ ↦ ?_)
      · have hmeas_four : AEStronglyMeasurable
            (fun y : ℝ ↦ fourier (-m) (y : AddCircle (1 : ℝ))) volume := by
          simpa only [fourier_coe_apply] using (by fun_prop : Continuous fun y : ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (y : ℂ) /
              ((1 : ℝ) : ℂ))).aestronglyMeasurable
        refine ((hmeas_four.smul
          (((((by fun_prop : Continuous fun t : ℝ ↦
            (1 + Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ)))) *
              (Real.exp (-2 * Real.pi * t) : ℂ))).aestronglyMeasurable.indicator
              measurableSet_Ioi).comp_quasiMeasurePreserving
            ((Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hα.ne')).comp
              (measurePreserving_add_right volume
                ((k : ℝ) - α * β * (j : ℝ))).quasiMeasurePreserving) |>.congr
            (.of_forall fun y ↦ by
              dsimp only [rowKernel, twoPoleDualPlus, Function.comp_apply, smul_eq_mul]
              congr 1; ring)).mul aestronglyMeasurable_const)).indicator
          measurableSet_Ioo).restrict
      · by_cases hξ : ξ ∈ J
        · simp only [hξ, Set.indicator_of_mem, fourier_coe_apply, Complex.ofReal_one, div_one,
            smul_eq_mul, norm_mul]
          rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (ξ : ℂ) =
            ((2 * Real.pi * ((-m : ℤ) : ℝ) * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          dsimp only [rowKernel, twoPoleDualPlus]
          by_cases hp : 0 < (ξ + (k : ℝ) - α * β * (j : ℝ)) / α
          · rw [Set.indicator_of_mem (mem_Ioi.mpr hp), norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_nonneg _)]
            exact (mul_le_of_le_one_right (norm_nonneg _)
              (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos]))).trans
              (norm_one_add_exp_le_two _)
          · rw [Set.indicator_of_notMem hp, norm_zero]; norm_num
        · simp [hξ]
    rw [← integral_finsetSum S hint_k]
    refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
    by_cases hξ : ξ ∈ J
    · dsimp only [Φ]
      rw [Set.indicator_of_mem hξ, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [hξ]
    · dsimp only [Φ]
      rw [Set.indicator_of_notMem hξ, smul_zero,
        Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem hξ _]
  have hΦ_zero : ∀ j : ℤ, j ∉ Finset.Icc (0 : ℤ) N → Φ j = 0 := fun j hj ↦ by
    funext ξ
    dsimp only [Φ]
    by_cases hξ : ξ ∈ J
    · rw [Set.indicator_of_mem hξ, hrow_zero ξ hξ j hj]; rfl
    · rw [Set.indicator_of_notMem hξ]; rfl
  let C_bound : ℝ := ∑ k ∈ S, 2 * ‖c k‖
  have hΦ_memLp : ∀ j : ℤ, MemLp (Φ j) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := fun j ↦ by
    have hmeas_sum : AEStronglyMeasurable
        (fun y : ℝ ↦ ∑ k ∈ S, rowKernel α β y j k * c k) volume :=
      Finset.aestronglyMeasurable_fun_sum S fun k _ ↦
        ((((by fun_prop : Continuous fun t : ℝ ↦
          (1 + Complex.exp (-(2 * Real.pi * Complex.I * (t : ℂ)))) *
            (Real.exp (-2 * Real.pi * t) : ℂ))).aestronglyMeasurable.indicator
            measurableSet_Ioi).comp_quasiMeasurePreserving
          ((Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hα.ne')).comp
            (measurePreserving_add_right volume
              ((k : ℝ) - α * β * (j : ℝ))).quasiMeasurePreserving) |>.congr
          (.of_forall fun y ↦ by
            dsimp only [rowKernel, twoPoleDualPlus, Function.comp_apply, smul_eq_mul]
            congr 1; ring)).mul aestronglyMeasurable_const
    refine (memLp_const C_bound (μ := volume.restrict (Ioc (0 : ℝ) 1)) (p := 2)).mono'
      (hmeas_sum.indicator measurableSet_Ioo).restrict (.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ J
    · dsimp only [Φ]
      rw [Set.indicator_of_mem hξ]
      refine (norm_sum_le S _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      dsimp only [rowKernel, twoPoleDualPlus]
      by_cases hp : 0 < (ξ + (k : ℝ) - α * β * (j : ℝ)) / α
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hp), norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos]))).trans
          (norm_one_add_exp_le_two _)
      · rw [Set.indicator_of_notMem hp, norm_zero]; norm_num
    · dsimp only [Φ, C_bound]
      rw [Set.indicator_of_notMem hξ, norm_zero]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg zero_le_two (norm_nonneg (c k))
  have hrow_parseval : ∀ j : ℤ,
      HasSum (fun m : ℤ ↦ ‖⟪Gabor.gaborSystemLp (hgα_lp.toLp gα) (α * β) 1 (j, m), f⟫_ℂ‖ ^ 2)
        (∫ ξ in Ioc (0 : ℝ) 1, ‖Φ j ξ‖ ^ 2 ∂volume) := fun j ↦ by
    have hP := hasSum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (hΦ_memLp j)
    simp only [sub_zero, inv_one, one_smul, ← hinner_eq j] at hP
    rwa [intervalIntegral.integral_of_le zero_le_one] at hP
  obtain ⟨hsum_all, hlo, _⟩ := hframe_prop f
  have htsum_eq : ∑' jm : ℤ × ℤ,
      ‖⟪Gabor.gaborSystemLp (hgα_lp.toLp gα) (α * β) 1 jm, f⟫_ℂ‖ ^ 2 =
      ∑ j ∈ Finset.Icc (0 : ℤ) N, ∫ ξ in Ioc (0 : ℝ) 1, ‖Φ j ξ‖ ^ 2 ∂volume := by
    rw [hsum_all.tsum_prod]
    simp_rw [(hrow_parseval _).tsum_eq]
    refine tsum_eq_sum fun j hj ↦ ?_
    rw [hΦ_zero j hj]
    simp
  rw [htsum_eq, ← integral_finsetSum (Finset.Icc (0 : ℤ) N)
    (fun j _ ↦ (hΦ_memLp j).norm.integrable_sq)] at hlo
  have hint_bound : ∫ ξ in Ioc (0 : ℝ) 1,
      (∑ j ∈ Finset.Icc (0 : ℤ) N, ‖Φ j ξ‖ ^ 2) ∂volume ≤
      (2 * η) * ((A / 2) * ∑ k ∈ S, ‖c k‖ ^ 2) := by
    have hJ_sub : J ⊆ Ioc (0 : ℝ) 1 := fun y hy ↦ ⟨(hsub hy).1, (hsub hy).2.le⟩
    have hind_sum : (fun ξ : ℝ ↦ ∑ j ∈ Finset.Icc (0 : ℤ) N, ‖Φ j ξ‖ ^ 2) =
        Set.indicator J (fun ξ : ℝ ↦ ∑ j ∈ Finset.Icc (0 : ℤ) N,
          ‖∑ k ∈ S, rowKernel α β ξ j k * c k‖ ^ 2) := by
      funext ξ
      by_cases hξ : ξ ∈ J <;> simp [Φ, hξ]
    rw [hind_sum, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_self_of_subset_left hJ_sub]
    have hJ_fin : volume J ≠ ⊤ := by simp [J, Real.volume_Ioo]
    have hmeas_sum : IntegrableOn
        (fun ξ : ℝ ↦ ∑ j ∈ Finset.Icc (0 : ℤ) N, ‖Φ j ξ‖ ^ 2) J volume :=
      IntegrableOn.mono_set (integrable_finsetSum (Finset.Icc (0 : ℤ) N)
        fun j _ ↦ (hΦ_memLp j).norm.integrable_sq) hJ_sub
    have hdom : ∀ ξ ∈ J, (∑ j ∈ Finset.Icc (0 : ℤ) N, ‖Φ j ξ‖ ^ 2) ≤
        (A / 2) * ∑ k ∈ S, ‖c k‖ ^ 2 := fun ξ hξ ↦ by
      simpa only [Φ, hξ, Set.indicator_of_mem] using hrow_small ξ hξ
    have hle := setIntegral_mono_on hmeas_sum (integrableOn_const hJ_fin) measurableSet_Ioo hdom
    simp only [Φ] at hle
    have hcongr : ∫ ξ in J, (∑ j ∈ Finset.Icc (0 : ℤ) N,
        ‖Set.indicator J (fun y ↦ ∑ k ∈ S, rowKernel α β y j k * c k) ξ‖ ^ 2) ∂volume =
        ∫ ξ in J, (∑ j ∈ Finset.Icc (0 : ℤ) N,
          ‖∑ k ∈ S, rowKernel α β ξ j k * c k‖ ^ 2) ∂volume :=
      setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ by simp [hξ]
    rw [← hcongr]
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      show ξ₀ + η - (ξ₀ - η) = 2 * η by ring, ENNReal.toReal_ofReal (by positivity)]
  rw [hf_norm_sq] at hlo
  have hprod_pos : 0 < (2 * η) * ∑ k ∈ S, ‖c k‖ ^ 2 := mul_pos (by positivity) hc_pos
  nlinarith

/-- Necessary obstruction when `1 / α = m ∈ ℕ`: if `twoPoleCoeffA (twoPoleTau α β ξ 0)` can be
made arbitrarily small on subintervals of `(0, 1)` where `j = 0` is the unique row with
`twoPoleColIndex α β ξ j = 0`, then `(α, β) ∉ ℱ_{twoPoleWindow}`. -/
theorem not_mem_gaborFrameSet_twoPoleWindow_of_inv_alpha_nat_small {α β : ℝ}
    (hα : 0 < α) {m : ℕ} (hm : 1 / α = (m : ℝ))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ ξ₀ η : ℝ,
      0 < η ∧ Ioo (ξ₀ - η) (ξ₀ + η) ⊆ Ioo (0 : ℝ) 1 ∧
      (∀ ξ ∈ Ioo (ξ₀ - η) (ξ₀ + η), ∀ j : ℤ, twoPoleColIndex α β ξ j = 0 ↔ j = 0) ∧
      (∀ ξ ∈ Ioo (ξ₀ - η) (ξ₀ + η), ‖twoPoleCoeffA (twoPoleTau α β ξ 0)‖ ^ 2 ≤ ε)) :
    (α, β) ∉ Gabor.gaborFrameSet twoPoleWindow := by
  refine not_mem_gaborFrameSet_twoPoleWindow_of_ronShen_small hα fun ε hε ↦ ?_
  obtain ⟨ξ₀, η, hη0, hsub, huniq, hbound⟩ := hsmall ε hε
  let q₁ : ℂ := (Real.exp (-2 * Real.pi / α) : ℂ)
  let q₂ : ℂ := q₁ * Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ)))
  have hq_eq : q₁ = q₂ := by
    dsimp only [q₂]
    rw [hm, show -(2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ)) =
      ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let u : ℤ → ℂ := fun k ↦ if k = 0 then 1 else 0
  let c : ℤ → ℂ := fun k ↦ u k - q₂ * u (k + 1)
  have hu_sum : Summable (fun k : ℤ ↦ ‖u k‖ ^ 2) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp at hk; simp [u, hk]
  have hc_supp : ∀ k : ℤ, k ∉ Finset.Icc (-2 : ℤ) (0 : ℕ) → c k = 0 := fun k hk ↦ by
    simp only [Finset.mem_Icc, Nat.cast_zero] at hk
    have hk0 : k ≠ 0 := by omega
    have hk1 : k + 1 ≠ 0 := by omega
    simp [c, u, hk0, hk1]
  have hc_pos : 0 < ∑ k ∈ Finset.Icc (-2 : ℤ) (0 : ℕ), ‖c k‖ ^ 2 := by
    have hmem : (0 : ℤ) ∈ Finset.Icc (-2 : ℤ) (0 : ℕ) := by simp
    have hc0 : ‖c 0‖ ^ 2 = 1 := by simp [c, u]
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = ‖c 0‖ ^ 2 := hc0.symm
      _ ≤ ∑ k ∈ Finset.Icc (-2 : ℤ) (0 : ℕ), ‖c k‖ ^ 2 :=
          Finset.single_le_sum (f := fun k : ℤ ↦ ‖c k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem
  have hrow_eval : ∀ (ξ : ℝ) (j : ℤ),
      ∑ k ∈ Finset.Icc (-2 : ℤ) (0 : ℕ), rowKernel α β ξ j k * c k =
        if twoPoleColIndex α β ξ j = 0 then
          (Real.exp (-2 * Real.pi * twoPoleTau α β ξ j) : ℂ) *
            twoPoleCoeffA (twoPoleTau α β ξ j)
        else 0 := fun ξ j ↦ by
    have htsum : ∑ k ∈ Finset.Icc (-2 : ℤ) (0 : ℕ), rowKernel α β ξ j k * c k =
        ∑' k : ℤ, rowKernel α β ξ j k * (u k - q₂ * u (k + 1)) :=
      (tsum_eq_sum fun k hk ↦ by simp [hc_supp k hk]).symm
    rw [htsum, tsum_rowKernel_first_diff hα β ξ j hu_sum]
    have hzero_fn : (fun k : ℤ ↦
        if twoPoleColIndex α β ξ j + 1 ≤ k then
          (Real.exp (-2 * Real.pi * twoPoleTau α β ξ j) : ℂ) * (q₁ - q₂) *
            q₁ ^ (k - 1 - twoPoleColIndex α β ξ j).toNat * u k
        else (0 : ℂ)) = fun _ ↦ 0 := by
      funext k; rw [hq_eq, sub_self]; simp
    rw [hzero_fn, tsum_zero, add_zero]
    dsimp only [u]
    split_ifs <;> simp
  refine ⟨ξ₀, η, 0, c, hη0, hsub, hc_supp, hc_pos, fun ξ hξ j hj ↦ ?_, fun ξ hξ ↦ ?_⟩
  · simp only [Finset.mem_Icc, Nat.cast_zero] at hj
    have hj0 : j ≠ 0 := by omega
    rw [hrow_eval, ite_eq_right (mt (huniq ξ hξ j).mp hj0)]
  · have hIcc : Finset.Icc (0 : ℤ) (0 : ℕ) = {0} := by decide
    rw [hIcc, Finset.sum_singleton, hrow_eval, ite_eq_left ((huniq ξ hξ 0).mpr rfl), norm_mul,
      mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hτ0 := (twoPoleTau_mem_Ioc hα β ξ 0).1
    have hexp_le : Real.exp (-2 * Real.pi * twoPoleTau α β ξ 0) ^ 2 ≤ 1 :=
      pow_le_one₀ (Real.exp_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hτ0]))
    have hc_ge_one : 1 ≤ ∑ k ∈ Finset.Icc (-2 : ℤ) (0 : ℕ), ‖c k‖ ^ 2 := by
      have hmem : (0 : ℤ) ∈ Finset.Icc (-2 : ℤ) (0 : ℕ) := by simp
      have hc0 : ‖c 0‖ ^ 2 = 1 := by simp [c, u]
      rw [← hc0]
      exact Finset.single_le_sum (f := fun k : ℤ ↦ ‖c k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem
    calc Real.exp (-2 * Real.pi * twoPoleTau α β ξ 0) ^ 2 *
          ‖twoPoleCoeffA (twoPoleTau α β ξ 0)‖ ^ 2
        ≤ 1 * ‖twoPoleCoeffA (twoPoleTau α β ξ 0)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
      _ ≤ ε := by rw [one_mul]; exact hbound ξ hξ
      _ ≤ ε * ∑ k ∈ Finset.Icc (-2 : ℤ) (0 : ℕ), ‖c k‖ ^ 2 :=
          le_mul_of_one_le_right hε.le hc_ge_one

private lemma norm_shift_sub_lowerBound {q : ℂ} (hq : ‖q‖ < 1) {v : ℤ → ℂ}
    (hv : Summable (fun k : ℤ ↦ ‖v k‖ ^ 2)) :
    (1 - ‖q‖) ^ 2 * (∑' k : ℤ, ‖v k‖ ^ 2) ≤ ∑' k : ℤ, ‖v k - q * v (k + 1)‖ ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  let vLp : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨v, memℓp_gen (by simpa [h2] using hv)⟩
  let uLp := Gabor.bilateralShiftOp q vLp
  have hv_norm : ‖vLp‖ ^ 2 = ∑' k : ℤ, ‖v k‖ ^ 2 := by
    simpa [h2, vLp] using lp.norm_rpow_eq_tsum (by rw [h2]; positivity) vLp
  have hu_norm : ‖uLp‖ ^ 2 = ∑' k : ℤ, ‖v k - q * v (k + 1)‖ ^ 2 := by
    have h1 := lp.norm_rpow_eq_tsum (by rw [h2]; positivity) uLp
    simpa [h2, uLp, Gabor.bilateralShiftOp_apply, vLp] using h1
  have htri : (1 - ‖q‖) * ‖vLp‖ ≤ ‖uLp‖ := by
    dsimp only [uLp]
    rw [Gabor.bilateralShiftOp_def]
    change (1 - ‖q‖) * ‖vLp‖ ≤ ‖vLp - q • Gabor.bilateralShiftLp vLp‖
    have h1 := norm_sub_norm_le vLp (q • Gabor.bilateralShiftLp vLp)
    rw [norm_smul, Gabor.bilateralShiftLp.norm_map] at h1
    linarith
  rw [← hv_norm, ← hu_norm, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hq.le) (norm_nonneg _)) htri 2

/-- Necessary obstruction for finite bidiagonal chains (`n ≥ 2`): if for every `ε > 0` there
exists a finitely supported sequence `w` on `Icc 1 N` whose bidiagonal row outputs vanish outside
`Icc 0 N` and have squared norm sum at most `ε * ∑ k, ‖w k‖ ^ 2` on a subinterval of `(0, 1)`,
then `(α, β) ∉ ℱ_{twoPoleWindow}`. -/
theorem not_mem_gaborFrameSet_twoPoleWindow_of_bidiag_small {α β : ℝ} (hα : 0 < α)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ (ξ₀ η : ℝ) (N : ℕ) (w : ℤ → ℂ),
      0 < η ∧ Ioo (ξ₀ - η) (ξ₀ + η) ⊆ Ioo (0 : ℝ) 1 ∧
      (∀ k : ℤ, k ∉ Finset.Icc (1 : ℤ) N → w k = 0) ∧
      0 < (∑ k ∈ Finset.Icc (1 : ℤ) N, ‖w k‖ ^ 2) ∧
      (∀ ξ ∈ Ioo (ξ₀ - η) (ξ₀ + η), ∀ j : ℤ, j ∉ Finset.Icc (0 : ℤ) N →
        twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
          twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1) = 0) ∧
      (∀ ξ ∈ Ioo (ξ₀ - η) (ξ₀ + η),
        ∑ j ∈ Finset.Icc (0 : ℤ) N,
          ‖twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
            twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1)‖ ^ 2 ≤
          ε * ∑ k ∈ Finset.Icc (1 : ℤ) N, ‖w k‖ ^ 2)) :
    (α, β) ∉ Gabor.gaborFrameSet twoPoleWindow := by
  refine not_mem_gaborFrameSet_twoPoleWindow_of_ronShen_small hα fun ε hε ↦ ?_
  let q : ℝ := Real.exp (-2 * Real.pi / α)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hα)
  have h1q : 0 < (1 - q) ^ 4 := pow_pos (sub_pos.mpr hq_lt) 4
  obtain ⟨ξ₀, η, N, w, hη0, hsub, hw_supp, hw_pos, hrow_zero, hrow_small⟩ :=
    hsmall (ε * (1 - q) ^ 4) (mul_pos hε h1q)
  let q₁ : ℂ := (q : ℂ)
  let q₂ : ℂ := q₁ * Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ)))
  have hq₁_norm : ‖q₁‖ = q := by
    dsimp only [q₁]; rw [Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
  have hq₂_norm : ‖q₂‖ = q := by
    dsimp only [q₂]; rw [norm_mul, hq₁_norm, norm_exp_neg_two_pi_I_mul_real, mul_one]
  let u : ℤ → ℂ := fun k ↦ w k - q₁ * w (k + 1)
  let c : ℤ → ℂ := fun k ↦ u k - q₂ * u (k + 1)
  have hw_sum : Summable (fun k : ℤ ↦ ‖w k‖ ^ 2) :=
    summable_of_ne_finset_zero (s := Finset.Icc (1 : ℤ) N) fun k hk ↦ by simp [hw_supp k hk]
  have hc_supp : ∀ k : ℤ, k ∉ Finset.Icc (-2 : ℤ) N → c k = 0 := fun k hk ↦ by
    simp only [Finset.mem_Icc] at hk
    have hu0 : ∀ l : ℤ, l < 0 ∨ (N : ℤ) < l → u l = 0 := fun l hl ↦ by
      have h1 : l ∉ Finset.Icc (1 : ℤ) N := by simp only [Finset.mem_Icc]; omega
      have h2 : l + 1 ∉ Finset.Icc (1 : ℤ) N := by simp only [Finset.mem_Icc]; omega
      simp [u, hw_supp l h1, hw_supp (l + 1) h2]
    have h_uk : u k = 0 := hu0 k (by omega)
    have h_uk1 : u (k + 1) = 0 := hu0 (k + 1) (by omega)
    simp [c, h_uk, h_uk1]
  have hu_sum : Summable (fun k : ℤ ↦ ‖u k‖ ^ 2) :=
    (tsum_rowKernel_second_diff hα β 0 0 hw_sum).1
  have hc_sum : Summable (fun k : ℤ ↦ ‖c k‖ ^ 2) :=
    summable_of_ne_finset_zero (s := Finset.Icc (-2 : ℤ) N) fun k hk ↦ by simp [hc_supp k hk]
  have hwc_le : (1 - q) ^ 4 * ∑ k ∈ Finset.Icc (1 : ℤ) N, ‖w k‖ ^ 2 ≤
      ∑ k ∈ Finset.Icc (-2 : ℤ) N, ‖c k‖ ^ 2 := by
    have h1 := norm_shift_sub_lowerBound (q := q₁) (by rw [hq₁_norm]; exact hq_lt) hw_sum
    have h2 := norm_shift_sub_lowerBound (q := q₂) (by rw [hq₂_norm]; exact hq_lt) hu_sum
    rw [hq₁_norm] at h1
    rw [hq₂_norm] at h2
    have hw_tsum : ∑' k : ℤ, ‖w k‖ ^ 2 = ∑ k ∈ Finset.Icc (1 : ℤ) N, ‖w k‖ ^ 2 :=
      tsum_eq_sum fun k hk ↦ by simp [hw_supp k hk]
    have hc_tsum : ∑' k : ℤ, ‖c k‖ ^ 2 = ∑ k ∈ Finset.Icc (-2 : ℤ) N, ‖c k‖ ^ 2 :=
      tsum_eq_sum fun k hk ↦ by simp [hc_supp k hk]
    rw [← hw_tsum, ← hc_tsum]
    calc (1 - q) ^ 4 * ∑' k : ℤ, ‖w k‖ ^ 2
        = (1 - q) ^ 2 * ((1 - q) ^ 2 * ∑' k : ℤ, ‖w k‖ ^ 2) := by ring
      _ ≤ (1 - q) ^ 2 * ∑' k : ℤ, ‖u k‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ ∑' k : ℤ, ‖c k‖ ^ 2 := h2
  have hc_pos : 0 < ∑ k ∈ Finset.Icc (-2 : ℤ) N, ‖c k‖ ^ 2 :=
    (mul_pos h1q hw_pos).trans_le hwc_le
  have hrow_eval : ∀ (ξ : ℝ) (j : ℤ),
      ∑ k ∈ Finset.Icc (-2 : ℤ) N, rowKernel α β ξ j k * c k =
        (Real.exp (-2 * Real.pi * twoPoleTau α β ξ j) : ℂ) *
          (twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
            twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1)) := by
    intro ξ j
    have htsum : ∑ k ∈ Finset.Icc (-2 : ℤ) N, rowKernel α β ξ j k * c k =
        ∑' k : ℤ, rowKernel α β ξ j k * (u k - q₂ * u (k + 1)) :=
      (tsum_eq_sum fun k hk ↦ by simp [hc_supp k hk]).symm
    rw [htsum]
    exact (tsum_rowKernel_second_diff hα β ξ j hw_sum).2
  refine ⟨ξ₀, η, N, c, hη0, hsub, hc_supp, hc_pos, fun ξ hξ j hj ↦ ?_, fun ξ hξ ↦ ?_⟩
  · rw [hrow_eval, hrow_zero ξ hξ j hj, mul_zero]
  · calc ∑ j ∈ Finset.Icc (0 : ℤ) N,
          ‖∑ k ∈ Finset.Icc (-2 : ℤ) N, rowKernel α β ξ j k * c k‖ ^ 2
        ≤ ∑ j ∈ Finset.Icc (0 : ℤ) N,
          ‖twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
            twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1)‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [hrow_eval, norm_mul, mul_pow, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_nonneg _)]
          have hτ := (twoPoleTau_mem_Ioc hα β ξ j).1
          have hexp_le : Real.exp (-2 * Real.pi * twoPoleTau α β ξ j) ^ 2 ≤ 1 :=
            pow_le_one₀ (Real.exp_nonneg _)
              (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hτ]))
          exact mul_le_of_le_one_left (sq_nonneg _) hexp_le
      _ ≤ (ε * (1 - q) ^ 4) * ∑ k ∈ Finset.Icc (1 : ℤ) N, ‖w k‖ ^ 2 := hrow_small ξ hξ
      _ = ε * ((1 - q) ^ 4 * ∑ k ∈ Finset.Icc (1 : ℤ) N, ‖w k‖ ^ 2) := by ring
      _ ≤ ε * ∑ k ∈ Finset.Icc (-2 : ℤ) N, ‖c k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hwc_le hε.le

end Papers.arxiv_2404_00585
