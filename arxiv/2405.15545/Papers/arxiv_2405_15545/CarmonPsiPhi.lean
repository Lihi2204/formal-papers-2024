module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Tyurin, Kaja Gruntkowska, Peter
   Richtárik, "Freya PAGE: First Optimal Time Complexity for Large-Scale Nonconvex Finite-Sum
   Optimization with Heterogeneous Asynchronous Computations", arXiv:2405.15545,
   https://arxiv.org/abs/2405.15545. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_15545/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Progress Function and Smooth Building Blocks for the Carmon Hard Function

Coordinate progress measure `prog`, smooth threshold function `carmonPsi` ($\Psi$), and scaled
Gaussian antiderivative `carmonPhi` ($\Phi$) with their first two derivatives and sharp global
analytic bounds, used to build the Carmon–Duchi–Hinder–Sidford zero-chain objective.

## Main declarations

* `Papers.arxiv_2405_15545.prog`: 1-based index of the last nonzero coordinate (`0` at `0`),
  together with `prog_def`, `prog_le_iff`, `coord_eq_zero_of_prog_le`,
  `lt_prog_of_coord_ne_zero`, `prog_le`, `prog_zero`, `prog_eq_zero_iff`, `prog_smul_le`,
  `prog_smul_of_ne_zero`, `prog_neg`, `prog_add_le`, and `prog_le_of_supp_subset`.
* `Papers.arxiv_2405_15545.carmonPsi`, `Papers.arxiv_2405_15545.carmonPsiDeriv`,
  `Papers.arxiv_2405_15545.carmonPsiDeriv2`: smooth threshold function $\Psi$ and its first two
  derivatives across $\mathbb{R}$, with monotonicity and sharp bounds `carmonPsiDeriv_le`
  ($\le 446/100$) and `abs_carmonPsiDeriv2_le` ($\le 3242/100$).
* `Papers.arxiv_2405_15545.carmonPhi`, `Papers.arxiv_2405_15545.carmonPhiDeriv`,
  `Papers.arxiv_2405_15545.carmonPhiDeriv2`: scaled Gaussian antiderivative $\Phi$ and its
  first two derivatives, with Gaussian upper bounds `carmonPhi_le`, `carmonPhi_sub_le`, lower
  derivative bound `one_lt_carmonPhiDeriv_of_abs_lt_one`, and `abs_carmonPhiDeriv2_le_one`.

## Source correspondence

From `neurips_2024.tex` (`arXiv:2405.15545`), Section
`\label{sec:worst_case}`: `prog`, `carmonPsi`, and `carmonPhi`. At $x = 1/2$ the piecewise display
assigns the continuous limit value $0$ (`if x ≤ 1 / 2 then 0 else ...`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2405_15545

/-! ### Progress function `prog` -/

section Prog

/-- Progress of a vector `x : EuclideanSpace ℝ (Fin T)`, defined as the maximum of
`{0} ∪ {i.1 + 1 | i : Fin T, x i ≠ 0}` (1-based index of the last nonzero coordinate, or `0` when
`x = 0`). -/
def prog {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) : ℕ :=
  (Finset.univ.filter fun i : Fin T ↦ x i ≠ 0).sup fun i : Fin T ↦ i.1 + 1

/-- Defining formula for `Papers.arxiv_2405_15545.prog`. -/
theorem prog_def {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) :
    prog x = (Finset.univ.filter fun i : Fin T ↦ x i ≠ 0).sup fun i : Fin T ↦ i.1 + 1 := by rfl

/-- Characterization of `prog x ≤ k`: all coordinates with index `≥ k` vanish. -/
@[simp, grind =]
theorem prog_le_iff {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {k : ℕ} :
    prog x ≤ k ↔ ∀ i : Fin T, k ≤ i.1 → x i = 0 := by
  rw [prog_def, Finset.sup_le_iff]
  constructor
  · intro h i hi
    by_contra hne
    have hlt := h i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
    omega
  · intro h i hi
    have hne : x i ≠ 0 := (Finset.mem_filter.1 hi).2
    by_contra hgt
    exact hne (h i (by omega))

/-- Every coordinate at index `i.1 ≥ prog x` is zero. -/
theorem coord_eq_zero_of_prog_le {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} (i : Fin T)
    (hi : prog x ≤ i.1) : x i = 0 :=
  (prog_le_iff.1 le_rfl) i hi

/-- Every nonzero coordinate of `x` has index strictly less than `prog x`. -/
theorem lt_prog_of_coord_ne_zero {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} {i : Fin T}
    (hi : x i ≠ 0) : i.1 < prog x := by
  by_contra hge
  exact hi (coord_eq_zero_of_prog_le i (not_lt.1 hge))

/-- The progress of any vector in `EuclideanSpace ℝ (Fin T)` is at most `T`. -/
theorem prog_le {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) : prog x ≤ T :=
  prog_le_iff.2 fun i hi ↦ absurd i.2 (not_lt.2 hi)

/-- The zero vector has progress `0`. -/
@[simp, grind =]
theorem prog_zero {T : ℕ} : prog (0 : EuclideanSpace ℝ (Fin T)) = 0 := by
  rw [← Nat.le_zero, prog_le_iff]
  intro _ _
  rfl

/-- A vector has progress `0` if and only if it is the zero vector. -/
@[simp, grind =]
theorem prog_eq_zero_iff {T : ℕ} {x : EuclideanSpace ℝ (Fin T)} : prog x = 0 ↔ x = 0 := by
  rw [← Nat.le_zero, prog_le_iff]
  exact ⟨fun h ↦ by ext i; exact h i (Nat.zero_le _), fun h i _ ↦ by rw [h]; rfl⟩

/-- Scalar multiplication does not increase progress. -/
theorem prog_smul_le {T : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin T)) : prog (c • x) ≤ prog x := by
  rw [prog_le_iff]
  intro i hi
  simp [coord_eq_zero_of_prog_le i hi]

/-- Multiplying by a nonzero scalar preserves progress. -/
theorem prog_smul_of_ne_zero {T : ℕ} {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin T)) :
    prog (c • x) = prog x := by
  refine le_antisymm (prog_smul_le c x) ?_
  have h := prog_smul_le c⁻¹ (c • x)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h

/-- Negation preserves progress. -/
@[simp, grind =]
theorem prog_neg {T : ℕ} (x : EuclideanSpace ℝ (Fin T)) : prog (-x) = prog x := by
  simpa using prog_smul_of_ne_zero (by norm_num : (-1 : ℝ) ≠ 0) x

/-- The progress of a sum is at most the maximum of the summands' progresses. -/
theorem prog_add_le {T : ℕ} (x y : EuclideanSpace ℝ (Fin T)) :
    prog (x + y) ≤ max (prog x) (prog y) := by
  rw [prog_le_iff]
  intro i hi
  rw [PiLp.add_apply, coord_eq_zero_of_prog_le i (le_trans (le_max_left _ _) hi),
    coord_eq_zero_of_prog_le i (le_trans (le_max_right _ _) hi), add_zero]

/-- Support inclusion implies progress inequality. -/
theorem prog_le_of_supp_subset {T : ℕ} {x y : EuclideanSpace ℝ (Fin T)}
    (h : ∀ i : Fin T, x i ≠ 0 → y i ≠ 0) : prog x ≤ prog y := by
  rw [prog_le_iff]
  intro i hi
  by_contra hxi
  exact h i hxi (coord_eq_zero_of_prog_le i hi)

end Prog

/-! ### Smooth threshold function `carmonPsi` -/

section CarmonPsi

private lemma pow_mul_exp_neg_le {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    s ^ (m + 1) * Real.exp (-s) ≤ (m + 1 : ℝ) ^ (m + 1) := by
  have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have h1 : s / (m + 1 : ℝ) ≤ Real.exp (s / (m + 1 : ℝ)) := by
    linarith [Real.add_one_le_exp (s / (m + 1 : ℝ))]
  have h2 : (s / (m + 1 : ℝ)) ^ (m + 1) ≤ (Real.exp (s / (m + 1 : ℝ))) ^ (m + 1) :=
    pow_le_pow_left₀ (div_nonneg hs hm.le) h1 (m + 1)
  rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ hm.ne', div_pow] at h2
  have h3 : s ^ (m + 1) ≤ Real.exp s * (m + 1 : ℝ) ^ (m + 1) :=
    (div_le_iff₀ (pow_pos hm (m + 1))).1 h2
  calc s ^ (m + 1) * Real.exp (-s)
      ≤ Real.exp s * (m + 1 : ℝ) ^ (m + 1) * Real.exp (-s) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = (m + 1 : ℝ) ^ (m + 1) * (Real.exp s * Real.exp (-s)) := by ring
    _ = (m + 1 : ℝ) ^ (m + 1) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Smooth nondecreasing threshold function $\Psi : \mathbb{R} \to \mathbb{R}$ vanishing on
$(-\infty, 1/2]$ and equal to $\exp(1 - (2x - 1)^{-2})$ for $x > 1/2$. -/
def carmonPsi (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 0 else Real.exp (1 - (2 * x - 1)⁻¹ ^ 2)

/-- Defining formula for `carmonPsi`. -/
theorem carmonPsi_def (x : ℝ) :
    carmonPsi x = if x ≤ 1 / 2 then 0 else Real.exp (1 - (2 * x - 1)⁻¹ ^ 2) := by rfl

/-- `carmonPsi` vanishes on `(-∞, 1/2]`. -/
theorem carmonPsi_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : carmonPsi x = 0 := by
  rw [carmonPsi_def, ite_eq_left_iff.2 fun h ↦ absurd hx h]

/-- Formula for `carmonPsi` on `(1/2, ∞)`. -/
theorem carmonPsi_of_half_lt {x : ℝ} (hx : 1 / 2 < x) :
    carmonPsi x = Real.exp (1 - (2 * x - 1)⁻¹ ^ 2) := by
  rw [carmonPsi_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hx)]

/-- `carmonPsi 0 = 0`. -/
@[simp, grind =]
theorem carmonPsi_zero : carmonPsi 0 = 0 := carmonPsi_of_le_half (by norm_num)

/-- `carmonPsi 1 = 1`. -/
@[simp, grind =]
theorem carmonPsi_one : carmonPsi 1 = 1 := by
  rw [carmonPsi_of_half_lt (by norm_num)]; norm_num

/-- `carmonPsi` is everywhere nonnegative. -/
theorem carmonPsi_nonneg (x : ℝ) : 0 ≤ carmonPsi x := by
  rw [carmonPsi_def]
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

/-- `carmonPsi` is globally bounded above by `Real.exp 1`. -/
theorem carmonPsi_le_exp_one (x : ℝ) : carmonPsi x ≤ Real.exp 1 := by
  rw [carmonPsi_def]
  split_ifs
  · exact (Real.exp_pos 1).le
  · exact Real.exp_le_exp.2 (sub_le_self 1 (sq_nonneg _))

/-- `carmonPsi` is monotone nondecreasing on `ℝ`. -/
theorem carmonPsi_mono : Monotone carmonPsi := by
  intro x y hxy
  by_cases hx : x ≤ 1 / 2
  · rw [carmonPsi_of_le_half hx]; exact carmonPsi_nonneg y
  · have hx' : 1 / 2 < x := not_le.1 hx
    rw [carmonPsi_of_half_lt hx', carmonPsi_of_half_lt (hx'.trans_le hxy)]
    refine Real.exp_le_exp.2 (sub_le_sub_left ?_ 1)
    exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) (inv_anti₀ (by linarith) (by linarith)) 2

/-- Explicit first derivative $\Psi'$ of `carmonPsi`. -/
def carmonPsiDeriv (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 0 else 4 * (2 * x - 1)⁻¹ ^ 3 * Real.exp (1 - (2 * x - 1)⁻¹ ^ 2)

/-- Defining formula for `carmonPsiDeriv`. -/
theorem carmonPsiDeriv_def (x : ℝ) :
    carmonPsiDeriv x =
      if x ≤ 1 / 2 then 0 else 4 * (2 * x - 1)⁻¹ ^ 3 * Real.exp (1 - (2 * x - 1)⁻¹ ^ 2) := by rfl

/-- `carmonPsiDeriv` vanishes on `(-∞, 1/2]`. -/
theorem carmonPsiDeriv_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : carmonPsiDeriv x = 0 := by
  rw [carmonPsiDeriv_def, ite_eq_left_iff.2 fun h ↦ absurd hx h]

/-- `carmonPsiDeriv 0 = 0`. -/
@[simp, grind =]
theorem carmonPsiDeriv_zero : carmonPsiDeriv 0 = 0 := carmonPsiDeriv_of_le_half (by norm_num)

/-- `carmonPsiDeriv` is everywhere nonnegative. -/
theorem carmonPsiDeriv_nonneg (x : ℝ) : 0 ≤ carmonPsiDeriv x := by
  rw [carmonPsiDeriv_def]
  split_ifs with hx
  · exact le_rfl
  · have hu : 0 < 2 * x - 1 := by linarith
    positivity

private lemma hasDerivAt_inv_two_mul_sub_one {x : ℝ} (hx : 1 / 2 < x) :
    HasDerivAt (fun t : ℝ ↦ (2 * t - 1)⁻¹) (-(2 * (2 * x - 1)⁻¹ ^ 2)) x := by
  have hu : 2 * x - 1 ≠ 0 := by linarith
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  convert hlin.inv hu using 1
  field_simp [hu]

/-- `carmonPsi` is everywhere differentiable on `ℝ` with derivative `carmonPsiDeriv`. -/
theorem hasDerivAt_carmonPsi (x : ℝ) : HasDerivAt carmonPsi (carmonPsiDeriv x) x := by
  rcases lt_trichotomy x (1 / 2) with hx | rfl | hx
  · rw [carmonPsiDeriv_of_le_half hx.le]
    have hev : carmonPsi =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with t ht using carmonPsi_of_le_half ht.le
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [carmonPsiDeriv_of_le_half le_rfl, hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm (a := fun y : ℝ ↦ 4 * Real.exp 1 * |y - 1 / 2|) ?_ ?_
    · intro y
      rw [slope_def_field, carmonPsi_of_le_half le_rfl, sub_zero]
      by_cases hy : y ≤ 1 / 2
      · rw [carmonPsi_of_le_half hy, zero_div, norm_zero]; positivity
      · have hy' : 1 / 2 < y := not_le.1 hy
        have hbound : (2 * y - 1)⁻¹ ^ 2 * Real.exp (-((2 * y - 1)⁻¹ ^ 2)) ≤ 1 := by
          simpa using pow_mul_exp_neg_le (sq_nonneg (2 * y - 1)⁻¹) 0
        rw [carmonPsi_of_half_lt hy',
          Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith)),
          abs_of_pos (sub_pos.2 hy'), Real.exp_sub]
        have hEq : Real.exp 1 / Real.exp ((2 * y - 1)⁻¹ ^ 2) / (y - 1 / 2) =
            4 * Real.exp 1 * (y - 1 / 2) *
              ((2 * y - 1)⁻¹ ^ 2 * Real.exp (-((2 * y - 1)⁻¹ ^ 2))) := by
          have hyne : y - 1 / 2 ≠ 0 := by linarith
          rw [Real.exp_neg, show 2 * y - 1 = 2 * (y - 1 / 2) by ring]
          field_simp [hyne]; ring
        rw [hEq]
        exact mul_le_of_le_one_right (by positivity) hbound
    · have hcont : ContinuousAt (fun y : ℝ ↦ 4 * Real.exp 1 * |y - 1 / 2|) (1 / 2) :=
        (by fun_prop : Continuous _).continuousAt
      have h0 : 4 * Real.exp 1 * |(1 / 2 : ℝ) - 1 / 2| = 0 := by simp
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · rw [carmonPsiDeriv_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hx)]
    have hev : carmonPsi =ᶠ[𝓝 x] fun t ↦ Real.exp (1 - (2 * t - 1)⁻¹ ^ 2) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using carmonPsi_of_half_lt ht
    have hpow : HasDerivAt (fun t : ℝ ↦ 1 - (2 * t - 1)⁻¹ ^ 2) (4 * (2 * x - 1)⁻¹ ^ 3) x := by
      convert ((hasDerivAt_inv_two_mul_sub_one hx).pow 2).const_sub 1 using 1; ring
    refine (hpow.exp.congr_of_eventuallyEq hev).congr_deriv ?_; ring

/-- Sharp global upper bound `carmonPsiDeriv x ≤ 446 / 100`. -/
theorem carmonPsiDeriv_le (x : ℝ) : carmonPsiDeriv x ≤ 446 / 100 := by
  rw [carmonPsiDeriv_def]
  split_ifs with hx
  · norm_num
  · have hu : 0 < 2 * x - 1 := by linarith
    set v : ℝ := (2 * x - 1)⁻¹
    have hv : 0 < v := inv_pos.2 hu
    set s : ℝ := v ^ 2
    have h3 : (2 * s / 3) ^ 3 ≤ Real.exp (2 * s - 3) := by
      have h1 : 2 * s / 3 ≤ Real.exp (2 * s / 3 - 1) := by
        linarith [Real.add_one_le_exp (2 * s / 3 - 1)]
      have hpow := pow_le_pow_left₀ (by positivity) h1 3
      rw [← Real.exp_nat_mul] at hpow
      convert hpow using 2; push_cast; ring
    have hsq_bound : (4 * v ^ 3 * Real.exp (1 - v ^ 2)) ^ 2 ≤ 54 * Real.exp (-1) := by
      have hlhs : (4 * v ^ 3 * Real.exp (1 - v ^ 2)) ^ 2 =
          54 * (2 * s / 3) ^ 3 * Real.exp (2 - 2 * s) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul,
          show (2 : ℕ) * (1 - v ^ 2) = 2 - 2 * s by push_cast; simp [s]; ring]
        simp only [s]; ring
      rw [hlhs]
      calc 54 * (2 * s / 3) ^ 3 * Real.exp (2 - 2 * s)
          ≤ 54 * Real.exp (2 * s - 3) * Real.exp (2 - 2 * s) := by gcongr
        _ = 54 * Real.exp (-1) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    have h54 : 54 * Real.exp (-1) ≤ (446 / 100 : ℝ) ^ 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 1)]
      nlinarith [Real.exp_one_gt_d9]
    have hnn : 0 ≤ 4 * v ^ 3 * Real.exp (1 - v ^ 2) := by positivity
    nlinarith [sq_nonneg (4 * v ^ 3 * Real.exp (1 - v ^ 2) - 446 / 100)]

/-- Explicit second derivative $\Psi''$ of `carmonPsi`. -/
def carmonPsiDeriv2 (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then 0
  else 8 * (2 * (2 * x - 1)⁻¹ ^ 6 - 3 * (2 * x - 1)⁻¹ ^ 4) * Real.exp (1 - (2 * x - 1)⁻¹ ^ 2)

/-- Defining formula for `carmonPsiDeriv2`. -/
theorem carmonPsiDeriv2_def (x : ℝ) :
    carmonPsiDeriv2 x =
      if x ≤ 1 / 2 then 0
      else 8 * (2 * (2 * x - 1)⁻¹ ^ 6 - 3 * (2 * x - 1)⁻¹ ^ 4) *
        Real.exp (1 - (2 * x - 1)⁻¹ ^ 2) := by rfl

/-- `carmonPsiDeriv2` vanishes on `(-∞, 1/2]`. -/
theorem carmonPsiDeriv2_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : carmonPsiDeriv2 x = 0 := by
  rw [carmonPsiDeriv2_def, ite_eq_left_iff.2 fun h ↦ absurd hx h]

/-- `carmonPsiDeriv` is everywhere differentiable on `ℝ` with derivative `carmonPsiDeriv2`. -/
theorem hasDerivAt_carmonPsiDeriv (x : ℝ) : HasDerivAt carmonPsiDeriv (carmonPsiDeriv2 x) x := by
  rcases lt_trichotomy x (1 / 2) with hx | rfl | hx
  · rw [carmonPsiDeriv2_of_le_half hx.le]
    have hev : carmonPsiDeriv =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with t ht using carmonPsiDeriv_of_le_half ht.le
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [carmonPsiDeriv2_of_le_half le_rfl, hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm (a := fun y : ℝ ↦ 864 * Real.exp 1 * (y - 1 / 2) ^ 2) ?_ ?_
    · intro y
      rw [slope_def_field, carmonPsiDeriv_of_le_half le_rfl, sub_zero]
      by_cases hy : y ≤ 1 / 2
      · rw [carmonPsiDeriv_of_le_half hy, zero_div, norm_zero]; positivity
      · have hy' : 1 / 2 < y := not_le.1 hy
        have hu : 0 < 2 * y - 1 := by linarith
        set s : ℝ := (2 * y - 1)⁻¹ ^ 2
        have hbound : s ^ 3 * Real.exp (-s) ≤ 27 := by
          have h := pow_mul_exp_neg_le (sq_nonneg (2 * y - 1)⁻¹) 2
          have h27 : ((2 : ℕ) + 1 : ℝ) ^ (2 + 1) = 27 := by norm_num
          simpa only [s, h27] using h
        rw [carmonPsiDeriv_def, ite_eq_right_iff.2 fun h ↦ absurd h hy,
          Real.norm_of_nonneg (div_nonneg (by positivity) (by linarith))]
        have hEq : 4 * (2 * y - 1)⁻¹ ^ 3 * Real.exp (1 - (2 * y - 1)⁻¹ ^ 2) / (y - 1 / 2) =
            32 * Real.exp 1 * (y - 1 / 2) ^ 2 * (s ^ 3 * Real.exp (-s)) := by
          have hyne : y - 1 / 2 ≠ 0 := by linarith
          rw [show 1 - (2 * y - 1)⁻¹ ^ 2 = 1 + -s by simp [s, sub_eq_add_neg], Real.exp_add]
          simp only [s, show 2 * y - 1 = 2 * (y - 1 / 2) by ring]
          field_simp [hyne]; ring
        rw [hEq]
        calc 32 * Real.exp 1 * (y - 1 / 2) ^ 2 * (s ^ 3 * Real.exp (-s))
            ≤ 32 * Real.exp 1 * (y - 1 / 2) ^ 2 * 27 :=
              mul_le_mul_of_nonneg_left hbound (by positivity)
          _ = 864 * Real.exp 1 * (y - 1 / 2) ^ 2 := by ring
    · have hcont : ContinuousAt (fun y : ℝ ↦ 864 * Real.exp 1 * (y - 1 / 2) ^ 2) (1 / 2) :=
        (by fun_prop : Continuous _).continuousAt
      have h0 : 864 * Real.exp 1 * ((1 / 2 : ℝ) - 1 / 2) ^ 2 = 0 := by simp
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · rw [carmonPsiDeriv2_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 hx)]
    have hev : carmonPsiDeriv =ᶠ[𝓝 x]
        fun t ↦ 4 * (2 * t - 1)⁻¹ ^ 3 * Real.exp (1 - (2 * t - 1)⁻¹ ^ 2) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [carmonPsiDeriv_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 ht)]
    have hv := hasDerivAt_inv_two_mul_sub_one hx
    have hpref : HasDerivAt (fun t : ℝ ↦ 4 * (2 * t - 1)⁻¹ ^ 3)
        (-24 * (2 * x - 1)⁻¹ ^ 4) x := by
      convert (hv.pow 3).const_mul (4 : ℝ) using 1; ring
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (1 - (2 * t - 1)⁻¹ ^ 2))
        (4 * (2 * x - 1)⁻¹ ^ 3 * Real.exp (1 - (2 * x - 1)⁻¹ ^ 2)) x := by
      have hpow : HasDerivAt (fun t : ℝ ↦ 1 - (2 * t - 1)⁻¹ ^ 2) (4 * (2 * x - 1)⁻¹ ^ 3) x := by
        convert (hv.pow 2).const_sub 1 using 1; ring
      convert hpow.exp using 1; ring
    refine ((hpref.mul hexp).congr_of_eventuallyEq hev).congr_deriv ?_; ring

private lemma psiDeriv2_poly_exp_le {s : ℝ} (hs : 3 / 2 ≤ s) :
    8 * (2 * s ^ 3 - 3 * s ^ 2) * Real.exp (1 - s) ≤ 3242 / 100 := by
  let g : ℝ → ℝ := fun t ↦ (2 * t ^ 3 - 3 * t ^ 2) * Real.exp (-t)
  let s0 : ℝ := (9 + Real.sqrt 33) / 4
  have hsqrt_lo : (5.744 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_hi : Real.sqrt 33 < (5.748 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0_lo : (3.686 : ℝ) < s0 := by simp only [s0]; linarith
  have hs0_hi : s0 < (3.687 : ℝ) := by simp only [s0]; linarith
  have hsq33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hs0_quad : 2 * s0 ^ 2 - 9 * s0 + 6 = 0 := by simp only [s0]; nlinarith
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-(t * (2 * t ^ 2 - 9 * t + 6)) * Real.exp (-t)) t := by
    intro t
    have hp : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 3 - 3 * u ^ 2) (6 * t ^ 2 - 6 * t) t := by
      have h1 := ((hasDerivAt_pow 3 t).const_mul (2 : ℝ)).sub
        ((hasDerivAt_pow 2 t).const_mul (3 : ℝ))
      exact h1.congr_deriv (by ring)
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    exact (hp.mul he).congr_deriv (by ring)
  have hquad_fac : ∀ t : ℝ, 2 * t ^ 2 - 9 * t + 6 =
      2 * (t - s0) * (t - (9 - Real.sqrt 33) / 4) := fun t ↦ by simp only [s0]; nlinarith
  have hgs_le_gs0 : g s ≤ g s0 := by
    rcases le_total s s0 with hle | hge
    · have hmono : MonotoneOn g (Icc (3 / 2) s0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hg_deriv t).deriv, hquad_fac t]
        have ht0 : 0 ≤ t := by linarith [ht.1]
        have ht1 : t - s0 ≤ 0 := sub_nonpos.2 ht.2.le
        have ht2 : 0 ≤ t - (9 - Real.sqrt 33) / 4 := by linarith [ht.1, hsqrt_lo]
        have hfac_np : 2 * (t - s0) * (t - (9 - Real.sqrt 33) / 4) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ht1) ht2
        have hneg_nn : 0 ≤ -(t * (2 * (t - s0) * (t - (9 - Real.sqrt 33) / 4))) :=
          neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos ht0 hfac_np)
        exact mul_nonneg hneg_nn (Real.exp_pos _).le
      exact hmono ⟨hs, hle⟩ ⟨by linarith, le_rfl⟩ hle
    · have hanti : AntitoneOn g (Ici s0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici _)
          (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [interior_Ici] at ht
        rw [(hg_deriv t).deriv, hquad_fac t]
        have hts0 : s0 < t := ht
        have ht0 : 0 ≤ t := by linarith [hts0, hs0_lo]
        have ht1 : 0 ≤ t - s0 := sub_nonneg.2 hts0.le
        have ht2 : 0 ≤ t - (9 - Real.sqrt 33) / 4 := by linarith [hts0, hs0_lo, hsqrt_lo]
        have hfac_nn : 0 ≤ 2 * (t - s0) * (t - (9 - Real.sqrt 33) / 4) := by positivity
        have hneg_np : -(t * (2 * (t - s0) * (t - (9 - Real.sqrt 33) / 4))) ≤ 0 :=
          neg_nonpos.2 (mul_nonneg ht0 hfac_nn)
        exact mul_nonpos_of_nonpos_of_nonneg hneg_np (Real.exp_pos _).le
      exact hanti le_rfl hge hge
  have hpoly_s0 : 2 * s0 ^ 3 - 3 * s0 ^ 2 = 21 * s0 - 18 := by
    have : 2 * s0 ^ 3 - 3 * s0 ^ 2 - (21 * s0 - 18) =
        (s0 + 3) * (2 * s0 ^ 2 - 9 * s0 + 6) := by ring
    rw [hs0_quad, mul_zero] at this; linarith
  have hexp_frac : (1.9855 : ℝ) ≤ Real.exp (686 / 1000) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 686 / 1000) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have hexp_2686 : (2.7182818283 : ℝ) ^ 2 * 1.9855 ≤ Real.exp (2686 / 1000) := by
    have he2 : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 2 := by
      have hsq := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hsq
    rw [show Real.exp (2686 / 1000) = Real.exp 2 * Real.exp (686 / 1000) by
      rw [← Real.exp_add]; norm_num]
    exact mul_le_mul he2 hexp_frac (by norm_num) (Real.exp_pos 2).le
  have hexp_s0 : Real.exp (1 - s0) ≤ (Real.exp (2686 / 1000))⁻¹ := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
  have hlhs_eq : 8 * (2 * s ^ 3 - 3 * s ^ 2) * Real.exp (1 - s) = 8 * Real.exp 1 * g s := by
    simp only [g]; rw [show 1 - s = 1 + -s by ring, Real.exp_add]; ring
  rw [hlhs_eq]
  calc 8 * Real.exp 1 * g s
      ≤ 8 * Real.exp 1 * g s0 := mul_le_mul_of_nonneg_left hgs_le_gs0 (by positivity)
    _ = 8 * (21 * s0 - 18) * Real.exp (1 - s0) := by
        simp only [g]; rw [hpoly_s0, show 1 - s0 = 1 + -s0 by ring, Real.exp_add]; ring
    _ ≤ 8 * (21 * 3.687 - 18) * (Real.exp (2686 / 1000))⁻¹ :=
        mul_le_mul (by linarith) hexp_s0 (Real.exp_pos _).le (by norm_num)
    _ ≤ 3242 / 100 := by rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; nlinarith

/-- Sharp global upper bound `|carmonPsiDeriv2 x| ≤ 3242 / 100`. -/
theorem abs_carmonPsiDeriv2_le (x : ℝ) : |carmonPsiDeriv2 x| ≤ 3242 / 100 := by
  rw [carmonPsiDeriv2_def]
  split_ifs with hx
  · norm_num
  · set s : ℝ := (2 * x - 1)⁻¹ ^ 2
    have hs : 0 ≤ s := sq_nonneg _
    rw [show 8 * (2 * (2 * x - 1)⁻¹ ^ 6 - 3 * (2 * x - 1)⁻¹ ^ 4) *
        Real.exp (1 - (2 * x - 1)⁻¹ ^ 2) =
        8 * (2 * s ^ 3 - 3 * s ^ 2) * Real.exp (1 - s) by simp only [s]; ring]
    rcases le_or_gt (3 / 2 : ℝ) s with hge | hlt
    · have hnn : 0 ≤ 8 * (2 * s ^ 3 - 3 * s ^ 2) * Real.exp (1 - s) :=
        mul_nonneg (mul_nonneg (by norm_num) (by
          rw [show 2 * s ^ 3 - 3 * s ^ 2 = s ^ 2 * (2 * s - 3) by ring]
          exact mul_nonneg (sq_nonneg s) (by linarith))) (Real.exp_pos _).le
      rw [abs_of_nonneg hnn]
      exact psiDeriv2_poly_exp_le hge
    · have hnp : 8 * (2 * s ^ 3 - 3 * s ^ 2) * Real.exp (1 - s) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by
          rw [show 2 * s ^ 3 - 3 * s ^ 2 = s ^ 2 * (2 * s - 3) by ring]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) (by linarith))) (Real.exp_pos _).le
      rw [abs_of_nonpos hnp, show -(8 * (2 * s ^ 3 - 3 * s ^ 2) * Real.exp (1 - s)) =
          8 * (3 * s ^ 2 - 2 * s ^ 3) * Real.exp (1 - s) by ring]
      have hpoly1 : 3 * s ^ 2 - 2 * s ^ 3 ≤ 1 := by
        have hnn : 0 ≤ (s - 1) ^ 2 * (2 * s + 1) := mul_nonneg (sq_nonneg _) (by linarith)
        linarith
      have h1 : 8 * (3 * s ^ 2 - 2 * s ^ 3) * Real.exp (1 - s) ≤ 8 * 1 * Real.exp 1 :=
        mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by norm_num)
      linarith [Real.exp_one_lt_d9]

end CarmonPsi

/-! ### Scaled Gaussian antiderivative `carmonPhi` -/

section CarmonPhi

private lemma integrable_exp_neg_sq_div_two :
    Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2)) := by
  convert integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) using 1
  ext t; congr 1; ring

private lemma integral_Iic_exp_eq_add_intervalIntegral (x : ℝ) :
    (∫ t in Iic x, Real.exp (-(t ^ 2) / 2)) =
      (∫ t in Iic (0 : ℝ), Real.exp (-(t ^ 2) / 2)) +
        ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2) / 2) := by
  have hint := integrable_exp_neg_sq_div_two
  rcases le_total 0 x with hx | hx
  · rw [intervalIntegral.integral_of_le hx, ← setIntegral_union
        (disjoint_left.2 fun _ (ht1 : _ ≤ 0) (ht2 : 0 < _ ∧ _) ↦ not_lt.2 ht1 ht2.1)
        measurableSet_Ioc hint.integrableOn hint.integrableOn, Iic_union_Ioc_eq_Iic hx]
  · rw [intervalIntegral.integral_of_ge hx]
    have hunion : (∫ t in Iic (0 : ℝ), Real.exp (-(t ^ 2) / 2)) =
        (∫ t in Iic x, Real.exp (-(t ^ 2) / 2)) + ∫ t in Ioc x 0, Real.exp (-(t ^ 2) / 2) := by
      rw [← setIntegral_union
        (disjoint_left.2 fun _ (ht1 : _ ≤ x) (ht2 : x < _ ∧ _) ↦ not_lt.2 ht1 ht2.1)
        measurableSet_Ioc hint.integrableOn hint.integrableOn, Iic_union_Ioc_eq_Iic hx]
    linarith

/-- Scaled Gaussian antiderivative $\Phi(x) = \sqrt{e} \int_{-\infty}^{x} e^{-t^2 / 2}\,dt$. -/
def carmonPhi (x : ℝ) : ℝ :=
  Real.sqrt (Real.exp 1) * ∫ t in Iic x, Real.exp (-(t ^ 2) / 2)

/-- Defining formula for `carmonPhi`. -/
theorem carmonPhi_def (x : ℝ) :
    carmonPhi x = Real.sqrt (Real.exp 1) * ∫ t in Iic x, Real.exp (-(t ^ 2) / 2) := by rfl

/-- `carmonPhi` is everywhere strictly positive. -/
theorem carmonPhi_pos (x : ℝ) : 0 < carmonPhi x := by
  rw [carmonPhi_def]
  refine mul_pos (Real.sqrt_pos.2 (Real.exp_pos 1)) ?_
  have hint := integrable_exp_neg_sq_div_two
  have hle : (∫ t in Icc (x - 1) x, Real.exp (-(t ^ 2) / 2)) ≤
      ∫ t in Iic x, Real.exp (-(t ^ 2) / 2) :=
    setIntegral_mono_set hint.integrableOn (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ ht ↦ ht.2)
  have hlow : (∫ _t in Icc (x - 1) x, Real.exp (-((max |x - 1| |x|) ^ 2) / 2)) ≤
      ∫ t in Icc (x - 1) x, Real.exp (-(t ^ 2) / 2) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
      measurableSet_Icc fun t ht ↦ Real.exp_le_exp.2 ?_
    have habs : |t| ≤ max |x - 1| |x| := abs_le.2
      ⟨by linarith [neg_abs_le (x - 1), le_max_left |x - 1| |x|, ht.1],
       by linarith [le_abs_self x, le_max_right |x - 1| |x|, ht.2]⟩
    have hsq : t ^ 2 ≤ (max |x - 1| |x|) ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) habs 2
    linarith
  have hconst : (∫ _t in Icc (x - 1) x, Real.exp (-((max |x - 1| |x|) ^ 2) / 2)) =
      Real.exp (-((max |x - 1| |x|) ^ 2) / 2) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]; simp
  linarith [Real.exp_pos (-((max |x - 1| |x|) ^ 2) / 2)]

/-- Global Gaussian upper bound `carmonPhi x ≤ √(2 * π * e)`. -/
theorem carmonPhi_le (x : ℝ) : carmonPhi x ≤ Real.sqrt (2 * Real.pi * Real.exp 1) := by
  rw [carmonPhi_def]
  have hle : (∫ t in Iic x, Real.exp (-(t ^ 2) / 2)) ≤ ∫ t : ℝ, Real.exp (-(t ^ 2) / 2) :=
    setIntegral_le_integral integrable_exp_neg_sq_div_two
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hgauss : (∫ t : ℝ, Real.exp (-(t ^ 2) / 2)) = Real.sqrt (2 * Real.pi) := by
    rw [show (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2)) =
        fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2) by ext t; congr 1; ring,
      integral_gaussian (1 / 2 : ℝ)]
    congr 1; ring
  calc Real.sqrt (Real.exp 1) * ∫ t in Iic x, Real.exp (-(t ^ 2) / 2)
      ≤ Real.sqrt (Real.exp 1) * Real.sqrt (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left (hle.trans_eq hgauss) (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 * Real.pi * Real.exp 1) := by
        rw [← Real.sqrt_mul (Real.exp_pos 1).le, mul_comm]

/-- Half-Gaussian increment bound `carmonPhi x - carmonPhi 0 ≤ √(π * e / 2)`. -/
theorem carmonPhi_sub_le (x : ℝ) :
    carmonPhi x - carmonPhi 0 ≤ Real.sqrt (Real.pi * Real.exp 1 / 2) := by
  rw [carmonPhi_def, carmonPhi_def, ← mul_sub, integral_Iic_exp_eq_add_intervalIntegral,
    add_sub_cancel_left]
  rcases le_total 0 x with hx | hx
  · rw [intervalIntegral.integral_of_le hx]
    have hle : (∫ t in Ioc 0 x, Real.exp (-(t ^ 2) / 2)) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2) / 2) :=
      setIntegral_mono_set integrable_exp_neg_sq_div_two.integrableOn
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall fun _ ht ↦ ht.1)
    have hgauss : (∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2) / 2)) = Real.sqrt (Real.pi / 2) := by
      rw [show (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2)) =
          fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2) by ext t; congr 1; ring,
        integral_gaussian_Ioi (1 / 2 : ℝ),
        show Real.pi / (1 / 2 : ℝ) = 2 ^ 2 * (Real.pi / 2) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    calc Real.sqrt (Real.exp 1) * ∫ t in Ioc 0 x, Real.exp (-(t ^ 2) / 2)
        ≤ Real.sqrt (Real.exp 1) * Real.sqrt (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left (hle.trans_eq hgauss) (Real.sqrt_nonneg _)
      _ = Real.sqrt (Real.pi * Real.exp 1 / 2) := by
          rw [← Real.sqrt_mul (Real.exp_pos 1).le]; congr 1; ring
  · rw [intervalIntegral.integral_of_ge hx]
    have hnn : 0 ≤ ∫ t in Ioc x 0, Real.exp (-(t ^ 2) / 2) :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (neg_nonpos.2 hnn)).trans
      (Real.sqrt_nonneg _)

/-- Explicit first derivative $\Phi'(x) = \sqrt{e}\, e^{-x^2 / 2}$ of `carmonPhi`. -/
def carmonPhiDeriv (x : ℝ) : ℝ :=
  Real.sqrt (Real.exp 1) * Real.exp (-(x ^ 2) / 2)

/-- Defining formula for `carmonPhiDeriv`. -/
theorem carmonPhiDeriv_def (x : ℝ) :
    carmonPhiDeriv x = Real.sqrt (Real.exp 1) * Real.exp (-(x ^ 2) / 2) := by rfl

/-- `carmonPhi` is everywhere differentiable on `ℝ` with derivative `carmonPhiDeriv`. -/
theorem hasDerivAt_carmonPhi (x : ℝ) : HasDerivAt carmonPhi (carmonPhiDeriv x) x := by
  have heq : carmonPhi = fun y : ℝ ↦
      Real.sqrt (Real.exp 1) *
        ((∫ t in Iic (0 : ℝ), Real.exp (-(t ^ 2) / 2)) +
          ∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2) / 2)) := by
    ext y; rw [carmonPhi_def, integral_Iic_exp_eq_add_intervalIntegral]
  rw [heq, carmonPhiDeriv_def]
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2)) := by fun_prop
  have hint : HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2) / 2))
      (Real.exp (-(x ^ 2) / 2)) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  exact (hint.const_add _).const_mul (Real.sqrt (Real.exp 1))

/-- `carmonPhiDeriv` is everywhere strictly positive. -/
theorem carmonPhiDeriv_pos (x : ℝ) : 0 < carmonPhiDeriv x :=
  mul_pos (Real.sqrt_pos.2 (Real.exp_pos 1)) (Real.exp_pos _)

/-- `carmonPhiDeriv` is globally bounded above by `√e`. -/
theorem carmonPhiDeriv_le (x : ℝ) : carmonPhiDeriv x ≤ Real.sqrt (Real.exp 1) :=
  mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x]))

private lemma sqrt_exp_one_eq : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
  rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos 1).le (Real.exp_pos _).le, ← Real.exp_nat_mul]
  norm_num

/-- For `|x| < 1`, `1 < carmonPhiDeriv x`. -/
theorem one_lt_carmonPhiDeriv_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : 1 < carmonPhiDeriv x := by
  rw [carmonPhiDeriv_def, sqrt_exp_one_eq, ← Real.exp_add, Real.one_lt_exp_iff]
  have hx2 : x ^ 2 < 1 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
  linarith

/-- Explicit second derivative $\Phi''(x) = -\sqrt{e}\, x\, e^{-x^2 / 2}$ of `carmonPhi`. -/
def carmonPhiDeriv2 (x : ℝ) : ℝ :=
  -Real.sqrt (Real.exp 1) * x * Real.exp (-(x ^ 2) / 2)

/-- Defining formula for `carmonPhiDeriv2`. -/
theorem carmonPhiDeriv2_def (x : ℝ) :
    carmonPhiDeriv2 x = -Real.sqrt (Real.exp 1) * x * Real.exp (-(x ^ 2) / 2) := by rfl

/-- `carmonPhiDeriv` is everywhere differentiable on `ℝ` with derivative `carmonPhiDeriv2`. -/
theorem hasDerivAt_carmonPhiDeriv (x : ℝ) : HasDerivAt carmonPhiDeriv (carmonPhiDeriv2 x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / 2) (-x) x :=
    ((hasDerivAt_pow 2 x).neg.div_const (2 : ℝ)).congr_deriv (by ring)
  rw [carmonPhiDeriv2_def]
  exact (h1.exp.const_mul (Real.sqrt (Real.exp 1))).congr_deriv (by ring)

/-- Global upper bound `|carmonPhiDeriv2 x| ≤ 1`. -/
theorem abs_carmonPhiDeriv2_le_one (x : ℝ) : |carmonPhiDeriv2 x| ≤ 1 := by
  rw [carmonPhiDeriv2_def, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.sqrt_pos.2 (Real.exp_pos 1)),
    abs_of_pos (Real.exp_pos _), sqrt_exp_one_eq]
  have ham : |x| ≤ Real.exp ((x ^ 2 - 1) / 2) := by
    have h1 : |x| ≤ (x ^ 2 + 1) / 2 := by
      have := sq_nonneg (|x| - 1); rw [sub_sq, sq_abs] at this; linarith
    linarith [Real.add_one_le_exp ((x ^ 2 - 1) / 2)]
  calc Real.exp (1 / 2) * |x| * Real.exp (-(x ^ 2) / 2)
      ≤ Real.exp (1 / 2) * Real.exp ((x ^ 2 - 1) / 2) * Real.exp (-(x ^ 2) / 2) := by gcongr
    _ = 1 := by
        rw [← Real.exp_add, ← Real.exp_add,
          show 1 / 2 + (x ^ 2 - 1) / 2 + -(x ^ 2) / 2 = 0 by ring, Real.exp_zero]

end CarmonPhi
end Papers.arxiv_2405_15545
end
