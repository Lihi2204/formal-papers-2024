/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Bonavia, S. Chockalingam, T. Cohen,
   "On the Nonlinear Eshelby Inclusion Problem and its Isomorphic Growth Limit",
   arXiv:2411.04948 (v1), https://arxiv.org/abs/2411.04948. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04948.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Isomorphic Limit of a Spheroidal Inclusion

Formalization of the spheroidal isomorphic growth limit under standard Lean axioms: spheroidal
reduction of ellipsoidal energy and pressure, critical-point equivalence via a strictly monotone
core, existence, uniqueness, strict global minimality, and monotonicity of
`isoSpheroidAspectRatio`, sphere/oblate/prolate classification, and asymptotic power laws and
unbounded pressure as `Φ₀ → ∞` and `Φ₀ → 0⁺`.

## Source correspondence

Corresponds to `arXiv:2411.04948v1`, Section 4.3 (Eqs. (44)–(47), Note 2, and Figure 7) and
Section 5.
-/

public section

namespace Papers.arxiv_2411_04948

noncomputable section

open Filter
open scoped Topology

/-! ### Spheroidal Reduction -/

/-- For an axisymmetric spheroid, `isoPsiMatrix 1 φ` reduces to `isoSpheroidPsiMatrix φ`. -/
theorem isoPsiMatrix_one_left (φ : ℝ) : isoPsiMatrix 1 φ = isoSpheroidPsiMatrix φ := by
  rw [isoPsiMatrix_def, isoSpheroidPsiMatrix_def]
  by_cases hφ : φ = 0 <;> simp [hφ]; field_simp [hφ]; ring

/-- For an axisymmetric spheroid, `isoPsiInclusion 1 Φ₀ 1 φ` simplifies for `Φ₀, φ ≥ 0`. -/
theorem isoPsiInclusion_one_left {Φ₀ φ : ℝ} (hΦ₀ : 0 ≤ Φ₀) (hφ : 0 ≤ φ) :
    isoPsiInclusion 1 Φ₀ 1 φ = 2 * (Φ₀ / φ) ^ (2 / 3 : ℝ) + (φ / Φ₀) ^ (4 / 3 : ℝ) - 3 := by
  rw [isoPsiInclusion_def,
    show 1 * φ ^ 2 / (1 * Φ₀ ^ 2) = (φ / Φ₀) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
    ← Real.rpow_mul (div_nonneg hφ hΦ₀), show (2 : ℝ) * (2 / 3 : ℝ) = 4 / 3 by norm_num]
  simp only [one_mul, one_pow]; ring

/-- For an axisymmetric spheroid, `isoPsiTotal 1 Φ₀ 1 φ = isoSpheroidPsiTotal Φ₀ φ`. -/
theorem isoPsiTotal_one_left {Φ₀ φ : ℝ} (hΦ₀ : 0 ≤ Φ₀) (hφ : 0 ≤ φ) :
    isoPsiTotal 1 Φ₀ 1 φ = isoSpheroidPsiTotal Φ₀ φ := by
  rw [isoPsiTotal_def, isoSpheroidPsiTotal_def, isoPsiMatrix_one_left,
    isoPsiInclusion_one_left hΦ₀ hφ]; ring

/-- For an axisymmetric spheroid, `isoPressureRatio 1 φ = isoSpheroidPressureRatio φ`. -/
theorem isoPressureRatio_one_left (φ : ℝ) :
    isoPressureRatio 1 φ = isoSpheroidPressureRatio φ := by
  rw [isoPressureRatio_def, isoPsiMatrix_one_left, isoSpheroidPsiMatrix_def,
    isoSpheroidPressureRatio_def]; ring

/-- The spheroidal isomorphic pressure ratio equals half of `isoSpheroidPsiMatrix φ`. -/
theorem isoSpheroidPressureRatio_eq_half_psiMatrix (φ : ℝ) :
    isoSpheroidPressureRatio φ = isoSpheroidPsiMatrix φ / 2 := by
  rw [isoSpheroidPressureRatio_def, isoSpheroidPsiMatrix_def]; ring

/-- The spheroidal isomorphic pressure ratio is never below `5 / 2`. -/
theorem five_halves_le_isoSpheroidPressureRatio (φ : ℝ) :
    5 / 2 ≤ isoSpheroidPressureRatio φ := by
  rw [isoSpheroidPressureRatio_def]
  linarith [show 0 ≤ (1 / 5 : ℝ) * (φ ^ 2 - 1) ^ 2 / φ ^ 2 by positivity]

/-- For `φ > 0`, `5 / 2 < isoSpheroidPressureRatio φ` if and only if `φ ≠ 1`. -/
theorem five_halves_lt_isoSpheroidPressureRatio_iff {φ : ℝ} (hφ : 0 < φ) :
    5 / 2 < isoSpheroidPressureRatio φ ↔ φ ≠ 1 := by
  rw [isoSpheroidPressureRatio_def]
  refine ⟨fun hlt heq ↦ by subst heq; norm_num at hlt, fun hne ↦ ?_⟩
  have hsq : φ ^ 2 - 1 ≠ 0 :=
    fun h0 ↦ hne ((sq_eq_one_iff.mp (sub_eq_zero.mp h0)).resolve_right (by linarith))
  linarith [show 0 < (1 / 5 : ℝ) * (φ ^ 2 - 1) ^ 2 / φ ^ 2 by positivity]

/-! ### Monotone Core, Polynomial Equivalence, and Derivatives -/

/-- Rescaled derivative core of `isoSpheroidPsiTotal Φ₀`, strictly monotone in `φ` and `Φ₀`. -/
def isoSpheroidMonotoneCore (Φ₀ φ : ℝ) : ℝ :=
  φ ^ (8 / 3 : ℝ) - φ ^ (-4 / 3 : ℝ) +
    (5 / 3 : ℝ) * Φ₀ ^ (-4 / 3 : ℝ) * φ ^ 2 - (5 / 3 : ℝ) * Φ₀ ^ (2 / 3 : ℝ)

/-- Definitional unfolding of `isoSpheroidMonotoneCore`. -/
theorem isoSpheroidMonotoneCore_def (Φ₀ φ : ℝ) :
    isoSpheroidMonotoneCore Φ₀ φ = φ ^ (8 / 3 : ℝ) - φ ^ (-4 / 3 : ℝ) +
      (5 / 3 : ℝ) * Φ₀ ^ (-4 / 3 : ℝ) * φ ^ 2 - (5 / 3 : ℝ) * Φ₀ ^ (2 / 3 : ℝ) := by rfl

private theorem strictMono_cube : StrictMono (fun x : ℝ ↦ x ^ 3) :=
  (by decide : Odd 3).strictMono_pow

private theorem cube_add_cube_lt_iff {a b : ℝ} : a ^ 3 + b ^ 3 < 0 ↔ a + b < 0 := by
  rw [show a ^ 3 + b ^ 3 < 0 ↔ a ^ 3 < (-b) ^ 3 by
    constructor <;> intro h <;> linarith [show (-b) ^ 3 = -b ^ 3 by ring],
    strictMono_cube.lt_iff_lt]
  constructor <;> intro h <;> linarith

private theorem mul_isoSpheroidMonotoneCore_eq {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ : 0 < φ) :
    3 * Φ₀ ^ (4 / 3 : ℝ) * φ ^ (4 / 3 : ℝ) * isoSpheroidMonotoneCore Φ₀ φ =
      3 * Φ₀ ^ (4 / 3 : ℝ) * (φ ^ 4 - 1) + 5 * φ ^ (4 / 3 : ℝ) * (φ ^ 2 - Φ₀ ^ 2) := by
  rw [isoSpheroidMonotoneCore_def]
  have hφ4 : φ ^ (4 / 3 : ℝ) * φ ^ (8 / 3 : ℝ) = φ ^ 4 := by rw [← Real.rpow_add hφ]; norm_num
  have hφ0 : φ ^ (4 / 3 : ℝ) * φ ^ (-4 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hφ]; norm_num
  have hΦ0 : Φ₀ ^ (4 / 3 : ℝ) * Φ₀ ^ (-4 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hΦ₀]; norm_num
  have hΦ2 : Φ₀ ^ (4 / 3 : ℝ) * Φ₀ ^ (2 / 3 : ℝ) = Φ₀ ^ 2 := by rw [← Real.rpow_add hΦ₀]; norm_num
  linear_combination (3 * Φ₀ ^ (4 / 3 : ℝ)) * hφ4 - (3 * Φ₀ ^ (4 / 3 : ℝ)) * hφ0 +
    (5 * φ ^ (4 / 3 : ℝ) * φ ^ 2) * hΦ0 - (5 * φ ^ (4 / 3 : ℝ)) * hΦ2

private theorem isoSpheroidPoly_eq_cube_sum {Φ₀ φ : ℝ} (hΦ₀ : 0 ≤ Φ₀) (hφ : 0 ≤ φ) :
    isoSpheroidPoly Φ₀ φ = (3 * Φ₀ ^ (4 / 3 : ℝ) * (φ ^ 4 - 1)) ^ 3 +
      (5 * φ ^ (4 / 3 : ℝ) * (φ ^ 2 - Φ₀ ^ 2)) ^ 3 := by
  have hp {x : ℝ} (hx : 0 ≤ x) : (x ^ (4 / 3 : ℝ)) ^ 3 = x ^ 4 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx]; norm_num
  rw [isoSpheroidPoly_def, ← hp hΦ₀, ← hp hφ]; ring

/-- `0 < isoSpheroidPoly Φ₀ φ ↔ 0 < isoSpheroidMonotoneCore Φ₀ φ` for `Φ₀, φ > 0`. -/
theorem isoSpheroidPoly_pos_iff_core {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ : 0 < φ) :
    0 < isoSpheroidPoly Φ₀ φ ↔ 0 < isoSpheroidMonotoneCore Φ₀ φ := by
  let u := 3 * Φ₀ ^ (4 / 3 : ℝ) * (φ ^ 4 - 1); let v := 5 * φ ^ (4 / 3 : ℝ) * (φ ^ 2 - Φ₀ ^ 2)
  rw [← neg_lt_zero, isoSpheroidPoly_eq_cube_sum hΦ₀.le hφ.le,
    show -(u ^ 3 + v ^ 3) = (-u) ^ 3 + (-v) ^ 3 by ring, cube_add_cube_lt_iff, ← neg_add,
    neg_lt_zero, show u + v = 3 * Φ₀ ^ (4 / 3 : ℝ) * φ ^ (4 / 3 : ℝ) *
      isoSpheroidMonotoneCore Φ₀ φ from (mul_isoSpheroidMonotoneCore_eq hΦ₀ hφ).symm]
  exact mul_pos_iff_of_pos_left (by positivity)

/-- `isoSpheroidPoly Φ₀ φ < 0 ↔ isoSpheroidMonotoneCore Φ₀ φ < 0` for `Φ₀, φ > 0`. -/
theorem isoSpheroidPoly_neg_iff_core {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ : 0 < φ) :
    isoSpheroidPoly Φ₀ φ < 0 ↔ isoSpheroidMonotoneCore Φ₀ φ < 0 := by
  rw [isoSpheroidPoly_eq_cube_sum hΦ₀.le hφ.le, cube_add_cube_lt_iff,
    ← mul_isoSpheroidMonotoneCore_eq hΦ₀ hφ]
  have hfac : 0 < 3 * Φ₀ ^ (4 / 3 : ℝ) * φ ^ (4 / 3 : ℝ) := by positivity
  exact ⟨fun h ↦ (mul_neg_iff.mp h).elim (·.2) (fun hc ↦ absurd hfac hc.1.not_gt),
    fun h ↦ mul_neg_of_pos_of_neg hfac h⟩

/-- `isoSpheroidPoly Φ₀ φ = 0 ↔ isoSpheroidMonotoneCore Φ₀ φ = 0` for `Φ₀, φ > 0`. -/
theorem isoSpheroidPoly_eq_zero_iff_core {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ : 0 < φ) :
    isoSpheroidPoly Φ₀ φ = 0 ↔ isoSpheroidMonotoneCore Φ₀ φ = 0 := by
  rw [isoSpheroidPoly_eq_cube_sum hΦ₀.le hφ.le, add_eq_zero_iff_eq_neg,
    show -(5 * φ ^ (4 / 3 : ℝ) * (φ ^ 2 - Φ₀ ^ 2)) ^ 3 =
      (-(5 * φ ^ (4 / 3 : ℝ) * (φ ^ 2 - Φ₀ ^ 2))) ^ 3 by ring,
    strictMono_cube.injective.eq_iff, eq_neg_iff_add_eq_zero,
    ← mul_isoSpheroidMonotoneCore_eq hΦ₀ hφ]
  simp [show 3 * Φ₀ ^ (4 / 3 : ℝ) * φ ^ (4 / 3 : ℝ) ≠ 0 by positivity]

/-- For fixed `Φ₀ > 0`, `isoSpheroidMonotoneCore Φ₀` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_isoSpheroidMonotoneCore {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) :
    StrictMonoOn (isoSpheroidMonotoneCore Φ₀) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y _ hxy; rw [isoSpheroidMonotoneCore_def, isoSpheroidMonotoneCore_def]
  linarith [Real.rpow_lt_rpow hx.le hxy (by norm_num : (0 : ℝ) < 8 / 3),
    Real.rpow_lt_rpow_of_neg hx hxy (by norm_num : (-4 / 3 : ℝ) < 0),
    mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hxy)
      (by positivity : 0 < (5 / 3 : ℝ) * Φ₀ ^ (-4 / 3 : ℝ))]

/-- For fixed `φ > 0`, `Φ₀ ↦ isoSpheroidMonotoneCore Φ₀ φ` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_isoSpheroidMonotoneCore_param {φ : ℝ} (hφ : 0 < φ) :
    StrictAntiOn (fun Φ₀ ↦ isoSpheroidMonotoneCore Φ₀ φ) (Set.Ioi 0) := by
  intro x (hx : 0 < x) y _ hxy; dsimp only
  rw [isoSpheroidMonotoneCore_def, isoSpheroidMonotoneCore_def]
  linarith [mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_neg hx hxy (by norm_num : (-4 / 3 : ℝ) < 0))
      (by positivity : 0 < (5 / 3 : ℝ) * φ ^ 2),
    Real.rpow_lt_rpow hx.le hxy (by norm_num : (0 : ℝ) < 2 / 3)]

/-- Exact derivative of `isoSpheroidPsiTotal Φ₀` at `φ > 0` for `Φ₀ > 0`. -/
theorem hasDerivAt_isoSpheroidPsiTotal {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ : 0 < φ) :
    HasDerivAt (isoSpheroidPsiTotal Φ₀)
      ((4 / 5 : ℝ) * φ ^ (-5 / 3 : ℝ) * isoSpheroidMonotoneCore Φ₀ φ) φ := by
  let g : ℝ → ℝ := fun t ↦ (2 / 5 : ℝ) * (t ^ 2 - 2 + t ^ (-(2 : ℝ))) + 5 +
    2 * (Φ₀ ^ (2 / 3 : ℝ) * t ^ (-(2 / 3 : ℝ))) + Φ₀ ^ (-(4 / 3 : ℝ)) * t ^ (4 / 3 : ℝ) - 3
  have hcong : isoSpheroidPsiTotal Φ₀ =ᶠ[𝓝 φ] g := by
    filter_upwards [Ioi_mem_nhds hφ] with t (ht : 0 < t)
    have hA : Φ₀ ^ (2 / 3 : ℝ) / t ^ (2 / 3 : ℝ) = Φ₀ ^ (2 / 3 : ℝ) * t ^ (-(2 / 3 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg ht.le]
    have hB : t ^ (4 / 3 : ℝ) / Φ₀ ^ (4 / 3 : ℝ) = Φ₀ ^ (-(4 / 3 : ℝ)) * t ^ (4 / 3 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hΦ₀.le, mul_comm]
    have hC : (2 / 5 : ℝ) * (t ^ 2 - 1) ^ 2 / t ^ 2 =
        (2 / 5 : ℝ) * (t ^ 2 - 2 + t ^ (-(2 : ℝ))) := by
      rw [Real.rpow_neg ht.le, Real.rpow_two]; field_simp [ht.ne']; ring
    rw [isoSpheroidPsiTotal_def, isoSpheroidPsiMatrix_def, Real.div_rpow hΦ₀.le ht.le,
      Real.div_rpow ht.le hΦ₀.le, hA, hB, hC]
  have hrp {p q : ℝ} (hp : p - 1 = q) : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * φ ^ q) φ := by
    subst hp; simpa using (hasDerivAt_id φ).rpow_const (p := p) (Or.inl hφ.ne')
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 2 + t ^ (-(2 : ℝ)))
      (2 * φ + (-2 : ℝ) * φ ^ (-3 : ℝ)) φ :=
    (by simpa using (hasDerivAt_pow 2 φ).sub_const 2 :
      HasDerivAt (fun t : ℝ ↦ t ^ 2 - 2) (2 * φ) φ).add (hrp (by norm_num))
  have hg := ((((h1.const_mul (2 / 5 : ℝ)).add_const 5).add
    (((hrp (by norm_num : -(2 / 3 : ℝ) - 1 = -5 / 3)).const_mul
      (Φ₀ ^ (2 / 3 : ℝ))).const_mul 2)).add
    ((hrp (by norm_num : (4 / 3 : ℝ) - 1 = 1 / 3)).const_mul
      (Φ₀ ^ (-(4 / 3 : ℝ))))).sub_const 3
  have ha : φ ^ (-5 / 3 : ℝ) * φ ^ (8 / 3 : ℝ) = φ := by rw [← Real.rpow_add hφ]; norm_num
  have hb : φ ^ (-5 / 3 : ℝ) * φ ^ (-4 / 3 : ℝ) = φ ^ (-3 : ℝ) := by
    rw [← Real.rpow_add hφ]; norm_num
  have hc : φ ^ (-5 / 3 : ℝ) * φ ^ 2 = φ ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_two φ, ← Real.rpow_add hφ]; norm_num
  refine (hg.congr_of_eventuallyEq hcong).congr_deriv ?_; rw [isoSpheroidMonotoneCore_def]
  rw [show -(4 / 3 : ℝ) = (-4 / 3 : ℝ) by norm_num] at *
  linear_combination (-4 / 5 : ℝ) * ha + (4 / 5 : ℝ) * hb + (-4 / 3 : ℝ) * Φ₀ ^ (-4 / 3 : ℝ) * hc

/-- Formula for `deriv (isoSpheroidPsiTotal Φ₀) φ` at `Φ₀ > 0`, `φ > 0`. -/
theorem deriv_isoSpheroidPsiTotal_eq {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ : 0 < φ) :
    deriv (isoSpheroidPsiTotal Φ₀) φ =
      (4 / 5 : ℝ) * φ ^ (-5 / 3 : ℝ) * isoSpheroidMonotoneCore Φ₀ φ :=
  (hasDerivAt_isoSpheroidPsiTotal hΦ₀ hφ).deriv

/-- For `Φ₀, φ > 0`, `deriv (isoSpheroidPsiTotal Φ₀) φ = 0 ↔ isoSpheroidPoly Φ₀ φ = 0`. -/
theorem deriv_isoSpheroidPsiTotal_eq_zero_iff {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ : 0 < φ) :
    deriv (isoSpheroidPsiTotal Φ₀) φ = 0 ↔ isoSpheroidPoly Φ₀ φ = 0 := by
  rw [deriv_isoSpheroidPsiTotal_eq hΦ₀ hφ, isoSpheroidPoly_eq_zero_iff_core hΦ₀ hφ]
  simp [show (4 / 5 : ℝ) * φ ^ (-5 / 3 : ℝ) ≠ 0 by positivity]

/-- Exact derivative of `isoSpheroidPoly Φ₀`. -/
theorem hasDerivAt_isoSpheroidPoly (Φ₀ φ : ℝ) :
    HasDerivAt (isoSpheroidPoly Φ₀) (isoSpheroidPolyDeriv Φ₀ φ) φ := by
  have hd (n : ℕ) (c : ℝ) : HasDerivAt (fun t : ℝ ↦ (t ^ n - c) ^ 3)
      (3 * (φ ^ n - c) ^ 2 * ((n : ℝ) * φ ^ (n - 1))) φ :=
    ((hasDerivAt_pow n φ).sub_const c |>.pow 3).congr_deriv (by ring)
  refine ((((hd 4 1).const_mul (27 * Φ₀ ^ 4)).add
    (((hasDerivAt_pow 4 φ).mul (hd 2 (Φ₀ ^ 2))).const_mul 125)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [isoSpheroidPoly_def]; simp only [Pi.add_apply, Pi.mul_apply]; ring
  · rw [isoSpheroidPolyDeriv_def]; norm_num; ring

/-- Formula for `deriv (isoSpheroidPoly Φ₀) φ`. -/
theorem deriv_isoSpheroidPoly_eq (Φ₀ φ : ℝ) :
    deriv (isoSpheroidPoly Φ₀) φ = isoSpheroidPolyDeriv Φ₀ φ :=
  (hasDerivAt_isoSpheroidPoly Φ₀ φ).deriv

/-! ### Existence, Uniqueness, and Global Energy Minimality -/

private theorem continuous_isoSpheroidPoly (Φ₀ : ℝ) : Continuous (isoSpheroidPoly Φ₀) := by
  rw [show isoSpheroidPoly Φ₀ = fun t ↦ 27 * Φ₀ ^ 4 * (t ^ 4 - 1) ^ 3 +
    125 * t ^ 4 * (t ^ 2 - Φ₀ ^ 2) ^ 3 from funext (isoSpheroidPoly_def Φ₀)]; fun_prop

private theorem isoSpheroidPoly_neg_of_nonpos_factors {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ : 0 < φ)
    (h1 : φ ^ 4 - 1 ≤ 0) (h2 : φ ^ 2 - Φ₀ ^ 2 ≤ 0)
    (hne : φ ^ 4 - 1 < 0 ∨ φ ^ 2 - Φ₀ ^ 2 < 0) : isoSpheroidPoly Φ₀ φ < 0 := by
  rw [isoSpheroidPoly_def]; have ho : Odd 3 := by decide
  rcases hne with h | h
  · linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 27 * Φ₀ ^ 4) (ho.pow_neg h),
      mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 125 * φ ^ 4) (ho.pow_nonpos h2)]
  · linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 27 * Φ₀ ^ 4) (ho.pow_nonpos h1),
      mul_neg_of_pos_of_neg (by positivity : 0 < 125 * φ ^ 4) (ho.pow_neg h)]

/-- For every `Φ₀ > 0`, `isoSpheroidPoly Φ₀` has a unique positive root. -/
theorem existsUnique_isoSpheroidRoot {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) :
    ∃! φ, 0 < φ ∧ isoSpheroidPoly Φ₀ φ = 0 := by
  let a : ℝ := min Φ₀ 1 / 2; let b : ℝ := max Φ₀ 1 + 1
  have ha0 : 0 < a := by positivity
  have hm : a < min Φ₀ 1 := half_lt_self (lt_min hΦ₀ zero_lt_one)
  have haΦ : a < Φ₀ := hm.trans_le (min_le_left _ _)
  have h1a : a ^ 4 - 1 < 0 := by
    linarith [pow_lt_one₀ ha0.le (hm.trans_le (min_le_right _ _)) (by norm_num : 4 ≠ 0)]
  have haP := isoSpheroidPoly_neg_of_nonpos_factors hΦ₀ ha0 h1a.le
    (by linarith [sq_lt_sq' (by linarith) haΦ]) (Or.inl h1a)
  have hbΦ : Φ₀ < b := by linarith [le_max_left Φ₀ 1]
  have hbP : 0 < isoSpheroidPoly Φ₀ b := by
    rw [isoSpheroidPoly_def]
    have h1 : 0 < b ^ 4 - 1 := by
      linarith [one_lt_pow₀ (by linarith [le_max_right Φ₀ 1] : 1 < b) (by norm_num : 4 ≠ 0)]
    have h2 : 0 < b ^ 2 - Φ₀ ^ 2 := by linarith [sq_lt_sq' (by linarith) hbΦ]
    positivity
  obtain ⟨φ, hφIcc, hφ0⟩ := intermediate_value_Icc (by linarith [haΦ, hbΦ] : a ≤ b)
    (continuous_isoSpheroidPoly Φ₀).continuousOn ⟨haP.le, hbP.le⟩
  have hφp : 0 < φ := lt_of_lt_of_le ha0 hφIcc.1
  exact ⟨φ, ⟨hφp, hφ0⟩, fun ψ hψ ↦ (strictMonoOn_isoSpheroidMonotoneCore hΦ₀).injOn hψ.1 hφp
    (((isoSpheroidPoly_eq_zero_iff_core hΦ₀ hψ.1).mp hψ.2).trans
      ((isoSpheroidPoly_eq_zero_iff_core hΦ₀ hφp).mp hφ0).symm)⟩

private theorem exists_isoSpheroidAspectRatio_aux (Φ₀ : ℝ) :
    ∃ φ : ℝ, (0 < Φ₀ → 0 < φ ∧ isoSpheroidPoly Φ₀ φ = 0) ∧ (Φ₀ ≤ 0 → φ = 0) :=
  if h : 0 < Φ₀ then let ⟨φ, hφ, _⟩ := existsUnique_isoSpheroidRoot h
    ⟨φ, fun _ ↦ hφ, fun hle ↦ absurd h hle.not_gt⟩
  else ⟨0, fun hgt ↦ absurd hgt h, fun _ ↦ rfl⟩

/-- Unique equilibrium isomorphic aspect ratio `φ_∞(Φ₀)` for `Φ₀ > 0` (and `0` for `Φ₀ ≤ 0`). -/
def isoSpheroidAspectRatio (Φ₀ : ℝ) : ℝ := Classical.choose (exists_isoSpheroidAspectRatio_aux Φ₀)

/-- `isoSpheroidAspectRatio Φ₀` satisfies `isoSpheroidPoly Φ₀ φ = 0` for `Φ₀ > 0`. -/
@[simp]
theorem isoSpheroidAspectRatio_spec {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) :
    isoSpheroidPoly Φ₀ (isoSpheroidAspectRatio Φ₀) = 0 :=
  ((Classical.choose_spec (exists_isoSpheroidAspectRatio_aux Φ₀)).1 hΦ₀).2

/-- `isoSpheroidAspectRatio Φ₀` is strictly positive for `Φ₀ > 0`. -/
@[simp]
theorem isoSpheroidAspectRatio_pos {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) : 0 < isoSpheroidAspectRatio Φ₀ :=
  ((Classical.choose_spec (exists_isoSpheroidAspectRatio_aux Φ₀)).1 hΦ₀).1

/-- Any positive root of `isoSpheroidPoly Φ₀` equals `isoSpheroidAspectRatio Φ₀`. -/
theorem isoSpheroidAspectRatio_unique {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ : 0 < φ)
    (hP : isoSpheroidPoly Φ₀ φ = 0) : φ = isoSpheroidAspectRatio Φ₀ :=
  (existsUnique_isoSpheroidRoot hΦ₀).unique ⟨hφ, hP⟩
    ⟨isoSpheroidAspectRatio_pos hΦ₀, isoSpheroidAspectRatio_spec hΦ₀⟩

private theorem isoSpheroidMonotoneCore_aspectRatio {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) :
    isoSpheroidMonotoneCore Φ₀ (isoSpheroidAspectRatio Φ₀) = 0 :=
  (isoSpheroidPoly_eq_zero_iff_core hΦ₀ (isoSpheroidAspectRatio_pos hΦ₀)).mp
    (isoSpheroidAspectRatio_spec hΦ₀)

/-- `isoSpheroidAspectRatio Φ₀ < φ ↔ 0 < isoSpheroidPoly Φ₀ φ` for `Φ₀, φ > 0`. -/
theorem isoSpheroidAspectRatio_lt_iff {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ : 0 < φ) :
    isoSpheroidAspectRatio Φ₀ < φ ↔ 0 < isoSpheroidPoly Φ₀ φ := by
  rw [isoSpheroidPoly_pos_iff_core hΦ₀ hφ, ← isoSpheroidMonotoneCore_aspectRatio hΦ₀]
  exact ((strictMonoOn_isoSpheroidMonotoneCore hΦ₀).lt_iff_lt
    (isoSpheroidAspectRatio_pos hΦ₀) hφ).symm

/-- `φ < isoSpheroidAspectRatio Φ₀ ↔ isoSpheroidPoly Φ₀ φ < 0` for `Φ₀, φ > 0`. -/
theorem lt_isoSpheroidAspectRatio_iff {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ : 0 < φ) :
    φ < isoSpheroidAspectRatio Φ₀ ↔ isoSpheroidPoly Φ₀ φ < 0 := by
  rw [isoSpheroidPoly_neg_iff_core hΦ₀ hφ, ← isoSpheroidMonotoneCore_aspectRatio hΦ₀]
  exact ((strictMonoOn_isoSpheroidMonotoneCore hΦ₀).lt_iff_lt
    hφ (isoSpheroidAspectRatio_pos hΦ₀)).symm

private theorem continuousOn_isoSpheroidPsiTotal {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) :
    ContinuousOn (isoSpheroidPsiTotal Φ₀) (Set.Ioi 0) := by
  rw [show isoSpheroidPsiTotal Φ₀ = fun t ↦ (2 / 5 : ℝ) * (t ^ 2 - 1) ^ 2 / t ^ 2 + 5 +
    2 * (Φ₀ / t) ^ (2 / 3 : ℝ) + (t / Φ₀) ^ (4 / 3 : ℝ) - 3 from funext fun t ↦ by
      rw [isoSpheroidPsiTotal_def, isoSpheroidPsiMatrix_def]]
  refine ((((continuousOn_const.mul (((continuousOn_pow 2).sub continuousOn_const).pow 2)).div
    (continuousOn_pow 2) fun t ht ↦ pow_ne_zero 2 (ne_of_gt ht)).add continuousOn_const).add
    (continuousOn_const.mul ((continuousOn_const.div continuousOn_id
      fun t ht ↦ ne_of_gt ht).rpow_const fun t ht ↦ Or.inl (div_pos hΦ₀ ht).ne'))).add
    ((continuousOn_id.div_const Φ₀).rpow_const fun _ _ ↦ Or.inr (by norm_num))
    |>.sub continuousOn_const

/-- `isoSpheroidPsiTotal Φ₀` is strictly decreasing on `(0, φ_∞(Φ₀)]`. -/
theorem isoSpheroidPsiTotal_strictAntiOn_left {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) :
    StrictAntiOn (isoSpheroidPsiTotal Φ₀) (Set.Ioc 0 (isoSpheroidAspectRatio Φ₀)) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 (isoSpheroidAspectRatio Φ₀))
    (f' := fun x ↦ (4 / 5 : ℝ) * x ^ (-5 / 3 : ℝ) * isoSpheroidMonotoneCore Φ₀ x)
    ((continuousOn_isoSpheroidPsiTotal hΦ₀).mono Set.Ioc_subset_Ioi_self)
    (fun x hx ↦ by
      rw [interior_Ioc] at hx; exact (hasDerivAt_isoSpheroidPsiTotal hΦ₀ hx.1).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioc] at hx; have hx0 : 0 < x := hx.1
      exact mul_neg_of_pos_of_neg (by positivity) ((isoSpheroidPoly_neg_iff_core hΦ₀ hx0).mp
        ((lt_isoSpheroidAspectRatio_iff hΦ₀ hx0).mp hx.2)))

/-- `isoSpheroidPsiTotal Φ₀` is strictly increasing on `[φ_∞(Φ₀), ∞)`. -/
theorem isoSpheroidPsiTotal_strictMonoOn_right {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) :
    StrictMonoOn (isoSpheroidPsiTotal Φ₀) (Set.Ici (isoSpheroidAspectRatio Φ₀)) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (isoSpheroidAspectRatio Φ₀))
    (f' := fun x ↦ (4 / 5 : ℝ) * x ^ (-5 / 3 : ℝ) * isoSpheroidMonotoneCore Φ₀ x)
    ((continuousOn_isoSpheroidPsiTotal hΦ₀).mono
      (Set.Ici_subset_Ioi.mpr (isoSpheroidAspectRatio_pos hΦ₀)))
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      exact (hasDerivAt_isoSpheroidPsiTotal hΦ₀
        (lt_trans (isoSpheroidAspectRatio_pos hΦ₀) hx)).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx; have hx0 : 0 < x := lt_trans (isoSpheroidAspectRatio_pos hΦ₀) hx
      exact mul_pos (by positivity) ((isoSpheroidPoly_pos_iff_core hΦ₀ hx0).mp
        ((isoSpheroidAspectRatio_lt_iff hΦ₀ hx0).mp hx)))

/-- `isoSpheroidAspectRatio Φ₀` is the strict global minimizer of `isoSpheroidPsiTotal Φ₀`. -/
theorem isoSpheroidPsiTotal_strictMin {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ : 0 < φ)
    (hne : φ ≠ isoSpheroidAspectRatio Φ₀) :
    isoSpheroidPsiTotal Φ₀ (isoSpheroidAspectRatio Φ₀) < isoSpheroidPsiTotal Φ₀ φ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact isoSpheroidPsiTotal_strictAntiOn_left hΦ₀
      ⟨hφ, hlt.le⟩ ⟨isoSpheroidAspectRatio_pos hΦ₀, le_rfl⟩ hlt
  · exact isoSpheroidPsiTotal_strictMonoOn_right hΦ₀ le_rfl hgt.le hgt

/-- Non-strict global minimality of `isoSpheroidAspectRatio Φ₀` on `(0, ∞)`. -/
theorem isoSpheroidPsiTotal_min {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ : 0 < φ) :
    isoSpheroidPsiTotal Φ₀ (isoSpheroidAspectRatio Φ₀) ≤ isoSpheroidPsiTotal Φ₀ φ :=
  if h : φ = isoSpheroidAspectRatio Φ₀ then by rw [h]
  else (isoSpheroidPsiTotal_strictMin hΦ₀ hφ h).le

/-- `Φ₀ ↦ isoSpheroidAspectRatio Φ₀` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_isoSpheroidAspectRatio :
    StrictMonoOn isoSpheroidAspectRatio (Set.Ioi 0) := by
  intro Φ₀₁ h1 Φ₀₂ h2 hlt
  refine (lt_isoSpheroidAspectRatio_iff h2 (isoSpheroidAspectRatio_pos h1)).mpr
    ((isoSpheroidPoly_neg_iff_core h2 (isoSpheroidAspectRatio_pos h1)).mpr ?_)
  rw [← isoSpheroidMonotoneCore_aspectRatio h1]
  exact strictAntiOn_isoSpheroidMonotoneCore_param (isoSpheroidAspectRatio_pos h1) h1 h2 hlt

/-! ### Sphere, Oblate, and Prolate Classification -/

/-- For a spherical inclusion (`Φ₀ = 1`), `isoSpheroidPoly 1 φ < 0` on `(0, 1)`. -/
theorem isoSpheroidPoly_one_neg {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < 1) : isoSpheroidPoly 1 φ < 0 :=
  have h1 : φ ^ 4 - 1 < 0 := by linarith [pow_lt_one₀ hφ₀.le hφ₁ (by norm_num : 4 ≠ 0)]
  isoSpheroidPoly_neg_of_nonpos_factors zero_lt_one hφ₀ h1.le
    (by linarith [sq_lt_sq' (by linarith) hφ₁]) (Or.inl h1)

/-- For a spherical inclusion (`Φ₀ = 1`), `0 < isoSpheroidPoly 1 φ` on `(1, ∞)`. -/
theorem isoSpheroidPoly_one_pos {φ : ℝ} (hφ₁ : 1 < φ) : 0 < isoSpheroidPoly 1 φ := by
  rw [isoSpheroidPoly_def]
  have h1 : 0 < φ ^ 4 - 1 := by linarith [one_lt_pow₀ hφ₁ (by norm_num : 4 ≠ 0)]
  have h2 : 0 < φ ^ 2 - (1 : ℝ) ^ 2 := by linarith [sq_lt_sq' (by linarith) hφ₁]
  positivity

/-- A spherical inclusion stays spherical in the isomorphic limit. -/
@[simp]
theorem isoSpheroidAspectRatio_one : isoSpheroidAspectRatio 1 = 1 :=
  (isoSpheroidAspectRatio_unique zero_lt_one zero_lt_one
    (by rw [isoSpheroidPoly_def]; norm_num)).symm

/-- A spheroidal inclusion remains spherical in the isomorphic limit iff `Φ₀ = 1`. -/
theorem isoSpheroidAspectRatio_eq_one_iff {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) :
    isoSpheroidAspectRatio Φ₀ = 1 ↔ Φ₀ = 1 :=
  ⟨fun h ↦ strictMonoOn_isoSpheroidAspectRatio.injOn hΦ₀ zero_lt_one
      (h.trans isoSpheroidAspectRatio_one.symm), fun h ↦ by rw [h, isoSpheroidAspectRatio_one]⟩

/-- At aspect ratio `1`, the spheroidal isomorphic pressure ratio equals `5 / 2`. -/
@[simp]
theorem isoSpheroidPressureRatio_one : isoSpheroidPressureRatio 1 = 5 / 2 := by
  rw [isoSpheroidPressureRatio_def]; norm_num

/-- For a spherical inclusion, the isomorphic pressure ratio equals `5 / 2`. -/
theorem isoSpheroidPressureRatio_sphere :
    isoSpheroidPressureRatio (isoSpheroidAspectRatio 1) = 5 / 2 := by
  rw [isoSpheroidAspectRatio_one, isoSpheroidPressureRatio_one]

/-- Any non-spherical inclusion (`Φ₀ ≠ 1`) has isomorphic pressure strictly above `5 / 2`. -/
theorem five_halves_lt_isoSpheroidPressureRatio_aspectRatio {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀)
    (hne : Φ₀ ≠ 1) : 5 / 2 < isoSpheroidPressureRatio (isoSpheroidAspectRatio Φ₀) :=
  (five_halves_lt_isoSpheroidPressureRatio_iff (isoSpheroidAspectRatio_pos hΦ₀)).mpr
    fun heq ↦ hne ((isoSpheroidAspectRatio_eq_one_iff hΦ₀).mp heq)

/-- For an oblate spheroid (`0 < Φ₀ < 1`), `isoSpheroidPoly Φ₀ φ < 0` on `(0, Φ₀]`. -/
theorem isoSpheroidPoly_neg_of_oblate {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀) (hΦ₀1 : Φ₀ < 1)
    (hφ₀ : 0 < φ) (hφ : φ ≤ Φ₀) : isoSpheroidPoly Φ₀ φ < 0 :=
  have h1 : φ ^ 4 - 1 < 0 := by
    linarith [pow_lt_one₀ hφ₀.le (lt_of_le_of_lt hφ hΦ₀1) (by norm_num : 4 ≠ 0)]
  isoSpheroidPoly_neg_of_nonpos_factors hΦ₀ hφ₀ h1.le
    (by linarith [sq_le_sq' (by linarith) hφ]) (Or.inl h1)

/-- For an oblate spheroid (`0 < Φ₀ < 1`), `0 < isoSpheroidPoly Φ₀ φ` on `[1, ∞)`. -/
theorem isoSpheroidPoly_pos_of_oblate {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀) (hΦ₀1 : Φ₀ < 1)
    (hφ : 1 ≤ φ) : 0 < isoSpheroidPoly Φ₀ φ := by
  rw [isoSpheroidPoly_def]
  have h1 : 0 ≤ φ ^ 4 - 1 := by linarith [one_le_pow₀ hφ (n := 4)]
  have h2 : 0 < φ ^ 2 - Φ₀ ^ 2 := by linarith [sq_lt_sq' (by linarith) (lt_of_lt_of_le hΦ₀1 hφ)]
  positivity

/-- For `0 < Φ₀ < φ < 1`, `0 < isoSpheroidPolyDeriv Φ₀ φ`. -/
theorem isoSpheroidPolyDeriv_pos_of_oblate {Φ₀ φ : ℝ} (hΦ₀ : 0 < Φ₀)
    (hlo : Φ₀ < φ) (hhi : φ < 1) : 0 < isoSpheroidPolyDeriv Φ₀ φ := by
  rw [isoSpheroidPolyDeriv_def]; have hφ0 : 0 < φ := lt_trans hΦ₀ hlo
  have h1 : 0 < (φ ^ 4 - 1) ^ 2 :=
    sq_pos_of_neg (by linarith [pow_lt_one₀ hφ0.le hhi (by norm_num : 4 ≠ 0)])
  have h2 : 0 < φ ^ 2 - Φ₀ ^ 2 := by linarith [sq_lt_sq' (by linarith) hlo]
  positivity

/-- For `0 < Φ₀`, `isoSpheroidPoly Φ₀` is strictly increasing on `[Φ₀, 1]`. -/
theorem strictMonoOn_isoSpheroidPoly_oblate {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) :
    StrictMonoOn (isoSpheroidPoly Φ₀) (Set.Icc Φ₀ 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc Φ₀ 1) (f' := isoSpheroidPolyDeriv Φ₀)
    (continuous_isoSpheroidPoly Φ₀).continuousOn
    (fun x _ ↦ (hasDerivAt_isoSpheroidPoly Φ₀ x).hasDerivWithinAt)
    fun x hx ↦ by rw [interior_Icc] at hx; exact isoSpheroidPolyDeriv_pos_of_oblate hΦ₀ hx.1 hx.2

/-- An oblate spheroid (`0 < Φ₀ < 1`) satisfies `Φ₀ < isoSpheroidAspectRatio Φ₀ < 1`. -/
theorem isoSpheroidAspectRatio_oblate_mem_Ioo {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) (hΦ₀1 : Φ₀ < 1) :
    Φ₀ < isoSpheroidAspectRatio Φ₀ ∧ isoSpheroidAspectRatio Φ₀ < 1 :=
  ⟨(lt_isoSpheroidAspectRatio_iff hΦ₀ hΦ₀).mpr
      (isoSpheroidPoly_neg_of_oblate hΦ₀ hΦ₀1 hΦ₀ le_rfl),
   (isoSpheroidAspectRatio_lt_iff hΦ₀ zero_lt_one).mpr
     (isoSpheroidPoly_pos_of_oblate hΦ₀ hΦ₀1 le_rfl)⟩

/-- An oblate spheroid (`0 < Φ₀ < 1`) has a unique root of `isoSpheroidPoly Φ₀` in `(Φ₀, 1)`. -/
theorem existsUnique_isoSpheroidRoot_oblate {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) (hΦ₀1 : Φ₀ < 1) :
    ∃! φ ∈ Set.Ioo Φ₀ 1, isoSpheroidPoly Φ₀ φ = 0 :=
  ⟨isoSpheroidAspectRatio Φ₀,
    ⟨isoSpheroidAspectRatio_oblate_mem_Ioo hΦ₀ hΦ₀1, isoSpheroidAspectRatio_spec hΦ₀⟩,
    fun _ ⟨hmem, h0⟩ ↦ isoSpheroidAspectRatio_unique hΦ₀ (lt_trans hΦ₀ hmem.1) h0⟩

/-- For an oblate spheroid (`0 < Φ₀ < 1`), the isomorphic pressure ratio exceeds `5 / 2`. -/
theorem isoSpheroidPressureRatio_gt_of_oblate {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) (hΦ₀1 : Φ₀ < 1) :
    5 / 2 < isoSpheroidPressureRatio (isoSpheroidAspectRatio Φ₀) :=
  five_halves_lt_isoSpheroidPressureRatio_aspectRatio hΦ₀ hΦ₀1.ne

/-- For a prolate spheroid (`1 < Φ₀`), `isoSpheroidPoly Φ₀ φ < 0` on `(0, 1]`. -/
theorem isoSpheroidPoly_neg_of_prolate {Φ₀ φ : ℝ} (hΦ₀ : 1 < Φ₀) (hφ₀ : 0 < φ) (hφ : φ ≤ 1) :
    isoSpheroidPoly Φ₀ φ < 0 :=
  have h2 : φ ^ 2 - Φ₀ ^ 2 < 0 := by linarith [sq_lt_sq' (by linarith) (lt_of_le_of_lt hφ hΦ₀)]
  isoSpheroidPoly_neg_of_nonpos_factors (lt_trans zero_lt_one hΦ₀) hφ₀
    (by linarith [pow_le_one₀ hφ₀.le hφ (n := 4)]) h2.le (Or.inr h2)

/-- For a prolate spheroid (`1 < Φ₀`), `0 < isoSpheroidPoly Φ₀ φ` on `[Φ₀, ∞)`. -/
theorem isoSpheroidPoly_pos_of_prolate {Φ₀ φ : ℝ} (hΦ₀ : 1 < Φ₀) (hφ : Φ₀ ≤ φ) :
    0 < isoSpheroidPoly Φ₀ φ := by
  rw [isoSpheroidPoly_def]
  have h1 : 0 < φ ^ 4 - 1 := by
    linarith [one_lt_pow₀ (lt_of_lt_of_le hΦ₀ hφ) (by norm_num : 4 ≠ 0)]
  have h2 : 0 ≤ φ ^ 2 - Φ₀ ^ 2 := by linarith [sq_le_sq' (by linarith) hφ]
  positivity

/-- A prolate spheroid (`1 < Φ₀`) satisfies `1 < isoSpheroidAspectRatio Φ₀ < Φ₀`. -/
theorem isoSpheroidAspectRatio_prolate_mem_Ioo {Φ₀ : ℝ} (hΦ₀ : 1 < Φ₀) :
    1 < isoSpheroidAspectRatio Φ₀ ∧ isoSpheroidAspectRatio Φ₀ < Φ₀ :=
  have hΦ₀0 : 0 < Φ₀ := lt_trans zero_lt_one hΦ₀
  ⟨(lt_isoSpheroidAspectRatio_iff hΦ₀0 zero_lt_one).mpr
      (isoSpheroidPoly_neg_of_prolate hΦ₀ zero_lt_one le_rfl),
   (isoSpheroidAspectRatio_lt_iff hΦ₀0 hΦ₀0).mpr (isoSpheroidPoly_pos_of_prolate hΦ₀ le_rfl)⟩

/-- A prolate spheroid (`1 < Φ₀`) admits a unique root of `isoSpheroidPoly Φ₀` in `(1, Φ₀)`. -/
theorem existsUnique_isoSpheroidRoot_prolate {Φ₀ : ℝ} (hΦ₀ : 1 < Φ₀) :
    ∃! φ ∈ Set.Ioo 1 Φ₀, isoSpheroidPoly Φ₀ φ = 0 :=
  have hΦ₀0 : 0 < Φ₀ := lt_trans zero_lt_one hΦ₀
  ⟨isoSpheroidAspectRatio Φ₀,
    ⟨isoSpheroidAspectRatio_prolate_mem_Ioo hΦ₀, isoSpheroidAspectRatio_spec hΦ₀0⟩,
    fun _ ⟨hmem, h0⟩ ↦ isoSpheroidAspectRatio_unique hΦ₀0 (lt_trans zero_lt_one hmem.1) h0⟩

/-- For a prolate spheroid (`1 < Φ₀`), the isomorphic pressure ratio exceeds `5 / 2`. -/
theorem isoSpheroidPressureRatio_gt_of_prolate {Φ₀ : ℝ} (hΦ₀ : 1 < Φ₀) :
    5 / 2 < isoSpheroidPressureRatio (isoSpheroidAspectRatio Φ₀) :=
  five_halves_lt_isoSpheroidPressureRatio_aspectRatio (lt_trans zero_lt_one hΦ₀) hΦ₀.ne'

/-! ### Asymptotic Limits and Pressure Unboundedness -/

private theorem mul_rpow_div {c y a b d : ℝ} (hc : 0 ≤ c) (hy : 0 < y) (h : a - b = d) :
    (c * y) ^ a / y ^ b = c ^ a * y ^ d := by
  rw [Real.mul_rpow hc hy.le, mul_div_assoc, ← Real.rpow_sub hy, h]

private theorem mul_sq_div_rpow {a c y b d : ℝ} (hy : 0 < y) (h : 2 - b = d) :
    (5 / 3 : ℝ) * a * (c * y) ^ 2 / y ^ b = (5 / 3 : ℝ) * c ^ 2 * (a * y ^ d) := by
  rw [show (5 / 3 : ℝ) * a * (c * y) ^ 2 / y ^ b =
      (5 / 3 : ℝ) * c ^ 2 * (a * (y ^ (2 : ℝ) / y ^ b)) by rw [Real.rpow_two]; ring,
    ← Real.rpow_sub hy, h]

private theorem tendsto_rpow_neg_atTop' (p q : ℝ) (hp : 0 < p) (hq : q = -p) {f : ℝ → ℝ}
    (hf : Tendsto f atTop atTop) : Tendsto (fun x ↦ f x ^ q) atTop (𝓝 0) := by
  subst hq; exact (tendsto_rpow_neg_atTop hp).comp hf

private theorem tendsto_rpow_nhdsGT_zero' (p : ℝ) (hp : 0 < p) {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) : Tendsto (fun x ↦ f x ^ p) (𝓝[>] 0) (𝓝 0) := by
  have ht := ((Real.continuous_rpow_const hp.le).tendsto 0).comp hf
  rwa [Real.zero_rpow hp.ne'] at ht

private theorem tendsto_const_mul_rpow_nhdsGT (a p : ℝ) (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ a * x ^ p) (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := a)).mul
    (tendsto_rpow_nhdsGT_zero' p hp (tendsto_id.mono_left nhdsWithin_le_nhds))

private theorem tendsto_atTop_of_div_one {l : Filter ℝ} {f b : ℝ → ℝ}
    (hb0 : ∀ᶠ x in l, b x ≠ 0) (hdiv : Tendsto (fun x ↦ f x / b x) l (𝓝 1))
    (hb : Tendsto b l atTop) : Tendsto f l atTop :=
  (Tendsto.pos_mul_atTop zero_lt_one hdiv hb).congr'
    (by filter_upwards [hb0] with x hx; rw [div_mul_cancel₀ _ hx])

private theorem tendsto_div_one_of_core_scaled {l : Filter ℝ} {g s L : ℝ → ℝ}
    (hpos : ∀ᶠ Φ₀ in l, 0 < Φ₀ ∧ 0 < g Φ₀ ∧ 0 < s Φ₀)
    (hlim : ∀ c : ℝ, 0 < c →
      Tendsto (fun Φ₀ ↦ isoSpheroidMonotoneCore Φ₀ (c * g Φ₀) / s Φ₀) l (𝓝 (L c)))
    (hLlo : ∀ c ∈ Set.Ioo (0 : ℝ) 1, L c < 0) (hLhi : ∀ c : ℝ, 1 < c → 0 < L c) :
    Tendsto (fun Φ₀ ↦ isoSpheroidAspectRatio Φ₀ / g Φ₀) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ ∧ δ < 1 ∧ δ < ε := ⟨lt_min (half_pos hε) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)⟩
  have h1 := (hlim (1 - δ) (by linarith)).eventually
    (gt_mem_nhds (hLlo _ ⟨by linarith, by linarith⟩))
  have h2 := (hlim (1 + δ) (by linarith)).eventually (lt_mem_nhds (hLhi _ (by linarith)))
  filter_upwards [hpos, h1, h2] with Φ₀ ⟨hΦ₀, hg, hs⟩ hloC hhiC
  have hlo : (1 - δ) * g Φ₀ < isoSpheroidAspectRatio Φ₀ :=
    (lt_isoSpheroidAspectRatio_iff hΦ₀ (mul_pos (by linarith) hg)).mpr
      ((isoSpheroidPoly_neg_iff_core hΦ₀ (mul_pos (by linarith) hg)).mpr (by
        rw [← div_mul_cancel₀ (isoSpheroidMonotoneCore Φ₀ _) hs.ne']
        exact mul_neg_of_neg_of_pos hloC hs))
  have hhi : isoSpheroidAspectRatio Φ₀ < (1 + δ) * g Φ₀ :=
    (isoSpheroidAspectRatio_lt_iff hΦ₀ (mul_pos (by linarith) hg)).mpr
      ((isoSpheroidPoly_pos_iff_core hΦ₀ (mul_pos (by linarith) hg)).mpr (by
        rw [← div_mul_cancel₀ (isoSpheroidMonotoneCore Φ₀ _) hs.ne']
        exact mul_pos hhiC hs))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(lt_div_iff₀ hg).mpr hlo], by linarith [(div_lt_iff₀ hg).mpr hhi]⟩

private theorem tendsto_isoSpheroidCore_scaled_atTop {c : ℝ} (hc : 0 < c) :
    let g : ℝ → ℝ := fun Φ₀ ↦ (125 / 27 : ℝ) ^ (1 / 8 : ℝ) * Φ₀ ^ (1 / 4 : ℝ)
    Tendsto (fun Φ₀ : ℝ ↦ isoSpheroidMonotoneCore Φ₀ (c * g Φ₀) / (g Φ₀) ^ (8 / 3 : ℝ))
      atTop (𝓝 (c ^ (8 / 3 : ℝ) - 1)) := by
  intro g
  have hc₀ : ((125 / 27 : ℝ) ^ (1 / 8 : ℝ)) ^ (8 / 3 : ℝ) = 5 / 3 := by
    rw [show (125 / 27 : ℝ) = (5 / 3 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hg : Tendsto g atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by positivity)
  have hlim : Tendsto (fun Φ₀ ↦ c ^ (8 / 3 : ℝ) - c ^ (-4 / 3 : ℝ) * (g Φ₀) ^ (-4 : ℝ) +
      (5 / 3 : ℝ) * c ^ 2 * (Φ₀ ^ (-4 / 3 : ℝ) * (g Φ₀) ^ (-2 / 3 : ℝ)) - 1)
      atTop (𝓝 (c ^ (8 / 3 : ℝ) - 1)) := by
    simpa only [mul_zero, sub_zero, add_zero, id_eq] using
      ((((tendsto_rpow_neg_atTop' 4 (-4) (by norm_num) (by norm_num) hg).const_mul
        (c ^ (-4 / 3 : ℝ))).const_sub (c ^ (8 / 3 : ℝ))).add
        (((tendsto_rpow_neg_atTop' (4 / 3) (-4 / 3) (by norm_num) (by norm_num) tendsto_id).mul
          (tendsto_rpow_neg_atTop' (2 / 3) (-2 / 3) (by norm_num) (by norm_num) hg)).const_mul
          ((5 / 3 : ℝ) * c ^ 2))).sub_const (1 : ℝ)
  refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with Φ₀ hΦ₀
  have hy : 0 < g Φ₀ := by positivity
  have h4 : (5 / 3 : ℝ) * Φ₀ ^ (2 / 3 : ℝ) / (g Φ₀) ^ (8 / 3 : ℝ) = 1 := by
    rw [show (g Φ₀) ^ (8 / 3 : ℝ) = (5 / 3 : ℝ) * Φ₀ ^ (2 / 3 : ℝ) by
      dsimp only [g]; rw [Real.mul_rpow (by positivity) (by positivity), hc₀,
        ← Real.rpow_mul hΦ₀.le]; norm_num, div_self (by positivity)]
  rw [isoSpheroidMonotoneCore_def, sub_div, add_div, sub_div, h4,
    mul_rpow_div hc.le hy (sub_self (8 / 3 : ℝ)), Real.rpow_zero, mul_one,
    mul_rpow_div hc.le hy (by norm_num : (-4 / 3 : ℝ) - 8 / 3 = -4),
    mul_sq_div_rpow hy (by norm_num : (2 : ℝ) - 8 / 3 = -2 / 3)]

/-- Asymptotic power-law limit `φ_∞(Φ₀) / ((125 / 27)^(1 / 8) * Φ₀^(1 / 4)) → 1` as `Φ₀ → ∞`. -/
theorem tendsto_isoSpheroidAspectRatio_div_atTop :
    Tendsto
      (fun Φ₀ ↦ isoSpheroidAspectRatio Φ₀ / ((125 / 27 : ℝ) ^ (1 / 8 : ℝ) * Φ₀ ^ (1 / 4 : ℝ)))
      atTop (𝓝 1) :=
  tendsto_div_one_of_core_scaled
    (g := fun Φ₀ ↦ (125 / 27 : ℝ) ^ (1 / 8 : ℝ) * Φ₀ ^ (1 / 4 : ℝ))
    (s := fun Φ₀ ↦ ((125 / 27 : ℝ) ^ (1 / 8 : ℝ) * Φ₀ ^ (1 / 4 : ℝ)) ^ (8 / 3 : ℝ))
    (L := fun c ↦ c ^ (8 / 3 : ℝ) - 1)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with Φ₀ hΦ₀
        exact ⟨hΦ₀, by positivity, by positivity⟩)
    (fun _ hc ↦ tendsto_isoSpheroidCore_scaled_atTop hc)
    (fun _ ⟨hc0, hc1⟩ ↦ by linarith [Real.rpow_lt_one hc0.le hc1 (by norm_num : (0 : ℝ) < 8 / 3)])
    (fun _ hc1 ↦ by linarith [Real.one_lt_rpow hc1 (by norm_num : (0 : ℝ) < 8 / 3)])

/-- As `Φ₀ → ∞`, `isoSpheroidAspectRatio Φ₀` tends to `+∞`. -/
theorem tendsto_isoSpheroidAspectRatio_atTop : Tendsto isoSpheroidAspectRatio atTop atTop :=
  tendsto_atTop_of_div_one
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with Φ₀ hΦ₀; positivity)
    tendsto_isoSpheroidAspectRatio_div_atTop
    ((tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by positivity))

/-- Asymptotic power-law limit `(p_∞ / μ) / ((1 / 5) * (125 / 27)^(1 / 4) * Φ₀^(1 / 2)) → 1`
as `Φ₀ → ∞`. -/
theorem tendsto_isoSpheroidPressureRatio_div_atTop :
    Tendsto (fun Φ₀ ↦ isoSpheroidPressureRatio (isoSpheroidAspectRatio Φ₀) /
        ((1 / 5 : ℝ) * (125 / 27 : ℝ) ^ (1 / 4 : ℝ) * Φ₀ ^ (1 / 2 : ℝ)))
      atTop (𝓝 1) := by
  let g : ℝ → ℝ := fun Φ₀ ↦ (125 / 27 : ℝ) ^ (1 / 8 : ℝ) * Φ₀ ^ (1 / 4 : ℝ)
  have h1 : Tendsto (fun Φ₀ : ℝ ↦ (5 / 2) / ((1 / 5 : ℝ) * (g Φ₀) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      ((tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by positivity))).const_mul_atTop
      (by norm_num))
  have hinv : Tendsto (fun Φ₀ ↦ (isoSpheroidAspectRatio Φ₀ ^ 2)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_isoSpheroidAspectRatio_atTop).inv_tendsto_atTop
  have h2 : Tendsto (fun Φ₀ ↦ (isoSpheroidAspectRatio Φ₀ / g Φ₀) ^ 2 *
      (1 - ((isoSpheroidAspectRatio Φ₀) ^ 2)⁻¹) ^ 2) atTop (𝓝 1) := by
    simpa only [one_pow, sub_zero, mul_one] using
      (tendsto_isoSpheroidAspectRatio_div_atTop.pow 2).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow 2)
  have hsum := h1.add h2; rw [zero_add] at hsum; refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Φ₀ hΦ₀
  have hg2 : (1 / 5 : ℝ) * (g Φ₀) ^ 2 =
      (1 / 5 : ℝ) * (125 / 27 : ℝ) ^ (1 / 4 : ℝ) * Φ₀ ^ (1 / 2 : ℝ) := by
    dsimp only [g]; rw [mul_pow, ← Real.rpow_natCast ((125 / 27 : ℝ) ^ _) 2,
      ← Real.rpow_natCast (Φ₀ ^ _) 2, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hΦ₀.le]
    norm_num; ring
  rw [isoSpheroidPressureRatio_def, ← hg2]
  field_simp [(by positivity : g Φ₀ ≠ 0), (isoSpheroidAspectRatio_pos hΦ₀).ne']

/-- As `Φ₀ → ∞`, the isomorphic pressure ratio grows without bound. -/
theorem tendsto_isoSpheroidPressureRatio_atTop :
    Tendsto (fun Φ₀ ↦ isoSpheroidPressureRatio (isoSpheroidAspectRatio Φ₀)) atTop atTop :=
  tendsto_atTop_of_div_one
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with Φ₀ hΦ₀; positivity)
    tendsto_isoSpheroidPressureRatio_div_atTop
    ((tendsto_rpow_atTop (by norm_num)).const_mul_atTop (by positivity))

private theorem tendsto_isoSpheroidCore_scaled_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    let h : ℝ → ℝ := fun Φ₀ ↦ (27 / 125 : ℝ) ^ (1 / 10 : ℝ) * Φ₀ ^ (2 / 5 : ℝ)
    Tendsto (fun Φ₀ : ℝ ↦ isoSpheroidMonotoneCore Φ₀ (c * h Φ₀) / (h Φ₀) ^ (-4 / 3 : ℝ))
      (𝓝[>] 0) (𝓝 (c ^ 2 - c ^ (-4 / 3 : ℝ))) := by
  intro h
  have hc₁ : ((27 / 125 : ℝ) ^ (1 / 10 : ℝ)) ^ (10 / 3 : ℝ) = 3 / 5 := by
    rw [show (27 / 125 : ℝ) = (3 / 5 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hh0 := tendsto_const_mul_rpow_nhdsGT ((27 / 125 : ℝ) ^ (1 / 10 : ℝ)) (2 / 5) (by norm_num)
  have hlim : Tendsto (fun Φ₀ ↦ c ^ (8 / 3 : ℝ) * (h Φ₀) ^ (4 : ℝ) - c ^ (-4 / 3 : ℝ) + c ^ 2 -
      (5 / 3 : ℝ) * Φ₀ ^ (2 / 3 : ℝ) * (h Φ₀) ^ (4 / 3 : ℝ))
      (𝓝[>] 0) (𝓝 (c ^ 2 - c ^ (-4 / 3 : ℝ))) := by
    have hr2 := (tendsto_const_mul_rpow_nhdsGT (5 / 3) (2 / 3) (by norm_num)).mul
      (tendsto_rpow_nhdsGT_zero' (4 / 3) (by norm_num) hh0)
    simpa only [mul_zero, zero_sub, sub_zero, neg_add_eq_sub] using
      (((tendsto_rpow_nhdsGT_zero' 4 (by norm_num) hh0).const_mul (c ^ (8 / 3 : ℝ))).sub_const
        (c ^ (-4 / 3 : ℝ))).add_const (c ^ 2) |>.sub hr2
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with Φ₀ (hΦ₀ : 0 < Φ₀)
  have hy : 0 < h Φ₀ := by positivity
  have hh103 : (5 / 3 : ℝ) * Φ₀ ^ (-4 / 3 : ℝ) * (h Φ₀) ^ (10 / 3 : ℝ) = 1 := by
    have h0 : Φ₀ ^ (-4 / 3 : ℝ) * Φ₀ ^ ((2 / 5 : ℝ) * (10 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add hΦ₀]; norm_num
    rw [show h Φ₀ = (27 / 125 : ℝ) ^ (1 / 10 : ℝ) * Φ₀ ^ (2 / 5 : ℝ) from rfl,
      Real.mul_rpow (by positivity) (by positivity), hc₁, ← Real.rpow_mul hΦ₀.le]
    linear_combination ((5 / 3 : ℝ) * (3 / 5 : ℝ)) * h0
  rw [isoSpheroidMonotoneCore_def, sub_div, add_div, sub_div,
    mul_rpow_div hc.le hy (by norm_num : (8 / 3 : ℝ) - (-4 / 3 : ℝ) = 4),
    mul_rpow_div hc.le hy (sub_self (-4 / 3 : ℝ)), Real.rpow_zero, mul_one,
    mul_sq_div_rpow hy (by norm_num : (2 : ℝ) - (-4 / 3) = 10 / 3),
    show (5 / 3 : ℝ) * c ^ 2 * (Φ₀ ^ (-4 / 3 : ℝ) * (h Φ₀) ^ (10 / 3 : ℝ)) = c ^ 2 by
      linear_combination c ^ 2 * hh103,
    show (5 / 3 : ℝ) * Φ₀ ^ (2 / 3 : ℝ) / (h Φ₀) ^ (-4 / 3 : ℝ) =
      (5 / 3 : ℝ) * Φ₀ ^ (2 / 3 : ℝ) * (h Φ₀) ^ (4 / 3 : ℝ) by
      rw [div_eq_mul_inv, show (-4 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num, Real.rpow_neg hy.le,
        inv_inv]]

/-- Asymptotic power-law limit `φ_∞(Φ₀) / ((27 / 125)^(1 / 10) * Φ₀^(2 / 5)) → 1` as `Φ₀ → 0⁺`. -/
theorem tendsto_isoSpheroidAspectRatio_div_nhdsGT_zero :
    Tendsto
      (fun Φ₀ ↦ isoSpheroidAspectRatio Φ₀ / ((27 / 125 : ℝ) ^ (1 / 10 : ℝ) * Φ₀ ^ (2 / 5 : ℝ)))
      (𝓝[>] 0) (𝓝 1) :=
  tendsto_div_one_of_core_scaled
    (g := fun Φ₀ ↦ (27 / 125 : ℝ) ^ (1 / 10 : ℝ) * Φ₀ ^ (2 / 5 : ℝ))
    (s := fun Φ₀ ↦ ((27 / 125 : ℝ) ^ (1 / 10 : ℝ) * Φ₀ ^ (2 / 5 : ℝ)) ^ (-4 / 3 : ℝ))
    (L := fun c ↦ c ^ 2 - c ^ (-4 / 3 : ℝ))
    (by filter_upwards [self_mem_nhdsWithin] with Φ₀ (hΦ₀ : 0 < Φ₀)
        exact ⟨hΦ₀, by positivity, by positivity⟩)
    (fun _ hc ↦ tendsto_isoSpheroidCore_scaled_nhdsGT_zero hc)
    (fun c ⟨hc0, hc1⟩ ↦ by
      linarith [show 1 < c ^ (-4 / 3 : ℝ) by
        simpa using Real.rpow_lt_rpow_of_neg hc0 hc1 (by norm_num : (-4 / 3 : ℝ) < 0),
        show c ^ 2 < 1 by nlinarith])
    (fun c hc1 ↦ by
      linarith [show c ^ (-4 / 3 : ℝ) < 1 by
        simpa using Real.rpow_lt_rpow_of_neg zero_lt_one hc1 (by norm_num : (-4 / 3 : ℝ) < 0),
        show 1 < c ^ 2 by nlinarith])

/-- As `Φ₀ → 0⁺`, `isoSpheroidAspectRatio Φ₀` tends to `0⁺`. -/
theorem tendsto_isoSpheroidAspectRatio_nhdsGT_zero :
    Tendsto isoSpheroidAspectRatio (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa only [one_mul] using (tendsto_isoSpheroidAspectRatio_div_nhdsGT_zero.mul
      (tendsto_const_mul_rpow_nhdsGT ((27 / 125 : ℝ) ^ (1 / 10 : ℝ)) (2 / 5)
        (by norm_num))).congr' (by filter_upwards [self_mem_nhdsWithin] with Φ₀ (hΦ₀ : 0 < Φ₀)
                                   rw [div_mul_cancel₀ _ (by positivity)]))
    (by filter_upwards [self_mem_nhdsWithin] with Φ₀ (hΦ₀ : 0 < Φ₀)
        exact isoSpheroidAspectRatio_pos hΦ₀)

/-- Asymptotic power-law limit `(p_∞ / μ) / ((1 / 5) * (125 / 27)^(1 / 5) * Φ₀^(-4 / 5)) → 1`
as `Φ₀ → 0⁺`. -/
theorem tendsto_isoSpheroidPressureRatio_div_nhdsGT_zero :
    Tendsto (fun Φ₀ ↦ isoSpheroidPressureRatio (isoSpheroidAspectRatio Φ₀) /
        ((1 / 5 : ℝ) * (125 / 27 : ℝ) ^ (1 / 5 : ℝ) * Φ₀ ^ (-4 / 5 : ℝ)))
      (𝓝[>] 0) (𝓝 1) := by
  let c₁ : ℝ := (27 / 125 : ℝ) ^ (1 / 10 : ℝ)
  let h : ℝ → ℝ := fun Φ₀ ↦ c₁ * Φ₀ ^ (2 / 5 : ℝ)
  have hc₁2 : (c₁ ^ 2)⁻¹ = (125 / 27 : ℝ) ^ (1 / 5 : ℝ) := by
    dsimp only [c₁]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
      ← Real.inv_rpow (by norm_num)]; norm_num
  have h1 : Tendsto (fun Φ₀ : ℝ ↦ (5 / 2) * (5 * (h Φ₀) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
      (tendsto_const_nhds (x := (5 / 2 : ℝ))).mul ((tendsto_const_nhds (x := (5 : ℝ))).mul
        ((tendsto_const_mul_rpow_nhdsGT c₁ (2 / 5) (by norm_num)).pow 2))
  have hratio : Tendsto (fun Φ₀ ↦ h Φ₀ / isoSpheroidAspectRatio Φ₀) (𝓝[>] 0) (𝓝 1) := by
    simpa only [inv_one, inv_div] using
      tendsto_isoSpheroidAspectRatio_div_nhdsGT_zero.inv₀ one_ne_zero
  have h2 : Tendsto (fun Φ₀ ↦ (h Φ₀ / isoSpheroidAspectRatio Φ₀) ^ 2 *
      ((isoSpheroidAspectRatio Φ₀) ^ 2 - 1) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hφ0 := tendsto_isoSpheroidAspectRatio_nhdsGT_zero.mono_right nhdsWithin_le_nhds
    simpa only [one_pow, zero_pow (by norm_num : 2 ≠ 0), zero_sub, neg_sq, mul_one] using
      (hratio.pow 2).mul (((hφ0.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2)
  have hsum := h1.add h2; rw [zero_add] at hsum; refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Φ₀ (hΦ₀ : 0 < Φ₀)
  have hh2 : (1 / 5 : ℝ) * ((h Φ₀) ^ 2)⁻¹ =
      (1 / 5 : ℝ) * (125 / 27 : ℝ) ^ (1 / 5 : ℝ) * Φ₀ ^ (-4 / 5 : ℝ) := by
    dsimp only [h]; rw [mul_pow, mul_inv, hc₁2, ← Real.rpow_natCast (Φ₀ ^ _) 2,
      ← Real.rpow_mul hΦ₀.le, ← Real.rpow_neg hΦ₀.le]; norm_num; ring
  rw [isoSpheroidPressureRatio_def, ← hh2]
  field_simp [(by positivity : h Φ₀ ≠ 0), (isoSpheroidAspectRatio_pos hΦ₀).ne']

/-- As `Φ₀ → 0⁺`, the isomorphic pressure ratio grows without bound. -/
theorem tendsto_isoSpheroidPressureRatio_nhdsGT_zero :
    Tendsto (fun Φ₀ ↦ isoSpheroidPressureRatio (isoSpheroidAspectRatio Φ₀)) (𝓝[>] 0) atTop :=
  tendsto_atTop_of_div_one
    (by filter_upwards [self_mem_nhdsWithin] with Φ₀ (hΦ₀ : 0 < Φ₀); positivity)
    tendsto_isoSpheroidPressureRatio_div_nhdsGT_zero
    ((tendsto_rpow_neg_nhdsGT_zero (by norm_num)).const_mul_atTop (by positivity))

end

end Papers.arxiv_2411_04948
