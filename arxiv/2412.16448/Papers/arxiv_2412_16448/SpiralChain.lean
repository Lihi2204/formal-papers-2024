module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cosmas Kravaris, "Lower Bounds for the
   Universal TSP on the Plane", arXiv:2412.16448, https://arxiv.org/abs/2412.16448, DOI:
   https://doi.org/10.1007/s00454-026-00850-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16448.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Universal TSP on the Plane: Radial Rays and Spiral Chain Construction

This module formalizes Section 3 of Cosmas Kravaris, *"Lower bounds for the universal TSP on the
plane"* (`main.tex`, `arXiv:2412.16448`):

1. **Radial rays observation (`radialRay_perp_sec`)**: given `M ≥ 5`, ray index `j : ZMod M`, and
   radius `r ≥ 0`, the points on the adjacent rays `j ± 1` whose orthogonal projection onto
   `unitDir (gridAngle M j)` equals `r` lie at distance `r / Real.cos (2 * Real.pi / M)` from
   `centerPoint = (1/2, 1/2)` and are shifted by `± (r * Real.tan (2 * Real.pi / M))` along
   `unitNormal (gridAngle M j)`.
2. **Spiral chain construction (`SpiralChainData`, `spiral_chain_exists`)**: when the unit square
   `[0, 1]^2` contains no backtrack of length `l` and width `w` with `0 < w < l ≤ 0.01 M^(-4)`,
   `M > 180^2`, and `4 ∣ M`, inductive placement of backtracks perpendicular to the radial rays
   yields a strictly decreasing chain of `spiralChainLength M = M^2 / 50` points in `[0, 1]^2`
   whose consecutive distances are at least `0.1 / M` and whose radial indices step by `±1` in
   `ZMod M`.

## Main declarations

- `Papers.arxiv_2412_16448.centerPoint`: the center `(1/2, 1/2)` of `[0, 1]^2`.
- `Papers.arxiv_2412_16448.spiralChainLength`: chain length `M^2 / 50`.
- `Papers.arxiv_2412_16448.radialRay_perp_sec`: secant-expansion and orthogonal-shift observation
  for adjacent radial rays.
- `Papers.arxiv_2412_16448.SpiralChainData`: data and geometric invariants of a spiral chain.
- `Papers.arxiv_2412_16448.spiral_chain_exists`: existence of a spiral chain in a backtrack-free
  unit square.

## Source correspondence

- `main.tex`, Section 3 (lines 285–377).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_16448

/-! ### Center point, chain length, and radial ray geometry -/

/-- Center `(1/2, 1/2)` of the Euclidean unit square `[0, 1]^2`. -/
@[expose] noncomputable def centerPoint : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 2]

/-- Number of points `M^2 / 50` constructed along the spiral chain inside `[0, 1]^2`. -/
@[expose] def spiralChainLength (M : ℕ) : ℕ := M ^ 2 / 50

private theorem gridAngle_def (M : ℕ) (k : ZMod M) :
    gridAngle M k = 2 * Real.pi * (k.val : ℝ) / (M : ℝ) := rfl

private theorem unitDir_def (θ : ℝ) :
    unitDir θ = !₂[Real.cos θ, Real.sin θ] := rfl

private theorem unitNormal_def (θ : ℝ) :
    unitNormal θ = !₂[-Real.sin θ, Real.cos θ] := rfl

private theorem normalCoord_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalCoord θ x = -Real.sin θ * x 0 + Real.cos θ * x 1 := rfl

private theorem tangentCoord_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentCoord θ x = Real.cos θ * x 0 + Real.sin θ * x 1 := rfl

private theorem memDyadicSquareR_def {t : ℕ} (Q : DyadicSquare t) (x : EuclideanSpace ℝ (Fin 2)) :
    memDyadicSquareR Q x =
      ((Q.a.1 : ℝ) * dyadicSide t ≤ x 0 ∧ x 0 ≤ ((Q.a.1 : ℝ) + 1) * dyadicSide t ∧
       (Q.b.1 : ℝ) * dyadicSide t ≤ x 1 ∧ x 1 ≤ ((Q.b.1 : ℝ) + 1) * dyadicSide t) := rfl

private theorem memDyadicSquare_def {t : ℕ} (Q : DyadicSquare t) (p : UnitSquare) :
    memDyadicSquare Q p =
      ((Q.a.1 : ℝ) * dyadicSide t ≤ p.1 0 ∧ p.1 0 ≤ ((Q.a.1 : ℝ) + 1) * dyadicSide t ∧
       (Q.b.1 : ℝ) * dyadicSide t ≤ p.1 1 ∧ p.1 1 ≤ ((Q.b.1 : ℝ) + 1) * dyadicSide t) := rfl

private theorem unitDir_norm (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  rw [unitDir_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]

private theorem tangentCoord_sub (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    tangentCoord θ (x - y) = tangentCoord θ x - tangentCoord θ y := by
  simp only [tangentCoord_def, PiLp.sub_apply]
  ring

private theorem normalCoord_sub (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    normalCoord θ (x - y) = normalCoord θ x - normalCoord θ y := by
  simp only [normalCoord_def, PiLp.sub_apply]
  ring

private theorem tangentCoord_add (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    tangentCoord θ (x + y) = tangentCoord θ x + tangentCoord θ y := by
  simp only [tangentCoord_def, PiLp.add_apply]
  ring

private theorem normalCoord_add (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    normalCoord θ (x + y) = normalCoord θ x + normalCoord θ y := by
  simp only [normalCoord_def, PiLp.add_apply]
  ring

private theorem tangentCoord_smul (θ c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tangentCoord θ (c • x) = c * tangentCoord θ x := by
  simp only [tangentCoord_def, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem normalCoord_smul (θ c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    normalCoord θ (c • x) = c * normalCoord θ x := by
  simp only [normalCoord_def, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem tangentCoord_unitDir (θ : ℝ) : tangentCoord θ (unitDir θ) = 1 := by
  simp only [tangentCoord_def, unitDir_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [Real.cos_sq_add_sin_sq θ]

private theorem tangentCoord_unitNormal (θ : ℝ) : tangentCoord θ (unitNormal θ) = 0 := by
  simp only [tangentCoord_def, unitNormal_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem normalCoord_unitDir (θ : ℝ) : normalCoord θ (unitDir θ) = 0 := by
  simp only [normalCoord_def, unitDir_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem normalCoord_unitNormal (θ : ℝ) : normalCoord θ (unitNormal θ) = 1 := by
  simp only [normalCoord_def, unitNormal_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem norm_sq_eq_tangent_add_normal (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (tangentCoord θ v) ^ 2 + (normalCoord θ v) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp only [tangentCoord_def, normalCoord_def, Real.norm_eq_abs, sq_abs]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    v 0 ^ 2 + v 1 ^ 2 = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      rw [hcs, one_mul]
    _ = (Real.cos θ * v 0 + Real.sin θ * v 1) ^ 2 +
          (-Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2 := by ring

private theorem gridAngle_add_trig {M : ℕ} (hM : 0 < M) (a b : ZMod M) :
    Real.cos (gridAngle M (a + b)) = Real.cos (gridAngle M a + gridAngle M b) ∧
    Real.sin (gridAngle M (a + b)) = Real.sin (gridAngle M a + gridAngle M b) := by
  have : NeZero M := ⟨Nat.ne_of_gt hM⟩
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hval : (a + b).val = a.val + b.val ∨ (a + b).val + M = a.val + b.val := by
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    by_cases hlt : a.val + b.val < M
    · left
      rw [ZMod.val_add, Nat.mod_eq_of_lt hlt]
    · right
      rw [ZMod.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rcases hval with h1 | h2
  · have hang : gridAngle M (a + b) = gridAngle M a + gridAngle M b := by
      simp only [gridAngle_def, h1, Nat.cast_add]
      field_simp [hM_ne]
    rw [hang]
    exact ⟨rfl, rfl⟩
  · have hcast : ((a + b).val : ℝ) + (M : ℝ) = (a.val : ℝ) + (b.val : ℝ) := by
      exact_mod_cast h2
    have hang : gridAngle M (a + b) = gridAngle M a + gridAngle M b - 2 * Real.pi := by
      simp only [gridAngle_def]
      have hsub : ((a + b).val : ℝ) = (a.val : ℝ) + (b.val : ℝ) - (M : ℝ) := by linarith
      rw [hsub]
      field_simp [hM_ne]
    rw [hang, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    exact ⟨rfl, rfl⟩

private theorem gridAngle_add_one_trig {M : ℕ} (hM : 2 ≤ M) (j : ZMod M) :
    Real.cos (gridAngle M (j + 1)) = Real.cos (gridAngle M j + 2 * Real.pi / (M : ℝ)) ∧
    Real.sin (gridAngle M (j + 1)) = Real.sin (gridAngle M j + 2 * Real.pi / (M : ℝ)) := by
  have : Fact (1 < M) := ⟨by omega⟩
  have h1 : (1 : ZMod M).val = 1 := ZMod.val_one M
  have hang1 : gridAngle M 1 = 2 * Real.pi / (M : ℝ) := by
    simp [gridAngle_def, h1]
  simpa only [hang1] using gridAngle_add_trig (by omega : 0 < M) j 1

private theorem unitDir_gridAngle_add_one {M : ℕ} (hM : 2 ≤ M) (j : ZMod M) :
    unitDir (gridAngle M (j + 1)) =
      Real.cos (2 * Real.pi / (M : ℝ)) • unitDir (gridAngle M j) +
        Real.sin (2 * Real.pi / (M : ℝ)) • unitNormal (gridAngle M j) := by
  obtain ⟨hc, hs⟩ := gridAngle_add_one_trig hM j
  ext i
  fin_cases i
  · simp [unitDir_def, unitNormal_def, hc, Real.cos_add]
    ring
  · simp [unitDir_def, unitNormal_def, hs, Real.sin_add]
    ring

private theorem unitNormal_gridAngle_add_one {M : ℕ} (hM : 2 ≤ M) (j : ZMod M) :
    unitNormal (gridAngle M (j + 1)) =
      Real.cos (2 * Real.pi / (M : ℝ)) • unitNormal (gridAngle M j) -
        Real.sin (2 * Real.pi / (M : ℝ)) • unitDir (gridAngle M j) := by
  obtain ⟨hc, hs⟩ := gridAngle_add_one_trig hM j
  ext i
  fin_cases i
  · simp [unitDir_def, unitNormal_def, hs, Real.sin_add]
    ring
  · simp [unitDir_def, unitNormal_def, hc, Real.cos_add]
    ring

private theorem unitDir_gridAngle_sub_one {M : ℕ} (hM : 2 ≤ M) (j : ZMod M) :
    unitDir (gridAngle M (j - 1)) =
      Real.cos (2 * Real.pi / (M : ℝ)) • unitDir (gridAngle M j) -
        Real.sin (2 * Real.pi / (M : ℝ)) • unitNormal (gridAngle M j) := by
  have hd := unitDir_gridAngle_add_one hM (j - 1)
  have hn := unitNormal_gridAngle_add_one hM (j - 1)
  rw [sub_add_cancel] at hd hn
  let c := Real.cos (2 * Real.pi / (M : ℝ))
  let s := Real.sin (2 * Real.pi / (M : ℝ))
  calc
    unitDir (gridAngle M (j - 1))
      = (c ^ 2 + s ^ 2) • unitDir (gridAngle M (j - 1)) := by
          rw [Real.cos_sq_add_sin_sq, one_smul]
    _ = c • (c • unitDir (gridAngle M (j - 1)) + s • unitNormal (gridAngle M (j - 1))) -
          s • (c • unitNormal (gridAngle M (j - 1)) - s • unitDir (gridAngle M (j - 1))) := by
          module
    _ = c • unitDir (gridAngle M j) - s • unitNormal (gridAngle M j) := by
          rw [← hd, ← hn]

private theorem step_angle_bounds {M : ℕ} (hM : 5 ≤ M) :
    0 < 2 * Real.pi / (M : ℝ) ∧ 2 * Real.pi / (M : ℝ) < Real.pi / 2 ∧
      0 < Real.cos (2 * Real.pi / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM5 : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 < 2 * Real.pi / (M : ℝ) := by positivity
  have h2 : 2 * Real.pi / (M : ℝ) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hM_pos (by norm_num)]
    nlinarith
  have h3 : 0 < Real.cos (2 * Real.pi / (M : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  exact ⟨h1, h2, h3⟩

/-- **Radial ray perpendicular intersection**: for `M ≥ 5`, ray index `j : ZMod M`, and radial
distance `r ≥ 0`, the points on rays `j + 1` and `j - 1` whose orthogonal projection onto
`unitDir (gridAngle M j)` equals `r` are `centerPoint + (r / Real.cos (2 * Real.pi / M)) •
unitDir (gridAngle M (j ± 1))`. Each lies at Euclidean distance `r / Real.cos (2 * Real.pi / M)`
from `centerPoint` and differs from `centerPoint + r • unitDir (gridAngle M j)` by
`± (r * Real.tan (2 * Real.pi / M)) • unitNormal (gridAngle M j)`. -/
theorem radialRay_perp_sec {M : ℕ} (hM : 5 ≤ M) (j : ZMod M) {r : ℝ} (hr : 0 ≤ r) :
    let δ := 2 * Real.pi / (M : ℝ)
    let θ := gridAngle M j
    let s := r / Real.cos δ
    let a := centerPoint + s • unitDir (gridAngle M (j + 1))
    let b := centerPoint + s • unitDir (gridAngle M (j - 1))
    0 ≤ s ∧
    tangentCoord θ (a - centerPoint) = r ∧
    tangentCoord θ (b - centerPoint) = r ∧
    (∀ t : ℝ, tangentCoord θ ((centerPoint + t • unitDir (gridAngle M (j + 1))) - centerPoint) = r →
      t = s) ∧
    (∀ t : ℝ, tangentCoord θ ((centerPoint + t • unitDir (gridAngle M (j - 1))) - centerPoint) = r →
      t = s) ∧
    a - (centerPoint + r • unitDir θ) = (r * Real.tan δ) • unitNormal θ ∧
    b - (centerPoint + r • unitDir θ) = (-(r * Real.tan δ)) • unitNormal θ ∧
    ‖a - centerPoint‖ = s ∧
    ‖b - centerPoint‖ = s := by
  intro δ θ s a b
  obtain ⟨_, _, hcos_pos⟩ := step_angle_bounds hM
  have hcos_ne : Real.cos δ ≠ 0 := hcos_pos.ne'
  have hs_nonneg : 0 ≤ s := div_nonneg hr hcos_pos.le
  have hM2 : 2 ≤ M := by omega
  have hdir_add : unitDir (gridAngle M (j + 1)) =
      Real.cos δ • unitDir θ + Real.sin δ • unitNormal θ :=
    unitDir_gridAngle_add_one hM2 j
  have hdir_sub : unitDir (gridAngle M (j - 1)) =
      Real.cos δ • unitDir θ - Real.sin δ • unitNormal θ :=
    unitDir_gridAngle_sub_one hM2 j
  have hproj_add : ∀ t : ℝ,
      tangentCoord θ ((centerPoint + t • unitDir (gridAngle M (j + 1))) - centerPoint) =
        t * Real.cos δ := by
    intro t
    rw [add_sub_cancel_left, tangentCoord_smul, hdir_add, tangentCoord_add,
      tangentCoord_smul, tangentCoord_smul, tangentCoord_unitDir, tangentCoord_unitNormal]
    ring
  have hproj_sub : ∀ t : ℝ,
      tangentCoord θ ((centerPoint + t • unitDir (gridAngle M (j - 1))) - centerPoint) =
        t * Real.cos δ := by
    intro t
    rw [add_sub_cancel_left, tangentCoord_smul, hdir_sub, tangentCoord_sub,
      tangentCoord_smul, tangentCoord_smul, tangentCoord_unitDir, tangentCoord_unitNormal]
    ring
  refine ⟨hs_nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hproj_add s]
    exact div_mul_cancel₀ r hcos_ne
  · rw [hproj_sub s]
    exact div_mul_cancel₀ r hcos_ne
  · intro t ht
    rw [hproj_add t] at ht
    exact (eq_div_iff hcos_ne).mpr ht
  · intro t ht
    rw [hproj_sub t] at ht
    exact (eq_div_iff hcos_ne).mpr ht
  · have ha_sub : a - (centerPoint + r • unitDir θ) =
        s • unitDir (gridAngle M (j + 1)) - r • unitDir θ := by
      simp only [a]; abel
    rw [ha_sub, hdir_add, smul_add, smul_smul, smul_smul]
    have hsc : s * Real.cos δ = r := div_mul_cancel₀ r hcos_ne
    have hss : s * Real.sin δ = r * Real.tan δ := by
      simp only [s, Real.tan_eq_sin_div_cos]
      ring
    rw [hsc, hss, add_sub_cancel_left]
  · have hb_sub : b - (centerPoint + r • unitDir θ) =
        s • unitDir (gridAngle M (j - 1)) - r • unitDir θ := by
      simp only [b]; abel
    rw [hb_sub, hdir_sub, smul_sub, smul_smul, smul_smul]
    have hsc : s * Real.cos δ = r := div_mul_cancel₀ r hcos_ne
    have hss : s * Real.sin δ = r * Real.tan δ := by
      simp only [s, Real.tan_eq_sin_div_cos]
      ring
    rw [hsc, hss]
    module
  · simp only [a, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs_nonneg,
      unitDir_norm, mul_one]
  · simp only [b, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs_nonneg,
      unitDir_norm, mul_one]

private theorem gridAngle_add_quarter {M : ℕ} (hM : 5 ≤ M) (hM4 : 4 ∣ M) (j : ZMod M) :
    unitDir (gridAngle M (j + ↑(M / 4))) = unitNormal (gridAngle M j) := by
  have : NeZero M := ⟨by omega⟩
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  have hlt : M / 4 < M := Nat.div_lt_self (by omega) (by omega)
  have hval : ((M / 4 : ℕ) : ZMod M).val = M / 4 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hdiv : 4 * (M / 4) = M := Nat.mul_div_cancel' hM4
  have hdiv_real : (4 : ℝ) * ((M / 4 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hdiv
  have hq : gridAngle M ↑(M / 4) = Real.pi / 2 := by
    simp only [gridAngle_def, hval]
    rw [← hdiv_real]
    field_simp [hM_ne]
    norm_num
  obtain ⟨hc, hs⟩ := gridAngle_add_trig (by omega : 0 < M) j ↑(M / 4)
  rw [hq, Real.cos_add_pi_div_two] at hc
  rw [hq, Real.sin_add_pi_div_two] at hs
  ext i
  fin_cases i
  · simp [unitDir_def, unitNormal_def, hc]
  · simp [unitDir_def, unitNormal_def, hs]

/-! ### Analytic bounds on the spiral radius -/

private noncomputable def spiralRadius (M i : ℕ) : ℝ :=
  (1 / 4 : ℝ) * (Real.cos (2 * Real.pi / (M : ℝ))) ^ (-(i : ℤ))

private theorem spiralRadius_zero (M : ℕ) : spiralRadius M 0 = 1 / 4 := by
  simp [spiralRadius]

private theorem spiralRadius_succ {M : ℕ} (hM : 5 ≤ M) (i : ℕ) :
    spiralRadius M (i + 1) = spiralRadius M i / Real.cos (2 * Real.pi / (M : ℝ)) := by
  obtain ⟨_, _, hcos_pos⟩ := step_angle_bounds hM
  have hcos_ne : Real.cos (2 * Real.pi / (M : ℝ)) ≠ 0 := hcos_pos.ne'
  simp only [spiralRadius, Nat.cast_add, Nat.cast_one]
  have hexp : -((i : ℤ) + 1) = -(i : ℤ) + (-1) := by ring
  rw [hexp, zpow_add₀ hcos_ne, zpow_neg_one]
  ring

private theorem cos_step_lower {M : ℕ} (hM : 180 ^ 2 < M) :
    1 - 22 / (M : ℝ) ^ 2 ≤ Real.cos (2 * Real.pi / (M : ℝ)) ∧
      0 < Real.cos (2 * Real.pi / (M : ℝ)) := by
  have hM5 : 5 ≤ M := by omega
  obtain ⟨hδ_pos, _, hcos_pos⟩ := step_angle_bounds hM5
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let δ := 2 * Real.pi / (M : ℝ)
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hδ_le_one : δ ≤ 1 := by
    rw [div_le_one hM_pos]
    linarith
  have hcos_bd := Real.cos_bound (x := δ) (by rw [abs_le]; exact ⟨by linarith, hδ_le_one⟩)
  dsimp only [δ] at hcos_bd
  rw [abs_le] at hcos_bd
  have hpi_nonneg : 0 ≤ Real.pi := Real.pi_pos.le
  have hδ_nonneg : 0 ≤ 2 * Real.pi / (M : ℝ) := hδ_pos.le
  have hδ_le1 : 2 * Real.pi / (M : ℝ) ≤ 1 := hδ_le_one
  have hδ_sq_le_one : (2 * Real.pi / (M : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have h4_le_sq : |2 * Real.pi / (M : ℝ)| ^ 4 ≤ (2 * Real.pi / (M : ℝ)) ^ 2 := by
    rw [abs_of_nonneg hδ_nonneg]
    have h4 : (2 * Real.pi / (M : ℝ)) ^ 4 =
        (2 * Real.pi / (M : ℝ)) ^ 2 * (2 * Real.pi / (M : ℝ)) ^ 2 := by ring
    nlinarith
  have herr_le :
      (2 * Real.pi / (M : ℝ)) ^ 2 / 2 + |2 * Real.pi / (M : ℝ)| ^ 4 * (5 / 96) ≤
        22 / (M : ℝ) ^ 2 := by
    have h1 : (2 * Real.pi / (M : ℝ)) ^ 2 / 2 + |2 * Real.pi / (M : ℝ)| ^ 4 * (5 / 96) ≤
        (53 / 96 : ℝ) * (2 * Real.pi / (M : ℝ)) ^ 2 := by linarith
    have h2 : (53 / 96 : ℝ) * (2 * Real.pi / (M : ℝ)) ^ 2 =
        ((53 / 24 : ℝ) * Real.pi ^ 2) / (M : ℝ) ^ 2 := by ring
    have hnum : (53 / 24 : ℝ) * Real.pi ^ 2 ≤ 22 := by nlinarith
    have h3 : ((53 / 24 : ℝ) * Real.pi ^ 2) / (M : ℝ) ^ 2 ≤ 22 / (M : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    linarith
  refine ⟨by linarith [hcos_bd.1], hcos_pos⟩

private theorem spiralRadius_bounds {M i : ℕ} (hM : 180 ^ 2 < M) (hi : i ≤ spiralChainLength M) :
    (1 / 4 : ℝ) ≤ spiralRadius M i ∧ spiralRadius M i ≤ 9 / 20 := by
  obtain ⟨hcos_lo, hcos_pos⟩ := cos_step_lower hM
  have hcos_le_one : Real.cos (2 * Real.pi / (M : ℝ)) ≤ 1 := Real.cos_le_one _
  have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM_sq_gt : (32400 : ℝ) ^ 2 < (M : ℝ) ^ 2 := by nlinarith
  have hpow_le_one : Real.cos (2 * Real.pi / (M : ℝ)) ^ i ≤ 1 :=
    pow_le_one₀ hcos_pos.le hcos_le_one
  have hpow_pos : 0 < Real.cos (2 * Real.pi / (M : ℝ)) ^ i := pow_pos hcos_pos i
  have hrad_eq : spiralRadius M i = (1 / 4 : ℝ) * (Real.cos (2 * Real.pi / (M : ℝ)) ^ i)⁻¹ := by
    simp only [spiralRadius, zpow_neg, zpow_natCast]
  have hlo : (1 / 4 : ℝ) ≤ spiralRadius M i := by
    rw [hrad_eq]
    have hinv : 1 ≤ (Real.cos (2 * Real.pi / (M : ℝ)) ^ i)⁻¹ :=
      (one_le_inv₀ hpow_pos).mpr hpow_le_one
    linarith
  have hdiv_le_one : 22 / (M : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hstep_ge : (-2 : ℝ) ≤ -22 / (M : ℝ) ^ 2 := by
    rw [neg_div]; linarith
  have hbern : 1 + (i : ℝ) * (-22 / (M : ℝ) ^ 2) ≤ (1 + (-22 / (M : ℝ) ^ 2)) ^ i :=
    one_add_mul_le_pow hstep_ge i
  have hbase_nonneg : 0 ≤ 1 + (-22 / (M : ℝ) ^ 2) := by
    rw [neg_div]; linarith
  have hpow_ge : 1 + (-22 / (M : ℝ) ^ 2) ≤ Real.cos (2 * Real.pi / (M : ℝ)) := by
    rw [neg_div]; linarith
  have hpow_mono : (1 + (-22 / (M : ℝ) ^ 2)) ^ i ≤ Real.cos (2 * Real.pi / (M : ℝ)) ^ i :=
    pow_le_pow_left₀ hbase_nonneg hpow_ge i
  have hi_nat : 50 * i ≤ M ^ 2 := by
    have : i ≤ M ^ 2 / 50 := hi
    omega
  have hi_real : (50 : ℝ) * (i : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast hi_nat
  have hterm_le : (i : ℝ) * (22 / (M : ℝ) ^ 2) ≤ 11 / 25 := by
    have h1 : (i : ℝ) * 22 ≤ (11 / 25 : ℝ) * (M : ℝ) ^ 2 := by linarith
    calc
      (i : ℝ) * (22 / (M : ℝ) ^ 2) = ((i : ℝ) * 22) / (M : ℝ) ^ 2 := by ring
      _ ≤ ((11 / 25 : ℝ) * (M : ℝ) ^ 2) / (M : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h1 (by positivity)
      _ = 11 / 25 := mul_div_cancel_right₀ (11 / 25 : ℝ) (by positivity)
  have hpow_lower : (14 / 25 : ℝ) ≤ Real.cos (2 * Real.pi / (M : ℝ)) ^ i := by
    have hlin : (14 / 25 : ℝ) ≤ 1 + (i : ℝ) * (-22 / (M : ℝ) ^ 2) := by
      have : (i : ℝ) * (-22 / (M : ℝ) ^ 2) = -((i : ℝ) * (22 / (M : ℝ) ^ 2)) := by ring
      linarith
    linarith
  have hhi : spiralRadius M i ≤ 9 / 20 := by
    rw [hrad_eq]
    have hinv_le : (Real.cos (2 * Real.pi / (M : ℝ)) ^ i)⁻¹ ≤ 25 / 14 := by
      rw [inv_le_comm₀ hpow_pos (by norm_num)]
      linarith
    linarith
  exact ⟨hlo, hhi⟩

/-! ### Spiral chain data structure and inductive construction -/

/-- A spiral chain of `spiralChainLength M` points in `UnitSquare` strictly decreasing in `le`,
approximating radial ray intersections at exponentially growing radii `(1/4) sec(2π/M)^i`. -/
structure SpiralChainData (M : ℕ) (le : LinearOrder UnitSquare) (l : ℝ) where
  /-- Sequence of points `p_0 > p_1 > ... > p_{K-1}` in `UnitSquare`. -/
  p : Fin (spiralChainLength M) → UnitSquare
  /-- Radial ray index `j_i ∈ ZMod M` associated with `p_i`. -/
  rayIdx : Fin (spiralChainLength M) → ZMod M
  /-- The chain is strictly decreasing with respect to `le`. -/
  p_decreasing : ∀ i : Fin (spiralChainLength M - 1),
    @LT.lt UnitSquare le.toLT (p ⟨i.1 + 1, by omega⟩) (p ⟨i.1, by omega⟩)
  /-- Distance from `p_i` to `centerPoint` is within `2(i+1)l` of `(1/4) cos(2π/M)^(-i)`. -/
  norm_bounds : ∀ i : Fin (spiralChainLength M),
    (1 / 4 : ℝ) * (Real.cos (2 * Real.pi / M)) ^ (-(i.1 : ℤ)) - 2 * (i.1 + 1 : ℝ) * l ≤
      ‖(p i).1 - centerPoint‖ ∧
    ‖(p i).1 - centerPoint‖ ≤
      (1 / 4 : ℝ) * (Real.cos (2 * Real.pi / M)) ^ (-(i.1 : ℤ)) + 2 * (i.1 + 1 : ℝ) * l
  /-- Each `p_i` lies within `2(i+1)l` of a point on ray `rayIdx i` at radius `r ∈ [1/4, 1/2]`. -/
  ray_close : ∀ i : Fin (spiralChainLength M),
    ∃ r : ℝ, (1 / 4 : ℝ) ≤ r ∧ r ≤ (1 / 2 : ℝ) ∧
      ‖(p i).1 - (centerPoint + r • unitDir (gridAngle M (rayIdx i)))‖ ≤ 2 * (i.1 + 1 : ℝ) * l
  /-- Consecutive points along the chain have Euclidean distance at least `0.1 / M`. -/
  step_dist_ge : ∀ i : Fin (spiralChainLength M - 1),
    (1 / 10 : ℝ) / (M : ℝ) ≤ dist (p ⟨i.1, by omega⟩) (p ⟨i.1 + 1, by omega⟩)
  /-- Consecutive radial ray indices step by `+1` or `-1` in `ZMod M`. -/
  rayIdx_step : ∀ i : Fin (spiralChainLength M - 1),
    rayIdx ⟨i.1 + 1, by omega⟩ - rayIdx ⟨i.1, by omega⟩ ∈ ({1, -1} : Set (ZMod M))

private structure StepState (M : ℕ) (le : LinearOrder UnitSquare) (l : ℝ) (i : ℕ) where
  pt : UnitSquare
  ray : ZMod M
  close : ‖pt.1 - (centerPoint + spiralRadius M i • unitDir (gridAngle M ray))‖ ≤
    2 * (i : ℝ) * l

private noncomputable def initialStepState {M : ℕ} (hM : 5 ≤ M)
    (le : LinearOrder UnitSquare) (l : ℝ) : StepState M le l 0 := by
  have : NeZero M := ⟨by omega⟩
  have hval0 : (0 : ZMod M).val = 0 := ZMod.val_zero
  have hang0 : gridAngle M 0 = 0 := by simp [gridAngle_def, hval0]
  let p₀ : UnitSquare := mkUnitSquare (3 / 4) (1 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hp₀_eq : p₀.1 = centerPoint + spiralRadius M 0 • unitDir (gridAngle M 0) := by
    rw [spiralRadius_zero, hang0]
    ext k
    fin_cases k
    · simp [p₀, centerPoint, unitDir_def]
      norm_num
    · simp [p₀, centerPoint, unitDir_def]
  refine ⟨p₀, 0, ?_⟩
  rw [hp₀_eq, sub_self, norm_zero]
  simp

private theorem mem_unitSquare_of_norm_center_lt_half {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x - centerPoint‖ < 1 / 2) :
    x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : |x 0 - 1 / 2| ≤ ‖x - centerPoint‖ := by
    simpa [centerPoint, Real.norm_eq_abs] using
      PiLp.norm_apply_le (p := (2 : ENNReal)) (x - centerPoint) 0
  have h1 : |x 1 - 1 / 2| ≤ ‖x - centerPoint‖ := by
    simpa [centerPoint, Real.norm_eq_abs] using
      PiLp.norm_apply_le (p := (2 : ENNReal)) (x - centerPoint) 1
  rw [abs_le] at h0 h1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem rect_point_close {φ : ℝ} {p₀ c : EuclideanSpace ℝ (Fin 2)} {shift l w : ℝ}
    (hc : c = p₀ + shift • unitDir φ) (hwl : w ≤ l)
    {z : EuclideanSpace ℝ (Fin 2)}
    (htan : |tangentCoord φ (z - p₀) - shift| ≤ l / 2)
    (hnorm : |normalCoord φ z - normalCoord φ p₀| ≤ w) :
    ‖z - c‖ ≤ 2 * l := by
  have hl_nonneg : 0 ≤ l := by
    have : 0 ≤ l / 2 := le_trans (abs_nonneg _) htan
    linarith
  have hw_nonneg : 0 ≤ w := le_trans (abs_nonneg _) hnorm
  have hzc : z - c = (z - p₀) - shift • unitDir φ := by rw [hc]; abel
  have htc : tangentCoord φ (z - c) = tangentCoord φ (z - p₀) - shift := by
    rw [hzc, tangentCoord_sub, tangentCoord_smul, tangentCoord_unitDir, mul_one]
  have hnc : normalCoord φ (z - c) = normalCoord φ z - normalCoord φ p₀ := by
    rw [hzc, normalCoord_sub, normalCoord_smul, normalCoord_unitDir, mul_zero, sub_zero,
      normalCoord_sub]
  have hsq : ‖z - c‖ ^ 2 ≤ (2 * l) ^ 2 := by
    rw [norm_sq_eq_tangent_add_normal φ, htc, hnc]
    rw [abs_le] at htan hnorm
    have ht2 : (tangentCoord φ (z - p₀) - shift) ^ 2 ≤ (l / 2) ^ 2 := by nlinarith
    have hn2 : (normalCoord φ z - normalCoord φ p₀) ^ 2 ≤ w ^ 2 := by nlinarith
    have hw2 : w ^ 2 ≤ l ^ 2 := by nlinarith
    nlinarith
  nlinarith [norm_nonneg (z - c)]

private theorem shift_bounds {M i : ℕ} (hM : 180 ^ 2 < M) (hi : i < spiralChainLength M)
    {l : ℝ} (hl : l ≤ (1 / 100 : ℝ) / (M : ℝ) ^ 4) :
    (1 : ℝ) / (M : ℝ) ≤ spiralRadius M i * Real.tan (2 * Real.pi / (M : ℝ)) ∧
    0 < spiralRadius M i * Real.tan (2 * Real.pi / (M : ℝ)) - l / 2 := by
  have hM5 : 5 ≤ M := by omega
  have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  obtain ⟨hr_lo, _⟩ := spiralRadius_bounds hM (le_of_lt hi)
  obtain ⟨hδ_pos, hδ_lt_pi2, _⟩ := step_angle_bounds hM5
  have htan_ge : 2 * Real.pi / (M : ℝ) ≤ Real.tan (2 * Real.pi / (M : ℝ)) :=
    (Real.lt_tan hδ_pos hδ_lt_pi2).le
  have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hshift_ge : (1 : ℝ) / (M : ℝ) ≤ spiralRadius M i * Real.tan (2 * Real.pi / (M : ℝ)) := by
    have h1 : (4 : ℝ) / (M : ℝ) ≤ 2 * Real.pi / (M : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (4 : ℝ) / (M : ℝ) ≤ Real.tan (2 * Real.pi / (M : ℝ)) := le_trans h1 htan_ge
    calc
      (1 : ℝ) / (M : ℝ) = (1 / 4 : ℝ) * ((4 : ℝ) / (M : ℝ)) := by ring
      _ ≤ spiralRadius M i * Real.tan (2 * Real.pi / (M : ℝ)) :=
        mul_le_mul hr_lo h2 (by positivity) (by positivity)
  have hl_small : l ≤ (1 / 100 : ℝ) / (M : ℝ) := by
    have hM3 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    calc
      l ≤ (1 / 100 : ℝ) / (M : ℝ) ^ 4 := hl
      _ ≤ (1 / 100 : ℝ) / (M : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  have hl_half : l / 2 ≤ (1 / 200 : ℝ) / (M : ℝ) := by
    calc
      l / 2 ≤ ((1 / 100 : ℝ) / (M : ℝ)) / 2 :=
        div_le_div_of_nonneg_right hl_small (by norm_num)
      _ = (1 / 200 : ℝ) / (M : ℝ) := by ring
  have hMinv : 0 ≤ (M : ℝ)⁻¹ := by positivity
  have hgap : (1 / 2 : ℝ) / (M : ℝ) ≤
      spiralRadius M i * Real.tan (2 * Real.pi / (M : ℝ)) - l / 2 := by
    simp only [div_eq_mul_inv] at hshift_ge hl_half ⊢
    linarith
  exact ⟨hshift_ge, lt_of_lt_of_le (by positivity) hgap⟩

private theorem step_err_sum_le {M i : ℕ} (hM : 180 ^ 2 < M) (hi : i < spiralChainLength M)
    {l : ℝ} (hl_pos : 0 < l) (hl : l ≤ (1 / 100 : ℝ) / (M : ℝ) ^ 4) :
    2 * (i : ℝ) * l + 2 * ((i + 1 : ℕ) : ℝ) * l ≤ (9 / 10 : ℝ) / (M : ℝ) := by
  have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hi_nat : 50 * (i + 1) ≤ M ^ 2 := by
    have : i < M ^ 2 / 50 := hi
    omega
  have hi_real : (50 : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast hi_nat
  have hsum_i : 2 * (i : ℝ) + 2 * ((i + 1 : ℕ) : ℝ) ≤ (2 / 25 : ℝ) * (M : ℝ) ^ 2 := by
    push_cast at hi_real ⊢; linarith
  have hprod : (2 * (i : ℝ) + 2 * ((i + 1 : ℕ) : ℝ)) * l ≤
      ((2 / 25 : ℝ) * (M : ℝ) ^ 2) * ((1 / 100 : ℝ) / (M : ℝ) ^ 4) :=
    mul_le_mul hsum_i hl hl_pos.le (by positivity)
  have hfrac_eq : ((2 / 25 : ℝ) * (M : ℝ) ^ 2) * ((1 / 100 : ℝ) / (M : ℝ) ^ 4) =
      (1 / 1250 : ℝ) / (M : ℝ) ^ 2 := by
    have hM_ne : (M : ℝ) ≠ 0 := by positivity
    field_simp [hM_ne]
    norm_num
  have hfrac_le : (1 / 1250 : ℝ) / (M : ℝ) ^ 2 ≤ (9 / 10 : ℝ) / (M : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

private theorem step_err_single_lt {M i : ℕ} (hM : 180 ^ 2 < M) (hi : i < spiralChainLength M)
    {l : ℝ} (hl_pos : 0 < l) (hl : l ≤ (1 / 100 : ℝ) / (M : ℝ) ^ 4) :
    2 * l + 2 * (i : ℝ) * l < 1 / 20 := by
  have hM_gt : (32400 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hi_nat : 50 * (i + 1) ≤ M ^ 2 := by
    have : i < M ^ 2 / 50 := hi
    omega
  have hi_real : (50 : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast hi_nat
  have hsum_i : 2 + 2 * (i : ℝ) ≤ (1 / 25 : ℝ) * (M : ℝ) ^ 2 := by
    push_cast at hi_real ⊢; linarith
  have hprod : (2 + 2 * (i : ℝ)) * l ≤
      ((1 / 25 : ℝ) * (M : ℝ) ^ 2) * ((1 / 100 : ℝ) / (M : ℝ) ^ 4) :=
    mul_le_mul hsum_i hl hl_pos.le (by positivity)
  have hfrac_eq : ((1 / 25 : ℝ) * (M : ℝ) ^ 2) * ((1 / 100 : ℝ) / (M : ℝ) ^ 4) =
      (1 / 2500 : ℝ) / (M : ℝ) ^ 2 := by
    have hM_ne : (M : ℝ) ≠ 0 := by positivity
    field_simp [hM_ne]
    norm_num
  have hfrac_lt : (1 / 2500 : ℝ) / (M : ℝ) ^ 2 < 1 / 20 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

private theorem next_step_state {M : ℕ} (hM : 180 ^ 2 < M) (hM4 : 4 ∣ M)
    (le : LinearOrder UnitSquare) {l w : ℝ} (hw_pos : 0 < w) (hwl : w < l)
    (hl : l ≤ (1 / 100 : ℝ) / (M : ℝ) ^ 4)
    (hno_bt : ¬ ContainsBacktrack M le (⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩ : DyadicSquare 0) l w)
    {i : ℕ} (hi : i < spiralChainLength M) (s : StepState M le l i) :
    ∃ s' : StepState M le l (i + 1),
      @LT.lt UnitSquare le.toLT s'.pt s.pt ∧
      (1 / 10 : ℝ) / (M : ℝ) ≤ dist s.pt s'.pt ∧
      s'.ray - s.ray ∈ ({1, -1} : Set (ZMod M)) := by
  have hM5 : 5 ≤ M := by omega
  have hl_pos : 0 < l := lt_trans hw_pos hwl
  obtain ⟨hr_lo, _⟩ := spiralRadius_bounds hM (le_of_lt hi)
  obtain ⟨hr'_lo, hr'_hi⟩ := spiralRadius_bounds hM (Nat.succ_le_of_lt hi)
  let δ := 2 * Real.pi / (M : ℝ)
  let θ := gridAngle M s.ray
  let k : ZMod M := s.ray + ↑(M / 4)
  let φ := gridAngle M k
  have hdir_q : unitDir φ = unitNormal θ := gridAngle_add_quarter hM5 hM4 s.ray
  let shift := spiralRadius M i * Real.tan δ
  obtain ⟨hshift_ge, hgap_pos⟩ := shift_bounds hM hi hl
  let off := normalCoord φ s.pt.1
  let q_i := centerPoint + spiralRadius M i • unitDir θ
  let a := centerPoint + spiralRadius M (i + 1) • unitDir (gridAngle M (s.ray + 1))
  let b := centerPoint + spiralRadius M (i + 1) • unitDir (gridAngle M (s.ray - 1))
  let c := s.pt.1 + shift • unitDir φ
  let d := s.pt.1 - shift • unitDir φ
  obtain ⟨_, _, _, _, _, ha_shift, hb_shift, _, _⟩ :=
    radialRay_perp_sec hM5 s.ray (by linarith : 0 ≤ spiralRadius M i)
  have ha_eq : a = q_i + shift • unitDir φ := by
    rw [hdir_q]
    have hsub : a - q_i = shift • unitNormal θ := by
      simpa [a, q_i, θ, δ, shift, spiralRadius_succ hM5 i] using ha_shift
    calc
      a = q_i + (a - q_i) := (add_sub_cancel q_i a).symm
      _ = q_i + shift • unitNormal θ := by rw [hsub]
  have hb_eq : b = q_i - shift • unitDir φ := by
    rw [hdir_q]
    have hsub : b - q_i = (-(shift)) • unitNormal θ := by
      simpa [b, q_i, θ, δ, shift, spiralRadius_succ hM5 i] using hb_shift
    calc
      b = q_i + (b - q_i) := (add_sub_cancel q_i b).symm
      _ = q_i + (-(shift)) • unitNormal θ := by rw [hsub]
      _ = q_i - shift • unitNormal θ := by rw [neg_smul, sub_eq_add_neg]
  have hca : c - a = s.pt.1 - q_i := by rw [ha_eq]; simp only [c]; abel
  have hdb : d - b = s.pt.1 - q_i := by rw [hb_eq]; simp only [d]; abel
  let R₁R : Set (EuclideanSpace ℝ (Fin 2)) := {x : EuclideanSpace ℝ (Fin 2) |
    tangentCoord φ x - tangentCoord φ s.pt.1 ∈ Set.Icc (shift - l / 2) (shift + l / 2) ∧
    |normalCoord φ x - off| ≤ w}
  let R₂R : Set (EuclideanSpace ℝ (Fin 2)) := {x : EuclideanSpace ℝ (Fin 2) |
    tangentCoord φ x - tangentCoord φ s.pt.1 ∈
      Set.Icc (-(shift - l / 2) - l) (-(shift - l / 2)) ∧
    |normalCoord φ x - off| ≤ w}
  let R₁ : Set UnitSquare := {q : UnitSquare | q.1 ∈ R₁R}
  let R₂ : Set UnitSquare := {q : UnitSquare | q.1 ∈ R₂R}
  have h_all_unit : ∀ x ∈ R₁R ∪ R₂R,
      x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    have hxc_or_d : ‖x - c‖ ≤ 2 * l ∨ ‖x - d‖ ≤ 2 * l := by
      rcases hx with ⟨⟨ht1, ht2⟩, hn⟩ | ⟨⟨ht1, ht2⟩, hn⟩
      · left
        exact rect_point_close rfl hwl.le
          (by rw [tangentCoord_sub, abs_le]; exact ⟨by linarith, by linarith⟩) hn
      · right
        have hd_add : d = s.pt.1 + (-shift) • unitDir φ := by simp only [d, neg_smul]; abel
        exact rect_point_close hd_add hwl.le
          (by rw [tangentCoord_sub, abs_le]; exact ⟨by linarith, by linarith⟩) hn
    have hx_ab : ‖x - a‖ ≤ 2 * l + 2 * (i : ℝ) * l ∨ ‖x - b‖ ≤ 2 * l + 2 * (i : ℝ) * l := by
      rcases hxc_or_d with h1 | h2
      · left
        calc
          ‖x - a‖ ≤ ‖x - c‖ + ‖c - a‖ := norm_sub_le_norm_sub_add_norm_sub x c a
          _ ≤ 2 * l + 2 * (i : ℝ) * l := by rw [hca]; exact add_le_add h1 s.close
      · right
        calc
          ‖x - b‖ ≤ ‖x - d‖ + ‖d - b‖ := norm_sub_le_norm_sub_add_norm_sub x d b
          _ ≤ 2 * l + 2 * (i : ℝ) * l := by rw [hdb]; exact add_le_add h2 s.close
    have ha_norm : ‖a - centerPoint‖ ≤ 9 / 20 := by
      have hr'_nonneg : 0 ≤ spiralRadius M (i + 1) := le_trans (by norm_num) hr'_lo
      simp only [a, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hr'_nonneg, unitDir_norm, mul_one]
      exact hr'_hi
    have hb_norm : ‖b - centerPoint‖ ≤ 9 / 20 := by
      have hr'_nonneg : 0 ≤ spiralRadius M (i + 1) := le_trans (by norm_num) hr'_lo
      simp only [b, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hr'_nonneg, unitDir_norm, mul_one]
      exact hr'_hi
    have herr_lt := step_err_single_lt hM hi hl_pos hl
    have hx_center : ‖x - centerPoint‖ < 1 / 2 := by
      rcases hx_ab with hxa | hxb
      · calc
          ‖x - centerPoint‖ ≤ ‖x - a‖ + ‖a - centerPoint‖ :=
            norm_sub_le_norm_sub_add_norm_sub x a centerPoint
          _ ≤ (2 * l + 2 * (i : ℝ) * l) + 9 / 20 := add_le_add hxa ha_norm
          _ < 1 / 2 := by linarith
      · calc
          ‖x - centerPoint‖ ≤ ‖x - b‖ + ‖b - centerPoint‖ :=
            norm_sub_le_norm_sub_add_norm_sub x b centerPoint
          _ ≤ (2 * l + 2 * (i : ℝ) * l) + 9 / 20 := add_le_add hxb hb_norm
          _ < 1 / 2 := by linarith
    exact mem_unitSquare_of_norm_center_lt_half hx_center
  have h_all_mem : ∀ x ∈ R₁R ∪ R₂R,
      memDyadicSquareR (⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩ : DyadicSquare 0) x := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := h_all_unit x hx
    simp only [memDyadicSquareR_def, dyadicSide_eq_inv_pow, pow_zero, div_one, Nat.cast_zero,
      zero_mul, zero_add, one_mul]
    exact ⟨hx0.1, hx0.2, hx1.1, hx1.2⟩
  have hex_q : ∃ q ∈ R₁ ∪ R₂, ¬ @LT.lt UnitSquare le.toLT s.pt q := by
    by_contra hall
    push Not at hall
    let bt : Backtrack M le (dyadicSide 0 * l) (dyadicSide 0 * w) :=
      { p := s.pt
        angleIdx := k
        offset := off
        p_near_line := by
          simp only [off, φ, k, sub_self, abs_zero, dyadicSide_eq_inv_pow, pow_zero, div_one,
            one_mul]
          exact half_pos hw_pos
        gap₁ := shift - l / 2
        gap₂ := shift - l / 2
        gap₁_pos := hgap_pos
        gap₂_pos := hgap_pos
        rect₁_sub_unitSquare := by
          intro x _ hx
          apply h_all_unit x (Or.inl ?_)
          rcases hx with ⟨⟨ht1, ht2⟩, hn⟩
          simp only [dyadicSide_eq_inv_pow, pow_zero, div_one, one_mul] at ht1 ht2 hn
          exact ⟨⟨by linarith, by linarith⟩, hn⟩
        rect₂_sub_unitSquare := by
          intro x _ hx
          apply h_all_unit x (Or.inr ?_)
          rcases hx with ⟨⟨ht1, ht2⟩, hn⟩
          simp only [dyadicSide_eq_inv_pow, pow_zero, div_one, one_mul] at ht1 ht2 hn
          exact ⟨⟨by linarith, by linarith⟩, hn⟩
        backtrack_order := by
          intro q _ hq
          rcases hq with ⟨⟨ht1, ht2⟩ | ⟨ht1, ht2⟩, hn⟩
          · simp only [dyadicSide_eq_inv_pow, pow_zero, div_one, one_mul] at ht1 ht2 hn
            exact hall q (Or.inl ⟨⟨by linarith, by linarith⟩, hn⟩)
          · simp only [dyadicSide_eq_inv_pow, pow_zero, div_one, one_mul] at ht1 ht2 hn
            exact hall q (Or.inr ⟨⟨by linarith, by linarith⟩, hn⟩) }
    have hbt_mem :
        ContainsBacktrack M le (⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩ : DyadicSquare 0) l w := by
      refine ⟨bt, ?_, ?_, ?_⟩
      · simp only [memDyadicSquare_def, dyadicSide_eq_inv_pow, pow_zero, div_one, Nat.cast_zero,
          zero_mul, zero_add, one_mul]
        exact ⟨s.pt.2.1.1, s.pt.2.1.2, s.pt.2.2.1, s.pt.2.2.2⟩
      · intro x hx
        apply h_all_mem x (Or.inl ?_)
        rcases hx with ⟨⟨ht1, ht2⟩, hn⟩
        simp only [bt, dyadicSide_eq_inv_pow, pow_zero, div_one, one_mul] at ht1 ht2 hn
        exact ⟨⟨by linarith, by linarith⟩, hn⟩
      · intro x hx
        apply h_all_mem x (Or.inr ?_)
        rcases hx with ⟨⟨ht1, ht2⟩, hn⟩
        simp only [bt, dyadicSide_eq_inv_pow, pow_zero, div_one, one_mul] at ht1 ht2 hn
        exact ⟨⟨by linarith, by linarith⟩, hn⟩
    exact hno_bt hbt_mem
  rcases hex_q with ⟨q, hq, hnot_lt⟩
  have hle_qp : @LE.le UnitSquare le.toLE q s.pt := (@not_lt UnitSquare le s.pt q).mp hnot_lt
  have hne_qp : q ≠ s.pt := by
    intro heq
    subst heq
    rcases hq with ⟨⟨h1, _⟩, _⟩ | ⟨⟨_, h2⟩, _⟩
    · simp only [sub_self] at h1; linarith
    · simp only [sub_self] at h2; linarith
  have hlt_qp : @LT.lt UnitSquare le.toLT q s.pt :=
    @lt_of_le_of_ne UnitSquare le.toPartialOrder q s.pt hle_qp hne_qp
  have hq_next : ∃ r_next : ZMod M,
      ‖q.1 - (centerPoint + spiralRadius M (i + 1) • unitDir (gridAngle M r_next))‖ ≤
        2 * ((i + 1 : ℕ) : ℝ) * l ∧
      r_next - s.ray ∈ ({1, -1} : Set (ZMod M)) := by
    rcases hq with ⟨⟨ht1, ht2⟩, hn⟩ | ⟨⟨ht1, ht2⟩, hn⟩
    · have hqc : ‖q.1 - c‖ ≤ 2 * l := rect_point_close rfl hwl.le
        (by rw [tangentCoord_sub, abs_le]; exact ⟨by linarith, by linarith⟩) hn
      refine ⟨s.ray + 1, ?_, by simp⟩
      calc
        ‖q.1 - a‖ ≤ ‖q.1 - c‖ + ‖c - a‖ := norm_sub_le_norm_sub_add_norm_sub q.1 c a
        _ ≤ 2 * l + 2 * (i : ℝ) * l := by rw [hca]; exact add_le_add hqc s.close
        _ = 2 * ((i + 1 : ℕ) : ℝ) * l := by push_cast; ring
    · have hd_add : d = s.pt.1 + (-shift) • unitDir φ := by simp only [d, neg_smul]; abel
      have hqd : ‖q.1 - d‖ ≤ 2 * l := rect_point_close hd_add hwl.le
        (by rw [tangentCoord_sub, abs_le]; exact ⟨by linarith, by linarith⟩) hn
      refine ⟨s.ray - 1, ?_, by simp [sub_eq_add_neg]⟩
      calc
        ‖q.1 - b‖ ≤ ‖q.1 - d‖ + ‖d - b‖ := norm_sub_le_norm_sub_add_norm_sub q.1 d b
        _ ≤ 2 * l + 2 * (i : ℝ) * l := by rw [hdb]; exact add_le_add hqd s.close
        _ = 2 * ((i + 1 : ℕ) : ℝ) * l := by push_cast; ring
  rcases hq_next with ⟨r_next, hq_close, hstep_ray⟩
  let s' : StepState M le l (i + 1) := ⟨q, r_next, hq_close⟩
  have hstep_dist : (1 / 10 : ℝ) / (M : ℝ) ≤ dist s.pt s'.pt := by
    let q_next := centerPoint + spiralRadius M (i + 1) • unitDir (gridAngle M r_next)
    have hqq : shift ≤ ‖q_next - q_i‖ := by
      rcases hstep_ray with h1 | h2
      · have hr_eq : r_next = s.ray + 1 := by
          have := sub_eq_iff_eq_add.mp h1
          simpa [add_comm] using this
        have hq_eq : q_next = a := by simp only [q_next, a, hr_eq]
        rw [hq_eq, ha_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          unitDir_norm, mul_one, abs_of_nonneg (by linarith)]
      · have hr_eq : r_next = s.ray - 1 := by
          have := sub_eq_iff_eq_add.mp h2
          rw [sub_eq_add_neg, add_comm]
          exact this
        have hq_eq : q_next = b := by simp only [q_next, b, hr_eq]
        rw [hq_eq, hb_eq, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          unitDir_norm, mul_one, abs_of_nonneg (by linarith)]
    have htri : ‖q_next - q_i‖ ≤ ‖q_next - q.1‖ + ‖q.1 - s.pt.1‖ + ‖s.pt.1 - q_i‖ := by
      calc
        ‖q_next - q_i‖ ≤ ‖q_next - s.pt.1‖ + ‖s.pt.1 - q_i‖ :=
          norm_sub_le_norm_sub_add_norm_sub q_next s.pt.1 q_i
        _ ≤ (‖q_next - q.1‖ + ‖q.1 - s.pt.1‖) + ‖s.pt.1 - q_i‖ := by
          gcongr
          exact norm_sub_le_norm_sub_add_norm_sub q_next q.1 s.pt.1
    have herr_le := step_err_sum_le hM hi hl_pos hl
    have hdist_eq : dist s.pt s'.pt = ‖q.1 - s.pt.1‖ := by
      rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
    rw [hdist_eq]
    rw [norm_sub_rev] at hq_close
    have hdiff_lo : (1 : ℝ) / (M : ℝ) - (9 / 10 : ℝ) / (M : ℝ) ≤ ‖q.1 - s.pt.1‖ := by
      linarith [s.close]
    calc
      (1 / 10 : ℝ) / (M : ℝ) = (1 : ℝ) / (M : ℝ) - (9 / 10 : ℝ) / (M : ℝ) := by ring
      _ ≤ ‖q.1 - s.pt.1‖ := hdiff_lo
  exact ⟨s', hlt_qp, hstep_dist, hstep_ray⟩

private structure ChainPrefix (M : ℕ) (le : LinearOrder UnitSquare) (l : ℝ) (n : ℕ) where
  state : ∀ i : ℕ, i ≤ n → StepState M le l i
  dec : ∀ i : ℕ, (hi : i < n) →
    @LT.lt UnitSquare le.toLT (state (i + 1) (Nat.succ_le_of_lt hi)).pt
      (state i (le_of_lt hi)).pt
  dist_ge : ∀ i : ℕ, (hi : i < n) →
    (1 / 10 : ℝ) / (M : ℝ) ≤
      dist (state i (le_of_lt hi)).pt (state (i + 1) (Nat.succ_le_of_lt hi)).pt
  ray_step : ∀ i : ℕ, (hi : i < n) →
    (state (i + 1) (Nat.succ_le_of_lt hi)).ray - (state i (le_of_lt hi)).ray ∈
      ({1, -1} : Set (ZMod M))

private noncomputable def buildChainPrefix {M : ℕ} (hM : 180 ^ 2 < M) (hM4 : 4 ∣ M)
    (le : LinearOrder UnitSquare) {l w : ℝ} (hw_pos : 0 < w) (hwl : w < l)
    (hl : l ≤ (1 / 100 : ℝ) / (M : ℝ) ^ 4)
    (hno_bt : ¬ ContainsBacktrack M le (⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩ : DyadicSquare 0) l w)
    (n : ℕ) : n ≤ spiralChainLength M → ChainPrefix M le l n :=
  Nat.rec
    (fun _ ↦
      { state := fun i hi ↦ by
          obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
          exact initialStepState (by omega) le l
        dec := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
        dist_ge := fun i hi ↦ absurd hi (Nat.not_lt_zero i)
        ray_step := fun i hi ↦ absurd hi (Nat.not_lt_zero i) })
    (fun n ih hn ↦
      let prev := ih (Nat.le_of_succ_le hn)
      let hex := next_step_state hM hM4 le hw_pos hwl hl hno_bt
        (Nat.lt_of_succ_le hn) (prev.state n le_rfl)
      let step := Classical.choose hex
      have hstep := Classical.choose_spec hex
      { state := fun i hi ↦
          if hlt : i ≤ n then prev.state i hlt
          else
            have heq : i = n + 1 := by omega
            heq ▸ step
        dec := fun i hi ↦ by
          split_ifs with h1 h2
          · exact prev.dec i (by omega)
          · omega
          · have heq : i = n := by omega
            subst heq
            exact hstep.1
          · omega
        dist_ge := fun i hi ↦ by
          split_ifs with h1 h2
          · exact prev.dist_ge i (by omega)
          · have heq : i = n := by omega
            subst heq
            exact hstep.2.1
          · omega
          · omega
        ray_step := fun i hi ↦ by
          split_ifs with h1 h2
          · exact prev.ray_step i (by omega)
          · omega
          · have heq : i = n := by omega
            subst heq
            exact hstep.2.2
          · omega })
    n

/-- **Spiral chain existence**: if `[0, 1]^2` contains no backtrack of length `l` and width `w`
with `0 < w < l ≤ 0.01 M^(-4)`, `M > 180^2`, and `4 ∣ M`, then there exists a spiral chain of
length `M^2 / 50` strictly decreasing in `le` whose consecutive points are separated by at least
`0.1 / M` and step along adjacent radial rays. -/
theorem spiral_chain_exists {M : ℕ} (hM : 180 ^ 2 < M) (hM4 : 4 ∣ M)
    (le : LinearOrder UnitSquare) {l w : ℝ} (hw_pos : 0 < w) (hwl : w < l)
    (hl : l ≤ (1 / 100 : ℝ) / (M : ℝ) ^ 4)
    (hno_bt :
      ¬ ContainsBacktrack M le (⟨⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩⟩ : DyadicSquare 0) l w) :
    Nonempty (SpiralChainData M le l) := by
  have hl_pos : 0 < l := lt_trans hw_pos hwl
  let pref := buildChainPrefix hM hM4 le hw_pos hwl hl hno_bt (spiralChainLength M) le_rfl
  refine ⟨
    { p := fun i ↦ (pref.state i.1 (le_of_lt i.2)).pt
      rayIdx := fun i ↦ (pref.state i.1 (le_of_lt i.2)).ray
      p_decreasing := fun i ↦ pref.dec i.1 (by omega)
      norm_bounds := fun i ↦ by
        let st := pref.state i.1 (le_of_lt i.2)
        let q := centerPoint + spiralRadius M i.1 • unitDir (gridAngle M st.ray)
        have hq_norm : ‖q - centerPoint‖ = spiralRadius M i.1 := by
          obtain ⟨hr_lo, _⟩ := spiralRadius_bounds hM (le_of_lt i.2)
          have hr_nonneg : 0 ≤ spiralRadius M i.1 := le_trans (by norm_num) hr_lo
          simp only [q, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg hr_nonneg, unitDir_norm, mul_one]
        have herr : ‖st.pt.1 - q‖ ≤ 2 * (i.1 + 1 : ℝ) * l := by
          calc
            ‖st.pt.1 - q‖ ≤ 2 * (i.1 : ℝ) * l := st.close
            _ ≤ 2 * (i.1 + 1 : ℝ) * l := by nlinarith
        have hrad_eq : spiralRadius M i.1 =
            (1 / 4 : ℝ) * (Real.cos (2 * Real.pi / M)) ^ (-(i.1 : ℤ)) := rfl
        dsimp only [st] at herr ⊢
        rw [← hrad_eq, ← hq_norm]
        refine ⟨?_, ?_⟩
        · have htri : ‖q - centerPoint‖ ≤
              ‖(pref.state i.1 (le_of_lt i.2)).pt.1 - q‖ +
              ‖(pref.state i.1 (le_of_lt i.2)).pt.1 - centerPoint‖ := by
            rw [norm_sub_rev (pref.state i.1 (le_of_lt i.2)).pt.1 q]
            exact norm_sub_le_norm_sub_add_norm_sub q _ centerPoint
          linarith
        · have htri : ‖(pref.state i.1 (le_of_lt i.2)).pt.1 - centerPoint‖ ≤
              ‖(pref.state i.1 (le_of_lt i.2)).pt.1 - q‖ + ‖q - centerPoint‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ q centerPoint
          linarith
      ray_close := fun i ↦ by
        obtain ⟨hr_lo, hr_hi⟩ := spiralRadius_bounds hM (le_of_lt i.2)
        refine ⟨spiralRadius M i.1, hr_lo, by linarith, ?_⟩
        calc
          ‖(pref.state i.1 (le_of_lt i.2)).pt.1 -
              (centerPoint + spiralRadius M i.1 •
                unitDir (gridAngle M (pref.state i.1 (le_of_lt i.2)).ray))‖
            ≤ 2 * (i.1 : ℝ) * l := (pref.state i.1 (le_of_lt i.2)).close
          _ ≤ 2 * (i.1 + 1 : ℝ) * l := by nlinarith
      step_dist_ge := fun i ↦ pref.dist_ge i.1 (by omega)
      rayIdx_step := fun i ↦ pref.ray_step i.1 (by omega) }⟩

end Papers.arxiv_2412_16448
