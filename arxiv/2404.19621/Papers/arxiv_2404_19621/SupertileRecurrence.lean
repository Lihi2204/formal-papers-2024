module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiying Dong, "Fibonacci and Lucas
   Sequences in Aperiodic Monotile Supertiles", arXiv:2404.19621,
   https://arxiv.org/abs/2404.19621. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19621.Defs

import Mathlib.Tactic.FinCases

/-!
# Supertile Vector Recurrences for Hat and General `Tile(a, b)` Tilings

Formalization of the base supervector computations, the complex-number decomposition of
generation-`n` supervectors, and the fundamental three-term recurrence `Vₙ = 3 V_{n-1} - V_{n-2}`
for both the hat monotile and the general `Tile(a, b)` family from Shiying Dong,
*Fibonacci and Lucas Sequences in Aperiodic Monotile Supertiles* (`arXiv:2404.19621`).

## Main declarations

* `supervec_zero`, `supervec_one`, `supervec_two`, `supervec_three`: explicit coordinates of the
  first four supervectors for general `Tile(a, b)`.
* `hatSupervec_zero`, `hatSupervec_one`, `hatSupervec_two`, `hatSupervec_three`: specializations
  to the hat tile (`a = 1`, `b = √3`).
* `halfHexagonVec`, `bridgeA`, `bridgeW`, `bridgeZ`, `bridgeY`, `bridgeU`: complex-number
  decomposition of the generation-`n + 3` supertile geometry.
* `hatSupervec_add_three`, `hat_supervector_recurrence`: hat-tile recurrence (`lem:1`).
* `supervec_add_three_recurrence`, `supervec_recurrence`: general `Tile(a, b)` recurrence (`lem:2`).

## Source correspondence

* `rotatinghat.tex`: Section *Supertile Rotaions* (`lem:1`,
  `eqn:2`, initial values) and Section *General Aperiodic Monotiles* (`lem:2`, base calculations
  for `Tile(a, b)`).
-/

namespace Papers.arxiv_2404_19621

public section

/-! ### Base supervector calculations for general `Tile(a, b)` -/

/-- Complex supervector `v₂ = 3 s + 7 t i` for `Tile(a, b)`. -/
theorem superComplex_two_eq (a b : ℝ) :
    superComplex a b 2 = 3 * tileS a b + 7 * tileT a b * Complex.I := by
  rw [superComplex_two, superComplex_one]
  ring

/-- Planar supervector `V₀ = (0, 2t)` for `Tile(a, b)`. -/
theorem supervec_zero (a b : ℝ) : supervec a b 0 = !₂[0, 2 * tileT a b] := by
  ext i
  fin_cases i
  · simp [superComplex_zero]
  · simp [superComplex_zero]

/-- Planar supervector `V₁ = (s, 3t)` for `Tile(a, b)`. -/
theorem supervec_one (a b : ℝ) : supervec a b 1 = !₂[tileS a b, 3 * tileT a b] := by
  ext i
  fin_cases i
  · simp [superComplex_one]
  · simp [superComplex_one]

/-- Planar supervector `V₂ = (3s, 7t)` for `Tile(a, b)`. -/
theorem supervec_two (a b : ℝ) : supervec a b 2 = !₂[3 * tileS a b, 7 * tileT a b] := by
  ext i
  fin_cases i
  · simp [superComplex_two_eq]
  · simp [superComplex_two_eq]

/-- Incremental formula `V₂ = V₁ + (2s, 4t)` for `Tile(a, b)`. -/
theorem supervec_two_eq_add (a b : ℝ) :
    supervec a b 2 = supervec a b 1 + !₂[2 * tileS a b, 4 * tileT a b] := by
  ext i
  fin_cases i
  · simp [supervec_two, supervec_one]
    ring
  · simp [supervec_two, supervec_one]
    ring

/-- Defining recurrence compatibility `V₀ = 3 V₁ - V₂` for `Tile(a, b)`. -/
theorem supervec_zero_eq_sub (a b : ℝ) :
    supervec a b 0 = 3 • supervec a b 1 - supervec a b 2 := by
  ext i
  fin_cases i
  · simp [supervec_zero, supervec_one, supervec_two]
  · simp [supervec_zero, supervec_one, supervec_two]
    ring

/-- Complex supervector `v₃ = 8 s + 18 t i` computed from the third-generation layout. -/
theorem superComplex_three (a b : ℝ) :
    superComplex a b 3 = 8 * tileS a b + 18 * tileT a b * Complex.I := by
  have h03 : (0 : ℕ) + 3 = 1 + 2 := rfl
  have h02 : (0 : ℕ) + 2 = 2 := rfl
  have h12 : (1 : ℕ) + 2 - 1 = 2 := rfl
  simp only [superComplex_add_three a b 0, h03, h02, pieceTail_add_two_five a b 1, pieceHead_def,
    h12, pieceAngle_four, pieceTail_add_two_four a b 1, pieceTail_add_two_one a b 1,
    rotStep_zero, rotStep_one, rotStep_neg_one, rotStep_neg_two, thirdSubHead_two,
    thcTail_two, superComplex_two_eq, superComplex_one]
  rw [rotSixty_inv_sq_eq_neg, rotSixty_inv, rotSixty_eq]
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  ring_nf
  rw [h3, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]
  ring

/-- Planar supervector `V₃ = (8s, 18t)` for `Tile(a, b)`. -/
theorem supervec_three (a b : ℝ) : supervec a b 3 = !₂[8 * tileS a b, 18 * tileT a b] := by
  ext i
  fin_cases i
  · simp [superComplex_three]
  · simp [superComplex_three]

/-- Incremental formula `V₃ = V₂ + 4 V₁ + (s, -t)` for `Tile(a, b)`. -/
theorem supervec_three_eq_add (a b : ℝ) :
    supervec a b 3 = supervec a b 2 + 4 • supervec a b 1 + !₂[tileS a b, -tileT a b] := by
  ext i
  fin_cases i
  · simp [supervec_three, supervec_two, supervec_one]
    ring
  · simp [supervec_three, supervec_two, supervec_one]
    ring

/-- Base recurrence `V₃ = 3 V₂ - V₁` for `Tile(a, b)`. -/
theorem supervec_three_eq_recurrence (a b : ℝ) :
    supervec a b 3 = 3 • supervec a b 2 - supervec a b 1 := by
  ext i
  fin_cases i
  · simp [supervec_three, supervec_two, supervec_one]
    ring
  · simp [supervec_three, supervec_two, supervec_one]
    ring

/-! ### Hat monotile specializations -/

/-- Hat supervector `V₀ = (0, 2√3)`. -/
theorem hatSupervec_zero : hatSupervec 0 = !₂[0, 2 * Real.sqrt 3] := by
  rw [hatSupervec_def, supervec_zero, tileT_hat]

/-- Hat supervector `V₁ = (1, 3√3)`. -/
theorem hatSupervec_one : hatSupervec 1 = !₂[1, 3 * Real.sqrt 3] := by
  rw [hatSupervec_def, supervec_one, tileS_hat, tileT_hat]

/-- Hat supervector `V₂ = (3, 7√3)`. -/
theorem hatSupervec_two : hatSupervec 2 = !₂[3, 7 * Real.sqrt 3] := by
  rw [hatSupervec_def, supervec_two, tileS_hat, tileT_hat]
  norm_num

/-- Hat supervector `V₃ = (8, 18√3)`. -/
theorem hatSupervec_three : hatSupervec 3 = !₂[8, 18 * Real.sqrt 3] := by
  rw [hatSupervec_def, supervec_three, tileS_hat, tileT_hat]
  norm_num

/-! ### Half-hexagon and bridge-vector decomposition -/

/-- Half-hexagon complex vector sum `Xₙ = e^{-iπ/3} vₙ + vₙ + e^{iπ/3} vₙ`. -/
noncomputable def halfHexagonVec (a b : ℝ) (n : ℕ) : ℂ :=
  rotStep (-1) (superComplex a b n) + superComplex a b n + rotStep 1 (superComplex a b n)

/-- Bridge vector `aₙ = (1 + e^{-iπ/3}) vₙ` in the parallel-movement step. -/
noncomputable def bridgeA (a b : ℝ) (n : ℕ) : ℂ :=
  (1 + rotSixty⁻¹) * superComplex a b n

/-- Bridge vector `wₙ = (1 + e^{-iπ/3}) v_{n+1} - aₙ` in the generation-`n + 3` decomposition. -/
noncomputable def bridgeW (a b : ℝ) (n : ℕ) : ℂ :=
  (1 + rotSixty⁻¹) * superComplex a b (n + 1) - bridgeA a b n

/-- Vector `zₙ` obtained by rotating `wₙ` by `120°` counterclockwise. -/
noncomputable def bridgeZ (a b : ℝ) (n : ℕ) : ℂ :=
  rotStep 2 (bridgeW a b n)

/-- Vector `yₙ` obtained by rotating `zₙ` by `120°` counterclockwise. -/
noncomputable def bridgeY (a b : ℝ) (n : ℕ) : ℂ :=
  rotStep 2 (bridgeZ a b n)

/-- Vector `uₙ = -yₙ` appearing in the generation-`n + 3` decomposition. -/
noncomputable def bridgeU (a b : ℝ) (n : ℕ) : ℂ :=
  -bridgeY a b n

theorem halfHexagonVec_def (a b : ℝ) (n : ℕ) :
    halfHexagonVec a b n =
      rotStep (-1) (superComplex a b n) + superComplex a b n + rotStep 1 (superComplex a b n) :=
  by rfl

theorem bridgeA_def (a b : ℝ) (n : ℕ) :
    bridgeA a b n = (1 + rotSixty⁻¹) * superComplex a b n := by rfl

theorem bridgeW_def (a b : ℝ) (n : ℕ) :
    bridgeW a b n = (1 + rotSixty⁻¹) * superComplex a b (n + 1) - bridgeA a b n := by rfl

theorem bridgeZ_def (a b : ℝ) (n : ℕ) : bridgeZ a b n = rotStep 2 (bridgeW a b n) := by rfl

theorem bridgeY_def (a b : ℝ) (n : ℕ) : bridgeY a b n = rotStep 2 (bridgeZ a b n) := by rfl

theorem bridgeU_def (a b : ℝ) (n : ℕ) : bridgeU a b n = -bridgeY a b n := by rfl

/-- Half-hexagon identity `Xₙ = 2 vₙ`. -/
theorem halfHexagonVec_eq_two_mul (a b : ℝ) (n : ℕ) :
    halfHexagonVec a b n = 2 * superComplex a b n := by
  rw [halfHexagonVec_def, rotStep_neg_one, rotStep_one]
  calc
    rotSixty⁻¹ * superComplex a b n + superComplex a b n + rotSixty * superComplex a b n
      = (rotSixty⁻¹ + 1 + rotSixty) * superComplex a b n := by ring
    _ = 2 * superComplex a b n := by rw [rotSixty_inv_add_one_add_rotSixty]

/-- Parallel-movement relation `wₙ + aₙ = (1 + e^{-iπ/3}) v_{n+1}`. -/
theorem bridgeW_add_bridgeA (a b : ℝ) (n : ℕ) :
    bridgeW a b n + bridgeA a b n = (1 + rotSixty⁻¹) * superComplex a b (n + 1) := by
  rw [bridgeW_def]
  ring

/-- Rotation identity `uₙ = e^{iπ/3} wₙ` since `-e^{4iπ/3} = e^{iπ/3}`. -/
theorem bridgeU_eq_rotStep_one_bridgeW (a b : ℝ) (n : ℕ) :
    bridgeU a b n = rotStep 1 (bridgeW a b n) := by
  rw [bridgeU_def, bridgeY_def, bridgeZ_def, rotStep_add, rotStep_eq_zpow, rotStep_one]
  have h4 : rotSixty ^ (2 + 2 : ℤ) = -rotSixty := by
    rw [show (2 + 2 : ℤ) = (4 : ℕ) from rfl, zpow_natCast]
    calc
      rotSixty ^ 4 = rotSixty ^ 3 * rotSixty := by ring
      _ = (-1) * rotSixty := by rw [rotSixty_pow_three]
      _ = -rotSixty := by ring
  rw [h4]
  ring

private theorem bridgeW_add_bridgeU (a b : ℝ) (n : ℕ) :
    bridgeW a b n + bridgeU a b n = (1 + rotSixty) * bridgeW a b n := by
  rw [bridgeU_eq_rotStep_one_bridgeW, rotStep_one]
  ring

private theorem two_halfHexagon_add_bridges (a b : ℝ) (n : ℕ) :
    2 * halfHexagonVec a b (n + 1) + bridgeW a b n + bridgeU a b n + superComplex a b (n + 1) =
      5 * superComplex a b (n + 1) + (1 + rotSixty) * bridgeW a b n := by
  rw [halfHexagonVec_eq_two_mul, add_assoc (2 * (2 * superComplex a b (n + 1))),
    bridgeW_add_bridgeU]
  ring

private theorem five_add_bridgeW (a b : ℝ) (n : ℕ) :
    5 * superComplex a b (n + 1) + (1 + rotSixty) * bridgeW a b n =
      8 * superComplex a b (n + 1) - 3 * superComplex a b n := by
  rw [bridgeW_def, bridgeA_def]
  calc
    5 * superComplex a b (n + 1) +
        (1 + rotSixty) * ((1 + rotSixty⁻¹) * superComplex a b (n + 1) -
          (1 + rotSixty⁻¹) * superComplex a b n)
      = 5 * superComplex a b (n + 1) +
          ((1 + rotSixty) * (1 + rotSixty⁻¹)) *
            (superComplex a b (n + 1) - superComplex a b n) := by ring
    _ = 8 * superComplex a b (n + 1) - 3 * superComplex a b n := by
        rw [one_add_rotSixty_mul_one_add_inv]
        ring

/-! ### Exact supertile layout identities and inductive proof of the recurrence -/

/-- Recursive formula for `thirdSubHead a b (n + 2)` for all `n : ℕ`. -/
theorem thirdSubHead_add_two (a b : ℝ) (n : ℕ) :
    thirdSubHead a b (n + 2) =
      thcTail a b (n + 2) +
        (rotStep (-2) (superComplex a b (n + 1)) +
          rotStep (-1) (superComplex a b (n + 1)) + superComplex a b (n + 1)) := by
  cases n with
  | zero => exact thirdSubHead_two a b
  | succ m => exact thirdSubHead_add_three a b m

/-- Exact relation `thcTail a b (n + 3) = e^{iπ/3} * thcTail a b (n + 2) + 2 * v_{n+1}`. -/
theorem thcTail_add_three_eq (a b : ℝ) (n : ℕ) :
    thcTail a b (n + 3) = rotSixty * thcTail a b (n + 2) + 2 * superComplex a b (n + 1) := by
  rw [thcTail_add_three, thirdSubHead_add_two, rotStep_neg_two, rotStep_neg_one]
  have hinv : rotSixty * rotSixty⁻¹ = 1 := mul_inv_cancel₀ rotSixty_ne_zero
  calc
    rotSixty *
        (thcTail a b (n + 2) +
          (rotSixty⁻¹ ^ 2 * superComplex a b (n + 1) +
            rotSixty⁻¹ * superComplex a b (n + 1) + superComplex a b (n + 1)))
      = rotSixty * thcTail a b (n + 2) +
          ((rotSixty * rotSixty⁻¹) * rotSixty⁻¹ + (rotSixty * rotSixty⁻¹) + rotSixty) *
            superComplex a b (n + 1) := by ring
    _ = rotSixty * thcTail a b (n + 2) +
          (rotSixty⁻¹ + 1 + rotSixty) * superComplex a b (n + 1) := by rw [hinv]; ring
    _ = rotSixty * thcTail a b (n + 2) + 2 * superComplex a b (n + 1) := by
          rw [rotSixty_inv_add_one_add_rotSixty]

/-- Exact geometric identity connecting `v_{n+3}` to `v_{n+2}`, `v_{n+1}`, and `thcTail (n+2)`. -/
theorem superComplex_add_three_eq_thcTail (a b : ℝ) (n : ℕ) :
    superComplex a b (n + 3) =
      superComplex a b (n + 2) + (5 - 2 * rotSixty) * superComplex a b (n + 1) +
        2 * rotSixty * thcTail a b (n + 2) := by
  have h1 : n + 1 + 2 = n + 3 := rfl
  have h2 : n + 1 + 2 - 1 = n + 2 := by omega
  simp only [superComplex_add_three, pieceTail_add_two_five a b (n + 1), pieceHead_def,
    pieceAngle_four, pieceTail_add_two_four a b (n + 1), pieceTail_add_two_one a b (n + 1),
    rotStep_zero, rotStep_one, rotStep_neg_one, rotStep_neg_two, thirdSubHead_add_two, h1, h2]
  have hinv : rotSixty * rotSixty⁻¹ = 1 := mul_inv_cancel₀ rotSixty_ne_zero
  have hinv1 : rotSixty⁻¹ = 1 - rotSixty := by
    linear_combination rotSixty_inv_add_one_add_rotSixty
  have hsq : rotSixty ^ 2 = rotSixty - 1 := by
    rw [hinv1] at hinv
    linear_combination -hinv
  rw [rotSixty_inv_sq_eq_neg, hinv1]
  ring_nf
  rw [hsq]
  ring

/-- Base case `thcTail a b 2 = v₁ - e^{-iπ/3} v₀`. -/
theorem thcTail_two_eq (a b : ℝ) :
    thcTail a b 2 = superComplex a b 1 - rotSixty⁻¹ * superComplex a b 0 := by
  rw [thcTail_two, superComplex_one, superComplex_zero, rotSixty_inv]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem superComplex_add_two_base (a b : ℝ) :
    superComplex a b 2 = 3 * superComplex a b 1 - superComplex a b 0 := by
  rw [superComplex_two_eq, superComplex_one, superComplex_zero]
  ring

private theorem superComplex_add_three_eq_eight_sub_three_of (a b : ℝ) (n : ℕ)
    (hq : thcTail a b (n + 2) = superComplex a b (n + 1) - rotSixty⁻¹ * superComplex a b n)
    (hv : superComplex a b (n + 2) = 3 * superComplex a b (n + 1) - superComplex a b n) :
    superComplex a b (n + 3) = 8 * superComplex a b (n + 1) - 3 * superComplex a b n := by
  rw [superComplex_add_three_eq_thcTail, hq, hv]
  have hinv : rotSixty * rotSixty⁻¹ = 1 := mul_inv_cancel₀ rotSixty_ne_zero
  calc
    3 * superComplex a b (n + 1) - superComplex a b n +
        (5 - 2 * rotSixty) * superComplex a b (n + 1) +
        2 * rotSixty * (superComplex a b (n + 1) - rotSixty⁻¹ * superComplex a b n)
      = 8 * superComplex a b (n + 1) - superComplex a b n -
          2 * (rotSixty * rotSixty⁻¹) * superComplex a b n := by ring
    _ = 8 * superComplex a b (n + 1) - 3 * superComplex a b n := by
        rw [hinv]
        ring

private theorem thcTail_add_three_of (a b : ℝ) (n : ℕ)
    (hq : thcTail a b (n + 2) = superComplex a b (n + 1) - rotSixty⁻¹ * superComplex a b n)
    (hv : superComplex a b (n + 2) = 3 * superComplex a b (n + 1) - superComplex a b n) :
    thcTail a b (n + 3) = superComplex a b (n + 2) - rotSixty⁻¹ * superComplex a b (n + 1) := by
  rw [thcTail_add_three_eq, hq, hv]
  have hinv : rotSixty * rotSixty⁻¹ = 1 := mul_inv_cancel₀ rotSixty_ne_zero
  have hsum : rotSixty⁻¹ + 1 + rotSixty = 2 := rotSixty_inv_add_one_add_rotSixty
  calc
    rotSixty * (superComplex a b (n + 1) - rotSixty⁻¹ * superComplex a b n) +
        2 * superComplex a b (n + 1)
      = (2 + rotSixty) * superComplex a b (n + 1) -
          (rotSixty * rotSixty⁻¹) * superComplex a b n := by ring
    _ = 3 * superComplex a b (n + 1) - superComplex a b n -
          rotSixty⁻¹ * superComplex a b (n + 1) +
          (rotSixty⁻¹ + 1 + rotSixty - 2) * superComplex a b (n + 1) := by
        rw [hinv]
        ring
    _ = 3 * superComplex a b (n + 1) - superComplex a b n -
          rotSixty⁻¹ * superComplex a b (n + 1) := by
        rw [hsum]
        ring

private theorem thcTail_and_superComplex_recurrence (a b : ℝ) :
    ∀ n : ℕ,
      thcTail a b (n + 2) = superComplex a b (n + 1) - rotSixty⁻¹ * superComplex a b n ∧
      superComplex a b (n + 2) = 3 * superComplex a b (n + 1) - superComplex a b n
  | 0 => ⟨thcTail_two_eq a b, superComplex_add_two_base a b⟩
  | n + 1 => by
      obtain ⟨hq, hv⟩ := thcTail_and_superComplex_recurrence a b n
      refine ⟨thcTail_add_three_of a b n hq hv, ?_⟩
      have h8 := superComplex_add_three_eq_eight_sub_three_of a b n hq hv
      rw [h8, hv]
      ring

/-- Central two-tile compound tail identity `thcTail a b (n + 2) = v_{n+1} - e^{-iπ/3} vₙ`. -/
theorem thcTail_add_two_eq (a b : ℝ) (n : ℕ) :
    thcTail a b (n + 2) = superComplex a b (n + 1) - rotSixty⁻¹ * superComplex a b n :=
  (thcTail_and_superComplex_recurrence a b n).1

/-- Two-step complex supervector recurrence `v_{n+2} = 3 v_{n+1} - vₙ` for all `n : ℕ`. -/
theorem superComplex_add_two_recurrence (a b : ℝ) (n : ℕ) :
    superComplex a b (n + 2) = 3 * superComplex a b (n + 1) - superComplex a b n :=
  (thcTail_and_superComplex_recurrence a b n).2

/-- Decomposition `v_{n+3} = 2 X_{n+1} + wₙ + uₙ + v_{n+1}`. -/
theorem superComplex_eq_decomp (a b : ℝ) (n : ℕ) :
    superComplex a b (n + 3) =
      2 * halfHexagonVec a b (n + 1) + bridgeW a b n + bridgeU a b n +
        superComplex a b (n + 1) := by
  rw [two_halfHexagon_add_bridges, five_add_bridgeW]
  exact superComplex_add_three_eq_eight_sub_three_of a b n
    (thcTail_add_two_eq a b n) (superComplex_add_two_recurrence a b n)

/-- Bridge reduction `v_{n+3} = 5 v_{n+1} + (1 + e^{iπ/3}) wₙ`. -/
theorem superComplex_eq_five_add (a b : ℝ) (n : ℕ) :
    superComplex a b (n + 3) = 5 * superComplex a b (n + 1) + (1 + rotSixty) * bridgeW a b n := by
  rw [five_add_bridgeW]
  exact superComplex_add_three_eq_eight_sub_three_of a b n
    (thcTail_add_two_eq a b n) (superComplex_add_two_recurrence a b n)

/-- Reduced identity `v_{n+3} = 8 v_{n+1} - 3 vₙ`. -/
theorem superComplex_eq_eight_sub_three (a b : ℝ) (n : ℕ) :
    superComplex a b (n + 3) = 8 * superComplex a b (n + 1) - 3 * superComplex a b n :=
  superComplex_add_three_eq_eight_sub_three_of a b n
    (thcTail_add_two_eq a b n) (superComplex_add_two_recurrence a b n)

/-! ### Lemma 1 (hat monotile) and Lemma 3 (general `Tile(a, b)`) -/

/-- Three-term complex supervector recurrence `v_{n+3} = 3 v_{n+2} - v_{n+1}` for `Tile(a, b)`. -/
theorem superComplex_add_three_recurrence (a b : ℝ) (n : ℕ) :
    superComplex a b (n + 3) = 3 * superComplex a b (n + 2) - superComplex a b (n + 1) :=
  superComplex_add_two_recurrence a b (n + 1)

private theorem supervec_eq_three_smul_sub_of_complex {a b : ℝ} {k m p : ℕ}
    (h : superComplex a b k = 3 * superComplex a b m - superComplex a b p) :
    supervec a b k = 3 • supervec a b m - supervec a b p := by
  ext i
  fin_cases i
  · have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero] at hre
    simpa [supervec_apply_zero] using hre
  · have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      add_zero] at him
    simpa [supervec_apply_one] using him

/-- Three-term planar supervector recurrence `V_{n+2} = 3 • V_{n+1} - Vₙ` for `Tile(a, b)`. -/
theorem supervec_add_two_recurrence (a b : ℝ) (n : ℕ) :
    supervec a b (n + 2) = 3 • supervec a b (n + 1) - supervec a b n :=
  supervec_eq_three_smul_sub_of_complex (superComplex_add_two_recurrence a b n)

/-- Three-term planar supervector recurrence `V_{n+3} = 3 • V_{n+2} - V_{n+1}` for
`Tile(a, b)`. -/
theorem supervec_add_three_recurrence (a b : ℝ) (n : ℕ) :
    supervec a b (n + 3) = 3 • supervec a b (n + 2) - supervec a b (n + 1) :=
  supervec_eq_three_smul_sub_of_complex (superComplex_add_three_recurrence a b n)

/-- Three-term complex supervector recurrence `v_{n+3} = 3 v_{n+2} - v_{n+1}` for the hat tile. -/
theorem hatSupercomplex_add_three (n : ℕ) :
    hatSupercomplex (n + 3) = 3 * hatSupercomplex (n + 2) - hatSupercomplex (n + 1) := by
  simpa only [hatSupercomplex_def] using superComplex_add_three_recurrence 1 (Real.sqrt 3) n

/-- Three-term planar supervector recurrence `V_{n+2} = 3 • V_{n+1} - Vₙ` for the hat tile. -/
theorem hatSupervec_add_two (n : ℕ) :
    hatSupervec (n + 2) = 3 • hatSupervec (n + 1) - hatSupervec n := by
  simpa only [hatSupervec_def] using supervec_add_two_recurrence 1 (Real.sqrt 3) n

/-- Three-term planar supervector recurrence `V_{n+3} = 3 • V_{n+2} - V_{n+1}` for the
hat tile. -/
theorem hatSupervec_add_three (n : ℕ) :
    hatSupervec (n + 3) = 3 • hatSupervec (n + 2) - hatSupervec (n + 1) := by
  simpa only [hatSupervec_def] using supervec_add_three_recurrence 1 (Real.sqrt 3) n

/-- Hat-tile supervector recurrence `Vₙ = 3 • V_{n-1} - V_{n-2}` for all `n ≥ 3`. -/
theorem hat_supervector_recurrence {n : ℕ} (hn : 3 ≤ n) :
    hatSupervec n = 3 • hatSupervec (n - 1) - hatSupervec (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simpa using hatSupervec_add_three k

/-- General `Tile(a, b)` supervector recurrence `Vₙ = 3 • V_{n-1} - V_{n-2}` for all `n ≥ 3`.
Since the complex supertile algebra holds unconditionally for all `(a, b) : ℝ × ℝ`, the
aperiodicity condition `IsAperiodicPair a b` is not needed and is omitted. -/
theorem supervec_recurrence (a b : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    supervec a b n = 3 • supervec a b (n - 1) - supervec a b (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  simpa using supervec_add_three_recurrence a b k

end

end Papers.arxiv_2404_19621
