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

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Definitions for Aperiodic Monotile Supertiles and Supervectors

Foundational definitions for the formalization of Shiying Dong, *Fibonacci and Lucas Sequences in
Aperiodic Monotile Supertiles* (`arXiv:2404.19621`).

## Main declarations

* `tileS`, `tileT`, `tileBeta`, `IsAperiodicPair`: tile parameters `(a, b)` for `Tile(a, b)`,
  derived basis scalars `s = (√3 * b - a) / 2` and `t = (√3 * a + b) / 2`, and the tilt angle
  `β = arctan (s / t)`.
* `rotSixty`, `rotStep`: counterclockwise `60°` rotation `exp (i * π / 3)` and `m * 60°` rotations.
* `thcTail`, `thirdSubHead`, `pieceTail`, `pieceAngle`, `pieceHead`, `superComplex`, `supervec`,
  `hatSupercomplex`, `hatSupervec`: recursive `2`-dimensional rigid-motion supertile layout for
  generations `n ≥ 1` (and `V₀ = 3 V₁ - V₂`) on canonical `ℂ` and `EuclideanSpace ℝ (Fin 2)`.
* `arccot`, `superAngle`, `hatAngle`, `hiddenSeq`: rotation angles `θₙ` measured clockwise from `V₀`
  and the hidden integer sequence `Gₙ = (8 * L_{4n - 2} + 21) / 15`.

## Source correspondence

* `rotatinghat.tex`: Sections *Supertiles*, *Supertile Rotaions*,
  *A Hidden Sequence*, and *General Aperiodic Monotiles* (`eqn:theta`, `eqn:4`).
-/

namespace Papers.arxiv_2404_19621

public section

/-! ### Tile parameters -/

/-- Horizontal parameter `s = (√3 * b - a) / 2` associated with `Tile(a, b)`. -/
noncomputable def tileS (a b : ℝ) : ℝ :=
  (Real.sqrt 3 * b - a) / 2

/-- Vertical parameter `t = (√3 * a + b) / 2` associated with `Tile(a, b)`. -/
noncomputable def tileT (a b : ℝ) : ℝ :=
  (Real.sqrt 3 * a + b) / 2

/-- Tilt angle `β = arctan (s / t)` of `V₁` relative to `V₀` for `Tile(a, b)`. -/
noncomputable def tileBeta (a b : ℝ) : ℝ :=
  Real.arctan (tileS a b / tileT a b)

/-- Standing admissibility condition `a > 0`, `b > 0`, `a ≠ b` for an aperiodic `Tile(a, b)`. -/
def IsAperiodicPair (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ a ≠ b

theorem tileS_def (a b : ℝ) : tileS a b = (Real.sqrt 3 * b - a) / 2 := by rfl

theorem tileT_def (a b : ℝ) : tileT a b = (Real.sqrt 3 * a + b) / 2 := by rfl

theorem tileBeta_def (a b : ℝ) : tileBeta a b = Real.arctan (tileS a b / tileT a b) := by rfl

theorem isAperiodicPair_def (a b : ℝ) : IsAperiodicPair a b = (0 < a ∧ 0 < b ∧ a ≠ b) := by rfl

@[simp]
theorem isAperiodicPair_iff {a b : ℝ} : IsAperiodicPair a b ↔ 0 < a ∧ 0 < b ∧ a ≠ b := by
  exact Iff.rfl

@[simp]
theorem tileS_hat : tileS 1 (Real.sqrt 3) = 1 := by
  rw [tileS_def, Real.mul_self_sqrt (by norm_num)]
  norm_num

@[simp]
theorem tileT_hat : tileT 1 (Real.sqrt 3) = Real.sqrt 3 := by
  rw [tileT_def]
  ring

theorem tileT_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < tileT a b := by
  rw [tileT_def]
  positivity

theorem tileT_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : tileT a b ≠ 0 :=
  (tileT_pos ha hb).ne'

theorem isAperiodicPair_hat : IsAperiodicPair 1 (Real.sqrt 3) := by
  refine ⟨by norm_num, Real.sqrt_pos.mpr (by norm_num), ?_⟩
  intro h
  have hsq := congrArg (· ^ 2) h
  norm_num at hsq

/-! ### Sixty-degree planar rotations in `ℂ` -/

/-- Counterclockwise `60°` rotation factor `exp (i * π / 3)` in `ℂ`. -/
noncomputable def rotSixty : ℂ :=
  Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)

/-- Counterclockwise rotation by `m * 60°` in `ℂ`. -/
noncomputable def rotStep (m : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (((m : ℤ) : ℂ) * ((Real.pi / 3 : ℝ) : ℂ) * Complex.I) * z

theorem rotSixty_def : rotSixty = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by rfl

theorem rotStep_def (m : ℤ) (z : ℂ) :
    rotStep m z = Complex.exp (((m : ℤ) : ℂ) * ((Real.pi / 3 : ℝ) : ℂ) * Complex.I) * z := by
  rfl

theorem rotSixty_eq : rotSixty = (1 + Real.sqrt 3 * Complex.I) / 2 := by
  rw [rotSixty_def]
  have hexp :
      Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) =
        Complex.cos (Real.pi / 3 : ℝ) + Complex.sin (Real.pi / 3 : ℝ) * Complex.I := by
    rw [← Complex.cosh_add_sinh, Complex.cosh_mul_I, Complex.sinh_mul_I]
  rw [hexp, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

theorem rotSixty_ne_zero : rotSixty ≠ 0 := by
  rw [rotSixty_def]
  exact Complex.exp_ne_zero _

theorem rotSixty_inv : rotSixty⁻¹ = (1 - Real.sqrt 3 * Complex.I) / 2 := by
  apply inv_eq_of_mul_eq_one_left
  rw [rotSixty_eq]
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc
    (1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2 * ((1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2)
      = (1 - (Real.sqrt 3 : ℂ) ^ 2 * Complex.I ^ 2) / 4 := by ring
    _ = 1 := by
      rw [h3, Complex.I_sq]
      norm_num

theorem rotSixty_sq : rotSixty ^ 2 = (-1 + Real.sqrt 3 * Complex.I) / 2 := by
  rw [rotSixty_eq]
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc
    ((1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2) ^ 2
      = (1 + 2 * (Real.sqrt 3 : ℂ) * Complex.I + (Real.sqrt 3 : ℂ) ^ 2 * Complex.I ^ 2) / 4 := by
        ring
    _ = (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2 := by
      rw [h3, Complex.I_sq]
      ring

theorem rotSixty_pow_three : rotSixty ^ 3 = -1 := by
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc
    rotSixty ^ 3 = rotSixty ^ 2 * rotSixty := by ring
    _ = ((-1 + Real.sqrt 3 * Complex.I) / 2) * ((1 + Real.sqrt 3 * Complex.I) / 2) := by
      rw [rotSixty_sq, rotSixty_eq]
    _ = (-1 + (Real.sqrt 3 : ℂ) ^ 2 * Complex.I ^ 2) / 4 := by ring
    _ = -1 := by
      rw [h3, Complex.I_sq]
      norm_num

theorem rotSixty_inv_sq : rotSixty⁻¹ ^ 2 = (-1 - Real.sqrt 3 * Complex.I) / 2 := by
  rw [rotSixty_inv]
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc
    ((1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2) ^ 2
      = (1 - 2 * (Real.sqrt 3 : ℂ) * Complex.I + (Real.sqrt 3 : ℂ) ^ 2 * Complex.I ^ 2) / 4 := by
        ring
    _ = (-1 - (Real.sqrt 3 : ℂ) * Complex.I) / 2 := by
      rw [h3, Complex.I_sq]
      ring

theorem rotSixty_inv_sq_eq_neg : rotSixty⁻¹ ^ 2 = -rotSixty := by
  rw [rotSixty_inv_sq, rotSixty_eq]
  ring

theorem rotSixty_inv_add_one_add_rotSixty : rotSixty⁻¹ + 1 + rotSixty = 2 := by
  rw [rotSixty_inv, rotSixty_eq]
  ring

theorem one_add_rotSixty_mul_one_add_inv : (1 + rotSixty) * (1 + rotSixty⁻¹) = 3 := by
  have hinv : rotSixty * rotSixty⁻¹ = 1 := mul_inv_cancel₀ rotSixty_ne_zero
  calc
    (1 + rotSixty) * (1 + rotSixty⁻¹)
      = (rotSixty⁻¹ + 1 + rotSixty) + rotSixty * rotSixty⁻¹ := by ring
    _ = 3 := by
      rw [rotSixty_inv_add_one_add_rotSixty, hinv]
      norm_num

theorem rotStep_eq_zpow (m : ℤ) (z : ℂ) : rotStep m z = rotSixty ^ m * z := by
  rw [rotStep_def, rotSixty_def, mul_assoc, ← Complex.exp_int_mul]

@[simp]
theorem rotStep_zero (z : ℂ) : rotStep 0 z = z := by
  simp [rotStep_eq_zpow]

@[simp]
theorem rotStep_one (z : ℂ) : rotStep 1 z = rotSixty * z := by
  simp [rotStep_eq_zpow]

@[simp]
theorem rotStep_neg_one (z : ℂ) : rotStep (-1) z = rotSixty⁻¹ * z := by
  simp [rotStep_eq_zpow]

@[simp]
theorem rotStep_two (z : ℂ) : rotStep 2 z = rotSixty ^ 2 * z := by
  simp [rotStep_eq_zpow]

@[simp]
theorem rotStep_neg_two (z : ℂ) : rotStep (-2) z = rotSixty⁻¹ ^ 2 * z := by
  simp [rotStep_eq_zpow, inv_pow]

theorem rotStep_add (m k : ℤ) (z : ℂ) : rotStep m (rotStep k z) = rotStep (m + k) z := by
  simp only [rotStep_eq_zpow, ← mul_assoc, ← zpow_add₀ rotSixty_ne_zero]

/-! ### Recursive 2D supertile layout and supervectors -/

private noncomputable def supertileTriple (a b : ℝ) : ℕ → ℂ × ℂ × ℂ
  | 0 => (0, 2 * tileT a b * Complex.I, 0)
  | 1 => (0, tileS a b + 3 * tileT a b * Complex.I, 0)
  | 2 =>
    let v₁ : ℂ := tileS a b + 3 * tileT a b * Complex.I
    let q₂ : ℂ := (tileS a b - Real.sqrt 3 * tileT a b) + 2 * tileT a b * Complex.I
    let v₂ : ℂ := v₁ + (2 * tileS a b + 4 * tileT a b * Complex.I)
    let r₂ : ℂ := q₂ + (rotStep (-2) v₁ + rotStep (-1) v₁ + v₁)
    (q₂, v₂, r₂)
  | n + 3 =>
    let prev := supertileTriple a b (n + 2)
    let prev2 := supertileTriple a b (n + 1)
    let q := rotSixty * prev.2.2
    let p₄ := q + (rotStep (-2) prev2.2.1 + rotStep (-1) prev2.2.1)
    let p₅ := p₄ + prev.2.1
    let startPt := q + rotStep (-2) prev.2.2
    let endPt := p₅ + rotStep 1 prev.2.2
    let v := endPt - startPt
    let r := q + (rotStep (-2) prev.2.1 + rotStep (-1) prev.2.1 + prev.2.1)
    (q, v, r)

/-- Position of the central two-tile compound's tail in the generation-`n` supertile for
`Tile(a, b)` relative to the origin (`0` for `n ≤ 1`). -/
noncomputable def thcTail (a b : ℝ) (n : ℕ) : ℂ :=
  (supertileTriple a b n).1

/-- Complex supervector `vₙ` of the generation-`n` supertile for `Tile(a, b)`. -/
noncomputable def superComplex (a b : ℝ) (n : ℕ) : ℂ :=
  (supertileTriple a b n).2.1

/-- Head of the third sub-supertile inside the generation-`n` supertile (`0` for `n ≤ 1`). -/
noncomputable def thirdSubHead (a b : ℝ) (n : ℕ) : ℂ :=
  (supertileTriple a b n).2.2

/-- Relative `60°`-step orientation of the `k`-th sub-supertile (`0`: two-tile compound,
`1..6`: the six hat-type sub-supertiles) inside a generation-`n` supertile (`n ≥ 2`). -/
def pieceAngle (k : Fin 7) : ℤ :=
  ![0, -2, -1, 0, 0, 1, 2] k

/-- Tail position of the `k`-th sub-supertile inside the generation-`n` supertile for
`Tile(a, b)` (`0` when `n < 2`). -/
noncomputable def pieceTail (a b : ℝ) (n : ℕ) (k : Fin 7) : ℂ :=
  if n < 2 then 0
  else
    let q := thcTail a b n
    let vPrev := superComplex a b (n - 1)
    let vPrev2 := superComplex a b (n - 2)
    let p₄ := q + (rotStep (-2) vPrev2 + rotStep (-1) vPrev2)
    match k with
    | 0 => q
    | 1 => q
    | 2 => q + rotStep (-2) vPrev
    | 3 => q + rotStep (-2) vPrev + rotStep (-1) vPrev
    | 4 => p₄
    | 5 => p₄ + vPrev
    | 6 => p₄ + vPrev + rotStep 1 vPrev

/-- Head position of the `k`-th sub-supertile inside the generation-`n` supertile. -/
noncomputable def pieceHead (a b : ℝ) (n : ℕ) (k : Fin 7) : ℂ :=
  pieceTail a b n k + rotStep (pieceAngle k) (superComplex a b (n - 1))

/-- Planar supervector `Vₙ` in `EuclideanSpace ℝ (Fin 2)` for `Tile(a, b)`. -/
noncomputable def supervec (a b : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(superComplex a b n).re, (superComplex a b n).im]

/-- Complex supervector `vₙ` for the hat tile `Tile(1, √3)`. -/
noncomputable def hatSupercomplex (n : ℕ) : ℂ :=
  superComplex 1 (Real.sqrt 3) n

/-- Planar supervector `Vₙ` in `EuclideanSpace ℝ (Fin 2)` for the hat tile `Tile(1, √3)`. -/
noncomputable def hatSupervec (n : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  supervec 1 (Real.sqrt 3) n

theorem thcTail_zero (a b : ℝ) : thcTail a b 0 = 0 := by rfl

theorem thcTail_one (a b : ℝ) : thcTail a b 1 = 0 := by rfl

theorem thcTail_two (a b : ℝ) :
    thcTail a b 2 = (tileS a b - Real.sqrt 3 * tileT a b) + 2 * tileT a b * Complex.I := by rfl

theorem thcTail_add_three (a b : ℝ) (n : ℕ) :
    thcTail a b (n + 3) = rotSixty * thirdSubHead a b (n + 2) := by rfl

theorem superComplex_zero (a b : ℝ) : superComplex a b 0 = 2 * tileT a b * Complex.I := by rfl

theorem superComplex_one (a b : ℝ) :
    superComplex a b 1 = tileS a b + 3 * tileT a b * Complex.I := by rfl

theorem superComplex_two (a b : ℝ) :
    superComplex a b 2 =
      superComplex a b 1 + (2 * tileS a b + 4 * tileT a b * Complex.I) := by rfl

theorem thirdSubHead_two (a b : ℝ) :
    thirdSubHead a b 2 =
      thcTail a b 2 +
        (rotStep (-2) (superComplex a b 1) +
          rotStep (-1) (superComplex a b 1) + superComplex a b 1) := by rfl

theorem thirdSubHead_add_three (a b : ℝ) (n : ℕ) :
    thirdSubHead a b (n + 3) =
      thcTail a b (n + 3) +
        (rotStep (-2) (superComplex a b (n + 2)) +
          rotStep (-1) (superComplex a b (n + 2)) + superComplex a b (n + 2)) := by rfl

theorem superComplex_add_three (a b : ℝ) (n : ℕ) :
    superComplex a b (n + 3) =
      (pieceTail a b (n + 3) 5 + rotStep 1 (thirdSubHead a b (n + 2))) -
        (pieceTail a b (n + 3) 1 + rotStep (-2) (thirdSubHead a b (n + 2))) := by
  simp [superComplex, supertileTriple, pieceTail, thcTail, thirdSubHead]

@[simp]
theorem supervec_apply_zero (a b : ℝ) (n : ℕ) :
    supervec a b n 0 = (superComplex a b n).re := by rfl

@[simp]
theorem supervec_apply_one (a b : ℝ) (n : ℕ) :
    supervec a b n 1 = (superComplex a b n).im := by rfl

theorem supervec_def (a b : ℝ) (n : ℕ) :
    supervec a b n = !₂[(superComplex a b n).re, (superComplex a b n).im] := by rfl

theorem superComplex_eq_supervec (a b : ℝ) (n : ℕ) :
    superComplex a b n = (supervec a b n 0 : ℂ) + (supervec a b n 1 : ℂ) * Complex.I := by
  rw [supervec_apply_zero, supervec_apply_one, Complex.re_add_im]

theorem hatSupercomplex_def (n : ℕ) : hatSupercomplex n = superComplex 1 (Real.sqrt 3) n := by
  rfl

theorem hatSupervec_def (n : ℕ) : hatSupervec n = supervec 1 (Real.sqrt 3) n := by rfl

@[simp]
theorem hatSupervec_apply_zero (n : ℕ) : hatSupervec n 0 = (hatSupercomplex n).re := by rfl

@[simp]
theorem hatSupervec_apply_one (n : ℕ) : hatSupervec n 1 = (hatSupercomplex n).im := by rfl

theorem pieceAngle_def (k : Fin 7) : pieceAngle k = ![0, -2, -1, 0, 0, 1, 2] k := by rfl

@[simp] theorem pieceAngle_zero : pieceAngle 0 = 0 := by rfl
@[simp] theorem pieceAngle_one : pieceAngle 1 = -2 := by rfl
@[simp] theorem pieceAngle_two : pieceAngle 2 = -1 := by rfl
@[simp] theorem pieceAngle_three : pieceAngle 3 = 0 := by rfl
@[simp] theorem pieceAngle_four : pieceAngle 4 = 0 := by rfl
@[simp] theorem pieceAngle_five : pieceAngle 5 = 1 := by rfl
@[simp] theorem pieceAngle_six : pieceAngle 6 = 2 := by rfl

theorem pieceHead_def (a b : ℝ) (n : ℕ) (k : Fin 7) :
    pieceHead a b n k = pieceTail a b n k + rotStep (pieceAngle k) (superComplex a b (n - 1)) := by
  rfl

theorem pieceTail_add_two_zero (a b : ℝ) (n : ℕ) :
    pieceTail a b (n + 2) 0 = thcTail a b (n + 2) := by
  simp [pieceTail]

theorem pieceTail_add_two_one (a b : ℝ) (n : ℕ) :
    pieceTail a b (n + 2) 1 = thcTail a b (n + 2) := by
  simp [pieceTail]

theorem pieceTail_add_two_two (a b : ℝ) (n : ℕ) :
    pieceTail a b (n + 2) 2 = pieceHead a b (n + 2) 1 := by
  simp [pieceTail, pieceHead, pieceAngle]

theorem pieceTail_add_two_three (a b : ℝ) (n : ℕ) :
    pieceTail a b (n + 2) 3 = pieceHead a b (n + 2) 2 := by
  simp [pieceTail, pieceHead, pieceAngle, add_assoc]

theorem pieceTail_add_two_four (a b : ℝ) (n : ℕ) :
    pieceTail a b (n + 2) 4 =
      thcTail a b (n + 2) +
        (rotStep (-2) (superComplex a b n) + rotStep (-1) (superComplex a b n)) := by
  simp [pieceTail]

theorem pieceTail_add_two_five (a b : ℝ) (n : ℕ) :
    pieceTail a b (n + 2) 5 = pieceHead a b (n + 2) 4 := by
  simp [pieceTail, pieceHead, pieceAngle]

theorem pieceTail_add_two_six (a b : ℝ) (n : ℕ) :
    pieceTail a b (n + 2) 6 = pieceHead a b (n + 2) 5 := by
  simp [pieceTail, pieceHead, pieceAngle, add_assoc]

/-- Alignment identity for generation `n + 3`: the fourth `hat-(n+2)` sub-supertile places
its central `thc-(n+1)` tail exactly where the missing third `hat-(n+1)` of `piece 0` (`thc-(n+2)`)
would sit. -/
theorem piece4_thc_alignment (a b : ℝ) (n : ℕ) :
    pieceTail a b (n + 3) 4 + thcTail a b (n + 2) =
      pieceTail a b (n + 3) 0 + thcTail a b (n + 2) +
        (rotStep (-2) (superComplex a b (n + 1)) + rotStep (-1) (superComplex a b (n + 1))) := by
  rw [pieceTail_add_two_four, pieceTail_add_two_zero]
  ring

/-! ### Angles and the hidden integer sequence `Gₙ` -/

/-- Inverse cotangent `arccot x = π / 2 - arctan x`. -/
noncomputable def arccot (x : ℝ) : ℝ :=
  Real.pi / 2 - Real.arctan x

/-- Clockwise rotation angle `θₙ` of `Vₙ` relative to `V₀` for `Tile(a, b)`. -/
noncomputable def superAngle (a b : ℝ) (n : ℕ) : ℝ :=
  Real.arctan (supervec a b n 0 / supervec a b n 1)

/-- Clockwise rotation angle `θₙ` of `Vₙ` relative to `V₀` for the hat tile. -/
noncomputable def hatAngle (n : ℕ) : ℝ :=
  superAngle 1 (Real.sqrt 3) n

/-- Hidden integer sequence `Gₙ = (8 * L_{4n - 2} + 21) / 15` (`n ≥ 1`). -/
def hiddenSeq (n : ℕ) : ℕ :=
  (8 * Nat.lucas (4 * n - 2) + 21) / 15

theorem arccot_def (x : ℝ) : arccot x = Real.pi / 2 - Real.arctan x := by rfl

theorem arccot_pos_eq_arctan_inv {x : ℝ} (hx : 0 < x) : arccot x = Real.arctan x⁻¹ := by
  rw [arccot_def, Real.arctan_inv_of_pos hx]

theorem superAngle_def (a b : ℝ) (n : ℕ) :
    superAngle a b n = Real.arctan (supervec a b n 0 / supervec a b n 1) := by rfl

theorem hatAngle_def (n : ℕ) : hatAngle n = superAngle 1 (Real.sqrt 3) n := by rfl

theorem hiddenSeq_def (n : ℕ) : hiddenSeq n = (8 * Nat.lucas (4 * n - 2) + 21) / 15 := by rfl

end

end Papers.arxiv_2404_19621
