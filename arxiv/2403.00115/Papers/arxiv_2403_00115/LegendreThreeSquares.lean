module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00115.Defs

import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Legendre's Three-Squares Theorem (Mordell's Proof)

Unconditional proof of Legendre's three-squares theorem (`thm:threesqtheorem` in
`arXiv:2403.00115`): an integer `n ≥ 0` is a sum of three integer squares if and only if
`n` is not of the form `4 ^ a * (8 * k + 7)` with `a, k ∈ ℕ`.

We follow Mordell's 1958 proof cited in the paper:
1. Necessity is elementary modulo `8` and by descent on factors of `4`.
2. Unimodular positive-definite binary quadratic forms over `ℤ` represent `1` (by Gauss
   reduction) and hence are `SL₂(ℤ)`-equivalent to the identity form.
3. Unimodular positive-definite ternary quadratic forms over `ℤ` represent `1` (by Minkowski's
   convex body theorem applied to the explicit upper-triangular Cholesky ellipsoid of volume
   `(8 √2 / 3) π > 8`), and hence are `SL₃(ℤ)`-equivalent to the identity form.
4. For every `m ≥ 1` with `m % 8 ∈ {1, 2, 3, 5, 6}`, Dirichlet's theorem on primes in arithmetic
   progressions and quadratic reciprocity produce a unimodular positive-definite ternary form
   with bottom-right entry `m`, showing `m` is a sum of three squares.
-/

public section

namespace Papers.arxiv_2403_00115

open MeasureTheory Matrix

/-! ### Necessity: `4^a (8k + 7)` is not a sum of three squares -/

private theorem sq_mod_eight (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
    rw [sq, sq, Int.mul_emod]
  rw [h]
  have hlo : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
  have hhi : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
  interval_cases (x % 8) <;> norm_num

private theorem not_three_sq_mod_eight (a b c k : ℤ) :
    a ^ 2 + b ^ 2 + c ^ 2 ≠ 8 * k + 7 := by
  intro h
  have hmod : (a ^ 2 + b ^ 2 + c ^ 2) % 8 = 7 := by
    rw [h]; omega
  have ha := sq_mod_eight a
  have hb := sq_mod_eight b
  have hc := sq_mod_eight c
  omega

private theorem two_dvd_of_four_dvd_three_sq {a b c : ℤ}
    (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2 + c ^ 2) : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have hsq : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    intro x
    have : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by rw [sq, sq, Int.mul_emod]
    rw [this]
    have hlo : 0 ≤ x % 4 := Int.emod_nonneg x (by norm_num)
    have hhi : x % 4 < 4 := Int.emod_lt_of_pos x (by norm_num)
    interval_cases (x % 4) <;> norm_num
  have ha := hsq a
  have hb := hsq b
  have hc := hsq c
  have hmod : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 0 := Int.emod_eq_zero_of_dvd h
  have h0 : a ^ 2 % 4 = 0 ∧ b ^ 2 % 4 = 0 ∧ c ^ 2 % 4 = 0 := by omega
  have hdvd : ∀ x : ℤ, x ^ 2 % 4 = 0 → 2 ∣ x := by
    intro x hx
    have hlo : 0 ≤ x % 2 := Int.emod_nonneg x (by norm_num)
    have hhi : x % 2 < 2 := Int.emod_lt_of_pos x (by norm_num)
    have hrem : x = 2 * (x / 2) + x % 2 := by omega
    have hsq' : x ^ 2 % 4 = (x % 2) ^ 2 % 4 := by
      have : x ^ 2 = 4 * ((x / 2) ^ 2 + (x / 2) * (x % 2)) + (x % 2) ^ 2 := by
        calc x ^ 2 = (2 * (x / 2) + x % 2) ^ 2 := by rw [← hrem]
          _ = 4 * ((x / 2) ^ 2 + (x / 2) * (x % 2)) + (x % 2) ^ 2 := by ring
      rw [this, Int.mul_add_emod_self_left]
    rw [hsq'] at hx
    have : x % 2 = 0 := by
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h0 | h1
      · exact h0
      · rw [h1] at hx; norm_num at hx
    exact Int.dvd_of_emod_eq_zero this
  exact ⟨hdvd a h0.1, hdvd b h0.2.1, hdvd c h0.2.2⟩

/-- No integer of the form `4^a (8k + 7)` is a sum of three integer squares. -/
theorem not_isThreeSoS_four_pow_mul_eight_add_seven (e k : ℕ) :
    ¬ IsThreeSoS ((4 ^ e * (8 * k + 7) : ℕ) : ℤ) := by
  induction e with
  | zero =>
    rintro ⟨a, b, c, h⟩
    push_cast at h
    exact not_three_sq_mod_eight a b c (k : ℤ) (by linarith)
  | succ e ih =>
    rintro ⟨a, b, c, h⟩
    have h4 : (4 : ℤ) ∣ a ^ 2 + b ^ 2 + c ^ 2 := by
      rw [← h]
      refine ⟨(4 ^ e * (8 * k + 7) : ℕ), ?_⟩
      push_cast; ring
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ := two_dvd_of_four_dvd_three_sq h4
    apply ih
    refine ⟨a', b', c', ?_⟩
    rw [pow_succ] at h
    push_cast at h ⊢
    linarith

/-! ### Binary Unimodular Positive-Definite Forms over `ℤ` (Gauss Reduction) -/

/-- Every positive-definite binary quadratic form `a x^2 + 2 b x y + c y^2` over `ℤ` with
`a * c - b^2 = 1` represents `1`. -/
private theorem binary_unimodular_represents_one :
    ∀ (a : ℕ) (b c : ℤ), 0 < a → (a : ℤ) * c - b ^ 2 = 1 →
      ∃ x y : ℤ, (a : ℤ) * x ^ 2 + 2 * b * x * y + c * y ^ 2 = 1 := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b c ha hdet
    by_cases ha1 : a = 1
    · subst ha1
      exact ⟨1, 0, by norm_num⟩
    · have ha2 : (2 : ℤ) ≤ (a : ℤ) := by omega
      -- Choose `q : ℤ` so that `|b - q * a| ≤ a / 2` (specifically `|2 * (b - q * a)| ≤ a`).
      let r := b % (a : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg b (by omega)
      have hrlt : r < (a : ℤ) := Int.emod_lt_of_pos b (by omega)
      let q : ℤ := if 2 * r ≤ (a : ℤ) then b / (a : ℤ) else b / (a : ℤ) + 1
      let b' : ℤ := b - q * (a : ℤ)
      have hb' : |2 * b'| ≤ (a : ℤ) := by
        have hdiv : b = (a : ℤ) * (b / (a : ℤ)) + r := by
          have := Int.emod_add_mul_ediv b (a : ℤ)
          dsimp only [r]; linarith
        dsimp only [b', q]
        split_ifs with hle
        · have heq : b - b / (a : ℤ) * (a : ℤ) = r := by linarith
          rw [heq, abs_of_nonneg (by linarith)]
          exact hle
        · have heq : b - (b / (a : ℤ) + 1) * (a : ℤ) = r - (a : ℤ) := by linarith
          rw [heq, abs_of_nonpos (by linarith)]
          linarith
      let c' : ℤ := (a : ℤ) * q ^ 2 - 2 * b * q + c
      have hdet' : (a : ℤ) * c' - b' ^ 2 = 1 := by
        dsimp only [b', c']; nlinarith
      have h4b' : 4 * b' ^ 2 ≤ (a : ℤ) ^ 2 := by
        have hsq : (2 * b') ^ 2 ≤ (a : ℤ) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (by omega : (0 : ℤ) < (a : ℤ))]; exact hb')
        linarith
      have hc'pos : 0 < c' := by nlinarith
      have hc'lt : c' < (a : ℤ) := by nlinarith
      obtain ⟨x', y', hrep⟩ := ih c'.toNat (by omega) b' (a : ℤ) (by omega) (by
        rw [Int.toNat_of_nonneg (by omega)]
        linarith)
      rw [Int.toNat_of_nonneg (by omega)] at hrep
      refine ⟨y' - q * x', x', ?_⟩
      dsimp only [b', c'] at hrep
      linarith

/-- Every unimodular positive-definite binary form `B = [[a, b], [b, c]]` (`a > 0`, `a c - b^2 = 1`)
is `SL₂(ℤ)`-equivalent to the identity matrix: there exists `Q ∈ M₂(ℤ)` with `Q.det = 1` and
`Qᵀ * B * Q = 1`. -/
private theorem binary_unimodular_equiv_one (a b c : ℤ) (ha : 0 < a) (hdet : a * c - b ^ 2 = 1) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℤ, Q.det = 1 ∧
      Qᵀ * !![a, b; b, c] * Q = 1 := by
  obtain ⟨x, y, hxy⟩ := binary_unimodular_represents_one a.toNat b c (by omega) (by
    rw [Int.toNat_of_nonneg (by omega)]; exact hdet)
  rw [Int.toNat_of_nonneg (by omega)] at hxy
  have hgcd : Int.gcd x y = 1 := by
    have hd : (Int.gcd x y : ℤ) ∣ 1 := by
      rw [← hxy]
      have hx : (Int.gcd x y : ℤ) ∣ x := Int.gcd_dvd_left x y
      have hy : (Int.gcd x y : ℤ) ∣ y := Int.gcd_dvd_right x y
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_pow hx (by norm_num)) _)
        (dvd_mul_of_dvd_right hy _)) (dvd_mul_of_dvd_right (dvd_pow hy (by norm_num)) _)
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd)
  let s : ℤ := Int.gcdA x y
  let r : ℤ := -Int.gcdB x y
  have hbez : x * s - y * r = 1 := by
    have h := Int.gcd_eq_gcd_ab x y
    rw [hgcd] at h
    push_cast at h
    dsimp only [r, s]; linarith
  let P : Matrix (Fin 2) (Fin 2) ℤ := !![x, r; y, s]
  have hdetP : P.det = 1 := by
    simp [P, Matrix.det_fin_two]; linarith [hbez]
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; b, c]
  let B' : Matrix (Fin 2) (Fin 2) ℤ := Pᵀ * B * P
  have hB'00 : B' 0 0 = 1 := by
    simp only [B', P, B, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hB'sym : B' 0 1 = B' 1 0 := by
    simp only [B', P, B, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hdetB' : B'.det = 1 := by
    have hdetB : B.det = 1 := by simp [B, Matrix.det_fin_two]; linarith [hdet]
    simp [B', Matrix.det_mul, Matrix.det_transpose, hdetP, hdetB]
  let k : ℤ := B' 0 1
  have hB'11 : B' 1 1 = k ^ 2 + 1 := by
    rw [Matrix.det_fin_two, hB'00, ← hB'sym] at hdetB'
    dsimp only [k]; linarith
  let E : Matrix (Fin 2) (Fin 2) ℤ := !![1, -k; 0, 1]
  have hdetE : E.det = 1 := by simp [E, Matrix.det_fin_two]
  refine ⟨P * E, by simp [Matrix.det_mul, hdetP, hdetE], ?_⟩
  have hconj : (P * E)ᵀ * B * (P * E) = Eᵀ * B' * E := by
    simp [B', Matrix.transpose_mul, Matrix.mul_assoc]
  change (P * E)ᵀ * B * (P * E) = 1
  rw [hconj]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [E, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
      hB'00, hB'11, ← hB'sym] <;>
    dsimp only [k] <;> ring

/-! ### Ternary Unimodular Positive-Definite Forms via Minkowski's Theorem -/

/-- Minkowski's convex body theorem applied to the explicit upper-triangular Cholesky ellipsoid
of a unimodular positive-definite symmetric `3 × 3` integer matrix `A`: there exists a nonzero
`v : Fin 3 → ℤ` with `vᵀ A v = 1`. -/
private theorem ternary_unimodular_represents_one (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hsym : Aᵀ = A) (ha : 0 < A 0 0)
    (hΔ₂ : 0 < A 0 0 * A 1 1 - A 0 1 ^ 2) (hdet : A.det = 1) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ dotProduct v (A *ᵥ v) = 1 := by
  let a : ℝ := (A 0 0 : ℝ)
  let b : ℝ := (A 0 1 : ℝ)
  let d : ℝ := (A 0 2 : ℝ)
  let c : ℝ := (A 1 1 : ℝ)
  let e : ℝ := (A 1 2 : ℝ)
  let f : ℝ := (A 2 2 : ℝ)
  have h10 : A 1 0 = A 0 1 := by simpa using congrFun (congrFun hsym 0) 1
  have h20 : A 2 0 = A 0 2 := by simpa using congrFun (congrFun hsym 0) 2
  have h21 : A 2 1 = A 1 2 := by simpa using congrFun (congrFun hsym 1) 2
  have ha_pos : 0 < a := by dsimp only [a]; exact_mod_cast ha
  let Δ₂ : ℝ := a * c - b ^ 2
  have hΔ₂_pos : 0 < Δ₂ := by dsimp only [Δ₂, a, c, b]; exact_mod_cast hΔ₂
  have hdetR : a * (c * f - e ^ 2) - b * (b * f - d * e) + d * (b * e - c * d) = 1 := by
    have h1 := congrArg (Int.cast (R := ℝ)) hdet
    rw [Matrix.det_fin_three, h10, h20, h21] at h1
    push_cast at h1
    dsimp only [a, b, d, c, e, f]
    linarith
  -- Upper-triangular Cholesky factor `U` with `det U = 1` and `‖U x‖₂² = xᵀ A x`.
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.sqrt a, Real.sqrt a * (b / a), Real.sqrt a * (d / a);
       0, Real.sqrt (Δ₂ / a), Real.sqrt (Δ₂ / a) * ((a * e - b * d) / Δ₂);
       0, 0, Real.sqrt (1 / Δ₂)]
  have hdetU : U.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [U, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      zero_mul, mul_zero, sub_zero, add_zero]
    rw [← Real.sqrt_mul ha_pos.le, ← Real.sqrt_mul (by positivity)]
    have hprod : a * (Δ₂ / a) * (1 / Δ₂) = 1 := by
      field_simp [ha_pos.ne', hΔ₂_pos.ne']
    rw [hprod, Real.sqrt_one]
  have hquad : ∀ x : Fin 3 → ℝ,
      ∑ i : Fin 3, (U *ᵥ x) i ^ 2 =
        a * x 0 ^ 2 + 2 * b * x 0 * x 1 + 2 * d * x 0 * x 2 +
        c * x 1 ^ 2 + 2 * e * x 1 * x 2 + f * x 2 ^ 2 := by
    intro x
    simp only [Fin.sum_univ_three, U, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
    have hsq1 : (Real.sqrt a * x 0 + Real.sqrt a * (b / a) * x 1 +
        Real.sqrt a * (d / a) * x 2) ^ 2 =
        a * (x 0 + (b / a) * x 1 + (d / a) * x 2) ^ 2 := by
      have : Real.sqrt a * x 0 + Real.sqrt a * (b / a) * x 1 + Real.sqrt a * (d / a) * x 2 =
          Real.sqrt a * (x 0 + (b / a) * x 1 + (d / a) * x 2) := by ring
      rw [this, mul_pow, Real.sq_sqrt ha_pos.le]
    have hsq2 : (Real.sqrt (Δ₂ / a) * x 1 +
        Real.sqrt (Δ₂ / a) * ((a * e - b * d) / Δ₂) * x 2) ^ 2 =
        (Δ₂ / a) * (x 1 + ((a * e - b * d) / Δ₂) * x 2) ^ 2 := by
      have : Real.sqrt (Δ₂ / a) * x 1 + Real.sqrt (Δ₂ / a) * ((a * e - b * d) / Δ₂) * x 2 =
          Real.sqrt (Δ₂ / a) * (x 1 + ((a * e - b * d) / Δ₂) * x 2) := by ring
      rw [this, mul_pow, Real.sq_sqrt (by positivity)]
    have hsq3 : (Real.sqrt (1 / Δ₂) * x 2) ^ 2 = (1 / Δ₂) * x 2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hsq1, hsq2, hsq3]
    field_simp [ha_pos.ne', hΔ₂_pos.ne']
    dsimp only [Δ₂]
    linear_combination -a * x 2 ^ 2 * hdetR
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' U
  have hdetL : LinearMap.det L = 1 := by
    rw [LinearMap.det_toLin', hdetU]
  let B : Set (Fin 3 → ℝ) := (@WithLp.toLp 2 (Fin 3 → ℝ)) ⁻¹' Metric.ball 0 (Real.sqrt 2)
  let S : Set (Fin 3 → ℝ) := L ⁻¹' B
  have hmemS : ∀ x : Fin 3 → ℝ, x ∈ S ↔ ∑ i : Fin 3, (U *ᵥ x) i ^ 2 < 2 := by
    intro x
    change WithLp.toLp 2 (U *ᵥ x) ∈ Metric.ball 0 (Real.sqrt 2) ↔ _
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum_nn : 0 ≤ ∑ i : Fin 3, (U *ᵥ x) i ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_lt_sqrt_iff hsum_nn]
  have hsymS : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    rw [hmemS] at hx ⊢
    simpa [Matrix.mulVec_neg] using hx
  have hconvB : Convex ℝ B := by
    have hcb : Convex ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)) :=
      convex_ball 0 (Real.sqrt 2)
    exact hcb.linear_preimage (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have hconvS : Convex ℝ S := hconvB.linear_preimage L
  have hvolB : volume B = ENNReal.ofReal (Real.sqrt 2) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have hmp := (PiLp.volume_preserving_toLp (ι := Fin 3)).measure_preimage
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2))
      (MeasurableSet.nullMeasurableSet Metric.isOpen_ball.measurableSet)
    rw [hmp, EuclideanSpace.volume_ball_fin_three]
  have hvolS : volume S = ENNReal.ofReal (Real.sqrt 2) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have hpre := Measure.addHaar_preimage_linearMap (μ := (volume : Measure (Fin 3 → ℝ)))
      (f := L) (by rw [hdetL]; norm_num) B
    rw [hdetL, inv_one, abs_one, ENNReal.ofReal_one, one_mul, hvolB] at hpre
    exact hpre
  let bStd : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ) := Pi.basisFun ℝ (Fin 3)
  let F := ZSpan.fundamentalDomain bStd
  let Lat := (Submodule.span ℤ (Set.range bStd)).toAddSubgroup
  have hfund : IsAddFundamentalDomain Lat F volume := ZSpan.isAddFundamentalDomain' bStd volume
  have hvolF : volume F = 1 := by
    rw [ZSpan.volume_fundamentalDomain bStd]
    have hmat : Matrix.of bStd = 1 := by
      ext i j
      simp [bStd, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hmat, Matrix.det_one, abs_one, ENNReal.ofReal_one]
  have hvol_lt : volume F * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hvolF, one_mul, Module.finrank_fin_fun, hvolS]
    have hsqrt2 : (1.4 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hprod : (8 : ℝ) < Real.sqrt 2 ^ 3 * (Real.pi * 4 / 3) := by
      have h1 : (1.4 : ℝ) ^ 3 < Real.sqrt 2 ^ 3 := by gcongr
      have h2 : (4 : ℝ) < Real.pi * 4 / 3 := by linarith
      nlinarith
    have hrhs : ENNReal.ofReal (Real.sqrt 2) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) =
        ENNReal.ofReal (Real.sqrt 2 ^ 3 * (Real.pi * 4 / 3)) := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg 2),
        ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg 2) 3)]
    rw [hrhs, show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hprod
  have : Countable Lat := by
    have hsub : (Lat : Set (Fin 3 → ℝ)) =
        Set.range (fun v : Fin 3 → ℤ => ∑ i : Fin 3, v i • bStd i) := by
      ext y
      change y ∈ Submodule.span ℤ (Set.range bStd) ↔ _
      rw [Submodule.mem_span_range_iff_exists_fun]
      simp [eq_comm]
    exact Set.countable_coe_iff.mpr (hsub ▸ Set.countable_range _)
  obtain ⟨x, hxne, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hsymS hconvS hvol_lt
  -- Extract integer coordinates `v : Fin 3 → ℤ` of `x ∈ Lat`.
  have hxmem : (x : Fin 3 → ℝ) ∈ Submodule.span ℤ (Set.range bStd) := x.property
  rw [Submodule.mem_span_range_iff_exists_fun] at hxmem
  obtain ⟨v, hv⟩ := hxmem
  have hv_coord : ∀ i : Fin 3, (x : Fin 3 → ℝ) i = (v i : ℝ) := by
    intro i
    rw [← hv]
    simp only [Finset.sum_apply, zsmul_eq_mul, bStd, Pi.basisFun_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hvne : v ≠ 0 := by
    intro hv0
    apply hxne
    ext i
    rw [hv_coord i, hv0]; simp
  have hxS' : ∑ i : Fin 3, (U *ᵥ (x : Fin 3 → ℝ)) i ^ 2 < 2 := (hmemS _).mp hxS
  rw [hquad] at hxS'
  have hval_eq : ((dotProduct v (A *ᵥ v) : ℤ) : ℝ) =
      a * (x : Fin 3 → ℝ) 0 ^ 2 + 2 * b * (x : Fin 3 → ℝ) 0 * (x : Fin 3 → ℝ) 1 +
      2 * d * (x : Fin 3 → ℝ) 0 * (x : Fin 3 → ℝ) 2 + c * (x : Fin 3 → ℝ) 1 ^ 2 +
      2 * e * (x : Fin 3 → ℝ) 1 * (x : Fin 3 → ℝ) 2 + f * (x : Fin 3 → ℝ) 2 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, h10, h20, h21, hv_coord]
    push_cast
    dsimp only [a, b, d, c, e, f]
    ring
  have hval_pos : (0 : ℝ) < ((dotProduct v (A *ᵥ v) : ℤ) : ℝ) := by
    rw [hval_eq, ← hquad]
    have hUx_ne : U *ᵥ (x : Fin 3 → ℝ) ≠ 0 := by
      intro h0
      have hdet_ne : U.det ≠ 0 := by rw [hdetU]; norm_num
      have hx0 : (x : Fin 3 → ℝ) = 0 := by
        have hinv := congrArg (U⁻¹ *ᵥ ·) h0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
          Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
        exact hinv
      exact hvne (funext fun i => by
        have := hv_coord i; rw [hx0, Pi.zero_apply] at this
        exact Int.cast_eq_zero.mp this.symm)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hUx_ne
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hval_lt : dotProduct v (A *ᵥ v) < 2 := by
    have : ((dotProduct v (A *ᵥ v) : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by
      rw [hval_eq]; exact_mod_cast hxS'
    exact_mod_cast this
  have hval_gt : 0 < dotProduct v (A *ᵥ v) := by exact_mod_cast hval_pos
  exact ⟨v, hvne, by omega⟩

/-- Extend a primitive integer vector `v : Fin 3 → ℤ` (with `gcd(v 0, v 1, v 2) = 1`) to a matrix
`P ∈ SL₃(ℤ)` whose first column is `v`. -/
private theorem extend_primitive_vec_fin3 (v : Fin 3 → ℤ)
    (hprim : Int.gcd (Int.gcd (v 0) (v 1)) (v 2) = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det = 1 ∧ ∀ i, P i 0 = v i := by
  by_cases hg : Int.gcd (v 0) (v 1) = 0
  · have hv0 : v 0 = 0 := (Int.gcd_eq_zero_iff.mp hg).1
    have hv1 : v 1 = 0 := (Int.gcd_eq_zero_iff.mp hg).2
    simp only [hg, Int.natCast_zero, Int.gcd_zero_left] at hprim
    have hv2 : v 2 = 1 ∨ v 2 = -1 := Int.natAbs_eq_iff.mp hprim
    rcases hv2 with h2 | h2
    · refine ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], by simp [Matrix.det_fin_three], fun i => ?_⟩
      fin_cases i <;> simp [hv0, hv1, h2]
    · refine ⟨!![0, 0, 1; 0, 1, 0; -1, 0, 0], by simp [Matrix.det_fin_three], fun i => ?_⟩
      fin_cases i <;> simp [hv0, hv1, h2]
  · let g : ℤ := (Int.gcd (v 0) (v 1) : ℤ)
    have hg_ne : g ≠ 0 := by dsimp only [g]; exact_mod_cast hg
    obtain ⟨p, hp⟩ : g ∣ v 0 := Int.gcd_dvd_left (v 0) (v 1)
    obtain ⟨q, hq⟩ : g ∣ v 1 := Int.gcd_dvd_right (v 0) (v 1)
    have hbez1 : v 0 * Int.gcdA (v 0) (v 1) + v 1 * Int.gcdB (v 0) (v 1) = g :=
      (Int.gcd_eq_gcd_ab (v 0) (v 1)).symm
    let s : ℤ := Int.gcdA (v 0) (v 1)
    let r : ℤ := -Int.gcdB (v 0) (v 1)
    have hpsqr : p * s - q * r = 1 := by
      have : g * (p * s - q * r) = g * 1 := by
        have hbez1' : g * p * s + g * q * (-r) = g := by
          simpa only [s, r, neg_neg, ← hp, ← hq] using hbez1
        linear_combination hbez1'
      exact mul_left_cancel₀ hg_ne this
    have hbez2 : g * Int.gcdA g (v 2) + v 2 * Int.gcdB g (v 2) = 1 := by
      have h := Int.gcd_eq_gcd_ab g (v 2)
      have hgcd2 : Int.gcd g (v 2) = 1 := by simpa [g] using hprim
      rw [hgcd2] at h
      push_cast at h
      linarith
    let t : ℤ := Int.gcdA g (v 2)
    let u : ℤ := Int.gcdB g (v 2)
    refine ⟨!![v 0, r, -(p * u); v 1, s, -(q * u); v 2, 0, t], ?_, fun i => ?_⟩
    · rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hp, hq]
      calc g * p * s * t - g * p * -(q * u) * 0 - r * (g * q) * t +
            r * -(q * u) * v 2 + -(p * u) * (g * q) * 0 - -(p * u) * s * v 2
          = (g * t + v 2 * u) * (p * s - q * r) := by ring
        _ = 1 := by rw [hbez2, hpsqr, one_mul]
    · fin_cases i <;> simp

/-- Every unimodular positive-definite symmetric `3 × 3` integer matrix `A` is `SL₃(ℤ)`-equivalent
to `1`, so every entry `A i i` (in particular `A 2 2`) is a sum of three integer squares. -/
private theorem isThreeSoS_entry_of_ternary_unimodular (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hsym : Aᵀ = A) (ha : 0 < A 0 0)
    (hΔ₂ : 0 < A 0 0 * A 1 1 - A 0 1 ^ 2) (hdet : A.det = 1) :
    IsThreeSoS (A 2 2) := by
  obtain ⟨v, _, hv1⟩ := ternary_unimodular_represents_one A hsym ha hΔ₂ hdet
  have hprim : Int.gcd (Int.gcd (v 0) (v 1)) (v 2) = 1 := by
    let g : ℤ := (Int.gcd (Int.gcd (v 0) (v 1)) (v 2) : ℤ)
    have hdv : ∀ i : Fin 3, g ∣ v i := by
      intro i
      fin_cases i
      · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left (v 0) (v 1))
      · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right (v 0) (v 1))
      · exact Int.gcd_dvd_right _ _
    have hd1 : g ∣ 1 := by
      rw [← hv1]
      exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hdv i) _
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd1)
  obtain ⟨P, hdetP, hPcol⟩ := extend_primitive_vec_fin3 v hprim
  let A' : Matrix (Fin 3) (Fin 3) ℤ := Pᵀ * A * P
  have hA'sym : A'ᵀ = A' := by
    simp only [A', Matrix.transpose_mul, Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
  have hA'det : A'.det = 1 := by
    simp [A', Matrix.det_mul, Matrix.det_transpose, hdetP, hdet]
  have hA'00 : A' 0 0 = 1 := by
    have : A' 0 0 = dotProduct v (A *ᵥ v) := by
      simp only [A', dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ k, (∑ j, P j 0 * A j k) * P k 0
          = ∑ k, ∑ j, P j 0 * (A j k * P k 0) := by
            simp_rw [Finset.sum_mul, mul_assoc]
        _ = ∑ j, ∑ k, P j 0 * (A j k * P k 0) := Finset.sum_comm
        _ = ∑ j, v j * ∑ k, A j k * v k := by
            simp_rw [Finset.mul_sum, hPcol]
    rw [this, hv1]
  let E : Matrix (Fin 3) (Fin 3) ℤ := !![1, -A' 0 1, -A' 0 2; 0, 1, 0; 0, 0, 1]
  have hdetE : E.det = 1 := by simp [E, Matrix.det_fin_three]
  let A'' : Matrix (Fin 3) (Fin 3) ℤ := Eᵀ * A' * E
  have hA''det : A''.det = 1 := by
    simp [A'', Matrix.det_mul, Matrix.det_transpose, hdetE, hA'det]
  have hA'10 : A' 1 0 = A' 0 1 := by simpa using congrFun (congrFun hA'sym 0) 1
  have hA'20 : A' 2 0 = A' 0 2 := by simpa using congrFun (congrFun hA'sym 0) 2
  have hA'21 : A' 2 1 = A' 1 2 := by simpa using congrFun (congrFun hA'sym 1) 2
  have hA''00 : A'' 0 0 = 1 := by
    simp only [A'', E, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hA'00]
    ring
  have hA''01 : A'' 0 1 = 0 := by
    simp only [A'', E, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hA'00, hA'10, hA'20]
    ring
  have hA''02 : A'' 0 2 = 0 := by
    simp only [A'', E, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hA'00, hA'10, hA'20]
    ring
  have hA''10 : A'' 1 0 = 0 := by
    simp only [A'', E, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hA'00, hA'10, hA'20]
    ring
  have hA''20 : A'' 2 0 = 0 := by
    simp only [A'', E, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hA'00, hA'10, hA'20]
    ring
  have hA''21 : A'' 2 1 = A'' 1 2 := by
    simp only [A'', E, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hA'00, hA'10, hA'20, hA'21]
    ring
  have hdetB : A'' 1 1 * A'' 2 2 - A'' 1 2 ^ 2 = 1 := by
    rw [Matrix.det_fin_three, hA''00, hA''01, hA''02, hA''10, hA''20, hA''21] at hA''det
    linarith
  -- Positivity of `A'' 1 1`: `(P * E) e₁ ≠ 0` and `A` is positive definite on `ℤ³`.
  have hA''11_pos : 0 < A'' 1 1 := by
    let w : Fin 3 → ℤ := fun i => (P * E) i 1
    have hw_ne : w ≠ 0 := by
      intro h0
      have hdetPE : (P * E).det = 1 := by simp [Matrix.det_mul, hdetP, hdetE]
      have hcol0 : (P * E).det = 0 := Matrix.det_eq_zero_of_column_eq_zero (1 : Fin 3)
        (fun i => congrFun h0 i)
      omega
    have hquad_pos : 0 < dotProduct w (A *ᵥ w) := by
      have h10 : A 1 0 = A 0 1 := by simpa using congrFun (congrFun hsym 0) 1
      have h20 : A 2 0 = A 0 2 := by simpa using congrFun (congrFun hsym 0) 2
      have h21 : A 2 1 = A 1 2 := by simpa using congrFun (congrFun hsym 1) 2
      have hA_det := hdet
      rw [Matrix.det_fin_three, h10, h20, h21] at hA_det
      let x0 := w 0; let x1 := w 1; let x2 := w 2
      let A0 := A 0 0; let A1 := A 0 1; let A2 := A 0 2
      let B1 := A 1 1; let B2 := A 1 2; let C2 := A 2 2
      let Δ := A0 * B1 - A1 ^ 2
      let s1 := A0 * x0 + A1 * x1 + A2 * x2
      let s2 := Δ * x1 + (A0 * B2 - A1 * A2) * x2
      have hident : A0 * Δ * dotProduct w (A *ᵥ w) =
          Δ * s1 ^ 2 + s2 ^ 2 + A0 * x2 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, h10, h20, h21]
        dsimp only [s1, s2, x0, x1, x2, A0, A1, A2, B1, B2, C2, Δ] at hA_det ⊢
        linear_combination A0 * x2 ^ 2 * hA_det
      have hΔ0 : 0 < Δ := hΔ₂
      have hA0 : 0 < A0 := ha
      have hterm1 : 0 ≤ Δ * s1 ^ 2 := mul_nonneg hΔ0.le (sq_nonneg s1)
      have hterm2 : 0 ≤ s2 ^ 2 := sq_nonneg s2
      have hterm3 : 0 ≤ A0 * x2 ^ 2 := mul_nonneg hA0.le (sq_nonneg x2)
      have hsum_nn : 0 ≤ Δ * s1 ^ 2 + s2 ^ 2 + A0 * x2 ^ 2 := by
        linarith only [hterm1, hterm2, hterm3]
      have hsum_ne : Δ * s1 ^ 2 + s2 ^ 2 + A0 * x2 ^ 2 ≠ 0 := by
        intro h0
        have hx2sq : A0 * x2 ^ 2 = 0 := by linarith only [h0, hterm1, hterm2, hterm3]
        have hx2 : x2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hx2sq).resolve_left (by omega))
        have hs2sq : s2 ^ 2 = 0 := by linarith only [h0, hterm1, hterm2, hterm3]
        have hs2 : s2 = 0 := sq_eq_zero_iff.mp hs2sq
        have hx1 : x1 = 0 := by
          dsimp only [s2] at hs2
          rw [hx2, mul_zero, add_zero] at hs2
          exact (mul_eq_zero.mp hs2).resolve_left (by omega)
        have hs1sq : Δ * s1 ^ 2 = 0 := by linarith only [h0, hterm1, hterm2, hterm3]
        have hs1 : s1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hs1sq).resolve_left (by omega))
        have hx0 : x0 = 0 := by
          dsimp only [s1] at hs1
          rw [hx1, hx2, mul_zero, mul_zero, add_zero, add_zero] at hs1
          exact (mul_eq_zero.mp hs1).resolve_left (by omega)
        apply hw_ne
        ext i; fin_cases i <;> assumption
      have hAΔ : 0 < A0 * Δ := mul_pos ha hΔ₂
      have hsum_pos : 0 < Δ * s1 ^ 2 + s2 ^ 2 + A0 * x2 ^ 2 := lt_of_le_of_ne hsum_nn hsum_ne.symm
      have hprod_pos : 0 < A0 * Δ * dotProduct w (A *ᵥ w) := by rw [hident]; exact hsum_pos
      exact pos_of_mul_pos_right hprod_pos hAΔ.le
    have hA''11_eq : A'' 1 1 = dotProduct w (A *ᵥ w) := by
      have hPE : A'' = (P * E)ᵀ * A * (P * E) := by
        simp [A'', A', Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hPE]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, w]
      calc ∑ k, (∑ j, (P * E) j 1 * A j k) * (P * E) k 1
          = ∑ k, ∑ j, (P * E) j 1 * (A j k * (P * E) k 1) := by
            simp_rw [Finset.sum_mul, mul_assoc]
        _ = ∑ j, ∑ k, (P * E) j 1 * (A j k * (P * E) k 1) := Finset.sum_comm
        _ = ∑ j, (P * E) j 1 * ∑ k, A j k * (P * E) k 1 := by simp_rw [Finset.mul_sum]
    rw [hA''11_eq]
    exact hquad_pos
  obtain ⟨Q, hdetQ, hQ⟩ := binary_unimodular_equiv_one (A'' 1 1) (A'' 1 2) (A'' 2 2)
    hA''11_pos hdetB
  let Q3 : Matrix (Fin 3) (Fin 3) ℤ :=
    !![1, 0, 0; 0, Q 0 0, Q 0 1; 0, Q 1 0, Q 1 1]
  have hdetQ3 : Q3.det = 1 := by
    rw [Matrix.det_fin_three]
    rw [Matrix.det_fin_two] at hdetQ
    simp only [Q3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith
  let U : Matrix (Fin 3) (Fin 3) ℤ := P * E * Q3
  have hdetU : U.det = 1 := by simp [U, Matrix.det_mul, hdetP, hdetE, hdetQ3]
  have hU : Uᵀ * A * U = 1 := by
    have h1 : Uᵀ * A * U = Q3ᵀ * A'' * Q3 := by
      simp [U, A'', A', Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h1]
    have hQ00 := congrFun (congrFun hQ 0) 0
    have hQ01 := congrFun (congrFun hQ 0) 1
    have hQ10 := congrFun (congrFun hQ 1) 0
    have hQ11 := congrFun (congrFun hQ 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply, Fin.reduceEq, ↓reduceIte] at hQ00 hQ01 hQ10 hQ11
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Q3, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.one_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
        hA''00, hA''01, hA''02, hA''10, hA''20, hA''21] <;>
      linarith
  -- Since `det U = 1`, `V = adjugate U` satisfies `U * V = 1`, hence `A = Vᵀ * V`.
  let V : Matrix (Fin 3) (Fin 3) ℤ := Matrix.adjugate U
  have hUV : U * V = 1 := by
    rw [Matrix.mul_adjugate, hdetU, one_smul]
  have hAeq : A = Vᵀ * V := by
    calc A = 1 * A * 1 := by simp
      _ = (U * V)ᵀ * A * (U * V) := by rw [hUV, Matrix.transpose_one]
      _ = Vᵀ * (Uᵀ * A * U) * V := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Vᵀ * V := by rw [hU, Matrix.mul_one]
  refine ⟨V 0 2, V 1 2, V 2 2, ?_⟩
  have h22 := congrFun (congrFun hAeq 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h22
  linarith

/-! ### Constructing Mordell's Matrix for `m % 8 ∈ {1, 2, 3, 5, 6}` -/

/-- Given `c > 0`, `m > 0`, `p > 0` with `m * p = c + 1` and `b : ℤ` with `c ∣ b^2 + p`,
Mordell's matrix `[[a, b, 1], [b, c, 0], [1, 0, m]]` has `det = 1`, proving `IsThreeSoS m`. -/
private theorem isThreeSoS_of_mordell_congruence {m c p : ℕ} (_hc : 0 < c) (hp : 0 < p)
    (hmp : m * p = c + 1) {b : ℤ} (hdvd : (c : ℤ) ∣ b ^ 2 + (p : ℤ)) :
    IsThreeSoS (m : ℤ) := by
  obtain ⟨a, ha_eq⟩ := hdvd
  have ha_pos : 0 < a := by nlinarith [sq_nonneg b]
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![a, b, 1; b, (c : ℤ), 0; 1, 0, (m : ℤ)]
  have hsym : Aᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA00 : 0 < A 0 0 := ha_pos
  have hΔ₂ : 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 := by
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [ha_eq]
  have hdet : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hmpZ : (m : ℤ) * (p : ℤ) = (c : ℤ) + 1 := by exact_mod_cast hmp
    nlinarith [ha_eq, hmpZ]
  simpa [A] using isThreeSoS_entry_of_ternary_unimodular A hsym hA00 hΔ₂ hdet

/-- If `c` is an odd prime with `m * p = c + 1` and `J(-m | c) = 1`, then `c ∣ b^2 + p` for some
`b : ℤ`. -/
private theorem exists_sq_add_dvd_of_jacobi_eq_one {m c p : ℕ} (hc : c.Prime)
    (hmp : m * p = c + 1) (hjac : jacobiSym (-(m : ℤ)) c = 1) :
    ∃ b : ℤ, (c : ℤ) ∣ b ^ 2 + (p : ℤ) := by
  have : Fact c.Prime := ⟨hc⟩
  have hsq : IsSquare ((-(m : ℤ) : ℤ) : ZMod c) := ZMod.isSquare_of_jacobiSym_eq_one hjac
  obtain ⟨r, hr⟩ := hsq
  -- Since `m * p = c + 1`, in `ZMod c` we have `m * p = 1`, so `(r * p)^2 = -m * p^2 = -p`.
  have hmp_zmod : (m : ZMod c) * (p : ZMod c) = 1 := by
    have : ((m * p : ℕ) : ZMod c) = ((c + 1 : ℕ) : ZMod c) := by rw [hmp]
    simpa using this
  let x : ZMod c := r * (p : ZMod c)
  have hx : x ^ 2 = -(p : ZMod c) := by
    calc x ^ 2 = (r * r) * ((p : ZMod c) * (p : ZMod c)) := by dsimp only [x]; ring
      _ = (-(m : ZMod c)) * ((p : ZMod c) * (p : ZMod c)) := by
          rw [← hr]; push_cast; rfl
      _ = -(((m : ZMod c) * (p : ZMod c)) * (p : ZMod c)) := by ring
      _ = -(p : ZMod c) := by rw [hmp_zmod, one_mul]
  refine ⟨(x.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, hx, neg_add_cancel]

/-- Extract a positive cofactor `p > 0` with `t = m * p` from `t % m = 0` and `0 < t`. -/
private theorem exists_pos_mul_of_mod_eq_zero {m t : ℕ} (ht : 0 < t) (hmod : t % m = 0) :
    ∃ p : ℕ, 0 < p ∧ t = m * p := by
  obtain ⟨p, hmp⟩ := Nat.dvd_of_mod_eq_zero hmod
  refine ⟨p, ?_, hmp⟩
  by_contra hp0
  have hp : p = 0 := by omega
  subst hp; simp at hmp; omega

private theorem isThreeSoS_of_mod_four_eq_one {m : ℕ} (hm : m % 4 = 1) :
    IsThreeSoS (m : ℤ) := by
  have hm_pos : 0 < m := by omega
  let r : ℕ := 2 * m - 1
  have hcop : Nat.Coprime (4 * m) r := by
    have hodd : Nat.Coprime 4 r := by
      have : r % 2 = 1 := by omega
      exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr this)).pow_left 2
    have hcm : Nat.Coprime m r := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd : Nat.gcd m r ∣ 1 := by
        have h1 : Nat.gcd m r ∣ 2 * m := dvd_mul_of_dvd_right (Nat.gcd_dvd_left m r) 2
        have h2 : Nat.gcd m r ∣ r := Nat.gcd_dvd_right m r
        have : 2 * m - r = 1 := by omega
        rw [← this]
        exact Nat.dvd_sub h1 h2
      exact Nat.dvd_one.mp hd
    exact hodd.mul_left hcm
  have hmod_ne : (4 * m : ℕ) ≠ 0 := by omega
  have : NeZero (4 * m) := ⟨hmod_ne⟩
  have hunit : IsUnit (r : ZMod (4 * m)) :=
    (ZMod.isUnit_iff_coprime r (4 * m)).mpr hcop.symm
  obtain ⟨c, hc_gt, hc_prime, hc_mod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) (a := (r : ZMod (4 * m))) hunit (4 * m)
  have hc_modeq : c ≡ r [MOD 4 * m] := (ZMod.natCast_eq_natCast_iff c r (4 * m)).mp hc_mod
  have hc4 : c % 4 = 1 := by
    have h4 : c ≡ r [MOD 4] := hc_modeq.of_dvd (dvd_mul_right 4 m)
    rw [Nat.ModEq] at h4
    omega
  obtain ⟨p, hp_pos, hmp⟩ : ∃ p : ℕ, 0 < p ∧ c + 1 = m * p := by
    apply exists_pos_mul_of_mod_eq_zero (by omega)
    have hm' : c ≡ r [MOD m] := hc_modeq.of_dvd (dvd_mul_left m 4)
    have hadd : c + 1 ≡ r + 1 [MOD m] := hm'.add_right 1
    have hr1 : r + 1 = 2 * m := by omega
    rw [hr1, Nat.ModEq, Nat.mul_mod_left] at hadd
    exact hadd
  have hjac : jacobiSym (-(m : ℤ)) c = 1 := by
    have hc_odd : Odd c := Nat.odd_iff.mpr (by omega)
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hc_odd]
    rw [ZMod.χ₄_nat_one_mod_four hc4, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hc4]
    have hcm : ((c : ℤ) : ℤ) ≡ (-1 : ℤ) [ZMOD (m : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-(p : ℤ), by
        have : (c : ℤ) + 1 = (m : ℤ) * (p : ℤ) := by exact_mod_cast hmp
        linarith⟩
    rw [jacobiSym.mod_left' hcm, jacobiSym.at_neg_one hm_odd, ZMod.χ₄_nat_one_mod_four hm]
  obtain ⟨b, hb⟩ := exists_sq_add_dvd_of_jacobi_eq_one hc_prime hmp.symm hjac
  exact isThreeSoS_of_mordell_congruence hc_prime.pos hp_pos hmp.symm hb

private theorem isThreeSoS_of_mod_four_eq_two {m : ℕ} (hm : m % 4 = 2) :
    IsThreeSoS (m : ℤ) := by
  let m' : ℕ := m / 2
  have hm_eq : m = 2 * m' := by omega
  have hm'_odd : Odd m' := Nat.odd_iff.mpr (by omega)
  let r : ℕ := 4 * m' - 1
  have hcop : Nat.Coprime (8 * m') r := by
    have h8 : Nat.Coprime 8 r := by
      have : r % 2 = 1 := by omega
      exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr this)).pow_left 3
    have hcm' : Nat.Coprime m' r := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd : Nat.gcd m' r ∣ 1 := by
        have h1 : Nat.gcd m' r ∣ 4 * m' := dvd_mul_of_dvd_right (Nat.gcd_dvd_left m' r) 4
        have h2 : Nat.gcd m' r ∣ r := Nat.gcd_dvd_right m' r
        have : 4 * m' - r = 1 := by omega
        rw [← this]
        exact Nat.dvd_sub h1 h2
      exact Nat.dvd_one.mp hd
    exact h8.mul_left hcm'
  have hmod_ne : (8 * m' : ℕ) ≠ 0 := by omega
  have : NeZero (8 * m') := ⟨hmod_ne⟩
  have hunit : IsUnit (r : ZMod (8 * m')) :=
    (ZMod.isUnit_iff_coprime r (8 * m')).mpr hcop.symm
  obtain ⟨c, _, hc_prime, hc_mod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 8 * m') (a := (r : ZMod (8 * m'))) hunit (8 * m')
  have hc_modeq : c ≡ r [MOD 8 * m'] := (ZMod.natCast_eq_natCast_iff c r (8 * m')).mp hc_mod
  have hc8 : c % 8 = 3 := by
    have h8 : c ≡ r [MOD 8] := hc_modeq.of_dvd (dvd_mul_right 8 m')
    rw [Nat.ModEq] at h8
    omega
  obtain ⟨p, hp_pos, hmp⟩ : ∃ p : ℕ, 0 < p ∧ c + 1 = m * p := by
    apply exists_pos_mul_of_mod_eq_zero (by omega)
    have h4m' : c ≡ r [MOD 2 * m'] := hc_modeq.of_dvd ⟨4, by ring⟩
    have hadd : c + 1 ≡ r + 1 [MOD 2 * m'] := h4m'.add_right 1
    have hr1 : r + 1 = 2 * (2 * m') := by omega
    rw [hr1, Nat.ModEq, Nat.mul_mod_left] at hadd
    rw [hm_eq]
    exact hadd
  have hjac : jacobiSym (-(m : ℤ)) c = 1 := by
    have hc_odd : Odd c := Nat.odd_iff.mpr (by omega)
    have hcast : -(m : ℤ) = -2 * (m' : ℤ) := by omega
    rw [hcast, jacobiSym.mul_left, jacobiSym.at_neg_two hc_odd]
    have hcm' : (c : ℤ) ≡ (-1 : ℤ) [ZMOD (m' : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have hmp' : c + 1 = 2 * m' * p := by rw [hmp, hm_eq]
      exact ⟨-(2 * p : ℤ), by
        have : (c : ℤ) + 1 = 2 * (m' : ℤ) * (p : ℤ) := by exact_mod_cast hmp'
        linarith⟩
    have hchi8' : ZMod.χ₈' c = 1 := by
      rw [ZMod.χ₈'_nat_eq_if_mod_eight]; omega
    rw [hchi8', one_mul]
    rcases (by omega : m' % 4 = 1 ∨ m' % 4 = 3) with hm'1 | hm'3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four hm'1 hc_odd,
        jacobiSym.mod_left' hcm', jacobiSym.at_neg_one hm'_odd, ZMod.χ₄_nat_one_mod_four hm'1]
    · have hc4 : c % 4 = 3 := by omega
      rw [jacobiSym.quadratic_reciprocity_three_mod_four hm'3 hc4,
        jacobiSym.mod_left' hcm', jacobiSym.at_neg_one hm'_odd, ZMod.χ₄_nat_three_mod_four hm'3]
      norm_num
  obtain ⟨b, hb⟩ := exists_sq_add_dvd_of_jacobi_eq_one hc_prime hmp.symm hjac
  exact isThreeSoS_of_mordell_congruence hc_prime.pos hp_pos hmp.symm hb

private theorem isThreeSoS_of_mod_eight_eq_three {m : ℕ} (hm : m % 8 = 3) :
    IsThreeSoS (m : ℤ) := by
  let r₀ : ℕ := (m - 1) / 2
  have hr₀_eq : 2 * r₀ + 1 = m := by omega
  have hr₀4 : r₀ % 4 = 1 := by omega
  have hcop : Nat.Coprime (4 * m) r₀ := by
    have h4 : Nat.Coprime 4 r₀ := by
      have : r₀ % 2 = 1 := by omega
      exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr this)).pow_left 2
    have hcm : Nat.Coprime m r₀ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd : Nat.gcd m r₀ ∣ 1 := by
        have h1 : Nat.gcd m r₀ ∣ m := Nat.gcd_dvd_left m r₀
        have h2 : Nat.gcd m r₀ ∣ 2 * r₀ := dvd_mul_of_dvd_right (Nat.gcd_dvd_right m r₀) 2
        have : m - 2 * r₀ = 1 := by omega
        rw [← this]
        exact Nat.dvd_sub h1 h2
      exact Nat.dvd_one.mp hd
    exact h4.mul_left hcm
  have hmod_ne : (4 * m : ℕ) ≠ 0 := by omega
  have : NeZero (4 * m) := ⟨hmod_ne⟩
  have hunit : IsUnit (r₀ : ZMod (4 * m)) :=
    (ZMod.isUnit_iff_coprime r₀ (4 * m)).mpr hcop.symm
  obtain ⟨q, _, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) (a := (r₀ : ZMod (4 * m))) hunit (4 * m)
  have hq_modeq : q ≡ r₀ [MOD 4 * m] := (ZMod.natCast_eq_natCast_iff q r₀ (4 * m)).mp hq_mod
  have hq4 : q % 4 = 1 := by
    have h4 : q ≡ r₀ [MOD 4] := hq_modeq.of_dvd (dvd_mul_right 4 m)
    rw [Nat.ModEq] at h4; omega
  obtain ⟨p, hp_pos, hmp⟩ : ∃ p : ℕ, 0 < p ∧ 2 * q + 1 = m * p := by
    apply exists_pos_mul_of_mod_eq_zero (by omega)
    have hm' : q ≡ r₀ [MOD m] := hq_modeq.of_dvd (dvd_mul_left m 4)
    have hadd : 2 * q + 1 ≡ 2 * r₀ + 1 [MOD m] := (hm'.mul_left 2).add_right 1
    rw [hr₀_eq, Nat.ModEq, Nat.mod_self] at hadd
    exact hadd
  have hjac : jacobiSym (-(m : ℤ)) q = 1 := by
    have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hq_odd,
      ZMod.χ₄_nat_one_mod_four hq4, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hq4]
    have h2q : (2 : ℤ) * (q : ℤ) ≡ (-1 : ℤ) [ZMOD (m : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-(p : ℤ), by
        have : 2 * (q : ℤ) + 1 = (m : ℤ) * (p : ℤ) := by exact_mod_cast hmp
        linarith⟩
    have hchi8m : ZMod.χ₈ m = -1 := by
      rw [ZMod.χ₈_nat_eq_if_mod_eight]; omega
    have hchi4m : ZMod.χ₄ m = -1 := ZMod.χ₄_nat_three_mod_four (by omega)
    have hmul : jacobiSym 2 m * jacobiSym q m = jacobiSym (-1) m := by
      rw [← jacobiSym.mul_left, jacobiSym.mod_left' h2q]
    rw [jacobiSym.at_two hm_odd, jacobiSym.at_neg_one hm_odd, hchi8m, hchi4m] at hmul
    linarith
  -- Solve `b₁^2 ≡ -p [ZMOD q]` and adjust parity modulo `2` to get `2 * q ∣ b^2 + p`.
  have : Fact q.Prime := ⟨hq_prime⟩
  have hsq : IsSquare ((-(m : ℤ) : ℤ) : ZMod q) := ZMod.isSquare_of_jacobiSym_eq_one hjac
  obtain ⟨r, hr⟩ := hsq
  have hmp_zmod : (m : ZMod q) * (p : ZMod q) = 1 := by
    have : ((m * p : ℕ) : ZMod q) = ((2 * q + 1 : ℕ) : ZMod q) := by rw [← hmp]
    simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using this
  let x : ZMod q := r * (p : ZMod q)
  have hx : x ^ 2 = -(p : ZMod q) := by
    calc x ^ 2 = (r * r) * ((p : ZMod q) * (p : ZMod q)) := by dsimp only [x]; ring
      _ = (-(m : ZMod q)) * ((p : ZMod q) * (p : ZMod q)) := by
          rw [← hr]; push_cast; rfl
      _ = -(((m : ZMod q) * (p : ZMod q)) * (p : ZMod q)) := by ring
      _ = -(p : ZMod q) := by rw [hmp_zmod, one_mul]
  let b₁ : ℤ := (x.val : ℤ)
  have hq_dvd : (q : ℤ) ∣ b₁ ^ 2 + (p : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [b₁]
    rw [ZMod.natCast_zmod_val, hx, neg_add_cancel]
  let b : ℤ := if (b₁ ^ 2 + (p : ℤ)) % 2 = 0 then b₁ else b₁ + (q : ℤ)
  have h2q_dvd : ((2 * q : ℕ) : ℤ) ∣ b ^ 2 + (p : ℤ) := by
    have hq_dvd' : (q : ℤ) ∣ b ^ 2 + (p : ℤ) := by
      dsimp only [b]
      split_ifs
      · exact hq_dvd
      · have : (b₁ + (q : ℤ)) ^ 2 + (p : ℤ) =
            (b₁ ^ 2 + (p : ℤ)) + (q : ℤ) * (2 * b₁ + (q : ℤ)) := by ring
        rw [this]
        exact dvd_add hq_dvd (dvd_mul_right _ _)
    have h2_dvd' : (2 : ℤ) ∣ b ^ 2 + (p : ℤ) := by
      have hq_odd_z : (q : ℤ) % 2 = 1 := by omega
      dsimp only [b]
      split_ifs with heven
      · exact Int.dvd_of_emod_eq_zero heven
      · apply Int.dvd_of_emod_eq_zero
        have heq : (b₁ + (q : ℤ)) ^ 2 + (p : ℤ) =
            (b₁ ^ 2 + (p : ℤ)) + 2 * (b₁ * (q : ℤ)) + (q : ℤ) ^ 2 := by ring
        have hqsq : (q : ℤ) ^ 2 % 2 = 1 := by
          rw [sq, Int.mul_emod, hq_odd_z]; norm_num
        have hmod2 : ((b₁ ^ 2 + (p : ℤ)) + 2 * (b₁ * (q : ℤ)) + (q : ℤ) ^ 2) % 2 =
            ((b₁ ^ 2 + (p : ℤ)) % 2 + (q : ℤ) ^ 2 % 2) % 2 := by
          rw [Int.add_emod, Int.add_emod _ (2 * _), Int.mul_emod_right, add_zero, Int.emod_emod]
        rw [heq, hmod2, hqsq]
        omega
    have hcop2q : IsCoprime (2 : ℤ) (q : ℤ) := by
      exact_mod_cast (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : q % 2 = 1)))
    simpa [Nat.cast_mul] using hcop2q.mul_dvd h2_dvd' hq_dvd'
  exact isThreeSoS_of_mordell_congruence (by have := hq_prime.pos; omega) hp_pos hmp.symm h2q_dvd

/-! ### Main Theorem (`thm:threesqtheorem`) -/

/-- **Legendre's Three-Squares Theorem** (`thm:threesqtheorem`, Legendre 1797 / Gauss 1801 /
Mordell 1958): a natural number `n` is a sum of three integer squares if and only if `n` is not
of the form `4^a (8k + 7)` with `a, k ∈ ℕ`. -/
theorem isThreeSoS_nat_iff (n : ℕ) :
    IsThreeSoS (n : ℤ) ↔ ¬ ∃ a k : ℕ, n = 4 ^ a * (8 * k + 7) := by
  constructor
  · rintro h ⟨a, k, rfl⟩
    exact not_isThreeSoS_four_pow_mul_eight_add_seven a k h
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hnot
      by_cases hn0 : n = 0
      · subst hn0; exact ⟨0, 0, 0, by norm_num⟩
      · by_cases h4 : 4 ∣ n
        · obtain ⟨m, rfl⟩ := h4
          have hm_lt : m < 4 * m := by omega
          have hm_not : ¬ ∃ a k : ℕ, m = 4 ^ a * (8 * k + 7) := by
            rintro ⟨a, k, rfl⟩
            exact hnot ⟨a + 1, k, by ring⟩
          obtain ⟨x, y, z, hm_eq⟩ := ih m hm_lt hm_not
          refine ⟨2 * x, 2 * y, 2 * z, ?_⟩
          push_cast at hm_eq ⊢
          linarith
        · have hmod8 : n % 8 ≠ 7 := by
            intro h7
            exact hnot ⟨0, n / 8, by omega⟩
          have hmod4 : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 8 = 3 := by omega
          rcases hmod4 with h1 | h2 | h3
          · exact isThreeSoS_of_mod_four_eq_one h1
          · exact isThreeSoS_of_mod_four_eq_two h2
          · exact isThreeSoS_of_mod_eight_eq_three h3

/-- Integer version of Legendre's Three-Squares Theorem (`thm:threesqtheorem`):
an integer `N` is a sum of three squares iff `0 ≤ N` and `N` is not of the form `4^a (8k + 7)`. -/
theorem isThreeSoS_iff (N : ℤ) :
    IsThreeSoS N ↔ 0 ≤ N ∧ ¬ ∃ a k : ℕ, N = (4 ^ a * (8 * k + 7) : ℕ) := by
  constructor
  · rintro ⟨a, b, c, rfl⟩
    have hnn : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by positivity
    refine ⟨hnn, ?_⟩
    rintro ⟨e, k, heq⟩
    exact not_isThreeSoS_four_pow_mul_eight_add_seven e k ⟨a, b, c, heq.symm⟩
  · rintro ⟨hnn, hnot⟩
    have hnat : ¬ ∃ a k : ℕ, N.toNat = 4 ^ a * (8 * k + 7) := by
      rintro ⟨a, k, heq⟩
      apply hnot
      refine ⟨a, k, ?_⟩
      omega
    have h := (isThreeSoS_nat_iff N.toNat).mpr hnat
    rwa [Int.toNat_of_nonneg hnn] at h

end Papers.arxiv_2403_00115
